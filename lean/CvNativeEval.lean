/-!
The evaluator behind the two theorems that run the whole CakeML compiler, `dafny_compiler_compiled` and `scheme_compiler_compiled`.
This file has only the program, without a proof, and imports nothing: Lake compiles it to machine code, so that `native_decide` runs it at
full speed. `CakeML.CvTranslator.NativeEval` proves that its answers are correct.
HOL4 uses its evaluator `cv_compute` for the same step; that one is ML code inside HOL4's kernel and has no proof.
-/
namespace CvNative

/-- values: numbers and pairs, HOL4's type `cv` -/
inductive V where
  | num (n : Nat)
  | pair (a b : V)
  deriving Inhabited

inductive Op1 where | fst | snd | ispair
inductive Op2 where | add | sub | mul | div | mod | lt | eq | pair

mutual
/-- terms; variables are numbered from the innermost one -/
inductive E where
  | num (n : Nat)
  | var (i : Nat)
  | un (o : Op1) (a : E)
  | bin (o : Op2) (a b : E)
  | cond (c a b : E)
  | lets (a b : E)
  | app (c i : Nat) (as : Args)
inductive Args where
  | nil
  | cons (a : E) (as : Args)
end
instance : Inhabited E := ⟨.num 0⟩

@[inline] def V.n : V → Nat | .num n => n | .pair _ _ => 0

def V.beq : V → V → Bool
  | .num a, .num b => Nat.beq a b
  | .pair a b, .pair c d => match V.beq a c with | true => V.beq b d | false => false
  | _, _ => false

@[inline] def b2v : Bool → V | true => .num 1 | false => .num 0

@[inline] def op1 : Op1 → V → V
  | .fst, .pair a _ => a
  | .snd, .pair _ b => b
  | .ispair, .pair _ _ => .num 1
  | _, .num _ => .num 0

@[inline] def op2 : Op2 → V → V → V
  | .add, a, b => .num (a.n + b.n)
  | .sub, a, b => .num (a.n - b.n)
  | .mul, a, b => .num (a.n * b.n)
  | .div, a, b => .num (a.n / b.n)
  | .mod, a, b => .num (a.n % b.n)
  | .lt, .num a, .num b => b2v (Nat.blt a b)
  | .lt, _, _ => .num 0
  | .eq, a, b => b2v (V.beq a b)
  | .pair, a, b => .pair a b

def get : List V → Nat → V
  | [], _ => .num 0
  | v :: _, 0 => v
  | _ :: vs, i + 1 => get vs i

mutual
/-- the value of a term, if `k` steps are enough; the last call in a function body reuses its stack frame -/
def eval (code : Array (Array E)) : Nat → List V → E → Option V
  | 0, _, _ => none
  | k + 1, env, e => match e with
    | .num n => some (.num n)
    | .var i => some (get env i)
    | .un o a => match eval code k env a with
      | some x => some (op1 o x)
      | none => none
    | .bin o a b => match eval code k env a with
      | some x => match eval code k env b with
        | some y => some (op2 o x y)
        | none => none
      | none => none
    | .cond c a b => match eval code k env c with
      | some (.num (_ + 1)) => eval code k env a
      | some _ => eval code k env b
      | none => none
    | .lets a b => match eval code k env a with
      | some x => eval code k (x :: env) b
      | none => none
    | .app c i as => match evalArgs code k env as with
      | some xs => eval code k xs ((code.getD c #[]).getD i (.num 0))
      | none => none
  termination_by structural k => k
def evalArgs (code : Array (Array E)) : Nat → List V → Args → Option (List V)
  | 0, _, _ => none
  | k + 1, env, as => match as with
    | .nil => some []
    | .cons a as => match eval code k env a with
      | some x => match evalArgs code k env as with
        | some xs => some (x :: xs)
        | none => none
      | none => none
  termination_by structural k => k
end

/-- A value with much sharing, written as a list of nodes: `=5` is a number, `3 1` the pair of the third and the first node before it. The last node is the value. -/
def parseV (s : String) : V :=
  let ns := (s.splitOn ",").foldl (init := (#[] : Array V)) fun ns t =>
    match t.splitOn " " with
    | [a, b] => ns.push (.pair (ns.getD (ns.size - a.toNat!) (.num 0)) (ns.getD (ns.size - b.toNat!) (.num 0)))
    | _ => ns.push (.num ((t.drop 1).toString).toNat!)
  ns.getD (ns.size - 1) (.num 0)

/-- the `k` lowest digits of `n` in base `2 ^ b`, the lowest first, in front of `t`; `digitsCv` of the library -/
def digitsV (b : Nat) : Nat → Nat → V → V
  | 0, _, t => t
  | k + 1, n, t => .pair (.num (n % 2 ^ b)) (digitsV b k (n / 2 ^ b) t)

/-- a list of packed numbers; `packedCv` of the library -/
def packedV (b last : Nat) : List Nat → V
  | [] => .num 0
  | [n] => digitsV b last n (.num 0)
  | n :: m :: l => digitsV b 256 n (packedV b last (m :: l))

/-- the compiler's answer `SOME (code, length, data, length, ffis, 0, syms, conf)` has these parts, with any `syms` -/
def answer (code : V) (nc : Nat) (data : V) (nd : Nat) (ffis conf : V) : Option V → Bool
  | some (.pair (.num 1) (.pair c (.pair (.num n) (.pair d (.pair (.num m) (.pair f (.pair (.num 0) (.pair _ g)))))))) =>
    V.beq c code && Nat.beq n nc && V.beq d data && Nat.beq m nd && V.beq f ffis && V.beq g conf
  | _ => false

end CvNative
