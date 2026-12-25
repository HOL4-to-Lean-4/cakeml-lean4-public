import CakeML.Candle.Prover.Compute.ComputeEval
import CakeML.Basis.Pure.Mlvector

noncomputable section
open Classical
namespace compute_exec
open HOL mlstring ml_monadBase
open compute_syntax (compute_exp uop _CEXP_NUM _NUMERAL num2bit _CEXP_PAIR)
open compute_eval (timeout Equations)

/- HOL4: Overload return[local] = “st_ex_return” -/
local instance : Monad holKernel.M where
  pure := st_ex_return
  bind := st_ex_bind

/- HOL4: Datatype:
  cv = Num num | Pair cv cv -/
inductive cv where
  | Num : Nat → cv
  | Pair : cv → cv → cv
  deriving Inhabited
export cv (Num Pair)

/- HOL4: ⊢ (∀a0 f f0. cv_CASE (Num a0) f f0 = f a0) ∧ ∀a0 a1 f f0. cv_CASE (Pair a0 a1) f f0 = f0 a0 a1 -/
def cv_CASE (x : cv)
    (f0 : Nat → α)
    (f1 : cv → cv → α) :=
  match x with
  | Num x0 => f0 x0
  | Pair x0 x1 => f1 x0 x1

/- HOL4: cv_CONS (internal constructor, no saved equation) -/
opaque cv_CONS : ((Nat) ⊕ (cv × cv)) → cv

/- HOL4: ⊢ (∀a0. cv_size (Num a0) = 1 + a0) ∧ ∀a0 a1. cv_size (Pair a0 a1) = 1 + (cv_size a0 + cv_size a1) -/
def cv_size : cv → Nat
  | Num x0 => 1 + (x0)
  | Pair x0 x1 => 1 + (cv_size x0 + (cv_size x1))

/- HOL4: Datatype:
  ce = Const num
     | Var num
     | Monop (cv -> cv) ce
     | Binop (cv -> cv -> cv) ce ce
     | App num (ce list)
     | If ce ce ce
     | Let ce ce -/
inductive ce where
  | Const : Nat → ce
  | Var : Nat → ce
  | Monop : (cv → cv) → ce → ce
  | Binop : (cv → cv → cv) → ce → ce → ce
  | App : Nat → List ce → ce
  | If : ce → ce → ce → ce
  | Let : ce → ce → ce
  deriving Inhabited
export ce (Const Var Monop Binop App If Let)

/- HOL4: ⊢ (∀a0 f f0 f1 f2 f3 f4 f5. ce_CASE (Const a0) f f0 f1 f2 f3 f4 f5 = f a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5. ce_CASE (Var a0) f f0 f1 f2 f3 f4 f5 = f0 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5. ce_CASE (Monop a0 a1) f f0 f1 f2 f3 f4 f5 = f1 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5. ce_CASE (Binop a0 a1 a2) f f0 f1 f2 f3 f4 f5 = f2 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5. ce_CASE (App a0 a1) f f0 f1 f2 f3 f4 f5 = f3 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5. ce_CASE (If a0 a1 a2) f f0 f1 f2 f3 f4 f5 = f4 a0 a1 a2) ∧
  ∀a0 a1 f f0 f1 f2 f3 f4 f5. ce_CASE (Let a0 a1) f f0 f1 f2 f3 f4 f5 = f5 a0 a1 -/
def ce_CASE (x : ce)
    (f0 : Nat → α)
    (f1 : Nat → α)
    (f2 : (cv → cv) → ce → α)
    (f3 : (cv → cv → cv) → ce → ce → α)
    (f4 : Nat → List ce → α)
    (f5 : ce → ce → ce → α)
    (f6 : ce → ce → α) :=
  match x with
  | Const x0 => f0 x0
  | Var x0 => f1 x0
  | Monop x0 x1 => f2 x0 x1
  | Binop x0 x1 x2 => f3 x0 x1 x2
  | App x0 x1 => f4 x0 x1
  | If x0 x1 x2 => f5 x0 x1 x2
  | Let x0 x1 => f6 x0 x1

/- HOL4: ce_CONS (internal constructor, no saved equation) -/
opaque ce_CONS : ((Nat) ⊕ (Nat) ⊕ ((cv → cv) × ce) ⊕ ((cv → cv → cv) × ce × ce) ⊕ (Nat × List ce) ⊕ (ce × ce × ce) ⊕ (ce × ce)) → ce

/- HOL4: ⊢ (∀a0. ce_size (Const a0) = 1 + a0) ∧ (∀a0. ce_size (Var a0) = 1 + a0) ∧
  (∀a0 a1. ce_size (Monop a0 a1) = 1 + ce_size a1) ∧
  (∀a0 a1 a2. ce_size (Binop a0 a1 a2) = 1 + (ce_size a1 + ce_size a2)) ∧
  (∀a0 a1. ce_size (App a0 a1) = 1 + (a0 + list_size ce_size a1)) ∧
  (∀a0 a1 a2. ce_size (If a0 a1 a2) = 1 + (ce_size a0 + (ce_size a1 + ce_size a2))) ∧
  ∀a0 a1. ce_size (Let a0 a1) = 1 + (ce_size a0 + ce_size a1) -/
def ce_size : ce → Nat
  | Const x0 => 1 + (x0)
  | Var x0 => 1 + (x0)
  | Monop x0 x1 => 1 + ((ce_size x1))
  | Binop x0 x1 x2 => 1 + ((ce_size x1 + (ce_size x2)))
  | App x0 x1 => 1 + (x0 + ((x1.map (fun z => 1 + ce_size z)).sum))
  | If x0 x1 x2 => 1 + (ce_size x0 + (ce_size x1 + (ce_size x2)))
  | Let x0 x1 => 1 + (ce_size x0 + (ce_size x1))

/- HOL4: Definition env_lookup_def:
  env_lookup n [] = Num 0 /\
  env_lookup n (x::xs) =
    if n = 0n then x else env_lookup (n-1) xs -/
def env_lookup (n : Nat) : List cv → cv
  | [] => .Num 0
  | x::xs => if n = 0 then x else env_lookup (n-1) xs

/- HOL4: Definition get_code_def:
  get_code f funs =
    if f < length funs then
      return (sub funs f)
    else
      timeout -/
def get_code {α : Type} [Nonempty α] (f : Nat) (funs : regexp_compiler.vector α) : holKernel.M α :=
  if f < regexp_compiler.length funs then pure (regexp_compiler.sub funs f) else timeout

set_option maxHeartbeats 1000000
mutual

/- HOL4: Definition exec_def:
  exec funs env ck (Const n) =
    return (Num n) ∧
  exec funs env ck (Var n) =
    return (env_lookup n env) ∧
  exec funs env ck (Monop m x) =
    do
      v <- exec funs env ck x;
      return (m v)
    od ∧
  exec funs env ck (Binop b x y) =
    do
      v <- exec funs env ck x;
      w <- exec funs env ck y;
      return (b v w)
    od ∧
  exec funs env ck (App f xs) =
    (if ck = 0 then timeout else
    do
      vs <- exec_list funs env ck xs [];
      c <- get_code f funs;
      exec funs vs (ck-1n) c
    od) ∧
  exec funs env ck (Let x y) =
    (if ck = 0 then timeout else
    do
      v <- exec funs env ck x;
      exec funs (v::env) (ck-1) y
    od) ∧
  exec funs env ck (If x y z) =
    do
      v <- exec funs env ck x;
      exec funs env ck (case v of
                        | Num n    => if n = 0 then z else y
                        | Pair _ _ => z)
    od ∧
  exec_list funs env ck [] acc =
    return acc ∧
  exec_list funs env ck (x::xs) acc =
    do
      v <- exec funs env ck x;
      exec_list funs env ck xs (v::acc)
    od -/
def exec (funs : regexp_compiler.vector ce) (env : List cv) (ck : Nat) : ce → holKernel.M cv
  | .Const n => pure (.Num n)
  | .Var n => pure (env_lookup n env)
  | .Monop m x => do return m (← exec funs env ck x)
  | .Binop b x y => do
    let v ← exec funs env ck x
    let w ← exec funs env ck y
    return b v w
  | .App f xs => do
    if ck = 0 then timeout else
    let vs ← exec_list funs env ck xs []
    let c ← get_code f funs
    exec funs vs (ck-1) c
  | .Let x y => do
    if ck = 0 then timeout else
    let v ← exec funs env ck x
    exec funs (v::env) (ck-1) y
  | .If x y z => do
    match ← exec funs env ck x with
    | .Num 0 | .Pair _ _ => exec funs env ck z
    | .Num _ => exec funs env ck y
termination_by e => (ck, sizeOf e)
decreasing_by all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; simp <;> omega

/- HOL4: exec_list funs env ck [] acc =
    return acc ∧
  exec_list funs env ck (x::xs) acc =
    do
      v <- exec funs env ck x;
      exec_list funs env ck xs (v::acc)
    od -/
def exec_list (funs : regexp_compiler.vector ce) (env : List cv) (ck : Nat) :
    List ce → List cv → holKernel.M (List cv)
  | [], acc => pure acc
  | x::xs, acc => do
    let v ← exec funs env ck x
    exec_list funs env ck xs (v::acc)
termination_by xs _ => (ck, sizeOf xs)
decreasing_by all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; simp <;> omega
end

/- HOL4: Definition monop_fst_def:
  monop_fst = λx. case x of Pair y z => y | _ => Num 0 -/
def monop_fst : cv → cv | .Pair y _ => y | _ => .Num 0

/- HOL4: Definition monop_snd_def:
  monop_snd = λx. case x of Pair y z => z | _ => Num 0 -/
def monop_snd : cv → cv | .Pair _ z => z | _ => .Num 0

/- HOL4: Definition monop_ispair_def:
  monop_ispair = λx. case x of Pair y z => Num 1 | _ => Num 0 -/
def monop_ispair : cv → cv | .Pair _ _ => .Num 1 | _ => .Num 0

/- HOL4: Definition monop_def:
  monop Fst = monop_fst ∧
  monop Snd = monop_snd ∧
  monop IsPair = monop_ispair -/
def monop : uop → cv → cv
  | .Fst => monop_fst
  | .Snd => monop_snd
  | .Ispair => monop_ispair

/- HOL4: Definition to_num_def[simp]:
  to_num (Pair _ _) = 0 ∧
  to_num ((Num n):cv) = n -/
def to_num : cv → Nat | .Pair _ _ => 0 | .Num n => n

/- HOL4: Definition cv_T_def:
  cv_T = Num 1 : cv -/
def cv_T := Num 1

/- HOL4: Definition cv_F_def:
  cv_F = Num 0 : cv -/
def cv_F := Num 0

/- HOL4: Definition binop_add_def:
  binop_add = λx y. Num (to_num x + to_num y) -/
def binop_add (a b : cv) := Num (to_num a + to_num b)

/- HOL4: Definition binop_sub_def:
  binop_sub = λx y. Num (to_num x - to_num y) -/
def binop_sub (a b : cv) := Num (to_num a - to_num b)

/- HOL4: Definition binop_mul_def:
  binop_mul = λx y. Num (to_num x * to_num y) -/
def binop_mul (a b : cv) := Num (to_num a * to_num b)

/- HOL4: Definition binop_div_def:
  binop_div = λx y. Num (let k = to_num y in if k = 0 then 0 else to_num x DIV k) -/
def binop_div (a b : cv) := Num (compute_syntax.SAFEDIV (to_num a) (to_num b))

/- HOL4: Definition binop_mod_def:
  binop_mod =
    λx y. Num (let k = to_num y in if k = 0 then to_num x else to_num x MOD k) -/
def binop_mod (a b : cv) := Num (compute_syntax.SAFEMOD (to_num a) (to_num b))

/- HOL4: Definition binop_eq_def:
  binop_eq = λx y. if x = y then cv_T else cv_F -/
def binop_eq (x y : α) := if x = y then cv_T else cv_F

/- HOL4: Definition binop_less_def:
  binop_less =
    λx y. case x of
          | Pair _ _ => cv_F
          | Num n    => case y of
                        | Pair _ _ => cv_F
                        | Num m    => if n < m then cv_T else cv_F -/
def binop_less : cv → cv → cv
  | .Num n, .Num m => if n < m then cv_T else cv_F
  | _, _ => cv_F

/- HOL4: Definition binop_def:
  binop op =
    case op of
    | Add => binop_add
    | Sub => binop_sub
    | Mul => binop_mul
    | Div => binop_div
    | Mod => binop_mod
    | Eq => binop_eq
    | Less => binop_less -/
def binop : compute_syntax.binop → cv → cv → cv
  | .Add => binop_add
  | .Sub => binop_sub
  | .Mul => binop_mul
  | .Div => binop_div
  | .Mod => binop_mod
  | .Eq => binop_eq
  | .Less => binop_less

/- HOL4: Definition to_ce_def:
  to_ce (eqs:(mlstring # mlstring list # compute_exp) list)
    args ((Var v):compute_exp) = Var (findi v args) ∧
  to_ce eqs args (Num n) = Const n ∧
  to_ce eqs args (Pair x y) =
    Binop Pair (to_ce eqs args x) (to_ce eqs args y) ∧
  to_ce eqs args (If x y z) =
    If (to_ce eqs args x) (to_ce eqs args y) (to_ce eqs args z) ∧
  to_ce eqs args (Let s x y) =
    Let (to_ce eqs args x) (to_ce eqs (s::args) y) ∧
  to_ce eqs args (Uop m x) =
    Monop (monop m) (to_ce eqs args x) ∧
  to_ce eqs args (Binop b x y) =
    Binop (binop b) (to_ce eqs args x) (to_ce eqs args y) ∧
  to_ce eqs args (App f xs) =
    App (findi f (MAP FST eqs)) (MAP (to_ce eqs args) xs) -/
def to_ce (eqs : Equations) (args : List mlstring) : compute_exp → ce
  | .Var v => .Var (HOL.findi v args)
  | .Num n => .Const n
  | .Pair x y => .Binop Pair (to_ce eqs args x) (to_ce eqs args y)
  | .If x y z => .If (to_ce eqs args x) (to_ce eqs args y) (to_ce eqs args z)
  | .Let s x y => .Let (to_ce eqs args x) (to_ce eqs (s::args) y)
  | .Uop m x => .Monop (monop m) (to_ce eqs args x)
  | .Binop b x y => .Binop (binop b) (to_ce eqs args x) (to_ce eqs args y)
  | .App f xs => .App (HOL.findi f (eqs.map Prod.fst)) (xs.map (to_ce eqs args))

/- HOL4: Definition compile_to_ce_def:
  compile_to_ce eqs (n,args,body) = to_ce eqs (REVERSE args) body -/
def compile_to_ce (eqs : Equations) (p : α × List mlstring × compute_exp) :=
  to_ce eqs p.2.1.reverse p.2.2

/- HOL4: Definition build_funs_def:
  build_funs eqs = Vector ((MAP (compile_to_ce eqs) eqs) : ce list) -/
def build_funs (eqs : Equations) := regexp_compiler.Vector (eqs.map (compile_to_ce eqs))

/- HOL4: Definition cv2term_def:
  cv2term ((Num n):cv) = _CEXP_NUM (_NUMERAL (num2bit n)) ∧
  cv2term (Pair p q)   = _CEXP_PAIR (cv2term p) (cv2term q) -/
def cv2term : cv → holSyntax.term
  | .Num n => _CEXP_NUM (_NUMERAL (num2bit n))
  | .Pair p q => _CEXP_PAIR (cv2term p) (cv2term q)

end compute_exec
