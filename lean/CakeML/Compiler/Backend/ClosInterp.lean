import CakeML.Compiler.Backend.ClosLang

/-! Translation of CakeML `compiler/backend/clos_interpScript.sml`: an interpreter for closLang
expressions written in closLang. The `[local]` overloads `V`, `IsCase`, `GetEl`, `CallInterp` and
`CallInterpList` of the script are local macros here, so the definitions contain their expansions. -/

open Classical
noncomputable section
namespace clos_interp
open HOL backend_common closLang

/- HOL4: can_interpret_op (BlockOp (Cons tag)) l = (l = 0n ∨ tag < 3n) ∧
  can_interpret_op (IntOp (Const i)) l = (l = 0) ∧
  can_interpret_op (GlobOp (Global n)) l = (l = 0) ∧
  can_interpret_op (BlockOp (Constant c)) l = (l = 0) ∧
  can_interpret_op _ l = F -/
def can_interpret_op : op → Nat → Prop
  | .BlockOp (.Cons tag), l => l = 0 ∨ tag < 3
  | .IntOp (.Const _), l => l = 0
  | .GlobOp (.Global _), l => l = 0
  | .BlockOp (.Constant _), l => l = 0
  | _, _ => False

/- HOL4: can_interpret ((Var t n):closLang$exp) = T ∧
  can_interpret (If t e1 e2 e3) =
    (can_interpret e1 ∧ can_interpret e2 ∧ can_interpret e3) ∧
  can_interpret (Let t es e) = (can_interpret e ∧ can_interpret_list es) ∧
  can_interpret (Op t p es) =
    (can_interpret_op p (LENGTH es) ∧ can_interpret_list es) ∧
  can_interpret (Raise t e) = can_interpret e ∧
  can_interpret (Tick t e) = can_interpret e ∧
  can_interpret (Fn _ _ _ _ e) = F ∧
  can_interpret (Handle t e1 e2) = (can_interpret e1 ∧ can_interpret e2) ∧
  can_interpret (Call _ _ _ es) = F ∧
  can_interpret (App _ opt e es) =
    (IS_NONE opt ∧ can_interpret e ∧ can_interpret_list es ∧ LENGTH es = 1) ∧
  can_interpret (Letrec _ _ _ fns e) = F ∧
  can_interpret_list [] = T ∧
  can_interpret_list (x::xs) = (can_interpret x ∧ can_interpret_list xs) -/
mutual
def can_interpret : exp → Prop
  | .Var _ _ => True
  | .If _ e1 e2 e3 => can_interpret e1 ∧ can_interpret e2 ∧ can_interpret e3
  | .Let _ es e => can_interpret e ∧ can_interpret_list es
  | .Op _ p es => can_interpret_op p (LENGTH es) ∧ can_interpret_list es
  | .Raise _ e => can_interpret e
  | .Tick _ e => can_interpret e
  | .Fn _ _ _ _ _ => False
  | .Handle _ e1 e2 => can_interpret e1 ∧ can_interpret e2
  | .Call _ _ _ _ => False
  | .App _ opt e es => IS_NONE opt ∧ can_interpret e ∧ can_interpret_list es ∧ LENGTH es = 1
  | .Letrec _ _ _ _ _ => False

def can_interpret_list : List exp → Prop
  | [] => True
  | x :: xs => can_interpret x ∧ can_interpret_list xs
end

/- HOL4: check_size_op k (BlockOp (Cons tag)) l = (if l = 0:num then k else k-1:num) ∧
  check_size_op k (IntOp (Const i)) l = (k:num) ∧
  check_size_op k (GlobOp (Global n)) l = k ∧
  check_size_op k _ l = k-1 -/
def check_size_op (k : Nat) : op → Nat → Nat
  | .BlockOp (.Cons _), l => if l = 0 then k else k - 1
  | .IntOp (.Const _), _ => k
  | .GlobOp (.Global _), _ => k
  | _, _ => k - 1

/- HOL4: check_size k ((Var t n):closLang$exp) = (k:num) ∧
  check_size k (If t e1 e2 e3) =
    (let k = check_size k e1 in if k = 0 then 0 else
       let k = check_size k e2 in if k = 0 then 0 else
         check_size k e3) ∧
  check_size k (Let t es e) =
    (let k = check_size_list k es in if k = 0 then 0 else
       check_size k e) ∧
  check_size k (Op t p es) =
    (let k = check_size_op k p (LENGTH es) in if k = 0 then 0 else
       check_size_list k es) ∧
  check_size k (Raise t e) = check_size k e ∧
  check_size k (Tick t e) = check_size k e ∧
  check_size k (Fn _ _ _ _ e) = k ∧
  check_size k (Handle t e1 e2) =
    (let k = check_size k e1 in if k = 0 then 0 else
       check_size k e2) ∧
  check_size k (Call _ _ _ es) = k ∧
  check_size k (App _ _ e es) =
    (let k = check_size (k - 1) e in if k = 0 then 0 else
       check_size_list k es) ∧
  check_size k (Letrec _ _ _ fns e) = k ∧
  check_size_list k [] = k ∧
  check_size_list k (x::xs) =
    (let k = check_size k x in if k = 0 then 0 else
       check_size_list k xs) -/
mutual
def check_size : Nat → exp → Nat
  | k, .Var _ _ => k
  | k, .If _ e1 e2 e3 =>
      let k := check_size k e1
      if k = 0 then 0 else
        let k := check_size k e2
        if k = 0 then 0 else check_size k e3
  | k, .Let _ es e =>
      let k := check_size_list k es
      if k = 0 then 0 else check_size k e
  | k, .Op _ p es =>
      let k := check_size_op k p (LENGTH es)
      if k = 0 then 0 else check_size_list k es
  | k, .Raise _ e => check_size k e
  | k, .Tick _ e => check_size k e
  | k, .Fn _ _ _ _ _ => k
  | k, .Handle _ e1 e2 =>
      let k := check_size k e1
      if k = 0 then 0 else check_size k e2
  | k, .Call _ _ _ _ => k
  | k, .App _ _ e es =>
      let k := check_size (k - 1) e
      if k = 0 then 0 else check_size_list k es
  | k, .Letrec _ _ _ _ _ => k

def check_size_list : Nat → List exp → Nat
  | k, [] => k
  | k, x :: xs =>
      let k := check_size k x
      if k = 0 then 0 else check_size_list k xs
end

/- HOL4: nontrivial_size e = (check_size 8 e = 0) -/
def nontrivial_size (e : exp) : Prop := check_size 8 e = 0

/- HOL4: to_constant_op (IntOp (Const i)) l cs = ConstCons 1 [ConstInt i] ∧
  to_constant_op (BlockOp (Constant c)) l cs = ConstCons 1 [c] ∧
  to_constant_op (GlobOp (Global n)) l cs = ConstCons 2 [ConstInt (& n)] ∧
  to_constant_op (BlockOp (Cons tag)) l cs =
    (if l = 0n then ConstCons 1 [ConstCons tag []]
               else ConstCons (tag + 5) [cs]) ∧
  to_constant_op _ l cs = ConstInt 0 -/
def to_constant_op : op → Nat → const → const
  | .IntOp (.Const i), _, _ => ConstCons 1 [ConstInt i]
  | .BlockOp (.Constant c), _, _ => ConstCons 1 [c]
  | .GlobOp (.Global n), _, _ => ConstCons 2 [ConstInt (n : Int)]
  | .BlockOp (.Cons tag), l, cs =>
      if l = 0 then ConstCons 1 [ConstCons tag []] else ConstCons (tag + 5) [cs]
  | _, _, _ => ConstInt 0

/- HOL4: to_constant ((Var t n):closLang$exp) =
    ConstCons 0 [ConstInt (& n)] ∧
  to_constant (App _ _ e es) =
    ConstCons 0 [to_constant e; case es of [] => ConstInt 0 | (e1::_) => to_constant e1] ∧
  to_constant (If t e1 e2 e3) =
    ConstCons 0 [to_constant e1; to_constant e2; to_constant e3] ∧
  to_constant (Let t es e) = ConstCons 1 [to_constant_list es; to_constant e] ∧
  to_constant (Op t p es) = to_constant_op p (LENGTH es) (to_constant_list es) ∧
  to_constant (Raise t e) = ConstCons 3 [to_constant e] ∧
  to_constant (Tick t e) = ConstCons 4 [to_constant e] ∧
  to_constant (Handle t e1 e2) = ConstCons 2 [to_constant e1; to_constant e2] ∧
  to_constant (Fn _ _ _ _ e) = ConstInt 0 ∧
  to_constant (Call _ _ _ es) = ConstInt 0 ∧
  to_constant (Letrec _ _ _ fns e) = ConstInt 0 ∧
  to_constant_list [] = ConstCons 0 [] ∧
  to_constant_list (x::xs) = ConstCons 0 [to_constant x; to_constant_list xs] -/
mutual
def to_constant : exp → const
  | .Var _ n => ConstCons 0 [ConstInt (n : Int)]
  | .App _ _ e es =>
      ConstCons 0 [to_constant e, match es with | [] => ConstInt 0 | e1 :: _ => to_constant e1]
  | .If _ e1 e2 e3 => ConstCons 0 [to_constant e1, to_constant e2, to_constant e3]
  | .Let _ es e => ConstCons 1 [to_constant_list es, to_constant e]
  | .Op _ p es => to_constant_op p (LENGTH es) (to_constant_list es)
  | .Raise _ e => ConstCons 3 [to_constant e]
  | .Tick _ e => ConstCons 4 [to_constant e]
  | .Handle _ e1 e2 => ConstCons 2 [to_constant e1, to_constant e2]
  | .Fn _ _ _ _ _ => ConstInt 0
  | .Call _ _ _ _ => ConstInt 0
  | .Letrec _ _ _ _ _ => ConstInt 0

def to_constant_list : List exp → const
  | [] => ConstCons 0 []
  | x :: xs => ConstCons 0 [to_constant x, to_constant_list xs]
end

/-! The interpreter as a closLang program. -/

/- HOL4: Overload V[local] = “Var None” -/
local macro:max "V" n:num : term => `(exp.Var tra.None $n)

/- HOL4: Overload IsCase[local] = “λtag len. If None (Op None (BlockOp (TagLenEq tag len)) [V 0])” -/
local macro:max "IsCase" tag:num len:num : term =>
  `(exp.If tra.None (exp.Op tra.None (op.BlockOp (block_op.TagLenEq $tag $len)) [exp.Var tra.None 0]))

/- HOL4: Overload GetEl[local] = “λn x. Op None (BlockOp (ElemAt n)) [x]” -/
local macro "GetEl" n:num x:term:max : term =>
  `(exp.Op tra.None (op.BlockOp (block_op.ElemAt $n)) [$x])

/- HOL4: Overload CallInterp[local] =
  “λenv x. App None NONE (App None NONE (App None NONE (Op None (GlobOp (Global 0)) [])
            [env]) [Op None (BlockOp (Cons 0)) []]) [x]” -/
local macro "CallInterp" env:term:max x:term:max : term =>
  `(exp.App tra.None none (exp.App tra.None none
      (exp.App tra.None none (exp.Op tra.None (op.GlobOp (glob_op.Global 0)) []) [$env])
      [exp.Op tra.None (op.BlockOp (block_op.Cons 0)) []]) [$x])

/- HOL4: Overload CallInterpList[local] =
  “λenv x. App None NONE (App None NONE (App None NONE (Op None (GlobOp (Global 0)) [])
            [env]) [Op None (BlockOp (Cons 1)) []]) [x]” -/
local macro "CallInterpList" env:term:max x:term:max : term =>
  `(exp.App tra.None none (exp.App tra.None none
      (exp.App tra.None none (exp.Op tra.None (op.GlobOp (glob_op.Global 0)) []) [$env])
      [exp.Op tra.None (op.BlockOp (block_op.Cons 1)) []]) [$x])

/- HOL4: clos_interp_el =
    If None (Op None (BlockOp (EqualConst (Int 0))) [V 1])
      (GetEl 0 $ V 0) $
    App None NONE (App None NONE (V 2)
      [Op None (IntOp Sub) [Op None (IntOp (Const 1)) []; V 1]]) [GetEl 1 $ V 0] -/
def clos_interp_el : exp :=
  .If .None (.Op .None (.BlockOp (.EqualConst (.Int 0))) [V 1])
    (GetEl 0 (V 0)) <|
  .App .None none (.App .None none (V 2)
    [.Op .None (.IntOp .Sub) [.Op .None (.IntOp (.Const 1)) [], V 1]]) [GetEl 1 (V 0)]

/- HOL4: clos_interp_rev =
    If None (Op None (BlockOp (LenEq 0)) [V 1])
      (V 0) $
    App None NONE (App None NONE (V 2)
      [GetEl 1 $ V 1]) [Op None (BlockOp (Cons 0)) [V 0; GetEl 0 $ V 1]] -/
def clos_interp_rev : exp :=
  .If .None (.Op .None (.BlockOp (.LenEq 0)) [V 1])
    (V 0) <|
  .App .None none (.App .None none (V 2)
    [GetEl 1 (V 1)]) [.Op .None (.BlockOp (.Cons 0)) [V 0, GetEl 0 (V 1)]]

/- HOL4: clos_interpreter_body =
      If None (V 1) (* is _list version *)
        (If None (Op None (BlockOp (LenEq 0)) [V 0]) (V 0) $
           Let None [CallInterp (V 2) (GetEl 0 $ V 0);
                     CallInterpList (V 2) (GetEl 1 $ V 0)] $
             (Op None (BlockOp (Cons 0)) [V 1; V 0])) $
      (* normal cases *)
      IsCase 0 2 (* App *)
        (App None NONE (CallInterp (V 2) (GetEl 0 $ V 0))
                       [CallInterp (V 2) (GetEl 1 $ V 0)]) $
      IsCase 1 1 (* Constant *)
        (GetEl 0 $ V 0) $
      IsCase 2 1 (* Global *)
        (Op None (GlobOp (Global 0)) [GetEl 0 $ V 0]) $
      IsCase 0 1 (* Var *)
        (Letrec [] NONE NONE
           [(1,Fn (implode "") NONE NONE 1 clos_interp_el)] $
           App None NONE (App None NONE (V 0) [GetEl 0 $ V 1]) [V 3]) $
      IsCase 1 2 (* Let *)
        (Let None [CallInterpList (V 2) (GetEl 0 $ V 0)] $
           CallInterp (Op None (BlockOp ListAppend) [V 3; V 0]) (GetEl 1 $ V 1)) $
      IsCase 2 2 (* Handle *)
        (Handle None (CallInterp (V 2) (GetEl 0 $ V 0)) $
           CallInterp (Op None (BlockOp (Cons 0)) [V 3; V 0]) (GetEl 1 $ V 1)) $
      IsCase 0 3 (* If *)
        (If None (CallInterp (V 2) (GetEl 0 $ V 0))
                 (CallInterp (V 2) (GetEl 1 $ V 0))
                 (CallInterp (V 2) (GetEl 2 $ V 0))) $
      IsCase 3 1 (* Raise *)
        (Raise None (CallInterp (V 2) (GetEl 0 $ V 0))) $
      IsCase 4 1 (* Tick *)
        (CallInterp (V 2) (GetEl 0 $ V 0)) $
      (* Cons for non-empty payload *)
      Let None [CallInterpList (V 2) (GetEl 0 $ V 0)] $
      Letrec [] NONE NONE
        [(1,Fn (implode "") NONE NONE 1 clos_interp_rev)] $
      Let None [App None NONE (App None NONE (V 0) [V 1]) [Op None (BlockOp (Cons 0)) []]] $
      Let None [V 3] $
      IsCase 5 1 (* Cons 0 *) (Op None (BlockOp (FromList 0)) [V 1]) $
      IsCase 6 1 (* Cons 1 *) (Op None (BlockOp (FromList 1)) [V 1]) $
      IsCase 7 1 (* Cons 2 *) (Op None (BlockOp (FromList 2)) [V 1]) $
      Op None (BlockOp (Cons 0)) [] -/
def clos_interpreter_body : exp :=
  .If .None (V 1)
    (.If .None (.Op .None (.BlockOp (.LenEq 0)) [V 0]) (V 0) <|
       .Let .None [CallInterp (V 2) (GetEl 0 (V 0)),
                   CallInterpList (V 2) (GetEl 1 (V 0))] <|
         (.Op .None (.BlockOp (.Cons 0)) [V 1, V 0])) <|
  IsCase 0 2
    (.App .None none (CallInterp (V 2) (GetEl 0 (V 0)))
                     [CallInterp (V 2) (GetEl 1 (V 0))]) <|
  IsCase 1 1
    (GetEl 0 (V 0)) <|
  IsCase 2 1
    (.Op .None (.GlobOp (.Global 0)) [GetEl 0 (V 0)]) <|
  IsCase 0 1
    (.Letrec [] none none
       [(1, .Fn (mlstring.implode (lit "")) none none 1 clos_interp_el)] <|
       .App .None none (.App .None none (V 0) [GetEl 0 (V 1)]) [V 3]) <|
  IsCase 1 2
    (.Let .None [CallInterpList (V 2) (GetEl 0 (V 0))] <|
       CallInterp (.Op .None (.BlockOp .ListAppend) [V 3, V 0]) (GetEl 1 (V 1))) <|
  IsCase 2 2
    (.Handle .None (CallInterp (V 2) (GetEl 0 (V 0))) <|
       CallInterp (.Op .None (.BlockOp (.Cons 0)) [V 3, V 0]) (GetEl 1 (V 1))) <|
  IsCase 0 3
    (.If .None (CallInterp (V 2) (GetEl 0 (V 0)))
               (CallInterp (V 2) (GetEl 1 (V 0)))
               (CallInterp (V 2) (GetEl 2 (V 0)))) <|
  IsCase 3 1
    (.Raise .None (CallInterp (V 2) (GetEl 0 (V 0)))) <|
  IsCase 4 1
    (CallInterp (V 2) (GetEl 0 (V 0))) <|
  .Let .None [CallInterpList (V 2) (GetEl 0 (V 0))] <|
  .Letrec [] none none
    [(1, .Fn (mlstring.implode (lit "")) none none 1 clos_interp_rev)] <|
  .Let .None [.App .None none (.App .None none (V 0) [V 1]) [.Op .None (.BlockOp (.Cons 0)) []]] <|
  .Let .None [V 3] <|
  IsCase 5 1 (.Op .None (.BlockOp (.FromList 0)) [V 1]) <|
  IsCase 6 1 (.Op .None (.BlockOp (.FromList 1)) [V 1]) <|
  IsCase 7 1 (.Op .None (.BlockOp (.FromList 2)) [V 1]) <|
  .Op .None (.BlockOp (.Cons 0)) []

/- HOL4: clos_interpreter =
    Fn (implode "env") NONE NONE 1 $
    Fn (implode "exp") NONE NONE 1 $
      clos_interpreter_body -/
def clos_interpreter : exp :=
  .Fn (mlstring.implode (lit "env")) none none 1 <|
  .Fn (mlstring.implode (lit "exp")) none none 1 <|
    clos_interpreter_body

/- HOL4: opt_interp e =
    if can_interpret e ∧ nontrivial_size e then
      SOME $ CallInterp (Op None (BlockOp (Cons 0)) []) (Op None (BlockOp (Constant (to_constant e))) [])
    else NONE -/
def opt_interp (e : exp) : Option exp :=
  if can_interpret e ∧ nontrivial_size e then
    some (CallInterp (.Op .None (.BlockOp (.Cons 0)) [])
      (.Op .None (.BlockOp (.Constant (to_constant e))) []))
  else none

/- HOL4: opt_interp1 e =
    case opt_interp e of
    | SOME x => x
    | NONE => e -/
def opt_interp1 (e : exp) : exp :=
  match opt_interp e with
  | some x => x
  | none => e

/- HOL4: insert_interp1 e =
    case opt_interp e of
    | SOME x => x
    | NONE =>
        case e of
        | Let t ys y => Let None (MAP opt_interp1 ys) y
        | _ => e -/
def insert_interp1 (e : exp) : exp :=
  match opt_interp e with
  | some x => x
  | none =>
      match e with
      | .Let _ ys y => .Let .None (MAP opt_interp1 ys) y
      | _ => e

/- HOL4: compile_init b =
    Let None [Op None (GlobOp AllocGlobal) [Op None (IntOp (Const 1)) []];
              if b then
                Fn (implode "clos_interpreter") NONE NONE 1 clos_interpreter
              else
                Op None (BlockOp (Cons 0)) []]
      (Op None (GlobOp (SetGlobal 0)) [Var None 1]) -/
def compile_init (b : Prop) : exp :=
  .Let .None [.Op .None (.GlobOp .AllocGlobal) [.Op .None (.IntOp (.Const 1)) []],
              if b then
                .Fn (mlstring.implode (lit "clos_interpreter")) none none 1 clos_interpreter
              else
                .Op .None (.BlockOp (.Cons 0)) []]
    (.Op .None (.GlobOp (.SetGlobal 0)) [.Var .None 1])

/- HOL4: attach_interpreter xs =
    compile_init (has_install_list xs) :: xs -/
def attach_interpreter (xs : List exp) : List exp :=
  compile_init (has_install_list xs) :: xs

/- HOL4: insert_interp xs = MAP insert_interp1 xs -/
def insert_interp (xs : List exp) : List exp := MAP insert_interp1 xs

/- HOL4: can_interpret_op p l =
    pmatch p of
    | BlockOp (Cons tag) => (l = 0n ∨ tag < 3n)
    | IntOp (Const i) => (l = 0)
    | GlobOp (Global n) => (l = 0)
    | BlockOp (Constant c) => (l = 0)
    | _ => F -/
theorem can_interpret_op_pmatch {p : op} {l : Nat} :
    can_interpret_op p l =
      (match p with
        | .BlockOp (.Cons tag) => l = 0 ∨ tag < 3
        | .IntOp (.Const _) => l = 0
        | .GlobOp (.Global _) => l = 0
        | .BlockOp (.Constant _) => l = 0
        | _ => False) := by
  cases p <;> try rfl
  all_goals rename_i q; cases q <;> rfl

/- HOL4: check_size_op k p l =
    pmatch p of
    | BlockOp (Cons tag) => (if l = 0:num then k else k-1:num)
    | IntOp (Const i) => k
    | GlobOp (Global n) => k
    | _ => k-1 -/
theorem check_size_op_pmatch {k : Nat} {p : op} {l : Nat} :
    check_size_op k p l =
      (match p with
        | .BlockOp (.Cons _) => if l = 0 then k else k - 1
        | .IntOp (.Const _) => k
        | .GlobOp (.Global _) => k
        | _ => k - 1) := by
  cases p <;> try rfl
  all_goals rename_i q; cases q <;> rfl

/- HOL4: to_constant_op p l cs =
    pmatch p of
    | IntOp (Const i) => ConstCons 1 [ConstInt i]
    | BlockOp (Constant c) => ConstCons 1 [c]
    | GlobOp (Global n) => ConstCons 2 [ConstInt (& n)]
    | BlockOp (Cons tag) => (if l = 0n then ConstCons 1 [ConstCons tag []]
                             else ConstCons (tag + 5) [cs])
    | _ => ConstInt 0 -/
theorem to_constant_op_pmatch {p : op} {l : Nat} {cs : const} :
    to_constant_op p l cs =
      (match p with
        | .IntOp (.Const i) => ConstCons 1 [ConstInt i]
        | .BlockOp (.Constant c) => ConstCons 1 [c]
        | .GlobOp (.Global n) => ConstCons 2 [ConstInt (n : Int)]
        | .BlockOp (.Cons tag) =>
            if l = 0 then ConstCons 1 [ConstCons tag []] else ConstCons (tag + 5) [cs]
        | _ => ConstInt 0) := by
  cases p <;> try rfl
  all_goals rename_i q; cases q <;> rfl

end clos_interp
