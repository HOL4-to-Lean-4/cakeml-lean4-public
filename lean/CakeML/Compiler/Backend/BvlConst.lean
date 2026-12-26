import CakeML.Compiler.Backend.Bvl
import CakeML.Misc.Misc

open Classical
noncomputable section
namespace bvl_const
open HOL bvl backend_common misc

/- HOL4: dest_simple (Op (IntOp (Const i)) xs) = if NULL xs then SOME i else NONE -/
def dest_simple : bvl.exp → Option Int
  | .Op (.IntOp (.Const i)) xs => if xs.isEmpty then some i else none
  | _ => none

/- HOL4: case_op_const exp = case exp of Op op [x1; Op (IntOp (Const n2)) l] => if NULL l then SOME (op,x1,n2) else NONE | _ => NONE -/
def case_op_const : bvl.exp → Option (closLang.op × bvl.exp × Int)
  | .Op op [x1, .Op (.IntOp (.Const n2)) l] => if l.isEmpty then some (op,x1,n2) else none
  | _ => none

/- HOL4: SmartOp_flip op x1 x2 = case dest_simple x1 of SOME i => if MEM op [IntOp Add; IntOp Mult] then (op,x2,x1) else if op = IntOp Sub then (IntOp Add,x2,Op (IntOp (Const (-i))) []) else (op,x1,x2) | _ => (op,x1,x2) -/
def SmartOp_flip (op : closLang.op) (x1 x2 : bvl.exp) : closLang.op × bvl.exp × bvl.exp :=
  match dest_simple x1 with
  | some i => if op = .IntOp .Add ∨ op = .IntOp .Mult then (op,x2,x1)
      else if op = .IntOp .Sub then (.IntOp .Add,x2,.Op (.IntOp (.Const (-i))) []) else (op,x1,x2)
  | none => (op,x1,x2)

/- HOL4: dest_EqualInt (BlockOp (EqualConst (Int i))) = SOME i ∧
  dest_EqualInt _ = NONE -/
def dest_EqualInt : closLang.op → Option Int
  | .BlockOp (.EqualConst (.Int i)) => some i
  | _ => none

/- HOL4:
  SmartOp2 (op, x1:bvl$exp, x2:bvl$exp) =
    let mk_add_const x1 c2 =
      if c2 = 0 then x1
      else Op (IntOp Add) [x1; Op (IntOp (Const c2)) []]
    in
    let mk_add x1 x2 =
      let default = Op (IntOp Add) [x1; x2] in
        case (dest_simple x2) of
        | (SOME n2) => (
            case (case_op_const x1) of
            | SOME (op, x11, n12) =>
                if op = IntOp Add then mk_add_const x11 (n2+n12)
                else if op = IntOp Sub then Op (IntOp Sub) [x11; Op (IntOp (Const (n2+n12))) []]
                else default
            | _ => case (dest_simple x1) of
                | SOME n1 => Op (IntOp (Const (n2+n1))) []
                | _ => mk_add_const x1 n2)
        | _ => case (case_op_const x1, case_op_const x2) of
            | (SOME (op1, x11, n12), SOME (op2, x21, n22)) =>
                if op1 = IntOp Add /\ op2 = IntOp Add then
                  mk_add_const (Op (IntOp Add) [x11; x21]) (n22+n12)
                else if op1 = IntOp Add /\ op2 = IntOp Sub then
                  Op (IntOp Sub) [Op (IntOp Sub) [x11; x21]; Op (IntOp (Const (n22+n12))) []]
                else if op1 = IntOp Sub /\ op2 = IntOp Add then
                  mk_add_const (Op (IntOp Sub) [x11; x21]) (n22+n12)
                else default
            | _ => default
    in
    let mk_sub x1 x2 =
      let default = Op (IntOp Sub) [x1; x2] in
        case (dest_simple x2) of
        | (SOME n2) => (
            case (case_op_const x1) of
            | SOME (op, x11, n12) =>
                if op = IntOp Add then Op (IntOp Sub) [x11; Op (IntOp (Const (n2-n12))) []]
                else if op = IntOp Sub then mk_add_const x11 (n2-n12)
                else default
            | _ => case (dest_simple x1) of
                | SOME n1 => Op (IntOp (Const (n2-n1))) []
                | _ => default)
        | _ => case (case_op_const x1, case_op_const x2) of
            | (SOME (op1, x11, n12), SOME (op2, x21, n22)) =>
                if op1 = IntOp Add /\ op2 = IntOp Add then
                  Op (IntOp Add) [Op (IntOp Sub) [x11; x21]; Op (IntOp (Const (n22-n12))) []]
                else if op1 = IntOp Add /\ op2 = IntOp Sub then
                  Op (IntOp Sub) [Op (IntOp Add) [x11; x21]; Op (IntOp (Const (n22-n12))) []]
                else if op1 = IntOp Sub /\ op2 = IntOp Add then
                  mk_add_const (Op (IntOp Add) [x11; x21]) (n22-n12)
                else default
            | _ => default
    in
    let mk_mul x1 x2 =
      let default = Op (IntOp Mult) [x1; x2] in
        case (dest_simple x2) of
        | (SOME n2) => (
            case (case_op_const x1) of
            | SOME (op, x11, n12) =>
                if op = IntOp Mult then Op (IntOp Mult) [x11; Op (IntOp (Const (n2*n12))) []]
                else default
            | _ => case (dest_simple x1) of
                | SOME n1 => Op (IntOp (Const (n2*n1))) []
                | _ => if n2 = 1 then x1
                    else if n2 = -1 then mk_sub x1 (Op (IntOp (Const 0)) [])
                    else default)
        | _ => case (case_op_const x1, case_op_const x2) of
            | (SOME (op1, x11, n12), SOME (op2, x21, n22)) =>
                if op1 = IntOp Mult /\ op2 = IntOp Mult then
                  Op (IntOp Mult) [Op (IntOp (Const (n22*n12))) []; Op (IntOp Mult) [x11; x21]]
                else default
            | _ => default
    in
    let default = Op op [x1;x2] in
    if op = IntOp Add then mk_add x1 x2
    else if op = IntOp Sub then mk_sub x1 x2
    else if op = IntOp Mult then mk_mul x1 x2
    else if MEM op [IntOp Div; IntOp Mod; IntOp Less; IntOp LessEq; IntOp Greater; IntOp GreaterEq] then
      case (dest_simple x1, dest_simple x2) of
      | (SOME x1, SOME (x2:int)) =>
          (case op of
           | IntOp Div => if x1 = 0 then default else Op (IntOp (Const (x2 / x1))) []
           | IntOp Mod => if x1 = 0 then default else Op (IntOp (Const (x2 % x1))) []
           | IntOp Less => Bool (x2 < x1)
           | IntOp LessEq => Bool (x2 <= x1)
           | IntOp Greater => Bool (x2 > x1)
           | IntOp GreaterEq => Bool (x2 >= x1)
           | _ => default)
      | _ => default
    else if op = BlockOp Equal then
      case (dest_simple x1, dest_simple x2) of
      | (SOME i, SOME j) => Bool (j = i)
      | (SOME i, _) => Op (BlockOp (EqualConst (Int i))) [x2]
      | (_, SOME i) => Op (BlockOp (EqualConst (Int i))) [x1]
      | _ => default
    else if op = MemOp El then
      case dest_simple x1 of
      | SOME i => if i < 0 then default else Op (BlockOp (ElemAt (Num i))) [x2]
      | _ => default
    else default -/
def SmartOp2 : closLang.op × bvl.exp × bvl.exp → bvl.exp
  | (op, x1, x2) =>
    let mkAddConst (a : bvl.exp) (c : Int) : bvl.exp :=
      if c = 0 then a else .Op (.IntOp (.Add)) [a, .Op (.IntOp (.Const c)) []]
    let default : bvl.exp := .Op op [x1, x2]
    let mkSub (a b : bvl.exp) : bvl.exp :=
      let d := .Op (.IntOp (.Sub)) [a,b]
      match dest_simple b with
      | some n2 =>
        match case_op_const a with
        | some (o,a0,n12) =>
          if o = .IntOp .Add then .Op (.IntOp .Sub) [a0,.Op (.IntOp (.Const (n2-n12))) []]
          else if o = .IntOp .Sub then mkAddConst a0 (n2-n12) else d
        | none => match dest_simple a with
          | some n1 => .Op (.IntOp (.Const (n2-n1))) []
          | none => d
      | none =>
        match case_op_const a, case_op_const b with
        | some (o1,a0,n12), some (o2,b0,n22) =>
          if o1 = .IntOp .Add ∧ o2 = .IntOp .Add then
            .Op (.IntOp .Add) [.Op (.IntOp .Sub) [a0,b0], .Op (.IntOp (.Const (n22-n12))) []]
          else if o1 = .IntOp .Add ∧ o2 = .IntOp .Sub then
            .Op (.IntOp .Sub) [.Op (.IntOp .Add) [a0,b0], .Op (.IntOp (.Const (n22-n12))) []]
          else if o1 = .IntOp .Sub ∧ o2 = .IntOp .Add then
            mkAddConst (.Op (.IntOp .Add) [a0,b0]) (n22-n12)
          else d
        | _, _ => d
    let mkAdd (a b : bvl.exp) : bvl.exp :=
      let d := .Op (.IntOp .Add) [a,b]
      match dest_simple b with
      | some n2 =>
        match case_op_const a with
        | some (o,a0,n12) =>
          if o = .IntOp .Add then mkAddConst a0 (n2+n12)
          else if o = .IntOp .Sub then .Op (.IntOp .Sub) [a0,.Op (.IntOp (.Const (n2+n12))) []]
          else d
        | none => match dest_simple a with
          | some n1 => .Op (.IntOp (.Const (n2+n1))) []
          | none => mkAddConst a n2
      | none =>
        match case_op_const a, case_op_const b with
        | some (o1,a0,n12), some (o2,b0,n22) =>
          if o1 = .IntOp .Add ∧ o2 = .IntOp .Add then mkAddConst (.Op (.IntOp .Add) [a0,b0]) (n22+n12)
          else if o1 = .IntOp .Add ∧ o2 = .IntOp .Sub then
            .Op (.IntOp .Sub) [.Op (.IntOp .Sub) [a0,b0], .Op (.IntOp (.Const (n22+n12))) []]
          else if o1 = .IntOp .Sub ∧ o2 = .IntOp .Add then mkAddConst (.Op (.IntOp .Sub) [a0,b0]) (n22+n12)
          else d
        | _, _ => d
    let mkMul (a b : bvl.exp) : bvl.exp :=
      let d := .Op (.IntOp .Mult) [a,b]
      match dest_simple b with
      | some n2 =>
        match case_op_const a with
        | some (o,a0,n12) => if o = .IntOp .Mult then .Op (.IntOp .Mult) [a0,.Op (.IntOp (.Const (n2*n12))) []] else d
        | none => match dest_simple a with
          | some n1 => .Op (.IntOp (.Const (n2*n1))) []
          | none => if n2 = 1 then a else if n2 = -1 then mkSub a (.Op (.IntOp (.Const 0)) []) else d
      | none =>
        match case_op_const a, case_op_const b with
        | some (o1,a0,n12), some (o2,b0,n22) =>
          if o1 = .IntOp .Mult ∧ o2 = .IntOp .Mult then
            .Op (.IntOp .Mult) [.Op (.IntOp (.Const (n22*n12))) [], .Op (.IntOp .Mult) [a0,b0]] else d
        | _, _ => d
    if op = .IntOp .Add then mkAdd x1 x2
    else if op = .IntOp .Sub then mkSub x1 x2
    else if op = .IntOp .Mult then mkMul x1 x2
    else if op = .IntOp .Div ∨ op = .IntOp .Mod ∨ op = .IntOp .Less ∨
            op = .IntOp .LessEq ∨ op = .IntOp .Greater ∨ op = .IntOp .GreaterEq then
      match dest_simple x1, dest_simple x2 with
      | some n1, some n2 =>
        match op with
        | .IntOp .Div => if n1 = 0 then default else .Op (.IntOp (.Const (HOL.int_div n2 n1))) []
        | .IntOp .Mod => if n1 = 0 then default else .Op (.IntOp (.Const (HOL.int_mod n2 n1))) []
        | .IntOp .Less => Bool (n2 < n1)
        | .IntOp .LessEq => Bool (n2 ≤ n1)
        | .IntOp .Greater => Bool (n2 > n1)
        | .IntOp .GreaterEq => Bool (n2 ≥ n1)
        | _ => default
      | _, _ => default
    else if op = .BlockOp .Equal then
      match dest_simple x1, dest_simple x2 with
      | some i, some j => Bool (j = i)
      | some i, _ => .Op (.BlockOp (.EqualConst (.Int i))) [x2]
      | _, some i => .Op (.BlockOp (.EqualConst (.Int i))) [x1]
      | _, _ => default
    else if op = .MemOp .El then
      match dest_simple x1 with
      | some i => if i < 0 then default else .Op (.BlockOp (.ElemAt i.toNat)) [x2]
      | none => default
    else default

/- HOL4: SmartOp1 op x = case dest_EqualInt op of NONE => Op op [x] | SOME i => case dest_simple x of NONE => Op op [x] | SOME j => Bool (j = i) -/
def SmartOp1 (op : closLang.op) (x : bvl.exp) : bvl.exp :=
  match dest_EqualInt op with
  | none => .Op op [x]
  | some i => match dest_simple x with | none => .Op op [x] | some j => Bool (j = i)
/- HOL4: SmartOp op xs = case xs of [x1;x2] => SmartOp2 (SmartOp_flip op x1 x2) | [x] => SmartOp1 op x | _ => Op op xs -/
def SmartOp (op : closLang.op) (xs : List bvl.exp) : bvl.exp :=
  match xs with
  | [x1,x2] => SmartOp2 (SmartOp_flip op x1 x2)
  | [x] => SmartOp1 op x
  | _ => .Op op xs

/- HOL4: extract (Var n) ys = SOME (Var (n + LENGTH ys + 1)) /\ extract (Op (IntOp (Const i)) xs) ys = SOME (Op (IntOp (Const i)) []) /\ extract (Op (BlockOp (Cons t)) xs) ys = if NULL xs then SOME (Op (BlockOp (Cons t)) []) else NONE /\ extract _ _ = NONE -/
def extract {α : Type} : bvl.exp → List α → Option bvl.exp
  | .Var n, ys => some (.Var (n + ys.length + 1))
  | .Op (.IntOp (.Const i)) _, _ => some (.Op (.IntOp (.Const i)) [])
  | .Op (.BlockOp (.Cons t)) xs, _ => if xs.isEmpty then some (.Op (.BlockOp (.Cons t)) []) else none
  | _, _ => none
/- HOL4: (extract_list [] = []) /\ (extract_list (x::xs) = extract x xs :: extract_list xs) -/
def extract_list : List bvl.exp → List (Option bvl.exp)
  | [] => []
  | x::xs => extract x xs :: extract_list xs
/- HOL4: (delete_var (Var n) = Op (IntOp (Const 0)) []) /\ (delete_var x = x) -/
def delete_var : bvl.exp → bvl.exp
  | .Var _ => .Op (.IntOp (.Const 0)) []
  | x => x

/- HOL4: ∀op. dest_simple op = pmatch op of bvl$Op (IntOp (Const i)) [] => SOME i | _ => NONE -/
theorem dest_simple_pmatch : ∀ op, dest_simple op = match op with
  | .Op (.IntOp (.Const i)) [] => some i
  | _ => none := by
  intro op
  cases op <;> simp [dest_simple]
  case Op o xs =>
    cases o <;> try rfl
    case IntOp i =>
      cases i <;> cases xs <;> rfl

/- HOL4: ∀exp. case_op_const exp = pmatch exp of (Op op [x1; Op (IntOp (Const n2)) []]) => SOME (op,x1,n2) | _ => NONE -/
theorem case_op_const_pmatch : ∀ exp, case_op_const exp = match exp with
  | .Op op [x1, .Op (.IntOp (.Const n2)) []] => some (op, x1, n2)
  | _ => none := by
  intro exp
  cases exp <;> simp [case_op_const]
  case Op o xs =>
    cases xs <;> try simp [case_op_const]
    case cons x1 xs =>
      cases xs <;> try simp [case_op_const]
      case cons x2 xs =>
        cases xs <;> try simp [case_op_const]
        case nil =>
          cases x2 <;> try simp [case_op_const]
          case Op o2 ys =>
            cases o2 <;> try simp [case_op_const]
            case IntOp i =>
              cases i <;> cases ys <;> rfl

/- HOL4: ∀op x1 x2. SmartOp_flip op x1 x2 = pmatch (dest_simple x1) of SOME i => if MEM op [IntOp Add; IntOp Mult] then (op,x2,x1) else if op = IntOp Sub then (IntOp Add,x2,Op (IntOp (Const (-i))) []) else (op,x1,x2) | _ => (op,x1,x2) -/
theorem SmartOp_flip_pmatch : ∀ op x1 x2, SmartOp_flip op x1 x2 = match dest_simple x1 with
  | some i => if op = .IntOp .Add ∨ op = .IntOp .Mult then (op,x2,x1)
      else if op = .IntOp .Sub then (.IntOp .Add,x2,.Op (.IntOp (.Const (-i))) []) else (op,x1,x2)
  | none => (op,x1,x2) := by
  intro op x1 x2
  rfl
/- HOL4:
  (compile_sing env (Var v) =
     case LLOOKUP env v of
     | NONE => Var v | SOME NONE => Var v
     | SOME (SOME (Var i)) => Var (v + i) | SOME (SOME x) => x) /\
  (compile_sing env (If x1 x2 x3) =
     let y1 = compile_sing env x1 in let y2 = compile_sing env x2 in
     let y3 = compile_sing env x3 in
       if y1 = Bool T then y2 else if y1 = Bool F then y3 else If y1 y2 y3) /\
  (compile_sing env (Let xs x2) =
     let ys = compile_list env xs in
       Let (MAP delete_var ys) (compile_sing (extract_list ys ++ env) x2)) /\
  (compile_sing env (Handle x1 x2) =
     Handle (compile_sing env x1) (compile_sing (NONE::env) x2)) /\
  (compile_sing env (Raise x1) = Raise (compile_sing env x1)) /\
  (compile_sing env (Op op xs) = SmartOp op (compile_list env xs)) /\
  (compile_sing env (Tick x) = Tick (compile_sing env x)) /\
  (compile_sing env (Force loc v) =
     case LLOOKUP env v of
     | NONE => Force loc v | SOME NONE => Force loc v
     | SOME (SOME (Var i)) => Force loc (v + i) | SOME (SOME x) => Force loc v) ∧
  (compile_sing env (Call t dest xs) = Call t dest (compile_list env xs)) ∧
  (compile_list env [] = []) /\
  (compile_list env (x::xs) = compile_sing env x :: compile_list env xs) -/
mutual
def compile_sing : List (Option bvl.exp) → bvl.exp → bvl.exp
  | env, .Var v => match LLOOKUP env v with
    | none | some none => bvl.Var v
    | some (some (.Var i)) => bvl.Var (v+i)
    | some (some x) => x
  | env, .If x1 x2 x3 => let y1:=compile_sing env x1; let y2:=compile_sing env x2; let y3:=compile_sing env x3; if y1 = Bool True then y2 else if y1 = Bool False then y3 else .If y1 y2 y3
  | env, .Let xs x2 => let ys:=compile_list env xs; .Let (ys.map delete_var) (compile_sing (extract_list ys ++ env) x2)
  | env, .Handle x1 x2 => .Handle (compile_sing env x1) (compile_sing (none::env) x2)
  | env, .Raise x => .Raise (compile_sing env x)
  | env, .Op op xs => SmartOp op (compile_list env xs)
  | env, .Tick x => .Tick (compile_sing env x)
  | env, .Force loc v => match LLOOKUP env v with | some (some (.Var i)) => .Force loc (v+i) | _ => .Force loc v
  | env, .Call t dest xs => .Call t dest (compile_list env xs)
/- HOL4: (compile_list env [] = []) /\
  (compile_list env (x::xs) = compile_sing env x :: compile_list env xs) -/
def compile_list (env : List (Option bvl.exp)) : List bvl.exp → List bvl.exp
  | [] => []
  | x::xs => compile_sing env x :: compile_list env xs
end
/- HOL4:
  (compile env [] = []) /\
  (compile env (x::y::xs) = compile env [x] ++ compile env (y::xs)) /\
  (compile env [Var v] =
     case LLOOKUP env v of
     | NONE => [Var v] | SOME NONE => [Var v]
     | SOME (SOME (Var i)) => [Var (v + i)] | SOME (SOME x) => [x]) /\
  (compile env [If x1 x2 x3] =
     let y1 = HD (compile env [x1]) in let y2 = HD (compile env [x2]) in
     let y3 = HD (compile env [x3]) in
       if y1 = Bool T then [y2] else if y1 = Bool F then [y3] else [If y1 y2 y3]) /\
  (compile env [Let xs x2] =
     let ys = compile env xs in
       [Let (MAP delete_var ys) (HD (compile (extract_list ys ++ env) [x2]))]) /\
  (compile env [Handle x1 x2] =
     [Handle (HD (compile env [x1])) (HD (compile (NONE::env) [x2]))]) /\
  (compile env [Raise x1] = [Raise (HD (compile env [x1]))]) /\
  (compile env [Op op xs] = [SmartOp op (compile env xs)]) /\
  (compile env [Tick x] = [Tick (HD (compile env [x]))]) /\
  (compile env [Force loc v] =
     case LLOOKUP env v of
     | NONE => [Force loc v] | SOME NONE => [Force loc v]
     | SOME (SOME (Var i)) => [Force loc (v + i)]
     | SOME (SOME x) => [Force loc v]) /\
  (compile env [Call t dest xs] = [Call t dest (compile env xs)]) -/
def compile : List (Option bvl.exp) → List bvl.exp → List bvl.exp
  | env, [] => []
  | env, x::xs => compile_sing env x :: compile env xs
/- HOL4: compile_exp x = case compile [] [x] of y::_ => y | _ => Var 0 -/
def compile_exp (x : bvl.exp) : bvl.exp := (compile [] [x]).headD (.Var 0)

/- HOL4: ∀op x1 x2. dest_EqualInt x = pmatch x of BlockOp (EqualConst (Int i)) => SOME i | _ => NONE -/
theorem dest_EqualInt_pmatch : ∀ x, dest_EqualInt x = match x with
  | .BlockOp (.EqualConst (.Int i)) => some i
  | _ => none := by
  intro x
  cases x <;> rfl

/- HOL4: ∀op xs. SmartOp op xs = pmatch xs of [x1;x2] => SmartOp2 (SmartOp_flip op x1 x2) | [x] => SmartOp1 op x | _ => Op op xs -/
theorem SmartOp_pmatch : ∀ op xs, SmartOp op xs = match xs with
  | [x1, x2] => SmartOp2 (SmartOp_flip op x1 x2)
  | [x] => SmartOp1 op x
  | _ => .Op op xs := by
  intro op xs
  rfl

/- HOL4: SmartOp2 (op,x1,x2) = pmatch (op,x1,x2) with the complete SmartOp2 pattern match -/
theorem SmartOp2_pmatch : ∀ (op : closLang.op) (x1 x2 : bvl.exp), SmartOp2 (op,x1,x2) =
    (let mk_add_const (x1 : bvl.exp) (c2 : Int) : bvl.exp :=
      if c2 = 0 then x1 else .Op (.IntOp .Add) [x1, .Op (.IntOp (.Const c2)) []]
    let mk_add (x1 x2 : bvl.exp) : bvl.exp :=
      let default : bvl.exp := .Op (.IntOp .Add) [x1, x2]
      match dest_simple x2 with
      | some n2 =>
        match case_op_const x1 with
        | some (op,x11,n12) =>
          if op = .IntOp .Add then mk_add_const x11 (n2+n12)
          else if op = .IntOp .Sub then .Op (.IntOp .Sub) [x11, .Op (.IntOp (.Const (n2+n12))) []]
          else default
        | _ => match dest_simple x1 with
          | some n1 => .Op (.IntOp (.Const (n2+n1))) []
          | _ => mk_add_const x1 n2
      | _ =>
        match case_op_const x1, case_op_const x2 with
        | some (op1,x11,n12), some (op2,x21,n22) =>
          if op1 = .IntOp .Add ∧ op2 = .IntOp .Add then mk_add_const (.Op (.IntOp .Add) [x11, x21]) (n22+n12)
          else if op1 = .IntOp .Add ∧ op2 = .IntOp .Sub then
            .Op (.IntOp .Sub) [.Op (.IntOp .Sub) [x11, x21], .Op (.IntOp (.Const (n22+n12))) []]
          else if op1 = .IntOp .Sub ∧ op2 = .IntOp .Add then mk_add_const (.Op (.IntOp .Sub) [x11, x21]) (n22+n12)
          else default
        | _, _ => default
    let mk_sub (x1 x2 : bvl.exp) : bvl.exp :=
      let default : bvl.exp := .Op (.IntOp .Sub) [x1, x2]
      match dest_simple x2 with
      | some n2 =>
        match case_op_const x1 with
        | some (op,x11,n12) =>
          if op = .IntOp .Add then .Op (.IntOp .Sub) [x11, .Op (.IntOp (.Const (n2-n12))) []]
          else if op = .IntOp .Sub then mk_add_const x11 (n2-n12)
          else default
        | _ => match dest_simple x1 with
          | some n1 => .Op (.IntOp (.Const (n2-n1))) []
          | _ => default
      | _ =>
        match case_op_const x1, case_op_const x2 with
        | some (op1,x11,n12), some (op2,x21,n22) =>
          if op1 = .IntOp .Add ∧ op2 = .IntOp .Add then
            .Op (.IntOp .Add) [.Op (.IntOp .Sub) [x11, x21], .Op (.IntOp (.Const (n22-n12))) []]
          else if op1 = .IntOp .Add ∧ op2 = .IntOp .Sub then
            .Op (.IntOp .Sub) [.Op (.IntOp .Add) [x11, x21], .Op (.IntOp (.Const (n22-n12))) []]
          else if op1 = .IntOp .Sub ∧ op2 = .IntOp .Add then mk_add_const (.Op (.IntOp .Add) [x11, x21]) (n22-n12)
          else default
        | _, _ => default
    let mk_mul (x1 x2 : bvl.exp) : bvl.exp :=
      let default : bvl.exp := .Op (.IntOp .Mult) [x1, x2]
      match dest_simple x2 with
      | some n2 =>
        match case_op_const x1 with
        | some (op,x11,n12) =>
          if op = .IntOp .Mult then .Op (.IntOp .Mult) [x11, .Op (.IntOp (.Const (n2*n12))) []] else default
        | _ => match dest_simple x1 with
          | some n1 => .Op (.IntOp (.Const (n2*n1))) []
          | _ => if n2 = 1 then x1 else if n2 = -1 then mk_sub x1 (.Op (.IntOp (.Const 0)) []) else default
      | _ =>
        match case_op_const x1, case_op_const x2 with
        | some (op1,x11,n12), some (op2,x21,n22) =>
          if op1 = .IntOp .Mult ∧ op2 = .IntOp .Mult then
            .Op (.IntOp .Mult) [.Op (.IntOp (.Const (n22*n12))) [], .Op (.IntOp .Mult) [x11, x21]]
          else default
        | _, _ => default
    let default : bvl.exp := .Op op [x1, x2]
    if op = .IntOp .Add then mk_add x1 x2
    else if op = .IntOp .Sub then mk_sub x1 x2
    else if op = .IntOp .Mult then mk_mul x1 x2
    else if op = .IntOp .Div ∨ op = .IntOp .Mod ∨ op = .IntOp .Less ∨
            op = .IntOp .LessEq ∨ op = .IntOp .Greater ∨ op = .IntOp .GreaterEq then
      match dest_simple x1, dest_simple x2 with
      | some n1, some n2 =>
        match op with
        | .IntOp .Div => if n1 = 0 then default else .Op (.IntOp (.Const (HOL.int_div n2 n1))) []
        | .IntOp .Mod => if n1 = 0 then default else .Op (.IntOp (.Const (HOL.int_mod n2 n1))) []
        | .IntOp .Less => bvl.Bool (n2 < n1)
        | .IntOp .LessEq => bvl.Bool (n2 ≤ n1)
        | .IntOp .Greater => bvl.Bool (n2 > n1)
        | .IntOp .GreaterEq => bvl.Bool (n2 ≥ n1)
        | _ => default
      | _, _ => default
    else if op = .BlockOp .Equal then
      match dest_simple x1, dest_simple x2 with
      | some i, some j => bvl.Bool (j = i)
      | some i, _ => .Op (.BlockOp (.EqualConst (.Int i))) [x2]
      | _, some i => .Op (.BlockOp (.EqualConst (.Int i))) [x1]
      | _, _ => default
    else if op = .MemOp .El then
      match dest_simple x1 with
      | some i => if i < 0 then default else .Op (.BlockOp (.ElemAt i.toNat)) [x2]
      | _ => default
    else default) := by
  intro op x1 x2
  simp only [SmartOp2]
  cases dest_simple x1 <;> cases dest_simple x2 <;> cases case_op_const x1 <;>
    cases case_op_const x2 <;> rfl
/- HOL4: ∀op ys. extract op ys = pmatch op of Var n => SOME (Var (n + LENGTH ys + 1)) | Op (IntOp (Const i)) xs => SOME (Op (IntOp (Const i)) []) | Op (BlockOp (Cons t)) [] => SOME (Op (BlockOp (Cons t)) []) | _ => NONE -/
theorem extract_pmatch : ∀ op (ys : List α), extract op ys = match op with
  | .Var n => some (.Var (n + ys.length + 1))
  | .Op (.IntOp (.Const i)) _ => some (.Op (.IntOp (.Const i)) [])
  | .Op (.BlockOp (.Cons t)) [] => some (.Op (.BlockOp (.Cons t)) [])
  | _ => none := by
  intro op ys
  cases op <;> simp [extract]
  case Op o xs =>
    cases o <;> try rfl
    case IntOp i =>
      cases i <;> try rfl
    case BlockOp b =>
      cases b <;> try rfl
      case Cons t => cases xs <;> rfl

/- HOL4: ∀op. delete_var op = pmatch op of Var n => Op (IntOp (Const 0)) [] | x => x -/
theorem delete_var_pmatch : ∀ op, delete_var op = match op with
  | .Var _ => .Op (.IntOp (.Const 0)) []
  | x => x := by intro; rfl

/- HOL4: (∀env e. compile env [e] = [compile_sing env e]) ∧ (∀env es. compile env es = compile_list env es) -/
theorem compile_eq :
    (∀ env e, compile env [e] = [compile_sing env e]) ∧
    (∀ env es, compile env es = compile_list env es) := by
  constructor
  · intro env e
    simp [compile, compile_list]
  · intro env es
    induction es with
    | nil => rfl
    | cons x xs ih => simp [compile, compile_list, ih]

/- HOL4: ∀n xs. LENGTH (compile n xs) = LENGTH xs -/
theorem compile_length : ∀ n xs, (compile n xs).length = xs.length := by
  intro n xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [compile, ih]

/- HOL4: [HD (compile n [x])] = compile n [x] -/
theorem compile_HD_SING : [HOL.HD (compile n [x])] = compile n [x] := by
  simp [compile, HOL.HD]

/- HOL4: ∀x. compile_exp x = compile_sing [] x -/
theorem compile_exp_eq : ∀ x, compile_exp x = compile_sing [] x := by
  intro x
  simp [compile_exp, compile]

end bvl_const
