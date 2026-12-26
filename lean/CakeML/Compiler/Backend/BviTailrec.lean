import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Prelude.TypeDefinition
import CakeML.Aux.M11PartD.BviSize

open Classical
noncomputable section
namespace bvi_tailrec
open HOL bvi closLang backend_common

/- HOL4: dummy = bvi$Var 1234567890 -/
def dummy : bvi.exp := .Var 1234567890
/- HOL4: (is_rec name (bvi$Call _ d _ NONE) ⇔ d = SOME name) ∧ (is_rec _ _ ⇔ F) -/
def is_rec (name : Nat) : bvi.exp → Prop
  | .Call _ (some d) _ none => d = name | _ => False
/- HOL4: (is_const (IntOp (Const i)) <=> small_enough_int i) /\ (is_const _ <=> F) -/
def is_const : closLang.op → Prop
  | .IntOp (.Const i) => small_enough_int i | _ => False
/- HOL4: assoc_op = Plus | Times | Append | Noop -/
inductive assoc_op | Plus | Times | Append | Noop deriving Inhabited
/- HOL4: v_ty = Int | List | Any -/
inductive v_ty | Int | List | Any deriving Inhabited
/- HOL4: op_type Append = List /\ op_type Noop = Any /\ op_type _ = Int -/
def op_type : assoc_op → v_ty | .Append => .List | .Noop => .Any | _ => .Int
/- HOL4: assoc_op_CASE Plus p t a n = p ∧ assoc_op_CASE Times p t a n = t ∧
  assoc_op_CASE Append p t a n = a ∧ assoc_op_CASE Noop p t a n = n -/
def assoc_op_CASE {α : Type} (x : assoc_op) (p t a n : α) : α :=
  match x with | .Plus => p | .Times => t | .Append => a | .Noop => n
/- HOL4: assoc_op2num Plus = 0 /\ assoc_op2num Times = 1 /\
  assoc_op2num Append = 2 /\ assoc_op2num Noop = 3 -/
def assoc_op2num : assoc_op → Nat
  | .Plus => 0 | .Times => 1 | .Append => 2 | .Noop => 3
/- HOL4: num2assoc_op 0 = Plus /\ num2assoc_op 1 = Times /\
  num2assoc_op 2 = Append /\ num2assoc_op 3 = Noop. Values outside this range are unspecified. -/
opaque num2assoc_op_unspecified (_ : Nat) : assoc_op := .Plus
def num2assoc_op : Nat → assoc_op
  | 0 => .Plus | 1 => .Times | 2 => .Append | 3 => .Noop
  | n => num2assoc_op_unspecified n
/- HOL4: v_ty_CASE Int i l a = i ∧ v_ty_CASE List i l a = l ∧ v_ty_CASE Any i l a = a -/
def v_ty_CASE {α : Type} (x : v_ty) (i l a : α) : α :=
  match x with | .Int => i | .List => l | .Any => a
/- HOL4: v_ty2num Int = 0 /\ v_ty2num List = 1 /\ v_ty2num Any = 2 -/
def v_ty2num : v_ty → Nat
  | .Int => 0 | .List => 1 | .Any => 2
/- HOL4: num2v_ty 0 = Int /\ num2v_ty 1 = List /\ num2v_ty 2 = Any.
  Values outside this range are unspecified. -/
opaque num2v_ty_unspecified (_ : Nat) : v_ty := .Int
def num2v_ty : Nat → v_ty
  | 0 => .Int | 1 => .List | 2 => .Any
  | n => num2v_ty_unspecified n
/- HOL4: to_op Plus = IntOp Add /\ to_op Times = IntOp Mult /\
  to_op Append = BlockOp ListAppend /\ to_op Noop = IntOp Mod -/
def to_op : assoc_op → closLang.op
  | .Plus => .IntOp .Add | .Times => .IntOp .Mult | .Append => .BlockOp .ListAppend | .Noop => .IntOp .Mod
/- HOL4: from_op op = if op = IntOp Add then Plus else if op = IntOp Mult then Times
  else if op = BlockOp ListAppend then Append else Noop -/
def from_op (op : closLang.op) : assoc_op := if op = .IntOp .Add then .Plus else if op = .IntOp .Mult then .Times else if op = .BlockOp .ListAppend then .Append else .Noop
/- HOL4: (op_eq Plus (Op op xs) <=> op = IntOp Add) /\
  (op_eq Times (Op op xs) <=> op = IntOp Mult) /\
  (op_eq Append (Op op xs) <=> op = BlockOp ListAppend) /\ (op_eq _ _ <=> F) -/
def op_eq : assoc_op → bvi.exp → Prop
  | .Plus, .Op op _ => op = .IntOp .Add
  | .Times, .Op op _ => op = .IntOp .Mult
  | .Append, .Op op _ => op = .BlockOp .ListAppend
  | _, _ => False
/- HOL4: apply_op op e1 e2 = Op (to_op op) [e1; e2] -/
def apply_op (op : assoc_op) (e1 e2 : bvi.exp) : bvi.exp := bvi.exp.Op (to_op op) [e1,e2]
/- HOL4: id_from_op Plus = bvi$Op (IntOp (Const 0)) [] /\
  id_from_op Times = bvi$Op (IntOp (Const 1)) [] /\
  id_from_op Append = bvi$Op (BlockOp (Cons nil_tag)) [] /\ id_from_op Noop = dummy -/
def id_from_op : assoc_op → bvi.exp
  | .Plus => .Op (.IntOp (.Const 0)) [] | .Times => .Op (.IntOp (.Const 1)) []
  | .Append => .Op (.BlockOp (.Cons nil_tag)) [] | .Noop => dummy
/- HOL4: (index_of (bvi$Var i) = SOME i) ∧ (index_of _ = NONE) -/
def index_of : bvi.exp → Option Nat | .Var i => some i | _ => none
/- HOL4: (args_from (bvi$Call t (SOME d) as hdl) = SOME (t, d, as, hdl)) ∧ (args_from _ = NONE) -/
def args_from : bvi.exp → Option (Nat × Nat × List bvi.exp × Option bvi.exp)
  | .Call t (some d) as h => some (t,d,as,h) | _ => none
/- HOL4: get_bin_args op = case op of | bvi$Op _ [e1; e2] => SOME (e1, e2) | _ => NONE -/
def get_bin_args : bvi.exp → Option (bvi.exp × bvi.exp)
  | .Op _ [a,b] => some (a,b) | _ => none
/- HOL4: opbinargs opr exp = if ~op_eq opr exp then NONE else get_bin_args exp -/
def opbinargs (opr : assoc_op) (e : bvi.exp) := if op_eq opr e then get_bin_args e else none
/- HOL4: (try_update vty NONE ts = ts) ∧ (try_update vty (SOME n) ts =
  if n < LENGTH ts then if EL n ts = Any then TAKE n ts ++ [vty] ++ DROP (n + 1) ts else ts else ts) -/
def try_update (vty : v_ty) : Option Nat → List v_ty → List v_ty
  | none, ts => ts
  | some n, ts => if h : n < ts.length then if ts[n] = v_ty.Any then ts.take n ++ [vty] ++ ts.drop (n+1) else ts else ts
/- HOL4: is_arith op = case op of IntOp Add => T | IntOp Sub => T | IntOp Mult => T | _ => F -/
def is_arith : closLang.op → Prop
  | .IntOp .Add | .IntOp .Sub | .IntOp .Mult => True | _ => False
/- HOL4: is_rel op = case op of IntOp Less => T | IntOp LessEq => T | IntOp Greater => T | IntOp GreaterEq => T | _ => F -/
def is_rel : closLang.op → Prop
  | .IntOp .Less | .IntOp .LessEq | .IntOp .Greater | .IntOp .GreaterEq => True | _ => False
mutual
/- HOL4: term_ok_int ts expr = case expr of
    Var i => if i < LENGTH ts then EL i ts = Int else F
  | Op op xs => (case get_bin_args expr of NONE => xs = [] /\ is_const op
    | SOME (x,y) => is_arith op /\ term_ok_int ts x /\ term_ok_int ts y) | _ => F -/
def term_ok_int (ts : List v_ty) : bvi.exp → Prop
  | .Var i => i < ts.length ∧ ts[i]? = some .Int
  | .Op op [] => is_const op
  | .Op op [x,y] => is_arith op ∧ term_ok_int ts x ∧ term_ok_int ts y
  | .Op _ _ => False
  | _ => False
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega

/- HOL4: (term_ok_any ts list (Var i) <=> if ~list then i < LENGTH ts
    else if i < LENGTH ts then EL i ts = List else F) /\
  (term_ok_any ts list (Op op xs) <=> case get_bin_args (Op op xs) of
    NONE => xs = [] /\ if list then op = BlockOp (Cons 0) else is_const op
  | SOME (x,y) => if op = BlockOp ListAppend then term_ok_any ts T x /\ term_ok_any ts T y
    else if ~list /\ is_arith op then term_ok_int ts x /\ term_ok_int ts y
    else if ~list /\ is_rel op then term_ok_int ts x /\ term_ok_int ts y
    else if op = BlockOp (Cons 0) then term_ok_any ts T x /\ term_ok_any ts F y else F) /\
  (term_ok_any ts list expr <=> F) -/
def term_ok_any (ts : List v_ty) (list : Prop) : bvi.exp → Prop
  | .Var i => if ¬list then i < ts.length else i < ts.length ∧ ts[i]? = some .List
  | .Op op [] => if list then op = .BlockOp (.Cons 0) else is_const op
  | .Op op [x,y] =>
      if op = .BlockOp .ListAppend then term_ok_any ts True x ∧ term_ok_any ts True y
      else if ¬list ∧ is_arith op then term_ok_int ts x ∧ term_ok_int ts y
      else if ¬list ∧ is_rel op then term_ok_int ts x ∧ term_ok_int ts y
      else if op = .BlockOp (.Cons 0) then term_ok_any ts True x ∧ term_ok_any ts False y
      else False
  | .Op _ _ => False
  | _ => False
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
end
/- HOL4: term_ok ts ty expr = case ty of Any => term_ok_any ts F expr
  | Int => term_ok_int ts expr | List => term_ok_any ts T expr -/
def term_ok (ts : List v_ty) (ty : v_ty) (e : bvi.exp) : Prop :=
  match ty with | .Any => term_ok_any ts False e | .Int => term_ok_int ts e | .List => term_ok_any ts True e
/- HOL4: (try_swap loc Append exp = exp) /\ (try_swap loc opr exp =
  case opbinargs opr exp of NONE => exp | SOME (l,r) => if is_rec loc l then apply_op opr r l else exp) -/
def try_swap (loc : Nat) : assoc_op → bvi.exp → bvi.exp
  | .Append, e => e
  | opr, e => match opbinargs opr e with | none => e | some (l,r) => if is_rec loc l then apply_op opr r l else e
/- HOL4: check_op ts opr loc exp = case opbinargs opr (try_swap loc opr exp) of
  NONE => NONE | SOME (xs,f) => if is_rec loc f /\ term_ok ts (op_type opr) xs
    then SOME (apply_op opr xs f) else NONE -/
def check_op (ts : List v_ty) (opr : assoc_op) (loc : Nat) (e : bvi.exp) : Option bvi.exp :=
  match opbinargs opr (try_swap loc opr e) with
  | none => none
  | some (xs,f) => if is_rec loc f ∧ term_ok ts (op_type opr) xs then some (apply_op opr xs f) else none
/- HOL4: (decide_ty Int Int = Int) /\ (decide_ty List List = List) /\ (decide_ty _ _ = Any) -/
def decide_ty : v_ty → v_ty → v_ty
  | .Int, .Int => .Int | .List, .List => .List | _, _ => .Any
/- HOL4: LAST1 [] = NONE /\ LAST1 [x] = SOME x /\ LAST1 (x::xs) = LAST1 xs -/
def LAST1 : List α → Option α | [] => none | [x] => some x | _::xs => LAST1 xs
/- HOL4: update_context ty ts x1 x2 = try_update ty (index_of x2) (try_update ty (index_of x1) ts) -/
def update_context (ty : v_ty) (ts : List v_ty) (x1 x2 : bvi.exp) : List v_ty :=
  try_update ty (index_of x2) (try_update ty (index_of x1) ts)
/- HOL4: arg_ty (IntOp (Const i)) = (if small_enough_int i then Int else Any) /\
  arg_ty (IntOp Add) = Int /\ arg_ty (IntOp Sub) = Int /\ arg_ty (IntOp Mult) = Int /\
  arg_ty (IntOp Div) = Int /\ arg_ty (IntOp Mod) = Int /\ arg_ty (IntOp LessEq) = Int /\
  arg_ty (IntOp Less) = Int /\ arg_ty (IntOp Greater) = Int /\ arg_ty (IntOp GreaterEq) = Int /\
  arg_ty (BlockOp ListAppend) = List /\ arg_ty _ = Any -/
def arg_ty : closLang.op → v_ty
  | .IntOp (.Const i) => if small_enough_int i then .Int else .Any
  | .IntOp .Add | .IntOp .Sub | .IntOp .Mult | .IntOp .Div | .IntOp .Mod
  | .IntOp .LessEq | .IntOp .Less | .IntOp .Greater | .IntOp .GreaterEq => .Int
  | .BlockOp .ListAppend => .List | _ => .Any
/- HOL4: (op_ty (IntOp Add) = Int) /\ (op_ty (IntOp Sub) = Int) /\ (op_ty (IntOp Mult) = Int) /\
  (op_ty (IntOp Div) = Int) /\ (op_ty (IntOp Mod) = Int) /\ (op_ty (BlockOp ListAppend) = List) /\
  (op_ty (BlockOp (Cons tag)) = if tag = nil_tag \/ tag = cons_tag then List else Any) /\
  (op_ty (IntOp (Const i)) = if small_enough_int i then Int else Any) /\ (op_ty _ = Any) -/
def op_ty : closLang.op → v_ty
  | .IntOp .Add | .IntOp .Sub | .IntOp .Mult | .IntOp .Div | .IntOp .Mod => .Int
  | .BlockOp .ListAppend => .List
  | .BlockOp (.Cons tag) => if tag = nil_tag ∨ tag = cons_tag then .List else .Any
  | .IntOp (.Const i) => if small_enough_int i then .Int else .Any
  | _ => .Any
abbrev scan_result := List v_ty × v_ty × Prop × Option assoc_op
namespace Aux
mutual
  def exp_measure : bvi.exp → Nat
    | .Var _ => 1
    | .If a b c => 1 + exp_measure a + exp_measure b + exp_measure c
    | .Let xs e => 1 + list_measure xs + exp_measure e
    | .Raise e | .Tick e => 1 + exp_measure e
    | .Call _ _ xs h => 1 + list_measure xs + match h with | none => 0 | some e => exp_measure e
    | .Force _ _ => 1
    | .Op _ xs => 1 + list_measure xs
    | .LetCall _ _ _ xs e => 1 + list_measure xs + exp_measure e
    | .Return xs => 1 + list_measure xs
  def list_measure : List bvi.exp → Nat
    | [] => 0
    | x::xs => 1 + exp_measure x + list_measure xs
end
end Aux
mutual
/- HOL4: (scan_expr_sing ts loc (Var n) =
    let ty = if n < LENGTH ts then EL n ts else Any in (ts, ty, F, NONE)) ∧
  (scan_expr_sing ts loc (If xi xt xe) =
    let (ti, tyi, _, oi) = scan_expr_sing ts loc xi in
    let (tt, ty1, _, ot) = scan_expr_sing ti loc xt in
    let (te, ty2, _, oe) = scan_expr_sing ti loc xe in
    let op = case ot of NONE => oe | _ => ot in
    let ty = case op of NONE => decide_ty ty1 ty2
      | SOME opr => decide_ty ty1 (decide_ty ty2 (op_type opr)) in
      (MAP2 decide_ty tt te, ty, IS_SOME oe, op)) ∧
  (scan_expr_sing ts loc (Let xs x) =
    let ys = scan_expr_list ts loc xs in let tt = MAP (FST o SND) ys in
    let tr = (case LAST1 ys of SOME c => FST c | NONE => ts) in
    let (tu, ty, _, op) = scan_expr_sing (tt ++ tr) loc x in (DROP (LENGTH ys) tu, ty, F, op)) ∧
  (scan_expr_sing ts loc (Raise x) = (ts, Any, F, NONE)) ∧
  (scan_expr_sing ts loc (Tick x) = scan_expr_sing ts loc x) ∧
  (scan_expr_sing ts loc (Force _ n) =
    let ty = if n < LENGTH ts then EL n ts else Any in (ts, ty, F, NONE)) ∧
  (scan_expr_sing ts loc (Call t d xs h) = (ts, Any, F, NONE)) ∧
  (scan_expr_sing ts loc (Return xs) = (ts, Any, F, NONE)) ∧
  (scan_expr_sing ts loc (LetCall rets t d xs y) = (ts, Any, F, NONE)) ∧
  (scan_expr_sing ts loc (Op op xs) = let opr = from_op op in let opt = op_type opr in
    case opr of Noop => if arg_ty op = Int then
      case get_bin_args (Op op xs) of
      NONE => if is_const op then (ts, Int, F, NONE) else (ts, Any, F, NONE)
    | SOME (x,y) => if ~is_const op then (update_context Int ts x y, Any, F, NONE) else (ts, Any, F, NONE)
    else if op = BlockOp (Cons 0) /\ xs = [] then (ts, List, F, NONE) else (ts, Any, F, NONE)
    | _ => if IS_SOME (check_op ts opr loc (Op op xs)) then (ts, opt, F, SOME opr)
      else if term_ok ts opt (Op op xs) then case get_bin_args (Op op xs) of
        NONE => (ts, Any, F, NONE) | SOME (x,y) => (update_context opt ts x y, opt, F, NONE)
      else (ts, Any, F, NONE)) -/
def scan_expr_sing (ts : List v_ty) (loc : Nat) : bvi.exp → scan_result
  | .Var n => (ts, if h : n < ts.length then ts[n] else .Any, False, none)
  | .If xi xt xe =>
      let (ti,tyi,_,oi) := scan_expr_sing ts loc xi
      let (tt,ty1,_,ot) := scan_expr_sing ti loc xt
      let (te,ty2,_,oe) := scan_expr_sing ti loc xe
      let op := match ot with | none => oe | some _ => ot
      let ty := match op with
        | none => decide_ty ty1 ty2
        | some opr => decide_ty ty1 (decide_ty ty2 (op_type opr))
      (HOL.MAP2 decide_ty tt te, ty, oe.isSome, op)
  | .Let xs x =>
      let ys := scan_expr_list ts loc xs
      let tt := ys.map (fun q => q.2.1)
      let tr := match LAST1 ys with | some c => c.1 | none => ts
      let (tu,ty,_,op) := scan_expr_sing (tt ++ tr) loc x
      ((tu.drop ys.length),ty,False,op)
  | .Raise _ => (ts,.Any,False,none)
  | .Tick x => scan_expr_sing ts loc x
  | .Force _ n => (ts, if h : n < ts.length then ts[n] else .Any, False, none)
  | .Call _ _ _ _ | .Return _ | .LetCall _ _ _ _ _ => (ts,.Any,False,none)
  | .Op op xs =>
      let opr := from_op op
      let opt := op_type opr
      match opr with
      | .Noop =>
          if arg_ty op = .Int then
            match get_bin_args (.Op op xs) with
            | none => if is_const op then (ts,.Int,False,none) else (ts,.Any,False,none)
            | some (x,y) => if ¬is_const op then (update_context .Int ts x y,.Any,False,none) else (ts,.Any,False,none)
          else if op = .BlockOp (.Cons 0) ∧ xs = [] then (ts,.List,False,none)
          else (ts,.Any,False,none)
      | _ =>
          if (check_op ts opr loc (.Op op xs)).isSome then (ts,opt,False,some opr)
          else if term_ok ts opt (.Op op xs) then
            match get_bin_args (.Op op xs) with
            | none => (ts,.Any,False,none)
            | some (x,y) => (update_context opt ts x y,opt,False,none)
          else (ts,.Any,False,none)
termination_by e => Aux.exp_measure e
decreasing_by all_goals simp [Aux.exp_measure, Aux.list_measure] <;> omega

/- HOL4: (scan_expr_list ts loc [] = []) ∧
  (scan_expr_list ts loc (x::xs) = let (tx, ty, r, op) = scan_expr_sing ts loc x in
      (tx, ty, r, op)::scan_expr_list tx loc xs) -/
def scan_expr_list (ts : List v_ty) (loc : Nat) : List bvi.exp → List scan_result
  | [] => []
  | x :: xs =>
      let (tx,ty,r,op) := scan_expr_sing ts loc x
      (tx,ty,r,op) :: scan_expr_list tx loc xs
termination_by xs => Aux.list_measure xs
decreasing_by all_goals simp [Aux.exp_measure, Aux.list_measure] <;> omega
end

/- HOL4: (∀ts loc e. scan_expr ts loc [e] = [scan_expr_sing ts loc e]) ∧
  (∀ts loc es. scan_expr ts loc es = scan_expr_list ts loc es) -/
def scan_expr (ts : List v_ty) (loc : Nat) (xs : List bvi.exp) : List scan_result := scan_expr_list ts loc xs

/- HOL4: (push_call n op acc exp (SOME (ticks, dest, args, handler)) =
    Call ticks (SOME n) (args ++ [apply_op op (Var acc) exp]) handler) ∧
  (push_call _ _ _ _ _ = dummy) -/
def push_call {α : Type} (n : Nat) (op : assoc_op) (acc : Nat) (e : bvi.exp)
    : Option (Nat × α × List bvi.exp × Option bvi.exp) → bvi.exp
  | some (ticks,dest,args,handler) => .Call ticks (some n) (args ++ [apply_op op (.Var acc) e]) handler
  | none => dummy

/- HOL4: (rewrite loc next opr acc ts (Var n) = (F, Var n)) /\
  (rewrite loc next opr acc ts (If x1 x2 x3) =
    let t1 = FST (HD (scan_expr ts loc [x1])) in
    let (r2, y2) = rewrite loc next opr acc t1 x2 in
    let (r3, y3) = rewrite loc next opr acc t1 x3 in
    let z2 = if r2 then y2 else apply_op opr (Var acc) x2 in
    let z3 = if r3 then y3 else apply_op opr (Var acc) x3 in (r2 \/ r3, If x1 z2 z3)) /\
  (rewrite loc next opr acc ts (Let xs x) = let ys = scan_expr ts loc xs in
    let tt = MAP (FST o SND) ys in let tr = case LAST1 ys of NONE => ts | SOME c => FST c in
    let (r, y) = rewrite loc next opr (acc + LENGTH xs) (tt ++ tr) x in (r, Let xs y)) /\
  (rewrite loc next opr acc ts (Tick x) = let (r, y) = rewrite loc next opr acc ts x in (r, Tick y)) /\
  (rewrite loc next opr acc ts (Force l v) = (F, Force l v)) /\
  (rewrite loc next opr acc ts exp = case check_op ts opr loc exp of
    NONE => (F, apply_op opr (Var acc) exp)
  | SOME exp => case opbinargs opr exp of NONE => (F, apply_op opr (Var acc) exp)
    | SOME (xs, f) => (T, push_call next opr acc xs (args_from f))) -/
def rewrite (loc next : Nat) (opr : assoc_op) (acc : Nat) (ts : List v_ty) : bvi.exp → (Prop × bvi.exp)
  | .Var n => (False,.Var n)
  | .If x1 x2 x3 =>
      let t1 := (scan_expr_sing ts loc x1).1
      let (r2,y2) := rewrite loc next opr acc t1 x2
      let (r3,y3) := rewrite loc next opr acc t1 x3
      (r2 ∨ r3, .If x1 (if r2 then y2 else apply_op opr (.Var acc) x2)
                         (if r3 then y3 else apply_op opr (.Var acc) x3))
  | .Let xs x =>
      let ys := scan_expr ts loc xs
      let tt := ys.map (fun q => q.2.1)
      let tr := match LAST1 ys with | none => ts | some c => c.1
      let (r,y) := rewrite loc next opr (acc + xs.length) (tt ++ tr) x
      (r,.Let xs y)
  | .Tick x => let (r,y) := rewrite loc next opr acc ts x; (r,.Tick y)
  | .Force l v => (False,.Force l v)
  | e =>
      match check_op ts opr loc e with
      | none => (False,apply_op opr (.Var acc) e)
      | some e2 =>
          match opbinargs opr e2 with
          | none => (False,apply_op opr (.Var acc) e2)
          | some (xs,f) => (True,push_call next opr acc xs (args_from f))
termination_by e => Aux.exp_measure e
decreasing_by all_goals simp [Aux.exp_measure, Aux.list_measure] <;> omega

/- HOL4: (has_rec loc [] = F) /\
  (has_rec loc (x::y::xs) = if has_rec loc [x] then T else has_rec loc (y::xs)) /\
  (has_rec loc [If x1 x2 x3] = if has_rec loc [x2] then T else has_rec loc [x3]) /\
  (has_rec loc [Let xs x] = has_rec loc [x]) /\ (has_rec loc [Tick x] = has_rec loc [x]) /\
  (has_rec loc [Op op xs] = if EXISTS (is_rec loc) xs then T else has_rec loc xs) /\
  (has_rec loc [x] = F) -/
def has_rec (loc : Nat) : List bvi.exp → Prop
  | [] => False
  | x :: y :: xs => has_rec loc [x] ∨ has_rec loc (y::xs)
  | [.If _ x2 x3] => has_rec loc [x2] ∨ has_rec loc [x3]
  | [.Let _ x] | [.Tick x] => has_rec loc [x]
  | [.Op _ xs] => (∃ x ∈ xs, is_rec loc x) ∨ has_rec loc xs
  | [_] => False
termination_by xs => Aux.list_measure xs
decreasing_by all_goals simp [Aux.exp_measure, Aux.list_measure] <;> omega
/- HOL4: has_rec1 loc x = has_rec loc [x] -/
def has_rec1 (loc : Nat) (x : bvi.exp) := has_rec loc [x]
/- HOL4: (has_rec_sing loc (If x1 x2 x3) = if has_rec_sing loc x2 then T else has_rec_sing loc x3) /\
  (has_rec_sing loc (Let xs x) = has_rec_sing loc x) /\ (has_rec_sing loc (Tick x) = has_rec_sing loc x) /\
  (has_rec_sing loc (Op op xs) = if EXISTS (is_rec loc) xs then T else has_rec_list loc xs) /\
  (has_rec_sing loc x = F) -/
def has_rec_sing (loc : Nat) (x : bvi.exp) := has_rec loc [x]
/- HOL4: (has_rec_list loc [] = F) ∧
  (has_rec_list loc (x::xs) = if has_rec_sing loc x then T else has_rec_list loc xs) -/
def has_rec_list (loc : Nat) (xs : List bvi.exp) := has_rec loc xs
/- HOL4: check_exp loc arity exp = if ~has_rec1 loc exp then NONE else
  let context = REPLICATE arity Any in case scan_expr context loc [exp] of [] => NONE
  | (ts,ty,r,opr)::_ => case opr of NONE => NONE | SOME op => if ty <> op_type op then NONE else opr -/
def check_exp (loc arity : Nat) (e : bvi.exp) : Option assoc_op :=
  if ¬has_rec1 loc e then none else
    match scan_expr (List.replicate arity .Any) loc [e] with
    | [] => none
    | (_,ty,_,op) :: _ => match op with
      | none => none
      | some opr => if ty = op_type opr then some opr else none
/- HOL4: let_wrap arity id exp = Let ((GENLIST (λi. Var i) arity) ++ [id]) exp -/
def let_wrap (arity : Nat) (id exp : bvi.exp) : bvi.exp := .Let (List.ofFn (n := arity) (fun i => .Var i) ++ [id]) exp
/- HOL4: mk_aux_call loc arity id = Call 0 (SOME loc) (id :: GENLIST (λi. Var i) arity) NONE -/
def mk_aux_call (loc arity : Nat) (id : bvi.exp) : bvi.exp := .Call 0 (some loc) (id :: List.ofFn (n := arity) (fun i => .Var i)) none
/- HOL4: compile_exp loc next arity exp = case check_exp loc arity exp of NONE => NONE
  | SOME op => let context = REPLICATE arity Any in
    let (r, opt) = rewrite loc next op arity context exp in
    let aux = let_wrap arity (id_from_op op) opt in SOME (aux, opt) -/
def compile_exp (loc next arity : Nat) (e : bvi.exp) : Option (bvi.exp × bvi.exp) :=
  match check_exp loc arity e with
  | none => none
  | some op =>
      let context := List.replicate arity .Any
      let (r,opt) := rewrite loc next op arity context e
      some (let_wrap arity (id_from_op op) opt, opt)

/- HOL4: (compile_each next [] = (next, [])) ∧
  (compile_each next ((loc, arity, exp, md)::xs) = case compile_exp loc next arity exp of
    NONE => let (n, ys) = compile_each next xs in (n, (loc, arity, exp, md)::ys)
  | SOME (exp_aux, exp_opt) => let (n, ys) = compile_each (next + bvl_to_bvi_namespaces) xs in
    (n, (loc, arity, exp_aux, md)::(next, arity + 1, exp_opt, add_annotation BVI_Worker md)::ys)) -/
def compile_each (next : Nat) : List (Nat × Nat × bvi.exp × metadata) → Nat × List (Nat × Nat × bvi.exp × metadata)
  | [] => (next,[])
  | (loc,arity,e,md)::xs =>
      match compile_exp loc next arity e with
      | none => let (n,ys) := compile_each next xs; (n,(loc,arity,e,md)::ys)
      | some (ea,eo) =>
          let (n,ys) := compile_each (next + bvl_to_bvi_namespaces) xs
          (n,(loc,arity,ea,md) :: (next,arity+1,eo,add_annotation BVI_Worker md) :: ys)
termination_by xs => xs.length
decreasing_by all_goals simp_wf

/- HOL4: compile_prog do_it next xs = if do_it then compile_each next xs else (next, xs) -/
def compile_prog (do_it : Prop) (next : Nat) (xs : List (Nat × Nat × bvi.exp × metadata)) :=
  if do_it then compile_each next xs else (next,xs)

/- HOL4: ∀x. assoc_op_size x = 0 -/
def assoc_op_size (_ : assoc_op) : Nat := 0
/- HOL4: ∀x. v_ty_size x = 0 -/
def v_ty_size (_ : v_ty) : Nat := 0
private abbrev assoc_op_repr := Sum Unit (Sum Unit (Sum Unit Unit))
/- HOL4: (∀a. assoc_op_ABS (assoc_op_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ assoc_op_REP (assoc_op_ABS r) = r -/
opaque assoc_op_bij : HOL.Aux.DatatypeBijection assoc_op_repr assoc_op := {
  abs := fun r => match r with
    | .inl _ => .Plus | .inr (.inl _) => .Times
    | .inr (.inr (.inl _)) => .Append | .inr (.inr (.inr _)) => .Noop
  rep := fun r => match r with
    | .Plus => .inl () | .Times => .inr (.inl ())
    | .Append => .inr (.inr (.inl ())) | .Noop => .inr (.inr (.inr ()))
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro x; rcases x with a | (b | (c | d)) <;> cases ‹_› <;> rfl
}
/- HOL4: bvi_tailrec$assoc_op_ABS -/
def assoc_op_ABS := assoc_op_bij.abs
/- HOL4: bvi_tailrec$assoc_op_REP -/
def assoc_op_REP := assoc_op_bij.rep
/- HOL4: assoc_op_CONS = assoc_op_ABS -/
abbrev assoc_op_CONS := assoc_op_ABS

private abbrev v_ty_repr := Sum Unit (Sum Unit Unit)
/- HOL4: (∀a. v_ty_ABS (v_ty_REP a) = a) ∧ ∀r. (λx. T) r ⇔ v_ty_REP (v_ty_ABS r) = r -/
opaque v_ty_bij : HOL.Aux.DatatypeBijection v_ty_repr v_ty := {
  abs := fun r => match r with | .inl _ => .Int | .inr (.inl _) => .List | .inr (.inr _) => .Any
  rep := fun r => match r with | .Int => .inl () | .List => .inr (.inl ()) | .Any => .inr (.inr ())
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro x; rcases x with a | (b | c) <;> cases ‹_› <;> rfl
}
/- HOL4: bvi_tailrec$v_ty_ABS -/
def v_ty_ABS := v_ty_bij.abs
/- HOL4: bvi_tailrec$v_ty_REP -/
def v_ty_REP := v_ty_bij.rep
/- HOL4: v_ty_CONS = v_ty_ABS -/
abbrev v_ty_CONS := v_ty_ABS

/- HOL4: !expr. is_rec name expr =
    pmatch expr of Call _ d _ NONE => d = SOME name | _ => F -/
theorem is_rec_PMATCH (name) : ∀ expr, is_rec name expr =
    (match expr with | .Call _ d _ none => d = some name | _ => False) := by
  intro expr
  cases expr with
  | Call ticks dest args hdl => cases dest <;> cases hdl <;> simp [is_rec]
  | _ => rfl
/- HOL4: !op. is_const op =
    pmatch op of IntOp (Const i) => small_enough_int i | _ => F -/
theorem is_const_PMATCH : ∀ op, is_const op =
    (match op with | .IntOp (.Const i) => small_enough_int i | _ => False) := by
  intro op
  cases op <;> rfl
/- HOL4: !op. from_op op = pmatch op of
        IntOp Add => Plus | IntOp Mult => Times | BlockOp ListAppend => Append | _ => Noop -/
theorem from_op_PMATCH : ∀ op, from_op op =
    (match op with | .IntOp .Add => .Plus | .IntOp .Mult => .Times | .BlockOp .ListAppend => .Append | _ => .Noop) := by
  intro op
  cases op with
  | IntOp i => cases i <;> simp [from_op]
  | BlockOp b => cases b <;> simp [from_op]
  | _ => simp [from_op]
/- HOL4: from_op (Label a0) = Noop ∧ from_op (FFI a0) = Noop ∧
  from_op (IntOp a0) = (if a0 = Add then Plus else if a0 = Mult then Times else Noop) ∧ from_op (WordOp a0) = Noop ∧
  from_op (BlockOp a0) = (if a0 = ListAppend then Append else Noop) ∧ from_op (GlobOp a0) = Noop ∧
  from_op (MemOp a0) = Noop ∧ from_op Install = Noop ∧ from_op (ThunkOp a0) = Noop -/
theorem from_op_thm (n s i w b g m t) :
    from_op (.Label n) = .Noop ∧ from_op (.FFI s) = .Noop ∧
    from_op (.IntOp i) = (if i = .Add then .Plus else if i = .Mult then .Times else .Noop) ∧
    from_op (.WordOp w) = .Noop ∧
    from_op (.BlockOp b) = (if b = .ListAppend then .Append else .Noop) ∧
    from_op (.GlobOp g) = .Noop ∧ from_op (.MemOp m) = .Noop ∧
    from_op .Install = .Noop ∧ from_op (.ThunkOp t) = .Noop := by
  cases i <;> cases b <;> simp [from_op]
/- HOL4: !a expr. op_eq a expr = pmatch expr of
         Op op xs => (pmatch a of Plus => op = IntOp Add | Times => op = IntOp Mult
           | Append => op = BlockOp ListAppend | _ => F) | _ => F -/
theorem op_eq_PMATCH : ∀ a expr, op_eq a expr =
    (match expr with
     | .Op op _ => match a with
       | .Plus => op = .IntOp .Add | .Times => op = .IntOp .Mult
       | .Append => op = .BlockOp .ListAppend | _ => False
     | _ => False) := by
  intro a expr
  cases a <;> cases expr <;> rfl
/- HOL4: ∀iop op xs. op_eq iop (Op op xs) ⇔ op = to_op iop ∧ iop ≠ Noop -/
theorem op_eq_to_op : ∀ iop op xs, op_eq iop (.Op op xs) ↔ op = to_op iop ∧ iop ≠ .Noop := by
  intro iop op xs
  cases iop <;> cases op <;> simp [op_eq, to_op]
/- HOL4: !expr. index_of expr = pmatch expr of Var i => SOME i | _ => NONE -/
theorem index_of_PMATCH : ∀ expr, index_of expr = (match expr with | .Var i => some i | _ => none) := by
  intro expr
  cases expr <;> rfl
/- HOL4: !expr. args_from expr = pmatch expr of
         Call t (SOME d) as hdl => SOME (t,d,as,hdl) | _ => NONE -/
theorem args_from_PMATCH : ∀ expr, args_from expr =
    (match expr with | .Call t (some d) args hdl => some (t,d,args,hdl) | _ => none) := by
  intro expr
  cases expr <;> rfl
/- HOL4: !op. get_bin_args op = pmatch op of Op _ [e1; e2] => SOME (e1,e2) | _ => NONE -/
theorem get_bin_args_PMATCH : ∀ op, get_bin_args op =
    (match op with | .Op _ [e1,e2] => some (e1,e2) | _ => none) := by
  intro op
  cases op <;> rfl
/- HOL4: ∀x x1 x2. get_bin_args x = SOME (x1, x2) ⇒ exp_size x1 + exp_size x2 < exp_size x -/
theorem exp_size_get_bin_args : ∀ x x1 x2, get_bin_args x = some (x1,x2) →
    bvi.exp_size x1 + bvi.exp_size x2 < bvi.exp_size x := by
  intro x x1 x2 h
  unfold get_bin_args at h
  split at h
  · cases h
    exact _root_.Aux.M11PartD.expSize_binop _ _ _
  · cases h
/- HOL4: !op. is_arith op = pmatch op of
         IntOp Add => T | IntOp Sub => T | IntOp Mult => T | _ => F -/
theorem is_arith_PMATCH : ∀ op, is_arith op =
    (match op with | .IntOp .Add | .IntOp .Sub | .IntOp .Mult => True | _ => False) := by
  intro op
  cases op <;> rfl
/- HOL4: !op. is_rel op = pmatch op of IntOp Less => T | IntOp LessEq => T
       | IntOp Greater => T | IntOp GreaterEq => T | _ => F -/
theorem is_rel_PMATCH : ∀ op, is_rel op =
    (match op with | .IntOp .Less | .IntOp .LessEq | .IntOp .Greater | .IntOp .GreaterEq => True | _ => False) := by
  intro op
  cases op <;> rfl
/- HOL4: ∀P. (∀ts expr.
         (∀op xs x y. expr = Op op xs ∧ get_bin_args expr = SOME (x,y) ⇒ P ts y) ∧
         (∀op xs x y. expr = Op op xs ∧ get_bin_args expr = SOME (x,y) ⇒ P ts x) ⇒ P ts expr) ⇒
      ∀v v1. P v v1 -/
theorem term_ok_int_ind : ∀ P : List v_ty → bvi.exp → Prop,
    (∀ ts expr,
      (∀ op xs x y, expr = .Op op xs ∧ get_bin_args expr = some (x,y) → P ts y) ∧
      (∀ op xs x y, expr = .Op op xs ∧ get_bin_args expr = some (x,y) → P ts x) → P ts expr) →
    ∀ v v1, P v v1 := by
  intro P step
  have aux : ∀ n (e : bvi.exp), sizeOf e = n → ∀ ts, P ts e := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro e he ts
        apply step ts e
        constructor
        · intro op xs x y hxy
          rcases hxy with ⟨heq,hbin⟩
          subst e
          have hxs : xs = [x,y] := by
            cases xs with
            | nil => simp [get_bin_args] at hbin
            | cons a xs =>
                cases xs with
                | nil => simp [get_bin_args] at hbin
                | cons b xs =>
                    cases xs with
                    | nil =>
                        have hab : (a,b) = (x,y) := by simpa [get_bin_args] using hbin
                        rcases hab with ⟨rfl,rfl⟩
                        rfl
                    | cons c xs => simp [get_bin_args] at hbin
          subst xs
          have hlt : sizeOf y < n := by
            have hspec := he
            simp only [bvi.exp.Op.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hspec
            omega
          exact ih (sizeOf y) hlt y rfl ts
        · intro op xs x y hxy
          rcases hxy with ⟨heq,hbin⟩
          subst e
          have hxs : xs = [x,y] := by
            cases xs with
            | nil => simp [get_bin_args] at hbin
            | cons a xs =>
                cases xs with
                | nil => simp [get_bin_args] at hbin
                | cons b xs =>
                    cases xs with
                    | nil =>
                        have hab : (a,b) = (x,y) := by simpa [get_bin_args] using hbin
                        rcases hab with ⟨rfl,rfl⟩
                        rfl
                    | cons c xs => simp [get_bin_args] at hbin
          subst xs
          have hlt : sizeOf x < n := by
            have hspec := he
            simp only [bvi.exp.Op.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at hspec
            omega
          exact ih (sizeOf x) hlt x rfl ts
  intro v v1
  exact aux (sizeOf v1) v1 rfl v
/- HOL4: ~is_arith (BlockOp (Cons 0)) /\ ~is_arith (BlockOp ListAppend) /\
   ~is_rel (BlockOp (Cons 0)) /\ ~is_rel (BlockOp ListAppend) /\
   (!op. op <> BlockOp ListAppend /\ is_arith op <=> is_arith op) /\
   (!op. op <> BlockOp ListAppend /\ ~is_arith op /\ is_rel op <=> is_rel op) /\
   (!op. ~is_arith op /\ ~is_rel op /\ op = BlockOp (Cons 0) <=> op = BlockOp (Cons 0)) /\
   (!op. op <> BlockOp ListAppend /\ op = BlockOp (Cons 0) <=> op = BlockOp (Cons 0)) -/
theorem is_op_thms : ¬is_arith (.BlockOp (.Cons 0)) ∧ ¬is_arith (.BlockOp .ListAppend) ∧
    ¬is_rel (.BlockOp (.Cons 0)) ∧ ¬is_rel (.BlockOp .ListAppend) ∧
    (∀ op, op ≠ .BlockOp .ListAppend ∧ is_arith op ↔ is_arith op) ∧
    (∀ op, op ≠ .BlockOp .ListAppend ∧ ¬is_arith op ∧ is_rel op ↔ is_rel op) ∧
    (∀ op, ¬is_arith op ∧ ¬is_rel op ∧ op = .BlockOp (.Cons 0) ↔ op = .BlockOp (.Cons 0)) ∧
    (∀ op : closLang.op, op ≠ .BlockOp .ListAppend ∧ op = .BlockOp (.Cons 0) ↔ op = .BlockOp (.Cons 0)) := by
  constructor
  · simp [is_arith]
  constructor
  · simp [is_arith]
  constructor
  · simp [is_rel]
  constructor
  · simp [is_rel]
  constructor
  · intro op
    constructor
    · intro h
      exact h.2
    · intro h
      cases op with
      | IntOp i => exact ⟨by simp, h⟩
      | BlockOp b => cases b <;> simp [is_arith] at h
      | _ => simp [is_arith] at h
  constructor
  · intro op
    constructor
    · intro h
      exact h.2.2
    · intro h
      cases op with
      | IntOp i => cases i <;> simp [is_arith, is_rel] at h ⊢
      | BlockOp b => cases b <;> simp [is_arith, is_rel] at h ⊢
      | _ => simp [is_arith, is_rel] at h ⊢
  constructor
  · intro op
    cases op with
    | IntOp i => cases i <;> simp [is_arith, is_rel]
    | BlockOp b => cases b <;> simp [is_arith, is_rel]
    | _ => simp [is_arith, is_rel]
  · intro op
    cases op with
    | IntOp i => cases i <;> simp [is_arith, is_rel]
    | BlockOp b => cases b <;> simp [is_arith, is_rel]
    | _ => simp [is_arith, is_rel]
/- HOL4: ∀P. (∀ts list i. P ts list (Var i)) ∧
      (∀ts list op xs.
         (∀x y. get_bin_args (Op op xs) = SOME (x,y) ∧ op ≠ BlockOp ListAppend ∧ (list ∨ ¬is_arith op) ∧
            (list ∨ ¬is_rel op) ∧ op = BlockOp (Cons 0) ⇒ P ts F y) ∧
         (∀x y. get_bin_args (Op op xs) = SOME (x,y) ∧ op ≠ BlockOp ListAppend ∧ (list ∨ ¬is_arith op) ∧
            (list ∨ ¬is_rel op) ∧ op = BlockOp (Cons 0) ⇒ P ts T x) ∧
         (∀x y. get_bin_args (Op op xs) = SOME (x,y) ∧ op = BlockOp ListAppend ⇒ P ts T y) ∧
         (∀x y. get_bin_args (Op op xs) = SOME (x,y) ∧ op = BlockOp ListAppend ⇒ P ts T x) ⇒ P ts list (Op op xs)) ∧
      (∀ts list v6 v7 v8. P ts list (If v6 v7 v8)) ∧ (∀ts list v9 v10. P ts list (Let v9 v10)) ∧
      (∀ts list v11. P ts list (Raise v11)) ∧ (∀ts list v12. P ts list (Tick v12)) ∧
      (∀ts list v13 v14 v15 v16. P ts list (Call v13 v14 v15 v16)) ∧
      (∀ts list v17 v18. P ts list (Force v17 v18)) ∧
      (∀ts list v21 v22 v23 v24 v25. P ts list (LetCall v21 v22 v23 v24 v25)) ∧
      (∀ts list v26. P ts list (Return v26)) ⇒ ∀v v1 v2. P v v1 v2 -/
theorem term_ok_any_ind : ∀ P : List v_ty → Prop → bvi.exp → Prop,
    (∀ ts list i, P ts list (.Var i)) ∧
    (∀ ts list op xs,
      (∀ x y, get_bin_args (.Op op xs) = some (x,y) ∧ op ≠ .BlockOp .ListAppend ∧ (list ∨ ¬is_arith op) ∧
        (list ∨ ¬is_rel op) ∧ op = .BlockOp (.Cons 0) → P ts False y) ∧
      (∀ x y, get_bin_args (.Op op xs) = some (x,y) ∧ op ≠ .BlockOp .ListAppend ∧ (list ∨ ¬is_arith op) ∧
        (list ∨ ¬is_rel op) ∧ op = .BlockOp (.Cons 0) → P ts True x) ∧
      (∀ x y, get_bin_args (.Op op xs) = some (x,y) ∧ op = .BlockOp .ListAppend → P ts True y) ∧
      (∀ x y, get_bin_args (.Op op xs) = some (x,y) ∧ op = .BlockOp .ListAppend → P ts True x) → P ts list (.Op op xs)) ∧
    (∀ ts list a b c, P ts list (.If a b c)) ∧ (∀ ts list xs e, P ts list (.Let xs e)) ∧
    (∀ ts list e, P ts list (.Raise e)) ∧ (∀ ts list e, P ts list (.Tick e)) ∧
    (∀ ts list ticks d xs h, P ts list (.Call ticks d xs h)) ∧
    (∀ ts list l n, P ts list (.Force l n)) ∧
    (∀ ts list rets ticks d xs e, P ts list (.LetCall rets ticks d xs e)) ∧
    (∀ ts list xs, P ts list (.Return xs)) → ∀ v v1 v2, P v v1 v2 := by
  intro P step
  rcases step with ⟨hVar,hOp,hIf,hLet,hRaise,hTick,hCall,hForce,hLetCall,hReturn⟩
  have pair_shape : ∀ op xs x y, get_bin_args (.Op op xs) = some (x,y) → xs = [x,y] := by
    intro op xs x y h
    cases xs with
    | nil => simp [get_bin_args] at h
    | cons a xs =>
        cases xs with
        | nil => simp [get_bin_args] at h
        | cons b xs =>
            cases xs with
            | nil =>
                have hab : (a,b) = (x,y) := by simpa [get_bin_args] using h
                rcases hab with ⟨rfl,rfl⟩
                rfl
            | cons c xs => simp [get_bin_args] at h
  have aux : ∀ n (e : bvi.exp), sizeOf e = n → ∀ ts list, P ts list e := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro e he ts list
        cases e with
        | Var i => exact hVar ts list i
        | Op op xs =>
            apply hOp ts list op xs
            constructor
            · intro x y hxy
              have hxs := pair_shape op xs x y hxy.1
              subst xs
              have hlt : sizeOf y < n := by
                simp only [bvi.exp.Op.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at he
                omega
              exact ih (sizeOf y) hlt y rfl ts False
            constructor
            · intro x y hxy
              have hxs := pair_shape op xs x y hxy.1
              subst xs
              have hlt : sizeOf x < n := by
                simp only [bvi.exp.Op.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at he
                omega
              exact ih (sizeOf x) hlt x rfl ts True
            constructor
            · intro x y hxy
              have hxs := pair_shape op xs x y hxy.1
              subst xs
              have hlt : sizeOf y < n := by
                simp only [bvi.exp.Op.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at he
                omega
              exact ih (sizeOf y) hlt y rfl ts True
            · intro x y hxy
              have hxs := pair_shape op xs x y hxy.1
              subst xs
              have hlt : sizeOf x < n := by
                simp only [bvi.exp.Op.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at he
                omega
              exact ih (sizeOf x) hlt x rfl ts True
        | If a b c => exact hIf ts list a b c
        | Let xs x => exact hLet ts list xs x
        | Raise x => exact hRaise ts list x
        | Tick x => exact hTick ts list x
        | Call ticks dest xs handler => exact hCall ts list ticks dest xs handler
        | Force loc n => exact hForce ts list loc n
        | LetCall rets ticks dest xs x => exact hLetCall ts list rets ticks dest xs x
        | Return xs => exact hReturn ts list xs
  intro v v1 v2
  exact aux (sizeOf v2) v2 rfl v v1
/- HOL4: !ty1 ty2. decide_ty ty1 ty2 = pmatch (ty1,ty2) of
         (Int, Int) => Int | (List, List) => List | _ => Any -/
theorem decide_ty_PMATCH : ∀ ty1 ty2, decide_ty ty1 ty2 =
    (match ty1,ty2 with | .Int,.Int => .Int | .List,.List => .List | _,_ => .Any) := by
  intro ty1 ty2
  cases ty1 <;> cases ty2 <;> rfl
/- HOL4: !op. arg_ty op = pmatch op of IntOp Add => Int | IntOp Sub => Int | IntOp Mult => Int
       | IntOp Div => Int | IntOp Mod => Int | IntOp LessEq => Int | IntOp Less => Int
       | IntOp Greater => Int | IntOp GreaterEq => Int
       | IntOp (Const i) => if small_enough_int i then Int else Any | BlockOp ListAppend => List | _ => Any -/
theorem arg_ty_PMATCH : ∀ op, arg_ty op =
    (match op with
     | .IntOp .Add | .IntOp .Sub | .IntOp .Mult | .IntOp .Div | .IntOp .Mod
     | .IntOp .LessEq | .IntOp .Less | .IntOp .Greater | .IntOp .GreaterEq => .Int
     | .IntOp (.Const i) => if small_enough_int i then .Int else .Any
     | .BlockOp .ListAppend => .List | _ => .Any) := by
  intro op
  cases op with
  | IntOp i => cases i <;> rfl
  | BlockOp b => cases b <;> rfl
  | _ => rfl
/- HOL4: !op. op_ty op = pmatch op of IntOp Add => Int | IntOp Sub => Int | IntOp Mult => Int
       | IntOp Div => Int | IntOp Mod => Int | BlockOp ListAppend => List
       | BlockOp (Cons tag) => if tag = cons_tag \/ tag = nil_tag then List else Any
       | IntOp (Const i) => if small_enough_int i then Int else Any | _ => Any -/
theorem op_ty_PMATCH : ∀ op, op_ty op =
    (match op with
     | .IntOp .Add | .IntOp .Sub | .IntOp .Mult | .IntOp .Div | .IntOp .Mod => .Int
     | .BlockOp .ListAppend => .List
     | .BlockOp (.Cons tag) => if tag = cons_tag ∨ tag = nil_tag then .List else .Any
     | .IntOp (.Const i) => if small_enough_int i then .Int else .Any | _ => .Any) := by
  intro op
  cases op with
  | IntOp i => cases i <;> rfl
  | BlockOp b => cases b <;> rfl
  | _ => rfl
/- HOL4: (∀ts loc e. scan_expr ts loc [e] = [scan_expr_sing ts loc e]) ∧
  (∀ts loc es. scan_expr ts loc es = scan_expr_list ts loc es) -/
theorem scan_expr_eq : (∀ ts loc e, scan_expr ts loc [e] = [scan_expr_sing ts loc e]) ∧
    (∀ ts loc es, scan_expr ts loc es = scan_expr_list ts loc es) := by
  constructor
  · intro ts loc e
    simp [scan_expr, scan_expr_list]
  · intro ts loc es
    rfl

/- HOL4: !loc next opr acc ts expr. rewrite loc next opr acc ts expr =
       pmatch expr of Var n => (F, Var n)
       | If x1 x2 x3 => let t1 = FST (HD (scan_expr ts loc [x1])) in
           let (r2, y2) = rewrite loc next opr acc t1 x2 in
           let (r3, y3) = rewrite loc next opr acc t1 x3 in
           let z2 = if r2 then y2 else apply_op opr (Var acc) x2 in
           let z3 = if r3 then y3 else apply_op opr (Var acc) x3 in (r2 \/ r3, If x1 z2 z3)
       | Let xs x => let ys = scan_expr ts loc xs in let tt = MAP (FST o SND) ys in
           let tr = case LAST1 ys of NONE => ts | SOME c => FST c in
           let (r, y) = rewrite loc next opr (acc + LENGTH xs) (tt ++ tr) x in (r, Let xs y)
       | Tick x => let (r, y) = rewrite loc next opr acc ts x in (r, Tick y)
       | Force l v => (F, Force l v)
       | _ => case check_op ts opr loc expr of NONE => (F, apply_op opr (Var acc) expr)
           | SOME expr2 => case opbinargs opr expr2 of NONE => (F, apply_op opr (Var acc) expr2)
             | SOME (xs, f) => (T, push_call next opr acc xs (args_from f)) -/
theorem rewrite_PMATCH : ∀ loc next opr acc ts expr, rewrite loc next opr acc ts expr =
    (match expr with
     | .Var n => (False,.Var n)
     | .If x1 x2 x3 =>
       let t1 := (HD (scan_expr ts loc [x1])).1
       let (r2,y2) := rewrite loc next opr acc t1 x2
       let (r3,y3) := rewrite loc next opr acc t1 x3
       let z2 := if r2 then y2 else apply_op opr (.Var acc) x2
       let z3 := if r3 then y3 else apply_op opr (.Var acc) x3
       (r2 ∨ r3,.If x1 z2 z3)
     | .Let xs x =>
       let ys := scan_expr ts loc xs
       let tt := ys.map (fun q => q.2.1)
       let tr := match LAST1 ys with | none => ts | some c => c.1
       let (r,y) := rewrite loc next opr (acc+xs.length) (tt++tr) x
       (r,.Let xs y)
     | .Tick x => let (r,y) := rewrite loc next opr acc ts x; (r,.Tick y)
     | .Force l v => (False,.Force l v)
     | e => match check_op ts opr loc e with
       | none => (False,apply_op opr (.Var acc) e)
       | some e2 => match opbinargs opr e2 with
         | none => (False,apply_op opr (.Var acc) e2)
         | some (xs,f) => (True,push_call next opr acc xs (args_from f))) := by
  intro loc next opr acc ts expr
  cases expr <;> simp [rewrite, scan_expr, scan_expr_list, HD]

/- HOL4: (∀loc e. has_rec loc [e] = has_rec_sing loc e) ∧
  (∀loc es. has_rec loc es = has_rec_list loc es) -/
theorem has_rec_eq : (∀ loc e, has_rec loc [e] = has_rec_sing loc e) ∧
    (∀ loc es, has_rec loc es = has_rec_list loc es) := by
  constructor <;> intros <;> rfl
/- HOL4: ∀loc arity exp. check_exp loc arity exp =
    if ¬has_rec_sing loc exp then NONE else
      (let context = REPLICATE arity Any in case scan_expr_sing context loc exp of
           (ts,ty,r,opr) => case opr of NONE => NONE | SOME op => if ty ≠ op_type op then NONE else opr) -/
theorem check_exp_eq : ∀ loc arity exp, check_exp loc arity exp =
    (if ¬has_rec_sing loc exp then none else
      let context := List.replicate arity v_ty.Any
      let (_,ty,_,opr) := scan_expr_sing context loc exp
      match opr with | none => none | some op => if ty ≠ op_type op then none else opr) := by
  intro loc arity exp
  unfold check_exp has_rec_sing scan_expr
  simp only [scan_expr_list]
  by_cases hr : has_rec loc [exp]
  · simp only [has_rec1, hr, not_true, if_false]
    cases hs : scan_expr_sing (List.replicate arity v_ty.Any) loc exp with
    | mk ts rest =>
      cases rest with
      | mk ty rest2 =>
        cases rest2 with
        | mk r opr =>
          cases opr with
          | none => rfl
          | some op => by_cases ht : ty = op_type op <;> simp [ht]
  · simp [has_rec1, hr]
/- HOL4: !x. scan_expr ts loc [x] <> [] -/
theorem scan_expr_not_nil (ts loc) : ∀ x, scan_expr ts loc [x] ≠ [] := by
  intro x
  simp [scan_expr, scan_expr_list]
/- HOL4: ∀ts loc xs. LENGTH (scan_expr ts loc xs) = LENGTH xs -/
theorem LENGTH_scan_expr : ∀ ts loc xs, (scan_expr ts loc xs).length = xs.length := by
  intro ts loc xs
  induction xs generalizing ts with
  | nil => simp [scan_expr, scan_expr_list]
  | cons x xs ih =>
      simp [scan_expr, scan_expr_list]
      exact ih _
/- HOL4: [HD (scan_expr ts loc [x])] = scan_expr ts loc [x] -/
theorem scan_expr_SING (ts loc x) : [HD (scan_expr ts loc [x])] = scan_expr ts loc [x] := by
  simp [scan_expr, scan_expr_list, HD]
/- HOL4: HD (scan_expr ts loc [x]) = y ⇔ scan_expr ts loc [x] = [y] -/
theorem scan_expr_HD_SING (ts loc x y) : HD (scan_expr ts loc [x]) = y ↔ scan_expr ts loc [x] = [y] := by
  simp [scan_expr, scan_expr_list, HD]
/- HOL4: check_exp loc arity expr = SOME op <=> ?ts ty r.
       has_rec1 loc expr /\ scan_expr (REPLICATE arity Any) loc [expr] = [(ts,ty,r,SOME op)] /\ ty = op_type op -/
theorem check_exp_SOME_simp (loc arity expr op) : check_exp loc arity expr = some op ↔
    ∃ ts ty r, has_rec1 loc expr ∧ scan_expr (List.replicate arity v_ty.Any) loc [expr] = [(ts,ty,r,some op)] ∧ ty = op_type op := by
  have hprop : ∀ p : Prop, ∃ q : Prop, p ↔ q := fun p => ⟨p, Iff.rfl⟩
  simp [check_exp, scan_expr, scan_expr_list, hprop]
  intro hr
  cases hop : (scan_expr_sing (List.replicate arity v_ty.Any) loc expr).2.2.2 with
  | none => simp [hop]
  | some opr =>
      by_cases ht : (scan_expr_sing (List.replicate arity v_ty.Any) loc expr).2.1 = op_type opr
      · constructor
        · intro heq
          simp [hop, ht] at heq
          subst op
          exact ⟨ht, rfl⟩
        · intro h
          have heq : opr = op := Option.some.inj h.2
          subst op
          simp [hop, ht]
      · constructor
        · simp [hop, ht]
        · intro h
          have heq : opr = op := Option.some.inj h.2
          subst op
          exact (ht h.1).elim

/- HOL4: rewrite_eq -/
theorem rewrite_eq :
    (∀ ts opr next n loc acc, rewrite loc next opr acc ts (.Var n) = (False,.Var n)) ∧
    (∀ x3 x2 x1 ts opr next loc acc, rewrite loc next opr acc ts (.If x1 x2 x3) =
      (let t1 := (scan_expr_sing ts loc x1).1
       let (r2,y2) := rewrite loc next opr acc t1 x2
       let (r3,y3) := rewrite loc next opr acc t1 x3
       let z2 := if r2 then y2 else apply_op opr (.Var acc) x2
       let z3 := if r3 then y3 else apply_op opr (.Var acc) x3
       (r2 ∨ r3,.If x1 z2 z3))) ∧
    (∀ xs x ts opr next loc acc, rewrite loc next opr acc ts (.Let xs x) =
      (let ys := scan_expr ts loc xs
       let tt := ys.map (fun q => q.2.1)
       let tr := match LAST1 ys with | none => ts | some c => c.1
       let (r,y) := rewrite loc next opr (acc + xs.length) (tt ++ tr) x
       (r,.Let xs y))) ∧
    (∀ x ts opr next loc acc, rewrite loc next opr acc ts (.Tick x) =
      (let (r,y) := rewrite loc next opr acc ts x; (r,.Tick y))) ∧
    (∀ v ts opr next loc l acc, rewrite loc next opr acc ts (.Force l v) = (False,.Force l v)) ∧
    (∀ v ts opr next loc acc, rewrite loc next opr acc ts (.Raise v) =
      match check_op ts opr loc (.Raise v) with
      | none => (False,apply_op opr (.Var acc) (.Raise v))
      | some e1 => match opbinargs opr e1 with
        | none => (False,apply_op opr (.Var acc) e1)
        | some (xs,f) => (True,push_call next opr acc xs (args_from f))) ∧
    (∀ v23 v22 v21 v20 ts opr next loc acc, rewrite loc next opr acc ts (.Call v20 v21 v22 v23) =
      match check_op ts opr loc (.Call v20 v21 v22 v23) with
      | none => (False,apply_op opr (.Var acc) (.Call v20 v21 v22 v23))
      | some e1 => match opbinargs opr e1 with
        | none => (False,apply_op opr (.Var acc) e1)
        | some (xs,f) => (True,push_call next opr acc xs (args_from f))) ∧
    (∀ v27 v26 ts opr next loc acc, rewrite loc next opr acc ts (.Op v26 v27) =
      match check_op ts opr loc (.Op v26 v27) with
      | none => (False,apply_op opr (.Var acc) (.Op v26 v27))
      | some e1 => match opbinargs opr e1 with
        | none => (False,apply_op opr (.Var acc) e1)
        | some (xs,f) => (True,push_call next opr acc xs (args_from f))) ∧
    (∀ v32 v31 v30 v29 v28 ts opr next loc acc, rewrite loc next opr acc ts (.LetCall v28 v29 v30 v31 v32) =
      match check_op ts opr loc (.LetCall v28 v29 v30 v31 v32) with
      | none => (False,apply_op opr (.Var acc) (.LetCall v28 v29 v30 v31 v32))
      | some e1 => match opbinargs opr e1 with
        | none => (False,apply_op opr (.Var acc) e1)
        | some (xs,f) => (True,push_call next opr acc xs (args_from f))) ∧
    ∀ v33 ts opr next loc acc, rewrite loc next opr acc ts (.Return v33) =
      match check_op ts opr loc (.Return v33) with
      | none => (False,apply_op opr (.Var acc) (.Return v33))
      | some e1 => match opbinargs opr e1 with
        | none => (False,apply_op opr (.Var acc) e1)
        | some (xs,f) => (True,push_call next opr acc xs (args_from f)) := by
  constructor
  · intro ts opr next n loc acc
    rw [rewrite_PMATCH]
  constructor
  · intro x3 x2 x1 ts opr next loc acc
    rw [rewrite_PMATCH]
    simp [scan_expr, scan_expr_list, HD]
  constructor
  · intro xs x ts opr next loc acc
    rw [rewrite_PMATCH]
  constructor
  · intro x ts opr next loc acc
    rw [rewrite_PMATCH]
  constructor
  · intro v ts opr next loc l acc
    rw [rewrite_PMATCH]
  constructor
  · intro v ts opr next loc acc
    rw [rewrite_PMATCH]
  constructor
  · intro v23 v22 v21 v20 ts opr next loc acc
    rw [rewrite_PMATCH]
  constructor
  · intro v27 v26 ts opr next loc acc
    rw [rewrite_PMATCH]
  constructor
  · intro v32 v31 v30 v29 v28 ts opr next loc acc
    rw [rewrite_PMATCH]
  · intro v33 ts opr next loc acc
    rw [rewrite_PMATCH]

end bvi_tailrec
