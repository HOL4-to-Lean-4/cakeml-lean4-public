import CakeML.Compiler.Backend.ClosLang
import CakeML.Prelude.PatternMatches

open Classical
noncomputable section
namespace clos_op
open HOL closLang
set_option maxHeartbeats 4000000

/- HOL4: Definition dest_Const_def:
  dest_Const (IntOp (Const i)) = SOME i ∧
  dest_Const _ = NONE -/
def dest_Const : op → Option Int
  | .IntOp (.Const i) => some i
  | _ => none
/- HOL4: Definition dest_Constant_def:
  dest_Constant (BlockOp (Constant (ConstStr c))) = SOME (Str c) ∧
  dest_Constant (BlockOp (Constant (ConstInt c))) = SOME (Int c) ∧
  dest_Constant (BlockOp (Constant (ConstWord64 c))) = SOME (W64 c) ∧
  dest_Constant _ = NONE -/
def dest_Constant : op → Option const_part
  | .BlockOp (.Constant (.ConstStr c)) => some (.Str c)
  | .BlockOp (.Constant (.ConstInt c)) => some (.Int c)
  | .BlockOp (.Constant (.ConstWord64 c)) => some (.W64 c)
  | _ => none
/- HOL4: Definition dest_Cons_def:
  dest_Cons (BlockOp (Cons i)) = SOME i ∧
  dest_Cons _ = NONE -/
def dest_Cons : op → Option Nat
  | .BlockOp (.Cons i) => some i
  | _ => none
/- HOL4: Definition dest_ElemAt_def:
  dest_ElemAt (BlockOp (ElemAt i)) = SOME i ∧
  dest_ElemAt _ = NONE -/
def dest_ElemAt : op → Option Nat
  | .BlockOp (.ElemAt i) => some i
  | _ => none
/- HOL4: Definition dest_TagEq_def:
  dest_TagEq (BlockOp (TagEq i)) = SOME i ∧
  dest_TagEq _ = NONE -/
def dest_TagEq : op → Option Nat
  | .BlockOp (.TagEq i) => some i
  | _ => none
/- HOL4: Definition dest_LenEq_def:
  dest_LenEq (BlockOp (LenEq i)) = SOME i ∧
  dest_LenEq _ = NONE -/
def dest_LenEq : op → Option Nat
  | .BlockOp (.LenEq i) => some i
  | _ => none
/- HOL4: Definition dest_TagLenEq_def:
  dest_TagLenEq (BlockOp (TagLenEq i j)) = SOME (i,j) ∧
  dest_TagLenEq _ = NONE -/
def dest_TagLenEq : op → Option (Nat × Nat)
  | .BlockOp (.TagLenEq i j) => some (i,j)
  | _ => none
/- HOL4: Definition dest_Op_def:
  dest_Op f (Op t op xs) =
    (case f op of
     | NONE => NONE
     | SOME i => SOME (i,xs)) ∧
  dest_Op f _ = NONE -/
def dest_Op {α : Type} (f : op → Option α) : exp → Option (α × List exp)
  | .Op _ o xs => (f o).map (fun i => (i,xs))
  | _ => none
/- HOL4: Definition dest_Op_Nil_def:
  dest_Op_Nil f x =
    case dest_Op f x of
    | NONE => NONE
    | SOME (i,xs) => if NULL xs then SOME i else NONE -/
def dest_Op_Nil {α : Type} (f : op → Option α) (x : exp) : Option α :=
  match dest_Op f x with
  | some (i,[]) => some i
  | _ => none
/- HOL4: Overload dest_Op_Cons[local]     = “dest_Op dest_Cons” -/
abbrev dest_Op_Cons := dest_Op dest_Cons
/- HOL4: Overload dest_Op_Cons_Nil[local] = “dest_Op_Nil dest_Cons” -/
abbrev dest_Op_Cons_Nil := dest_Op_Nil dest_Cons
/- HOL4: Overload dest_Op_Const[local]    = “dest_Op_Nil dest_Const” -/
abbrev dest_Op_Const := dest_Op_Nil dest_Const
/- HOL4: Overload dest_Op_Constant[local]    = “dest_Op_Nil dest_Constant” -/
abbrev dest_Op_Constant := dest_Op_Nil dest_Constant
/- HOL4: Definition dest_Op_Consts_def:
  dest_Op_Consts x y =
    case dest_Op_Const x of
    | NONE => NONE
    | SOME i =>
      case dest_Op_Const y of
      | NONE => NONE
      | SOME j => SOME (i,j) -/
def dest_Op_Consts (x y : exp) := (dest_Op_Const x).bind fun i => (dest_Op_Const y).map (fun j => (i,j))
/- HOL4: Definition MakeBool_def:
  MakeBool b = closLang$Op None (BlockOp (Cons (if b then 1 else 0))) [] -/
def MakeBool (b : Prop) := Op .None (BlockOp (Cons (if b then 1 else 0))) []
/- HOL4: Definition MakeInt_def:
  MakeInt i = Op None (IntOp (Const i)) [] -/
def MakeInt (i : Int) := Op .None (IntOp (Const i)) []
/- HOL4: Definition int_op_def:
  int_op op i j =
    if op = IntOp Add then SOME (MakeInt (j+i)) else
    if op = IntOp Sub then SOME (MakeInt (j-i)) else
    if op = IntOp Mult then SOME (MakeInt (j*i)) else
    if op = IntOp Div then SOME (MakeInt (if i = 0 then 0 else j / i)) else
    if op = IntOp Mod then SOME (MakeInt (if i = 0 then 0 else j % i)) else
    if op = IntOp Less then SOME (MakeBool (j < i)) else
    if op = IntOp LessEq then SOME (MakeBool (j ≤ i)) else
    if op = IntOp Greater then SOME (MakeBool (i < j)) else
    if op = IntOp GreaterEq then SOME (MakeBool (i ≤ j)) else
    if op = BlockOp Equal then SOME (MakeBool (j = i)) else NONE -/
def int_op (o : op) (i j : Int) : Option exp :=
  match o with
  | .IntOp .Add => some (MakeInt (j+i))
  | .IntOp .Sub => some (MakeInt (j-i))
  | .IntOp .Mult => some (MakeInt (j*i))
  | .IntOp .Div => some (MakeInt (if i = 0 then 0 else int_div j i))
  | .IntOp .Mod => some (MakeInt (if i = 0 then 0 else int_mod j i))
  | .IntOp .Less => some (MakeBool (j < i))
  | .IntOp .LessEq => some (MakeBool (j ≤ i))
  | .IntOp .Greater => some (MakeBool (i < j))
  | .IntOp .GreaterEq => some (MakeBool (i ≤ j))
  | .BlockOp .Equal => some (MakeBool (j = i))
  | _ => none
/- HOL4: Definition cons_op_def:
  cons_op op t xs =
    case dest_ElemAt op of
    | SOME n => (if n < LENGTH xs then
                   SOME (Let None xs (Var None (LENGTH xs - (n + 1))))
                 else NONE)
    | NONE =>
    case dest_TagLenEq op of
    | SOME (n,l) => SOME (Let None xs (MakeBool (n = t ∧ LENGTH xs = l)))
    | NONE =>
    case dest_TagEq op of
    | SOME n => SOME (Let None xs (MakeBool (n = t)))
    | NONE =>
    case dest_LenEq op of
    | SOME l => SOME (Let None xs (MakeBool (LENGTH xs = l)))
    | NONE => NONE -/
def cons_op (o : op) (t : Nat) (xs : List exp) : Option exp :=
  match o with
  | .BlockOp (.ElemAt n) => if n < xs.length then some (.Let .None xs (.Var .None (xs.length-(n+1)))) else none
  | .BlockOp (.TagLenEq n l) => some (.Let .None xs (MakeBool (n = t ∧ xs.length = l)))
  | .BlockOp (.TagEq n) => some (.Let .None xs (MakeBool (n = t)))
  | .BlockOp (.LenEq l) => some (.Let .None xs (MakeBool (xs.length = l)))
  | _ => none
/- HOL4: Definition is_Var_def:
  is_Var (Var _ _) = T ∧
  is_Var _ = F -/
def is_Var : exp → Prop
  | .Var _ _ => True
  | _ => False
/- HOL4: Definition eq_direct_nil_def:
  eq_direct_nil x y =
    case dest_Op_Cons_Nil x of
    | SOME i =>
        (case dest_Op_Cons_Nil y of
         | SOME j => SOME (MakeBool (i = j))
         | NONE => SOME (Op None (BlockOp (TagLenEq i 0)) [y]))
    | NONE =>
        (case dest_Op_Cons_Nil y of
         | SOME i => SOME (Op None (BlockOp (TagLenEq i 0)) [x])
         | NONE => NONE) -/
def eq_direct_nil (x y : exp) : Option exp :=
  let test := fun a z => Op .None (.BlockOp (.TagLenEq a 0)) [z]
  match dest_Op_Cons_Nil x, dest_Op_Cons_Nil y with
  | some a,some b => some (MakeBool (a = b))
  | some a,none => some (test a y)
  | none,some b => some (test b x)
  | _,_ => none
/- HOL4: Definition eq_direct_const_def:
  eq_direct_const x y =
    case dest_Op_Const x of
    | SOME i =>
        (case dest_Op_Const y of
         | SOME j => SOME (MakeBool (i = j))
         | NONE => SOME (Op None (BlockOp (EqualConst (Int i))) [y]))
    | NONE =>
        (case dest_Op_Const y of
         | SOME i => SOME (Op None (BlockOp (EqualConst (Int i))) [x])
         | NONE => NONE) -/
def eq_direct_const (x y : exp) : Option exp :=
  let test := fun a z => Op .None (.BlockOp (.EqualConst (.Int a))) [z]
  match dest_Op_Const x, dest_Op_Const y with
  | some a,some b => some (MakeBool (a = b))
  | some a,none => some (test a y)
  | none,some b => some (test b x)
  | _,_ => none
/- HOL4: Definition eq_direct_constant_def:
  eq_direct_constant x y =
    case dest_Op_Constant x of
    | SOME p =>
        (case dest_Op_Constant y of
         | SOME q => SOME (MakeBool (q = p))
         | NONE => SOME (Op None (BlockOp (EqualConst p)) [y]))
    | NONE =>
        (case dest_Op_Constant y of
         | SOME p => SOME (Op None (BlockOp (EqualConst p)) [x])
         | NONE => NONE) -/
def eq_direct_constant (x y : exp) : Option exp :=
  let test := fun a z => Op .None (.BlockOp (.EqualConst a)) [z]
  match dest_Op_Constant x, dest_Op_Constant y with
  | some a,some b => some (MakeBool (a = b))
  | some a,none => some (test a y)
  | none,some b => some (test b x)
  | _,_ => none
/- HOL4: Definition eq_direct_def:
  eq_direct x y =
    case eq_direct_const x y of
    | SOME res => SOME res
    | NONE => case eq_direct_constant x y of
              | SOME res => SOME res
              | NONE => eq_direct_nil x y -/
def eq_direct (x y : exp) := eq_direct_const x y <|> eq_direct_constant x y <|> eq_direct_nil x y

mutual
/- HOL4: Definition cons_measure_def:
  cons_measure x =
    pmatch dest_Op_Cons x of
    | NONE => 0
    | SOME (_,xs) => SUM (MAP cons_measure xs) + LENGTH xs + 1 -/
def cons_measure : exp → Nat
  | .Op _ (.BlockOp (.Cons _)) xs => Aux.measures xs + 1
  | _ => 0
/- HOL4: SUM (MAP cons_measure xs) + LENGTH xs -/
def Aux.measures : List exp → Nat
  | [] => 0
  | x::xs => cons_measure x + 1 + Aux.measures xs
end

/- HOL4: eq_pure_list (xy::xys) = Append (eq_pure_list [xy]) (eq_pure_list xys) -/
def Aux.joinTests : List (misc.app_list exp) → misc.app_list exp
  | [] => .Nil
  | [x] => x
  | x::y::zs => .Append x (Aux.joinTests (y::zs))

namespace Aux

theorem dest_measure (e : exp) :
    cons_measure e = match dest_Op_Cons e with
      | none => 0
      | some (_,xs) => measures xs + 1 := by
  cases e <;> try rfl
  rename_i t o xs
  cases o <;> try rfl
  rename_i b
  cases b <;> rfl

theorem member_measure {x : exp} {xs : List exp} (h : x ∈ xs.reverse) :
    cons_measure x < measures xs + 1 := by
  rw [List.mem_reverse] at h
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [measures]
    rcases List.mem_cons.mp h with h | h
    · subst y
      omega
    · have := ih h
      omega

end Aux

/- HOL4: Definition eq_pure_list_def:
  eq_pure_list [] = Nil ∧
  eq_pure_list [(x,y)] =
   (case eq_direct x y of
    | SOME z => List [z]
    | NONE =>
      case dest_Op_Cons x, dest_Op_Cons y of
      | (NONE, NONE) => List [Op None (BlockOp Equal) [x;y]]
      | (SOME (t1,xs), SOME (t2,ys)) =>
           if t1 ≠ t2 ∨ LENGTH xs ≠ LENGTH ys then List [MakeBool F]
           else eq_pure_list (ZIP (REVERSE xs, REVERSE ys))
      | (SOME (t1,xs), NONE) =>
           Append (List [Op None (BlockOp (TagLenEq t1 (LENGTH xs))) [y]])
                  (eq_pure_list (MAPi (λi x. (x, Op None (BlockOp (ElemAt i)) [y])) (REVERSE xs)))
      | (NONE, SOME (t1,ys)) => eq_pure_list [(y,x)]) ∧
  eq_pure_list (xy::xys) = Append (eq_pure_list [xy]) (eq_pure_list xys) -/
def Aux.comparePair (x y : exp) : misc.app_list exp :=
  match eq_direct x y with
  | some z => .List [z]
  | none =>
    match hx : dest_Op_Cons x, hy : dest_Op_Cons y with
    | none,none => .List [Op .None (.BlockOp .Equal) [x,y]]
    | some (a,xs),some (b,ys) =>
      if a ≠ b ∨ xs.length ≠ ys.length then .List [MakeBool False]
      else Aux.joinTests ((xs.reverse.zip ys.reverse).attach.map fun p =>
        Aux.comparePair p.val.1 p.val.2)
    | some (a,xs),none =>
      .Append (.List [Op .None (.BlockOp (.TagLenEq a xs.length)) [y]])
        (Aux.joinTests ((xs.reverse.zip (List.range xs.length)).attach.map fun p =>
          Aux.comparePair p.val.1 (Op .None (.BlockOp (.ElemAt p.val.2)) [y])))
    | none,some _ => Aux.comparePair y x
termination_by (cons_measure x + cons_measure y, cons_measure y)
decreasing_by
  · apply Prod.Lex.left
    have h := List.of_mem_zip p.property
    rw [Aux.dest_measure x, Aux.dest_measure y, hx, hy]
    exact Nat.add_lt_add (Aux.member_measure h.1) (Aux.member_measure h.2)
  · apply Prod.Lex.left
    have h := Aux.member_measure (List.of_mem_zip p.property).1
    rw [Aux.dest_measure x, hx]
    change cons_measure p.val.fst + 0 < Aux.measures xs + 1 + cons_measure y
    rw [Nat.add_zero]
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  · rw [Nat.add_comm (cons_measure y)]
    apply Prod.Lex.right
    rw [Aux.dest_measure x, Aux.dest_measure y, hx, hy]
    simp
/- HOL4: Definition eq_pure_list_def:
  eq_pure_list [] = Nil ∧
  eq_pure_list [(x,y)] =
   (case eq_direct x y of
    | SOME z => List [z]
    | NONE =>
      case dest_Op_Cons x, dest_Op_Cons y of
      | (NONE, NONE) => List [Op None (BlockOp Equal) [x;y]]
      | (SOME (t1,xs), SOME (t2,ys)) =>
           if t1 ≠ t2 ∨ LENGTH xs ≠ LENGTH ys then List [MakeBool F]
           else eq_pure_list (ZIP (REVERSE xs, REVERSE ys))
      | (SOME (t1,xs), NONE) =>
           Append (List [Op None (BlockOp (TagLenEq t1 (LENGTH xs))) [y]])
                  (eq_pure_list (MAPi (λi x. (x, Op None (BlockOp (ElemAt i)) [y])) (REVERSE xs)))
      | (NONE, SOME (t1,ys)) => eq_pure_list [(y,x)]) ∧
  eq_pure_list (xy::xys) = Append (eq_pure_list [xy]) (eq_pure_list xys) -/
def eq_pure_list (ps : List (exp × exp)) := Aux.joinTests (ps.map fun p => Aux.comparePair p.1 p.2)
/- HOL4: Definition ConjList_def:
  ConjList [] = MakeBool T ∧
  ConjList [x] = x ∧
  ConjList (x::xs) = If None x (ConjList xs) (MakeBool F) -/
def ConjList : List exp → exp
  | [] => MakeBool True
  | [x] => x
  | x::y::xs => .If .None x (ConjList (y::xs)) (MakeBool False)
/- HOL4: Definition eq_pure_def:
  eq_pure x y = ConjList (append (eq_pure_list [(x,y)])) -/
def eq_pure (x y : exp) := ConjList (misc.append (eq_pure_list [(x,y)]))
/- HOL4: Definition dont_lift_def:
  dont_lift x =
    case dest_Op_Const x of
    | SOME i => T
    | NONE =>
      case dest_Op_Cons_Nil x of
      | SOME t => T
      | NONE =>
        case dest_Op_Constant x of
        | SOME t => T
        | NONE => F -/
def dont_lift (x : exp) := IS_SOME (dest_Op_Const x) ∨ IS_SOME (dest_Op_Cons_Nil x) ∨ IS_SOME (dest_Op_Constant x)
/- HOL4: Definition lift_exps_def:
  lift_exps [] n binds = ([],n,binds) ∧
  lift_exps (x::xs) n binds =
    if dont_lift x then
      (let (xs,n,binds) = lift_exps xs n binds in
         (x::xs,n,binds))
    else case dest_Op_Cons x of
         | SOME (t,ys) =>
            (let (ys,n,binds) = lift_exps ys n binds in
             let (xs,n,binds) = lift_exps xs n binds in
               (Op None (BlockOp (Cons t)) ys::xs,n,binds))
         | NONE =>
            (let (xs,n1,binds) = lift_exps xs (n + 1) (binds ++ [x]) in
              (Var None n::xs,n1,binds)) -/
def lift_exps : List exp → Nat → List exp → List exp × Nat × List exp
  | [],n,b => ([],n,b)
  | x::xs,n,b =>
    if dont_lift x then
      let (ys,m,c) := lift_exps xs n b
      (x::ys,m,c)
    else match x with
    | .Op _ (.BlockOp (.Cons t)) zs =>
      let (zs,m,c) := lift_exps zs n b
      let (ys,m,c) := lift_exps xs m c
      (Op .None (.BlockOp (.Cons t)) zs::ys,m,c)
    | _ =>
      let (ys,m,c) := lift_exps xs (n+1) (b++[x])
      (Var .None n::ys,m,c)
termination_by xs _ _ => sizeOf xs
decreasing_by all_goals simp_wf <;> omega
/- HOL4: Definition eq_any_def:
  eq_any x y =
    case lift_exps [x;y] 0 [] of
    | (x::y::_, _, binds) => SOME (Let None binds (eq_pure x y))
    | _ => NONE -/
def eq_any (x y : exp) : Option exp :=
  match lift_exps [x,y] 0 [] with
  | (a::b::_,_,bs) => some (.Let .None bs (eq_pure a b))
  | _ => none
/- HOL4: Definition eq_op_def:
  eq_op x y =
    if is_Var x ∧ is_Var y then NONE else
      case eq_direct x y of
      | NONE => eq_any x y
      | SOME res => SOME res -/
def eq_op (x y : exp) : Option exp :=
  if is_Var x ∧ is_Var y then none else eq_direct x y <|> eq_any x y
/- HOL4: Definition SmartOp'_def:
  SmartOp' tra op xs =
    case xs of
    | [x] =>
      (case dest_Op_Cons x of
       | SOME (t,xs) => cons_op op t xs
       | NONE => NONE)
    | [x;y] =>
      (case dest_Op_Consts x y of
       | SOME (i,j) => int_op op i j
       | NONE => if op = BlockOp Equal then eq_op x y else NONE)
    | _ => NONE -/
def SmartOp' {α : Type} (_t : α) (o : op) : List exp → Option exp
  | [x] => (dest_Op_Cons x).bind fun (t,xs) => cons_op o t xs
  | [x,y] =>
    match dest_Op_Consts x y with
    | some (i,j) => int_op o i j
    | none => if o = BlockOp Equal then eq_op x y else none
  | _ => none
/- HOL4: Definition SmartOp_def:
  SmartOp tra op xs =
    case SmartOp' tra op xs of
    | NONE => closLang$Op tra op xs
    | SOME x => x -/
def SmartOp (t : backend_common.tra) (o : op) (xs : List exp) := (SmartOp' t o xs).getD (Op t o xs)

/- HOL4: dest_Const x = pmatch x of IntOp (Const i) => SOME i | _ => NONE -/
theorem dest_Const_pmatch :
    ∀ x, dest_Const x =
      match x with
      | .IntOp (.Const i) => some i
      | _ => none := by intro x; cases x <;> rfl

/- HOL4: dest_Constant x = pmatch x of
                    | BlockOp (Constant (ConstStr c)) => SOME (Str c)
                    | BlockOp (Constant (ConstInt c)) => SOME (Int c)
                    | BlockOp (Constant (ConstWord64 c)) => SOME (W64 c)
                    | _ => NONE -/
theorem dest_Constant_pmatch :
    ∀ x, dest_Constant x =
      match x with
      | .BlockOp (.Constant (.ConstStr c)) => some (.Str c)
      | .BlockOp (.Constant (.ConstInt c)) => some (.Int c)
      | .BlockOp (.Constant (.ConstWord64 c)) => some (.W64 c)
      | _ => none := by intro x; cases x <;> rfl

/- HOL4: dest_Cons x = pmatch x of BlockOp (Cons i) => SOME i | _ => NONE -/
theorem dest_Cons_pmatch :
    ∀ x, dest_Cons x =
      match x with
      | .BlockOp (.Cons i) => some i
      | _ => none := by intro x; cases x <;> rfl

/- HOL4: dest_ElemAt x = pmatch x of BlockOp (ElemAt i) => SOME i | _ => NONE -/
theorem dest_ElemAt_pmatch :
    ∀ x, dest_ElemAt x =
      match x with
      | .BlockOp (.ElemAt i) => some i
      | _ => none := by intro x; cases x <;> rfl

/- HOL4: dest_TagEq x = pmatch x of BlockOp (TagEq i) => SOME i | _ => NONE -/
theorem dest_TagEq_pmatch :
    ∀ x, dest_TagEq x =
      match x with
      | .BlockOp (.TagEq i) => some i
      | _ => none := by intro x; cases x <;> rfl

/- HOL4: dest_LenEq x = pmatch x of BlockOp (LenEq i) => SOME i | _ => NONE -/
theorem dest_LenEq_pmatch :
    ∀ x, dest_LenEq x =
      match x with
      | .BlockOp (.LenEq i) => some i
      | _ => none := by intro x; cases x <;> rfl

/- HOL4: dest_TagLenEq x = pmatch x of BlockOp (TagLenEq i j) => SOME (i,j) | _ => NONE -/
theorem dest_TagLenEq_pmatch :
    ∀ x, dest_TagLenEq x =
      match x with
      | .BlockOp (.TagLenEq i j) => some (i,j)
      | _ => none := by intro x; cases x <;> rfl

/- HOL4: dest_Op f x =
    pmatch x of Op t op xs =>
      (case f op of
       | NONE => NONE
       | SOME i => SOME (i,xs))
    | _ => NONE -/
theorem dest_Op_pmatch {α : Type} (f : op → Option α) (x : exp) :
    dest_Op f x =
      match x with
      | .Op _ o xs =>
        match f o with
        | none => none
        | some i => some (i,xs)
      | _ => none := by
  cases x <;> simp [dest_Op, Option.map]
  cases h : f _ <;> simp [h]

/- HOL4: is_Var x = pmatch x of Var _ _ => T | _ => F -/
theorem is_Var_pmatch :
    ∀ x, is_Var x ↔ (match x with | .Var _ _ => True | _ => False) := by intro x; cases x <;> simp [is_Var]

/- HOL4: (dest_Op_Cons x = SOME (t,xs) ⇒ cons_measure x = SUM (MAP cons_measure xs) + LENGTH xs + 1) ∧
  (dest_Op_Cons x = NONE ⇒ cons_measure x = 0) ∧
  (cons_measure (Op None (BlockOp (ElemAt i)) [y]) = 0) -/
theorem cons_measure_lemma :
    ∀ x t xs i y,
      (dest_Op_Cons x = some (t,xs) → cons_measure x = SUM (MAP cons_measure xs) + LENGTH xs + 1) ∧
      (dest_Op_Cons x = none → cons_measure x = 0) ∧
      cons_measure (Op .None (BlockOp (ElemAt i)) [y]) = 0 := by
  intro x t xs i y
  have hm : ∀ zs : List exp, Aux.measures zs = SUM (MAP cons_measure zs) + LENGTH zs := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs ih => simp [Aux.measures, HOL.SUM, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  constructor
  · intro h
    rw [Aux.dest_measure]
    simp [h, hm]
  constructor
  · intro h
    rw [Aux.dest_measure]
    cases hx : dest_Op_Cons x <;> simp [hx] at h ⊢
  · rfl

end clos_op
