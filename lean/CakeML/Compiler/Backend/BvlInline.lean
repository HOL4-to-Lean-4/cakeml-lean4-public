import CakeML.Compiler.Backend.BvlHandle

open Classical
noncomputable section
namespace bvl_inline
open HOL bvl bvl_handle backend_common

/- HOL4:
  (tick_inline_sing cs (Var v) = Var v) /\
  (tick_inline_sing cs (If x1 x2 x3) =
     (If (tick_inline_sing cs x1) (tick_inline_sing cs x2) (tick_inline_sing cs x3))) /\
  (tick_inline_sing cs (Let xs x2) = (Let (tick_inline_list cs xs) (tick_inline_sing cs x2))) /\
  (tick_inline_sing cs (Raise x1) = (Raise (tick_inline_sing cs x1))) /\
  (tick_inline_sing cs (Handle x1 x2) = (Handle (tick_inline_sing cs x1) (tick_inline_sing cs x2))) /\
  (tick_inline_sing cs (Op op xs) = (Op op (tick_inline_list cs xs))) /\
  (tick_inline_sing cs (Tick x) = (Tick (tick_inline_sing cs x))) /\
  (tick_inline_sing cs (Force m n) = Force m n) /\
  (tick_inline_sing cs (Call ticks dest xs) =
     case dest of NONE => Call ticks dest (tick_inline_list cs xs) | SOME n =>
     case lookup n cs of
     | NONE => Call ticks dest (tick_inline_list cs xs)
     | SOME (arity,code) => Let (tick_inline_list cs xs) (mk_tick (SUC ticks) code)) ∧
  (tick_inline_list cs [] = []) /\
  (tick_inline_list cs (x::xs) = (tick_inline_sing cs x) :: tick_inline_list cs xs) -/
mutual
def tick_inline_sing {α : Type} (cs : HOL.num_map (α × bvl.exp)) : bvl.exp → bvl.exp
  | .Var v => .Var v
  | .If a b c => .If (tick_inline_sing cs a) (tick_inline_sing cs b) (tick_inline_sing cs c)
  | .Let xs e => .Let (tick_inline_list cs xs) (tick_inline_sing cs e)
  | .Raise e => .Raise (tick_inline_sing cs e)
  | .Handle a b => .Handle (tick_inline_sing cs a) (tick_inline_sing cs b)
  | .Op op xs => .Op op (tick_inline_list cs xs)
  | .Tick e => .Tick (tick_inline_sing cs e)
  | .Force m n => .Force m n
  | .Call ticks dest xs =>
    match dest with
    | none => .Call ticks dest (tick_inline_list cs xs)
    | some n => match sptree.lookup n cs with
      | none => .Call ticks dest (tick_inline_list cs xs)
      | some (_,code) => .Let (tick_inline_list cs xs) (bvl.mk_tick (ticks+1) code)
/- HOL4: (tick_inline_list cs [] = []) /\
  (tick_inline_list cs (x::xs) = (tick_inline_sing cs x) :: tick_inline_list cs xs) -/
def tick_inline_list {α : Type} (cs : HOL.num_map (α × bvl.exp)) : List bvl.exp → List bvl.exp
  | [] => []
  | x::xs => tick_inline_sing cs x :: tick_inline_list cs xs
end
/- HOL4:
  (is_rec_sing n (Var v) = F) /\
  (is_rec_sing n (If x1 x2 x3) =
     if is_rec_sing n x1 then T else if is_rec_sing n x2 then T else is_rec_sing n x3) /\
  (is_rec_sing n (Let xs x2) = if is_rec_list n xs then T else is_rec_sing n x2) /\
  (is_rec_sing n (Raise x1) = is_rec_sing n x1) /\
  (is_rec_sing n (Handle x1 x2) = if is_rec_sing n x1 then T else is_rec_sing n x2) /\
  (is_rec_sing n (Op op xs) = is_rec_list n xs) /\
  (is_rec_sing n (Tick x) = is_rec_sing n x) /\
  (is_rec_sing n (Force _ _) = F) /\
  (is_rec_sing n (Call ticks dest xs) = if dest = SOME n then T else is_rec_list n xs) /\
  (is_rec_list n [] = F) /\
  (is_rec_list n (x::xs) = if is_rec_sing n x then T else is_rec_list n xs) -/
mutual
def is_rec_sing (name : Nat) : bvl.exp → Prop
  | .Var _ => False
  | .If a b c => is_rec_sing name a ∨ is_rec_sing name b ∨ is_rec_sing name c
  | .Let xs e => is_rec_list name xs ∨ is_rec_sing name e
  | .Raise e => is_rec_sing name e
  | .Handle a b => is_rec_sing name a ∨ is_rec_sing name b
  | .Op _ xs => is_rec_list name xs
  | .Tick e => is_rec_sing name e
  | .Force _ _ => False
  | .Call _ dest xs => dest = some name ∨ is_rec_list name xs
/- HOL4: (is_rec_list n [] = F) /\
  (is_rec_list n (x::xs) = if is_rec_sing n x then T else is_rec_list n xs) -/
def is_rec_list (name : Nat) : List bvl.exp → Prop
  | [] => False
  | x::xs => is_rec_sing name x ∨ is_rec_list name xs
/- HOL4:
  (is_rec n [] = F) /\
  (is_rec n (x::y::xs) = if is_rec n [x] then T else is_rec n (y::xs)) /\
  (is_rec n [Var v] = F) /\
  (is_rec n [If x1 x2 x3] =
     if is_rec n [x1] then T else if is_rec n [x2] then T else is_rec n [x3]) /\
  (is_rec n [Let xs x2] = if is_rec n xs then T else is_rec n [x2]) /\
  (is_rec n [Raise x1] = is_rec n [x1]) /\
  (is_rec n [Handle x1 x2] = if is_rec n [x1] then T else is_rec n [x2]) /\
  (is_rec n [Op op xs] = is_rec n xs) /\
  (is_rec n [Tick x] = is_rec n [x]) /\ (is_rec n [Force _ _] = F) /\
  (is_rec n [Call ticks dest xs] = if dest = SOME n then T else is_rec n xs) -/
def is_rec (name : Nat) : List bvl.exp → Prop
  | [] => False
  | x::xs => is_rec_sing name x ∨ is_rec name xs
end
/- HOL4:
  (tick_inline cs [] = []) /\
  (tick_inline cs (x::y::xs) = HD (tick_inline cs [x]) :: tick_inline cs (y::xs)) /\
  (tick_inline cs [Var v] = [Var v]) /\
  (tick_inline cs [If x1 x2 x3] =
     [If (HD (tick_inline cs [x1])) (HD (tick_inline cs [x2])) (HD (tick_inline cs [x3]))]) /\
  (tick_inline cs [Let xs x2] = [Let (tick_inline cs xs) (HD (tick_inline cs [x2]))]) /\
  (tick_inline cs [Raise x1] = [Raise (HD (tick_inline cs [x1]))]) /\
  (tick_inline cs [Handle x1 x2] = [Handle (HD (tick_inline cs [x1])) (HD (tick_inline cs [x2]))]) /\
  (tick_inline cs [Op op xs] = [Op op (tick_inline cs xs)]) /\
  (tick_inline cs [Tick x] = [Tick (HD (tick_inline cs [x]))]) /\
  (tick_inline cs [Force m n] = [Force m n]) /\
  (tick_inline cs [Call ticks dest xs] =
     case dest of NONE => [Call ticks dest (tick_inline cs xs)] | SOME n =>
     case lookup n cs of
     | NONE => [Call ticks dest (tick_inline cs xs)]
     | SOME (arity,code) => [Let (tick_inline cs xs) (mk_tick (SUC ticks) code)]) -/
def tick_inline {α : Type} (cs : HOL.num_map (α × bvl.exp)) (xs : List bvl.exp) : List bvl.exp :=
  xs.map (tick_inline_sing cs)
/- HOL4:
  (is_small_sing n (Var v) = n) /\
  (is_small_sing n (If x1 x2 x3) =
     let n = n - 1 in if n = 0 then 0 else
     let n = is_small_sing n x1 in if n = 0 then 0 else
     let n = is_small_sing n x2 in if n = 0 then 0 else is_small_sing n x3) /\
  (is_small_sing n (Let xs x2) =
     let n = n - 1 in if n = 0 then 0 else
     let n = is_small_list n xs in if n = 0 then 0 else is_small_sing n x2) /\
  (is_small_sing n (Raise x1) = let n = n - 1 in if n = 0 then 0 else is_small_sing n x1) /\
  (is_small_sing n (Handle x1 x2) =
     let n = n - 1 in if n = 0 then 0 else
     let n = is_small_sing n x1 in if n = 0 then 0 else is_small_sing n x2) /\
  (is_small_sing n (Op op xs) = let n = n - 1 in if n = 0 then 0 else is_small_list n xs) /\
  (is_small_sing n (Tick x) = is_small_sing n x) /\
  (is_small_sing n (Force _ _) = n) /\
  (is_small_sing n (Call ticks dest xs) = let n = n - 1 in if n = 0 then 0 else is_small_list n xs) /\
  (is_small_list n [] = n) /\
  (is_small_list n (x::xs) = if n = 0n then n else
       let n = is_small_sing n x in if n = 0 then n else is_small_list n xs) -/
mutual
def is_small_sing (n : Nat) : bvl.exp → Nat
  | .Var _ => n
  | .If a b c => let n:=n-1; if n=0 then 0 else let n:=is_small_sing n a; if n=0 then 0 else let n:=is_small_sing n b; if n=0 then 0 else is_small_sing n c
  | .Let xs e => let n:=n-1; if n=0 then 0 else let n:=is_small_list n xs; if n=0 then 0 else is_small_sing n e
  | .Raise e => let n:=n-1; if n=0 then 0 else is_small_sing n e
  | .Handle a b => let n:=n-1; if n=0 then 0 else let n:=is_small_sing n a; if n=0 then 0 else is_small_sing n b
  | .Op _ xs => let n:=n-1; if n=0 then 0 else is_small_list n xs
  | .Tick e => is_small_sing n e
  | .Force _ _ => n
  | .Call _ _ xs => let n:=n-1; if n=0 then 0 else is_small_list n xs
/- HOL4: (is_small_list n [] = n) /\
  (is_small_list n (x::xs) = if n = 0n then n else
     let n = is_small_sing n x in if n = 0 then n else is_small_list n xs) -/
def is_small_list (n : Nat) : List bvl.exp → Nat
  | [] => n
  | x::xs => if n=0 then n else let n:=is_small_sing n x; if n=0 then n else is_small_list n xs
/- HOL4:
  (is_small_aux n [] = n) /\
  (is_small_aux n (x::y::xs) = if n = 0n then n else
       let n = is_small_aux n [x] in if n = 0 then n else is_small_aux n (y::xs)) /\
  (is_small_aux n [Var v] = n) /\
  (is_small_aux n [If x1 x2 x3] =
     let n = n - 1 in if n = 0 then 0 else
     let n = is_small_aux n [x1] in if n = 0 then 0 else
     let n = is_small_aux n [x2] in if n = 0 then 0 else is_small_aux n [x3]) /\
  (is_small_aux n [Let xs x2] = let n = n - 1 in if n = 0 then 0 else
     let n = is_small_aux n xs in if n = 0 then 0 else is_small_aux n [x2]) /\
  (is_small_aux n [Raise x1] = let n = n - 1 in if n = 0 then 0 else is_small_aux n [x1]) /\
  (is_small_aux n [Handle x1 x2] = let n = n - 1 in if n = 0 then 0 else
     let n = is_small_aux n [x1] in if n = 0 then 0 else is_small_aux n [x2]) /\
  (is_small_aux n [Op op xs] = let n = n - 1 in if n = 0 then 0 else is_small_aux n xs) /\
  (is_small_aux n [Tick x] = is_small_aux n [x]) /\
  (is_small_aux n [Force _ _] = n) /\
  (is_small_aux n [Call ticks dest xs] = let n = n - 1 in if n = 0 then 0 else is_small_aux n xs) -/
def is_small_aux (n : Nat) : List bvl.exp → Nat
  | [] => n
  | x::xs => if n=0 then n else let n:=is_small_sing n x; if n=0 then n else is_small_aux n xs
end
/- HOL4: is_small limit e <=> is_small_aux limit [e] <> 0 -/
def is_small (limit : Nat) (e : bvl.exp) : Prop := is_small_aux limit [e] ≠ 0
/- HOL4: must_inline name limit e = if is_small limit e then ~(is_rec name [e]) else F -/
def must_inline (name limit : Nat) (e : bvl.exp) := is_small limit e ∧ ¬ is_rec_sing name e
/- HOL4:
  (tick_inline_all limit cs [] aux = (cs,REVERSE aux)) /\
  (tick_inline_all limit cs ((n,arity:num,e1,md)::xs) aux =
     let e2 = HD (tick_inline cs [e1]) in
     let cs2 = if must_inline n limit e2 then insert n (arity,e2) cs else cs in
       tick_inline_all limit cs2 xs ((n,arity,e2,md)::aux)) -/
def tick_inline_all {α : Type} (limit : Nat) (cs : HOL.num_map (Nat × bvl.exp)) : List (Nat × Nat × bvl.exp × α) → List (Nat × Nat × bvl.exp × α) →
  HOL.num_map (Nat × bvl.exp) × List (Nat × Nat × bvl.exp × α)
  | [], aux => (cs, aux.reverse)
  | (n,arity,e,md)::xs, aux =>
    let e2 := (tick_inline cs [e]).headD (.Var 0)
    let cs2 := if must_inline n limit e2 then sptree.insert n (arity,e2) cs else cs
    tick_inline_all limit cs2 xs ((n,arity,e2,md)::aux)
/- HOL4: tick_compile_prog limit cs prog = tick_inline_all limit cs prog [] -/
def tick_compile_prog {α : Type} (limit : Nat) (cs : HOL.num_map (Nat × bvl.exp)) (prog : List (Nat × Nat × bvl.exp × α)) :=
  tick_inline_all limit cs prog []
/- HOL4:
  (remove_ticks_sing (Var v) = Var v) /\
  (remove_ticks_sing (If x1 x2 x3) =
     If (remove_ticks_sing x1) (remove_ticks_sing x2) (remove_ticks_sing x3)) /\
  (remove_ticks_sing (Let xs x2) = Let (remove_ticks_list xs) (remove_ticks_sing x2)) /\
  (remove_ticks_sing (Raise x1) = Raise (remove_ticks_sing x1)) /\
  (remove_ticks_sing (Handle x1 x2) = Handle (remove_ticks_sing x1) (remove_ticks_sing x2)) /\
  (remove_ticks_sing (Op op xs) = Op op (remove_ticks_list xs)) /\
  (remove_ticks_sing (Tick x) = remove_ticks_sing x) /\
  (remove_ticks_sing (Force m n) = Force m n) /\
  (remove_ticks_sing (Call ticks dest xs) = Call 0 dest (remove_ticks_list xs)) /\
  (remove_ticks_list [] = []) /\
  (remove_ticks_list (x::xs) = (remove_ticks_sing x) :: remove_ticks_list xs) -/
mutual
def remove_ticks_sing : bvl.exp → bvl.exp
  | .Var v => .Var v
  | .If a b c => .If (remove_ticks_sing a) (remove_ticks_sing b) (remove_ticks_sing c)
  | .Let xs e => .Let (remove_ticks_list xs) (remove_ticks_sing e)
  | .Raise e => .Raise (remove_ticks_sing e)
  | .Handle a b => .Handle (remove_ticks_sing a) (remove_ticks_sing b)
  | .Op op xs => .Op op (remove_ticks_list xs)
  | .Tick e => remove_ticks_sing e
  | .Force m n => .Force m n
  | .Call _ dest xs => .Call 0 dest (remove_ticks_list xs)
/- HOL4: (remove_ticks_list [] = []) /\
  (remove_ticks_list (x::xs) = (remove_ticks_sing x) :: remove_ticks_list xs) -/
def remove_ticks_list : List bvl.exp → List bvl.exp
  | [] => []
  | x::xs => remove_ticks_sing x :: remove_ticks_list xs
end
/- HOL4:
  (remove_ticks [] = []) /\
  (remove_ticks (x::y::xs) = HD (remove_ticks [x]) :: remove_ticks (y::xs)) /\
  (remove_ticks [Var v] = [Var v]) /\
  (remove_ticks [If x1 x2 x3] =
     [If (HD (remove_ticks [x1])) (HD (remove_ticks [x2])) (HD (remove_ticks [x3]))]) /\
  (remove_ticks [Let xs x2] = [Let (remove_ticks xs) (HD (remove_ticks [x2]))]) /\
  (remove_ticks [Raise x1] = [Raise (HD (remove_ticks [x1]))]) /\
  (remove_ticks [Handle x1 x2] = [Handle (HD (remove_ticks [x1])) (HD (remove_ticks [x2]))]) /\
  (remove_ticks [Op op xs] = [Op op (remove_ticks xs)]) /\
  (remove_ticks [Tick x] = remove_ticks [x]) /\
  (remove_ticks [Force m n] = [Force m n]) /\
  (remove_ticks [Call ticks dest xs] = [Call 0 dest (remove_ticks xs)]) -/
def remove_ticks (xs : List bvl.exp) : List bvl.exp := xs.map remove_ticks_sing
/- HOL4: var_list n [] [] = T /\
  var_list n (bvl$Var m :: xs) (y::ys) = (m = n /\ var_list (n+1) xs ys) /\
  var_list _ _ _ = F -/
def var_list {α : Type} : Nat → List bvl.exp → List α → Prop
  | _, [], [] => True
  | n, .Var m :: xs, _ :: ys => m = n ∧ var_list (n+1) xs ys
  | _, _, _ => False
/- HOL4: dest_op (bvl$Op op xs) args = (if var_list 0 xs args then SOME op else NONE) /\
  dest_op _ _ = NONE -/
def dest_op {α : Type} : bvl.exp → List α → Option closLang.op
  | .Op op xs, args => if var_list 0 xs args then some op else none
  | _, _ => none
/- HOL4:
  (let_op_one (Var v) = Var v) /\
  (let_op_one (If x1 x2 x3) = If (let_op_one x1) (let_op_one x2) (let_op_one x3)) /\
  (let_op_one (Let xs x2) =
     let xs = let_op_list xs in let x2 = let_op_one x2 in
       case dest_op x2 xs of | SOME op => Op op xs | NONE => Let xs x2) /\
  (let_op_one (Raise x1) = Raise (let_op_one x1)) /\
  (let_op_one (Handle x1 x2) = Handle (let_op_one x1) (let_op_one x2)) /\
  (let_op_one (Op op xs) = Op op (let_op_list xs)) /\
  (let_op_one (Tick x) = Tick (let_op_one x)) /\
  (let_op_one (Force m n) = Force m n) /\
  (let_op_one (Call ticks dest xs) = Call ticks dest (let_op_list xs)) /\
  (let_op_list [] = []) /\
  (let_op_list ((x:bvl$exp)::xs) = (let_op_one x) :: let_op_list xs) -/
mutual
def let_op_one : bvl.exp → bvl.exp
  | .Var v => .Var v
  | .If a b c => .If (let_op_one a) (let_op_one b) (let_op_one c)
  | .Let xs e => let ys:=let_op_list xs; let z:=let_op_one e; match dest_op z ys with | some op => .Op op ys | none => .Let ys z
  | .Raise e => .Raise (let_op_one e)
  | .Handle a b => .Handle (let_op_one a) (let_op_one b)
  | .Op op xs => .Op op (let_op_list xs)
  | .Tick e => .Tick (let_op_one e)
  | .Force m n => .Force m n
  | .Call ticks dest xs => .Call ticks dest (let_op_list xs)
/- HOL4: (let_op_list [] = []) /\
  (let_op_list ((x:bvl$exp)::xs) = (let_op_one x) :: let_op_list xs) -/
def let_op_list : List bvl.exp → List bvl.exp
  | [] => []
  | x::xs => let_op_one x :: let_op_list xs
end
/- HOL4:
  (let_op [] = []) /\
  (let_op ((x:bvl$exp)::y::xs) = HD (let_op [x]) :: let_op (y::xs)) /\
  (let_op [Var v] = [Var v]) /\
  (let_op [If x1 x2 x3] = [If (HD (let_op [x1])) (HD (let_op [x2])) (HD (let_op [x3]))]) /\
  (let_op [Let xs x2] =
     let xs = let_op xs in let x2 = HD (let_op [x2]) in
       case dest_op x2 xs of | SOME op => [Op op xs] | NONE => [Let xs x2]) /\
  (let_op [Raise x1] = [Raise (HD (let_op [x1]))]) /\
  (let_op [Handle x1 x2] = [Handle (HD (let_op [x1])) (HD (let_op [x2]))]) /\
  (let_op [Op op xs] = [Op op (let_op xs)]) /\
  (let_op [Tick x] = [Tick (HD (let_op [x]))]) /\
  (let_op [Force m n] = [Force m n]) /\
  (let_op [Call ticks dest xs] = [Call ticks dest (let_op xs)]) -/
def let_op : List bvl.exp → List bvl.exp
  | [] => []
  | x::xs => let_op_one x :: let_op xs
/- HOL4: let_op_sing x =
    case let_op [x] of | (y::ys) => y | _ => Op (IntOp (Const 0)) [] -/
def let_op_sing (x : bvl.exp) := let_op_one x
/- HOL4: optimise split_seq cut_size (name,arity,exp,md) =
    (name,arity,bvl_handle$compile_any split_seq cut_size arity
                  (let_op_sing (HD (remove_ticks [exp]))),md) -/
def optimise {α β : Type} (split_seq : Prop) (cut_size : Nat)
    (p : α × Nat × bvl.exp × β) : α × Nat × bvl.exp × β :=
  let (name,arity,e,md) := p
  (name, arity,
    bvl_handle.compile_any split_seq cut_size arity
      (let_op_sing ((remove_ticks [e]).headD (.Var 0))), md)
/- HOL4: compile_inc limit split_seq cut_size cs prog =
    let (cs,prog1) = tick_compile_prog limit cs prog in
      (cs, MAP (optimise split_seq cut_size) prog1) -/
def compile_inc {α : Type} (limit : Nat) (split_seq : Prop) (cut_size : Nat)
    (cs : HOL.num_map (Nat × bvl.exp)) (prog : List (Nat × Nat × bvl.exp × α)) :=
  let (cs1,prog1) := tick_compile_prog limit cs prog
  (cs1, prog1.map (optimise (α := Nat) (β := α) split_seq cut_size))
/- HOL4: compile_prog limit split_seq cut_size prog =
    compile_inc limit split_seq cut_size LN prog -/
def compile_prog {α : Type} (limit : Nat) (split_seq : Prop) (cut_size : Nat) (prog : List (Nat × Nat × bvl.exp × α)) :=
  compile_inc limit split_seq cut_size LN prog

/- HOL4: (∀cs e. tick_inline cs [e] = [tick_inline_sing cs e]) /\ ∀cs es. tick_inline_list cs es = tick_inline cs es -/
theorem tick_inline_sing_thm {α : Type} :
    (∀ (cs : HOL.num_map (α × bvl.exp)) e, tick_inline cs [e] = [tick_inline_sing cs e]) ∧
      ∀ (cs : HOL.num_map (α × bvl.exp)) es, tick_inline_list cs es = tick_inline cs es := by
  constructor
  · intro cs e
    rfl
  · intro cs es
    induction es with
    | nil => rfl
    | cons e es ih => simp [tick_inline, tick_inline_list, ih]

/- HOL4: (∀n e. is_small_aux n [e] = is_small_sing n e) /\ ∀n es. is_small_list n es = is_small_aux n es -/
theorem is_small_sing_thm :
    (∀ n e, is_small_aux n [e] = is_small_sing n e) ∧
      ∀ n es, is_small_list n es = is_small_aux n es := by
  constructor
  · intro n e
    cases n with
    | zero =>
      have hz : ∀ e : bvl.exp, is_small_sing 0 e = 0 := by
        intro e
        refine bvl.exp.rec (motive_1 := fun e => is_small_sing 0 e = 0)
          (motive_2 := fun es => is_small_list 0 es = 0)
          (Var := ?_) (If := ?_) (Let := ?_) (Raise := ?_) (Handle := ?_)
          (Tick := ?_) (Call := ?_) (Force := ?_) (Op := ?_) (nil := ?_) (cons := ?_) e
        all_goals simp_all [is_small_sing, is_small_list]
      simp [is_small_aux, hz e]
    | succ n => simp [is_small_aux]
  · intro n es
    induction es generalizing n with
    | nil => rfl
    | cons e es ih => simp [is_small_aux, is_small_list, ih]

/- HOL4: ∀limit e. is_small limit e ⇔ is_small_sing limit e <> 0 -/
theorem is_small_eq : ∀ limit e, is_small limit e ↔ is_small_sing limit e ≠ 0 := by
  intro limit e
  simp [is_small, is_small_sing_thm.1]

/- HOL4: (∀n e. is_rec n [e] ⇔ is_rec_sing n e) /\ ∀n es. is_rec_list n es ⇔ is_rec n es -/
theorem is_rec_sing_thm :
    (∀ n e, is_rec n [e] ↔ is_rec_sing n e) ∧
      ∀ n es, is_rec_list n es ↔ is_rec n es := by
  constructor
  · intro n e
    cases e <;> simp [is_rec, is_rec_sing, is_rec_list]
  · intro n es
    have hs : ∀ e, is_rec n [e] ↔ is_rec_sing n e := by
      intro e
      cases e <;> simp [is_rec, is_rec_sing, is_rec_list]
    induction es with
    | nil => simp [is_rec, is_rec_list]
    | cons e es ih => simp [is_rec, is_rec_list, hs, ih]

/- HOL4: ∀name limit e. must_inline name limit e ⇔ is_small limit e /\ ¬is_rec_sing name e -/
theorem must_inline_eq : ∀ name limit e,
    must_inline name limit e ↔ is_small limit e ∧ ¬ is_rec_sing name e := by simp [must_inline]

/- HOL4: (∀limit cs aux. tick_inline_all limit cs [] aux = (cs,REVERSE aux)) /\ ∀xs n md limit e1 cs aux arity. tick_inline_all limit cs ((n,arity,e1,md)::xs) aux = (let e2 = tick_inline_sing cs e1; cs2 = if must_inline n limit e2 then insert n (arity,e2) cs else cs in tick_inline_all limit cs2 xs ((n,arity,e2,md)::aux)) -/
theorem tick_inline_all_eq {α : Type} :
    (∀ limit (cs : HOL.num_map (Nat × bvl.exp)) (aux : List (Nat × Nat × bvl.exp × α)), tick_inline_all limit cs [] aux = (cs, aux.reverse)) ∧
      ∀ (xs : List (Nat × Nat × bvl.exp × α)) n md limit e1 (cs : HOL.num_map (Nat × bvl.exp)) (aux : List (Nat × Nat × bvl.exp × α)) arity,
        tick_inline_all limit cs ((n,arity,e1,md)::xs) aux =
          (let e2 := tick_inline_sing cs e1
           let cs2 := if must_inline n limit e2 then sptree.insert n (arity,e2) cs else cs
           tick_inline_all limit cs2 xs ((n,arity,e2,md)::aux)) := by
  constructor
  · intro limit cs aux
    rfl
  · intro xs n md limit e1 cs aux arity
    rfl

/- HOL4: ∀cs xs. LENGTH (tick_inline cs xs) = LENGTH xs -/
theorem LENGTH_tick_inline {α : Type} : ∀ (cs : HOL.num_map (α × bvl.exp)) (xs : List bvl.exp), (tick_inline cs xs).length = xs.length := by
  intro cs xs
  simp [tick_inline]

/- HOL4: [HD (tick_inline cs [x])] = tick_inline cs [x] -/
theorem HD_tick_inline {α : Type} (cs : HOL.num_map (α × bvl.exp)) (x : bvl.exp) : [HOL.HD (tick_inline cs [x])] = tick_inline cs [x] := by
  simp [tick_inline, HOL.HD]

/- HOL4: (∀e. remove_ticks [e] = [remove_ticks_sing e]) /\ ∀es. remove_ticks_list es = remove_ticks es -/
theorem remove_ticks_sing_thm :
    (∀ e, remove_ticks [e] = [remove_ticks_sing e]) ∧
      ∀ es, remove_ticks_list es = remove_ticks es := by
  constructor
  · intro e
    rfl
  · intro es
    induction es with
    | nil => rfl
    | cons e es ih => simp [remove_ticks, remove_ticks_list, ih]

/- HOL4: ∀xs. LENGTH (remove_ticks xs) = LENGTH xs -/
theorem LENGTH_remove_ticks : ∀ xs, (remove_ticks xs).length = xs.length := by
  intro xs
  simp [remove_ticks]

/- HOL4: [HD (remove_ticks [r])] = remove_ticks [r] -/
theorem remove_ticks_SING : [HOL.HD (remove_ticks [r])] = remove_ticks [r] := by
  simp [remove_ticks, HOL.HD]

/- HOL4: (∀e. let_op [e] = [let_op_one e]) /\ ∀es. let_op_list es = let_op es -/
theorem let_op_one_thm :
    (∀ e, let_op [e] = [let_op_one e]) ∧
      ∀ es, let_op_list es = let_op es := by
  constructor
  · intro e
    rfl
  · intro es
    induction es with
    | nil => rfl
    | cons e es ih => simp [let_op, let_op_list, ih]

/- HOL4: ∀x. let_op_sing x = let_op_one x -/
theorem let_op_sing_eq : ∀ x, let_op_sing x = let_op_one x := by intro x; rfl

/- HOL4: ∀split_seq cut_size name arity exp md. optimise split_seq cut_size (name,arity,exp,md) = (name,arity,compile_any split_seq cut_size arity (let_op_sing (remove_ticks_sing exp)),md) -/
theorem optimise_eq {α β : Type} : ∀ (split_seq : Prop) (cut_size : Nat) (name : α) (arity : Nat) (exp : bvl.exp) (md : β),
    optimise split_seq cut_size (name,arity,exp,md) =
      (name,arity,compile_any split_seq cut_size arity (let_op_sing (remove_ticks_sing exp)),md) := by
  intro split_seq cut_size name arity exp md
  rfl

end bvl_inline
