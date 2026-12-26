import CakeML.Compiler.Backend.BvlConst
import CakeML.Compiler.Backend.DbVars

open Classical
noncomputable section
namespace bvl_handle
open HOL bvl bvl_const db_vars backend_common

/- HOL4:
  (can_raise (Var v) = F) ∧
  (can_raise (If x1 x2 x3) = (can_raise x1 ∨ can_raise x2 ∨ can_raise x3)) ∧
  (can_raise (Let xs x2) = (can_raise x2 ∨ can_raise1 xs)) ∧
  (can_raise (Handle x1 x2) = can_raise x2) ∧
  (can_raise (Raise x1) = T) ∧
  (can_raise (Op op xs) = (op = ThunkOp ForceThunk ∨ can_raise1 xs)) ∧
  (can_raise (Tick x) = can_raise x) ∧
  (can_raise (Force m n) = T) ∧ (can_raise (Call t dest xs) = T) ∧
  (can_raise1 [] = F) ∧ (can_raise1 (x::xs) = (can_raise x ∨ can_raise1 xs)) -/
mutual
def can_raise : bvl.exp → Prop
  | .Var _ => False
  | .If a b c => can_raise a ∨ can_raise b ∨ can_raise c
  | .Let xs e => can_raise e ∨ can_raise1 xs
  | .Handle _ e => can_raise e
  | .Raise _ => True
  | .Op op xs => op = .ThunkOp .ForceThunk ∨ can_raise1 xs
  | .Tick e => can_raise e
  | .Force _ _ | .Call .. => True
/- HOL4: (can_raise1 [] = F) ∧
  (can_raise1 (x::xs) = (can_raise x ∨ can_raise1 xs)) -/
def can_raise1 : List bvl.exp → Prop
  | [] => False
  | x::xs => can_raise x ∨ can_raise1 xs
end

/- HOL4: dest_handle_Raise (Raise x) = (if can_raise x then NONE else SOME x) ∧
  dest_handle_Raise _ = NONE -/
def dest_handle_Raise : bvl.exp → Option bvl.exp
  | .Raise x => if can_raise x then none else some x
  | _ => none
/- HOL4: dest_handle_Let (Let xs x) = (if can_raise1 xs then NONE else SOME (xs,x)) ∧
  dest_handle_Let _ = NONE -/
def dest_handle_Let : bvl.exp → Option (List bvl.exp × bvl.exp)
  | .Let xs x => if can_raise1 xs then none else some (xs,x)
  | _ => none
/- HOL4: dest_handle_If (If x1 x2 x3) =
    (if can_raise x1 then NONE else
     if can_raise x2 then (if can_raise x3 then NONE else SOME (INL (x1,x2,x3))) else
     if can_raise x3 then (if can_raise x2 then NONE else SOME (INR (x1,x2,x3))) else NONE) ∧
  dest_handle_If _ = NONE -/
def dest_handle_If : bvl.exp → Option (Sum (bvl.exp × bvl.exp × bvl.exp) (bvl.exp × bvl.exp × bvl.exp))
  | .If x1 x2 x3 =>
      if can_raise x1 then none
      else if can_raise x2 then
        if can_raise x3 then none else some (.inl (x1, x2, x3))
      else if can_raise x3 then
        if can_raise x2 then none else some (.inr (x1, x2, x3))
      else none
  | _ => none

/- HOL4:
  (handle_adj_vars l d (Var v) = Var (if v < l then v else v+d)) ∧
  (handle_adj_vars l d (If x1 x2 x3) =
     If (handle_adj_vars l d x1) (handle_adj_vars l d x2) (handle_adj_vars l d x3)) ∧
  (handle_adj_vars l d (Let xs x2) =
     Let (handle_adj_vars1 l d xs) (handle_adj_vars (l + LENGTH xs) d x2)) ∧
  (handle_adj_vars l d (Handle x1 x2) =
     Handle (handle_adj_vars l d x1) (handle_adj_vars (l + 1) d x2)) ∧
  (handle_adj_vars l d (Raise x1) = Raise (handle_adj_vars l d x1)) ∧
  (handle_adj_vars l d (Op op xs) = Op op (handle_adj_vars1 l d xs)) ∧
  (handle_adj_vars l d (Tick x) = Tick (handle_adj_vars l d x)) ∧
  (handle_adj_vars l d (Force m v) = Force m (if v < l then v else v+d)) ∧
  (handle_adj_vars l d (Call t dest xs) = Call t dest (handle_adj_vars1 l d xs)) ∧
  (handle_adj_vars1 l d [] = []) ∧
  (handle_adj_vars1 l d (x::xs) = handle_adj_vars l d x :: handle_adj_vars1 l d xs) -/
mutual
def handle_adj_vars (l d : Nat) : bvl.exp → bvl.exp
  | .Var v => .Var (if v < l then v else v+d)
  | .If a b c => .If (handle_adj_vars l d a) (handle_adj_vars l d b) (handle_adj_vars l d c)
  | .Let xs e => .Let (handle_adj_vars1 l d xs) (handle_adj_vars (l+xs.length) d e)
  | .Handle a b => .Handle (handle_adj_vars l d a) (handle_adj_vars (l+1) d b)
  | .Raise e => .Raise (handle_adj_vars l d e)
  | .Op op xs => .Op op (handle_adj_vars1 l d xs)
  | .Tick e => .Tick (handle_adj_vars l d e)
  | .Force m v => .Force m (if v < l then v else v+d)
  | .Call t dest xs => .Call t dest (handle_adj_vars1 l d xs)
/- HOL4: (handle_adj_vars1 l d [] = []) ∧
  (handle_adj_vars1 l d (x::xs) = handle_adj_vars l d x :: handle_adj_vars1 l d xs) -/
def handle_adj_vars1 (l d : Nat) : List bvl.exp → List bvl.exp
  | [] => []
  | x::xs => handle_adj_vars l d x :: handle_adj_vars1 l d xs
end
/- HOL4:
  (handle_size (Var v) = 1) ∧
  (handle_size (If x1 x2 x3) = 1 + handle_size x1 + handle_size x2 + handle_size x3) ∧
  (handle_size (Let xs x2) = 1 + handle_size x2 + handle_size1 xs) ∧
  (handle_size (Handle x1 x2) = 1 + 5 * (handle_size x1 + handle_size x2)) ∧
  (handle_size (Raise x1) = 1 + handle_size x1) ∧
  (handle_size (Op op xs) = 1 + handle_size1 xs) ∧
  (handle_size (Tick x) = 1 + handle_size x) ∧ (handle_size (Force m n) = 1) ∧
  (handle_size (Call t dest xs) = 1 + handle_size1 xs) ∧
  (handle_size1 [] = 1:num) ∧
  (handle_size1 (x::xs) = 1 + handle_size x + handle_size1 xs) -/
mutual
def handle_size : bvl.exp → Nat
  | .Var _ | .Force _ _ => 1
  | .If a b c => 1 + handle_size a + handle_size b + handle_size c
  | .Let xs e => 1 + handle_size e + handle_size1 xs
  | .Handle a b => 1 + 5 * (handle_size a + handle_size b)
  | .Raise e | .Tick e => 1 + handle_size e
  | .Op _ xs | .Call _ _ xs => 1 + handle_size1 xs
/- HOL4: (handle_size1 [] = 1:num) ∧
  (handle_size1 (x::xs) = 1 + handle_size x + handle_size1 xs) -/
def handle_size1 : List bvl.exp → Nat
  | [] => 1
  | x::xs => 1 + handle_size x + handle_size1 xs
end
namespace Aux
theorem handle_size_pos (e : bvl.exp) : 0 < handle_size e := by
  cases e <;> simp [handle_size] <;> omega
theorem handle_size1_pos (xs : List bvl.exp) : 0 < handle_size1 xs := by
  cases xs with
  | nil => simp [handle_size1]
  | cons x xs => simp [handle_size1] <;> omega
end Aux
/- HOL4:
  (handle_simp (Handle x1 x2) = make_handle x1 x2 0) /\
  (handle_simp (Var v) = Var v) /\
  (handle_simp (If x1 x2 x3) = If (handle_simp x1) (handle_simp x2) (handle_simp x3)) /\
  (handle_simp (Let xs x2) = Let (handle_simp_list xs) (handle_simp x2)) /\
  (handle_simp (Raise x1) = Raise (handle_simp x1)) /\
  (handle_simp (Op op xs) = Op op (handle_simp_list xs)) /\
  (handle_simp (Tick x) = Tick (handle_simp x)) /\
  (handle_simp (Force m n) = Force m n) /\
  (handle_simp (Call t dest xs) = Call t dest (handle_simp_list xs)) -/
mutual
def handle_simp : bvl.exp → bvl.exp
  | .Handle a b => make_handle a b 0
  | .Var v => .Var v
  | .If a b c => .If (handle_simp a) (handle_simp b) (handle_simp c)
  | .Let xs e => .Let (handle_simp_list xs) (handle_simp e)
  | .Raise e => .Raise (handle_simp e)
  | .Op op xs => .Op op (handle_simp_list xs)
  | .Tick e => .Tick (handle_simp e)
  | .Force m n => .Force m n
  | .Call t dest xs => .Call t dest (handle_simp_list xs)
termination_by e => handle_size e
decreasing_by all_goals simp_wf <;> simp_all [handle_size, handle_size1, Aux.handle_size_pos, Aux.handle_size1_pos] <;> omega
/- HOL4: (handle_simp_list [] = ([]:bvl$exp list)) /\
  (handle_simp_list (x::xs) = handle_simp x :: handle_simp_list xs) -/
def handle_simp_list : List bvl.exp → List bvl.exp
  | [] => []
  | x::xs => handle_simp x :: handle_simp_list xs
termination_by es => handle_size1 es
decreasing_by all_goals simp_wf <;> simp_all [handle_size, handle_size1, Aux.handle_size_pos, Aux.handle_size1_pos] <;> omega
/- HOL4: make_handle x1 x2 l =
     case dest_handle_Raise x1 of
     | SOME r => Let [r] (handle_adj_vars 1 l (handle_simp x2))
     | NONE => case dest_handle_Let x1 of
     | SOME (xs,x) => Let (handle_simp_list xs) (make_handle x x2 (l + LENGTH xs))
     | NONE => case dest_handle_If x1 of
     | SOME (INR (b1,b2,b3)) => If (handle_simp b1) (handle_simp b2) (make_handle b3 x2 l)
     | SOME (INL (b1,b2,b3)) => If (handle_simp b1) (make_handle b2 x2 l) (handle_simp b3)
     | NONE => (Handle (handle_simp x1) (handle_adj_vars 1 l (handle_simp x2))) -/
def make_handle : bvl.exp → bvl.exp → Nat → bvl.exp
  | .Raise r, x2, l =>
      if can_raise r then .Handle (handle_simp (.Raise r)) (handle_adj_vars 1 l (handle_simp x2))
      else .Let [r] (handle_adj_vars 1 l (handle_simp x2))
  | .Let xs x, x2, l =>
      if can_raise1 xs then .Handle (handle_simp (.Let xs x)) (handle_adj_vars 1 l (handle_simp x2))
      else .Let (handle_simp_list xs) (make_handle x x2 (l + xs.length))
  | .If a b c, x2, l =>
      if can_raise a then .Handle (handle_simp (.If a b c)) (handle_adj_vars 1 l (handle_simp x2))
      else if can_raise b then
        if can_raise c then .Handle (handle_simp (.If a b c)) (handle_adj_vars 1 l (handle_simp x2))
        else .If (handle_simp a) (make_handle b x2 l) (handle_simp c)
      else if can_raise c then .If (handle_simp a) (handle_simp b) (make_handle c x2 l)
      else .Handle (handle_simp (.If a b c)) (handle_adj_vars 1 l (handle_simp x2))
  | x1, x2, l => .Handle (handle_simp x1) (handle_adj_vars 1 l (handle_simp x2))
termination_by x1 x2 l => handle_size x1 + handle_size x2
decreasing_by
  all_goals simp_wf
  all_goals simp_all [handle_size, handle_size1, Aux.handle_size_pos, Aux.handle_size1_pos] <;> omega
end

/- HOL4: SmartLet xs x = if NULL xs then x else Let xs x -/
def SmartLet (xs : List bvl.exp) (x : bvl.exp) := if xs.isEmpty then x else .Let xs x
/- HOL4: LetLet env_length fvs body = let xs = GENLIST I env_length; zs = FILTER (λn. IS_SOME (lookup n fvs)) xs; ys = MAPi (λi x. (x,i)) zs; long_list = GENLIST (λn. case ALOOKUP ys n of NONE => Op (IntOp (Const 0)) [] | SOME k => Var k) env_length in Let (MAP Var zs) (SmartLet long_list body) -/
def LetLet {α : Type} (env_length : Nat) (fvs : HOL.num_map α) (body : bvl.exp) : bvl.exp :=
  let xs := GENLIST (fun n => n) env_length
  let zs := FILTER (fun n => (sptree.lookup n fvs).isSome) xs
  let ys := MAPi (fun i x => (x, i)) zs
  let long_list := GENLIST (fun n =>
    match ALOOKUP ys n with
    | none => .Op (.IntOp (.Const 0)) []
    | some k => .Var k) env_length
  .Let (zs.map bvl.Var) (SmartLet long_list body)
/- HOL4: OptionalLetLet e env_size live s (limit:num) (nr:bool) =
    if s < limit then ([e],live,s,nr) else
      let fvs = db_to_set live in
      let flat_live = vars_from_list (MAP FST (toAList fvs)) in
        ([(Let [] (LetLet env_size fvs e))],flat_live,0n,nr) -/
def OptionalLetLet (e : bvl.exp) (env_size : Nat) (live : db_var_set) (s limit : Nat) (nr : Prop) : List bvl.exp × db_var_set × Nat × Prop :=
  if s < limit then ([e],live,s,nr) else
    let fvs := db_to_set live
    let flat_live := vars_from_list ((sptree.toAList fvs).map Prod.fst)
    ([.Let [] (LetLet env_size fvs e)],flat_live,0,nr)
/- HOL4: OptionalLetLet_sing e env_size live s (limit:num) (nr:bool) =
    if s < limit then (e,live,s,nr) else
      let fvs = db_to_set live in
      let flat_live = vars_from_list (MAP FST (toAList fvs)) in
        ((Let [] (LetLet env_size fvs e)),flat_live,0n,nr) -/
def OptionalLetLet_sing (e : bvl.exp) (env_size : Nat) (live : db_var_set) (s limit : Nat) (nr : Prop) : bvl.exp × db_var_set × Nat × Prop :=
  if s < limit then (e,live,s,nr) else
    let fvs := db_to_set live
    let flat_live := vars_from_list ((sptree.toAList fvs).map Prod.fst)
    (.Let [] (LetLet env_size fvs e),flat_live,0,nr)

/- HOL4:
  (compile_sing l n (Var v) = if v < n then (Var v,Var v,1,T)
                         else (Op (IntOp (Const 0)) [],Empty,1,T)) /\
  (compile_sing l n (If x1 x2 x3) =
     let (x1,l1,s1,nr1) = compile_sing l n x1 in
     let (x2,l2,s2,nr2) = compile_sing l n x2 in
     let (x3,l3,s3,nr3) = compile_sing l n x3 in
       OptionalLetLet_sing (If x1 x2 x3) n
         (mk_Union l1 (mk_Union l2 l3)) (s1+s2+s3+1) l (nr1 /\ nr2 /\ nr3)) /\
  (compile_sing l n (Let xs x2) =
     if NULL xs then compile_sing l n x2 else
       let k = LENGTH xs in let (xs,l1,s1,nr1) = compile_list l n xs in
       let (x2,l2,s2,nr2) = compile_sing l (n + k) x2 in
         OptionalLetLet_sing (Let xs x2) n
           (mk_Union l1 (Shift k l2)) (s1+s2+1) l (nr1 /\ nr2)) /\
  (compile_sing l n (Handle x1 x2) =
     let (y1,l1,s1,nr1) = compile_sing l n x1 in
       if nr1 then (y1,l1,s1,T) else
         let (y2,l2,s2,nr2) = compile_sing l (n+1) x2 in
           (Handle (LetLet n (db_to_set l1) y1) y2,
            mk_Union l1 (Shift 1 l2), s2, nr2)) /\
  (compile_sing l n (Raise x1) =
     let (dx,lx,s1,nr1) = compile_sing l n x1 in
       OptionalLetLet_sing (Raise dx) n lx (s1+1) l F) /\
  (compile_sing l n (Op op xs) =
     let (ys,lx,s1,nr1) = compile_list l n xs in
       if op = ThunkOp ForceThunk then (Op op ys,lx,s1+1,F)
       else OptionalLetLet_sing (Op op ys) n lx (s1+1) l nr1) /\
  (compile_sing l n (Tick x) =
     let (y,lx,s1,nr1) = compile_sing l n x in (Tick y,lx,s1,nr1)) /\
  (compile_sing l n (Force m v) = if v < n then (Force m v,Var v,1,F)
                                  else (Op (IntOp (Const 0)) [],Empty,1,T)) /\
  (compile_sing l n (Call t dest xs) =
     let (ys,lx,s1,nr1) = compile_list l n xs in
       OptionalLetLet_sing (Call t dest ys) n lx (s1+1) l F) ∧
  (compile_list l n [] = ([]:bvl$exp list,Empty,0n,T)) /\
  (compile_list l n (x::xs) =
     let (dx,lx,s1,nr1) = compile_sing l n x in
     let (dy,ly,s2,nr2) = compile_list l n xs in
       (dx :: dy, mk_Union lx ly, s1+s2, nr1 /\ nr2)) -/
mutual
  def compile_sing (l envn : Nat) : bvl.exp → bvl.exp × db_var_set × Nat × Prop
    | .Var v => if v < envn then (.Var v,Var v,1,True) else (.Op (.IntOp (.Const 0)) [],Empty,1,True)
    | .If a b c =>
      let (a',la,sa,ra):=compile_sing l envn a
      let (b',lb,sb,rb):=compile_sing l envn b
      let (c',lc,sc,rc):=compile_sing l envn c
      OptionalLetLet_sing (.If a' b' c') envn (mk_Union la (mk_Union lb lc)) (sa+sb+sc+1) l (ra ∧ rb ∧ rc)
    | .Let xs e =>
      if xs.isEmpty then compile_sing l envn e else
      let k := xs.length
      let (xs',l1,s1,r1):=compile_list l envn xs
      let (e',l2,s2,r2):=compile_sing l (envn+k) e
      OptionalLetLet_sing (.Let xs' e') envn (mk_Union l1 (db_vars.Shift k l2)) (s1+s2+1) l (r1 ∧ r2)
    | .Handle a b =>
      let (a',la,sa,ra):=compile_sing l envn a
      if ra then (a',la,sa,True) else
      let (b',lb,sb,rb):=compile_sing l (envn+1) b
      (.Handle (LetLet envn (db_to_set la) a') b', mk_Union la (db_vars.Shift 1 lb), sb, rb)
    | .Raise e =>
      let (e',le,se,re):=compile_sing l envn e
      OptionalLetLet_sing (.Raise e') envn le (se+1) l False
    | .Op op xs =>
      let (ys,le,se,re):=compile_list l envn xs
      if op = .ThunkOp .ForceThunk then (.Op op ys,le,se+1,False)
      else OptionalLetLet_sing (.Op op ys) envn le (se+1) l re
    | .Tick e =>
      let (e',le,se,re):=compile_sing l envn e
      (.Tick e',le,se,re)
    | .Force m v => if v < envn then (.Force m v,Var v,1,False) else (.Op (.IntOp (.Const 0)) [],Empty,1,True)
    | .Call t dest xs =>
      let (ys,le,se,re):=compile_list l envn xs
      OptionalLetLet_sing (.Call t dest ys) envn le (se+1) l False
  /- HOL4: (compile_list l n [] = ([]:bvl$exp list,Empty,0n,T)) /\
    (compile_list l n (x::xs) =
       let (dx,lx,s1,nr1) = compile_sing l n x in
       let (dy,ly,s2,nr2) = compile_list l n xs in
         (dx :: dy, mk_Union lx ly, s1+s2, nr1 /\ nr2)) -/
  def compile_list (l envn : Nat) : List bvl.exp → List bvl.exp × db_var_set × Nat × Prop
    | [] => ([],Empty,0,True)
    | x::xs =>
      let (x',lx,sx,rx):=compile_sing l envn x
      let (xs',ls,ss,rs):=compile_list l envn xs
      (x'::xs',mk_Union lx ls,sx+ss,rx ∧ rs)
end
/- HOL4:
  (compile l n [] = ([]:bvl$exp list,Empty,0n,T)) /\
  (compile l n (x::y::xs) =
     let (dx,lx,s1,nr1) = compile l n [x] in
     let (dy,ly,s2,nr2) = compile l n (y::xs) in
       (dx ++ dy, mk_Union lx ly, s1+s2, nr1 /\ nr2)) /\
  (compile l n [Var v] = if v < n then ([Var v],Var v,1,T)
                         else ([Op (IntOp (Const 0)) []],Empty,1,T)) /\
  (compile l n [If x1 x2 x3] =
     let (x1,l1,s1,nr1) = compile l n [x1] in
     let (x2,l2,s2,nr2) = compile l n [x2] in
     let (x3,l3,s3,nr3) = compile l n [x3] in
       OptionalLetLet (If (HD x1) (HD x2) (HD x3)) n
         (mk_Union l1 (mk_Union l2 l3)) (s1+s2+s3+1) l (nr1 /\ nr2 /\ nr3)) /\
  (compile l n [Let xs x2] =
     if NULL xs then compile l n [x2] else
       let k = LENGTH xs in let (xs,l1,s1,nr1) = compile l n xs in
       let (x2,l2,s2,nr2) = compile l (n + k) [x2] in
         OptionalLetLet (Let xs (HD x2)) n
           (mk_Union l1 (Shift k l2)) (s1+s2+1) l (nr1 /\ nr2)) /\
  (compile l n [Handle x1 x2] =
     let (y1,l1,s1,nr1) = compile l n [x1] in
       if nr1 then (y1,l1,s1,T) else
         let (y2,l2,s2,nr2) = compile l (n+1) [x2] in
           ([Handle (LetLet n (db_to_set l1) (HD y1)) (HD y2)],
            mk_Union l1 (Shift 1 l2), s2, nr2)) /\
  (compile l n [Raise x1] =
     let (dx,lx,s1,nr1) = compile l n [x1] in
       OptionalLetLet (Raise (HD dx)) n lx (s1+1) l F) /\
  (compile l n [Op op xs] =
     let (ys,lx,s1,nr1) = compile l n xs in
       if op = ThunkOp ForceThunk then ([Op op ys],lx,s1+1,F)
       else OptionalLetLet (Op op ys) n lx (s1+1) l nr1) /\
  (compile l n [Tick x] =
     let (y,lx,s1,nr1) = compile l n [x] in ([Tick (HD y)],lx,s1,nr1)) /\
  (compile l n [Force m v] = if v < n then ([Force m v],Var v,1,F)
                             else ([Op (IntOp (Const 0)) []],Empty,1,T)) /\
  (compile l n [Call t dest xs] =
     let (ys,lx,s1,nr1) = compile l n xs in
       OptionalLetLet (Call t dest ys) n lx (s1+1) l F) -/
def compile (l envn : Nat) (xs : List bvl.exp) := compile_list l envn xs
/- HOL4: compile_exp cut_size arity e =
    HD (FST (compile cut_size arity [handle_simp (bvl_const$compile_exp e)])) -/
def compile_exp (cut_size arity : Nat) (e : bvl.exp) : bvl.exp :=
  (compile cut_size arity [handle_simp (bvl_const.compile_exp e)]).1.headD (.Var 0)
/- HOL4: dest_Seq exp = pmatch exp of Let [e1;e2] (Var 1) => SOME (e1,e2) | _ => NONE -/
def dest_Seq : bvl.exp → Option (bvl.exp × bvl.exp)
  | .Let [e1,e2] (.Var 1) => some (e1,e2)
  | _ => none
/- HOL4: compile_seqs cut_size e acc = case dest_Seq e of NONE => let new_e = compile_exp cut_size 0 e in case acc of NONE => new_e | SOME rest => Let [new_e] (Let [] (Let [] rest)) | SOME (e1,e2) => compile_seqs cut_size e1 (SOME (compile_seqs cut_size e2 acc)) -/
def compile_seqs : Nat → bvl.exp → Option bvl.exp → bvl.exp
  | cut_size, .Let [e1,e2] (.Var 1), acc => compile_seqs cut_size e1 (some (compile_seqs cut_size e2 acc))
  | cut_size, e, acc =>
      let new_e := compile_exp cut_size 0 e
      match acc with
      | none => new_e
      | some rest => .Let [new_e] (.Let [] (.Let [] rest))
termination_by _ e _ => bvl.exp_size e
decreasing_by
  all_goals simp_wf <;> simp [bvl.exp_size, bvl.Aux.exps_size] <;> omega
/- HOL4: compile_any split_seq cut_size arity e =
    if (arity = 0) /\ split_seq then compile_seqs cut_size e NONE
    else compile_exp cut_size arity e -/
def compile_any (split_seq : Prop) (cut_size arity : Nat) (e : bvl.exp) :=
  if arity = 0 ∧ split_seq then compile_seqs cut_size e none else compile_exp cut_size arity e

/- HOL4: 0 < handle_size x -/
theorem handle_size_non_zero (x : bvl.exp) : 0 < handle_size x := by
  exact Aux.handle_size_pos x

/- HOL4: OptionalLetLet e sz lv s lim nr = (λ(d,l,s,nr). ([d],l,s,nr)) (OptionalLetLet_sing e sz lv s lim nr) -/
theorem OptionalLetLet_sing_eq (e : bvl.exp) (sz : Nat) (lv : db_var_set) (s lim : Nat) (nr : Prop) :
    OptionalLetLet e sz lv s lim nr = (fun (d,l,s,nr) => ([d],l,s,nr)) (OptionalLetLet_sing e sz lv s lim nr) := by
  unfold OptionalLetLet OptionalLetLet_sing
  split <;> rfl

/- HOL4: (∀l n e. compile l n [e] = (λ(d,l,s,nr). ([d],l,s,nr)) (compile_sing l n e)) ∧
  (∀l n es. compile l n es = compile_list l n es) -/
theorem compile_sing_eq :
    (∀ l n e, compile l n [e] = (fun (d,l,s,nr) => ([d],l,s,nr)) (compile_sing l n e)) ∧
    (∀ l n es, compile l n es = compile_list l n es) := by
  constructor
  · intro l n e
    change compile_list l n [e] = _
    simp [compile_list, mk_Union_Empty]
  · intro l n es
    rfl

/- HOL4: compile_exp cut_size arity e = FST (compile_sing cut_size arity (handle_simp (bvl_const$compile_exp e))) -/
theorem compile_exp_eq (cut_size arity : Nat) (e : bvl.exp) :
    compile_exp cut_size arity e = (compile_sing cut_size arity (handle_simp (bvl_const.compile_exp e))).1 := by
  simp [compile_exp, compile, compile_list]

/- HOL4: ∀exp. dest_Seq exp = pmatch exp of Let [e1;e2] (Var 1) => SOME (e1,e2) | _ => NONE -/
theorem dest_Seq_pmatch : ∀ exp : bvl.exp, dest_Seq exp =
    match exp with | .Let [e1,e2] (.Var 1) => some (e1,e2) | _ => none := by
  intro e
  rfl

/- HOL4: !l n xs. LENGTH (FST (compile l n xs)) = LENGTH xs -/
theorem compile_length : ∀ l n xs, (compile l n xs).1.length = xs.length := by
  intro l n xs
  change (compile_list l n xs).1.length = xs.length
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [compile_list, ih]

/- HOL4: compile l n [x] = (dx,lx,s) ==> ?y. dx = [y] -/
theorem compile_sing_thm : ∀ l n x dx lx s, compile l n [x] = (dx,lx,s) → ∃ y, dx = [y] := by
  intro l n x dx lx s h
  have hh := congrArg Prod.fst h
  simp [compile, compile_list] at hh
  exact ⟨(compile_sing l n x).1, hh.symm⟩

/- HOL4: compile_seqs c e NONE =
  (case dest_Seq e of NONE => compile_exp c 0 e | SOME (e1,e2) => compile_seqs c e1 (SOME (compile_seqs c e2 NONE))) ∧
  compile_seqs c e (SOME y) =
  case dest_Seq e of
    NONE => Let [compile_exp c 0 e] (Let [] (Let [] y))
  | SOME (e1,e2) => compile_seqs c e1 (SOME (compile_seqs c e2 (SOME y))) -/
theorem compile_seqs_compute :
    compile_seqs c e none = (match dest_Seq e with | none => compile_exp c 0 e | some (e1,e2) => compile_seqs c e1 (some (compile_seqs c e2 none))) ∧
    compile_seqs c e (some y) = (match dest_Seq e with | none => .Let [compile_exp c 0 e] (.Let [] (.Let [] y)) | some (e1,e2) => compile_seqs c e1 (some (compile_seqs c e2 (some y)))) := by
  cases e <;> simp [compile_seqs, dest_Seq]
  case Let xs body =>
    cases xs <;> try simp [compile_seqs, dest_Seq]
    case cons x xs =>
      cases xs <;> try simp [compile_seqs, dest_Seq]
      case cons x2 xs =>
        cases xs <;> try simp [compile_seqs, dest_Seq]
        case nil =>
          cases body <;> try simp [compile_seqs, dest_Seq]
          case Var n =>
            cases n <;> try simp [compile_seqs, dest_Seq]
            case succ n => cases n <;> simp [compile_seqs, dest_Seq]

end bvl_handle
