import CakeML.Compiler.Backend.DbVars
import CakeML.Compiler.Backend.ClosTicks
import CakeML.Compiler.Backend.ClosLetop
import CakeML.Compiler.Backend.ClosFvs
import CakeML.Compiler.Backend.ClosOp
import CakeML.Prelude.BvlSizes

open Classical
noncomputable section
namespace clos_known
open HOL closLang backend_common db_vars
set_option maxHeartbeats 4000000

mutual
/- HOL4: Definition get_size_aux_def:
  (get_size_aux [] = 0n) /\
  (get_size_aux (x::y::xs) =
     get_size_aux [x] + get_size_aux (y::xs)) /\
  (get_size_aux [Var t v] = 1) /\
  (get_size_aux [If t x1 x2 x3] =
     1 + get_size_aux [x1] + get_size_aux [x2] + get_size_aux [x3]) /\
  (get_size_aux [Let t xs x2] =
     1 + get_size_aux xs + get_size_aux [x2]) /\
  (get_size_aux [Raise t x1] =
     1 + get_size_aux [x1]) /\
  (get_size_aux [Handle t x1 x2] =
     1 + get_size_aux [x1] + get_size_aux [x2]) /\
  (get_size_aux [Op t op xs] =
     1 + get_size_aux xs) /\
  (get_size_aux [Tick t x] =
     get_size_aux [x]) /\
  (get_size_aux [Call t ticks dest xs] =
     1 + get_size_aux xs) /\
  (get_size_aux [Fn t loc_opt ws_opt num_args x1] =
     1 + get_size_aux [x1]) /\
  (get_size_aux [Letrec t loc_opt ws_opt fns x1] =
     1 + get_size_aux (MAP SND fns) + get_size_aux [x1]) /\
  (get_size_aux [App t loc_opt x1 xs] =
     1 + get_size_aux [x1] + get_size_aux xs) -/
def get_size_aux : List exp → Nat
  | [] => 0
  | x::xs => get_size x + get_size_aux xs
/- HOL4: Definition get_size_def:
  get_size e = get_size_aux [e] -/
def get_size : exp → Nat
  | .Var .. => 1
  | .If _ x y z => 1 + get_size x + get_size y + get_size z
  | .Let _ xs y | .App _ _ y xs => 1 + get_size_aux xs + get_size y
  | .Raise _ x | .Fn _ _ _ _ x => 1 + get_size x
  | .Tick _ x => get_size x
  | .Handle _ x y => 1 + get_size x + get_size y
  | .Op _ _ xs | .Call _ _ _ xs => 1 + get_size_aux xs
  | .Letrec _ _ _ fs y => 1 + Aux.fnSize fs + get_size y
/- HOL4: get_size_aux (MAP SND fns) -/
def Aux.fnSize : List (Nat × exp) → Nat
  | [] => 0
  | (_,x)::xs => get_size x + Aux.fnSize xs
end
mutual
/- HOL4: Definition get_size_sc_aux_def:
  (get_size_sc_aux n [] = n) /\
  (get_size_sc_aux n (x::y::xs) =
     if n = 0n then n else
       let n = get_size_sc_aux n [x] in if n = 0 then n else
         get_size_sc_aux n (y::xs)) /\
  (get_size_sc_aux n [Var t v] = n - 1) /\
  (get_size_sc_aux n [If t x1 x2 x3] =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux n [x1] in if n = 0 then 0 else
     let n = get_size_sc_aux n [x2] in if n = 0 then 0 else
       get_size_sc_aux n [x3]) /\
  (get_size_sc_aux n [Let t xs x2] =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux n xs in if n = 0 then 0 else
       get_size_sc_aux n [x2]) /\
  (get_size_sc_aux n [Raise t x1] =
     let n = n - 1 in if n = 0 then 0 else
       get_size_sc_aux n [x1]) /\
  (get_size_sc_aux n [Handle t x1 x2] =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux n [x1] in if n = 0 then 0 else
       get_size_sc_aux n [x2]) /\
  (get_size_sc_aux n [Op t op xs] =
     let n = n - 1 in if n = 0 then 0 else
       get_size_sc_aux n xs) /\
  (get_size_sc_aux n [Tick t x] = get_size_sc_aux n [x]) /\
  (get_size_sc_aux n [Call t ticks dest xs] =
     let n = n - 1 in if n = 0 then 0 else
       get_size_sc_aux n xs) /\
  (get_size_sc_aux n [Fn t loc_opt ws_opt num_args x1] =
     let n = n - 1 in if n = 0 then 0 else
       get_size_sc_aux n [x1]) /\
  (get_size_sc_aux n [Letrec t loc_opt ws_opt fns x1] =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux n (MAP SND fns) in if n = 0 then 0 else
       get_size_sc_aux n [x1]) /\
  (get_size_sc_aux n [App t loc_opt x1 xs] =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux n [x1] in if n = 0 then 0 else
       get_size_sc_aux n xs) -/
def get_size_sc_aux (n : Nat) : List exp → Nat
  | [] => n
  | x::xs =>
    if n = 0 then 0 else
    let r := Aux.sizeOne n x
    if r = 0 then 0 else get_size_sc_aux r xs
/- HOL4: get_size_sc_aux n [x] -/
def Aux.sizeOne (n : Nat) : exp → Nat
  | .Tick _ x => Aux.sizeOne n x
  | .Var .. => n-1
  | .Raise _ x | .Fn _ _ _ _ x =>
    if n-1 = 0 then 0 else Aux.sizeOne (n-1) x
  | .Op _ _ xs | .Call _ _ _ xs =>
    if n-1 = 0 then 0 else get_size_sc_aux (n-1) xs
  | .If _ x y z =>
    if n-1 = 0 then 0 else
    let a := Aux.sizeOne (n-1) x
    if a = 0 then 0 else
    let b := Aux.sizeOne a y
    if b = 0 then 0 else Aux.sizeOne b z
  | .Let _ xs y =>
    if n-1 = 0 then 0 else
    let a := get_size_sc_aux (n-1) xs
    if a = 0 then 0 else Aux.sizeOne a y
  | .Handle _ x y =>
    if n-1 = 0 then 0 else
    let a := Aux.sizeOne (n-1) x
    if a = 0 then 0 else Aux.sizeOne a y
  | .App _ _ x xs =>
    if n-1 = 0 then 0 else
    let a := Aux.sizeOne (n-1) x
    if a = 0 then 0 else get_size_sc_aux a xs
  | .Letrec _ _ _ fs y =>
    if n-1 = 0 then 0 else
    let a := Aux.sizeFns (n-1) fs
    if a = 0 then 0 else Aux.sizeOne a y
/- HOL4: get_size_sc_aux n (MAP SND fns) -/
def Aux.sizeFns (n : Nat) : List (Nat × exp) → Nat
  | [] => n
  | (_,x)::fs =>
    if n = 0 then 0 else
    let a := Aux.sizeOne n x
    if a = 0 then 0 else Aux.sizeFns a fs
end
/- HOL4: Definition get_size_sc_def:
  get_size_sc limit e =
    let n = get_size_sc_aux (limit + 1) [e] in
      if n = 0 then NONE else SOME (limit + 1 - n) -/
def get_size_sc (limit : Nat) (e : exp) :=
  let n := get_size_sc_aux (limit+1) [e]
  if n = 0 then none else some (limit+1-n)
mutual
/- HOL4: Definition free_def:
  (free [] = ([],Empty)) /\
  (free ((x:closLang$exp)::y::xs) =
     let (c1,l1) = free [x] in
     let (c2,l2) = free (y::xs) in
       (c1 ++ c2,mk_Union l1 l2)) /\
  (free [Var t v] = ([Var t v], Var v)) /\
  (free [If t x1 x2 x3] =
     let (c1,l1) = free [x1] in
     let (c2,l2) = free [x2] in
     let (c3,l3) = free [x3] in
       ([If t (HD c1) (HD c2) (HD c3)],mk_Union l1 (mk_Union l2 l3))) /\
  (free [Let t xs x2] =
     let (c1,l1) = free xs in
     let (c2,l2) = free [x2] in
       ([Let t c1 (HD c2)],mk_Union l1 (Shift (LENGTH xs) l2))) /\
  (free [Raise t x1] =
     let (c1,l1) = free [x1] in
       ([Raise t (HD c1)],l1)) /\
  (free [Tick t x1] =
     let (c1,l1) = free [x1] in
       ([Tick t (HD c1)],l1)) /\
  (free [Op t op xs] =
     let (c1,l1) = free xs in
       ([Op t op c1],l1)) /\
  (free [App t loc_opt x1 xs2] =
     let (c1,l1) = free [x1] in
     let (c2,l2) = free xs2 in
       ([App t loc_opt (HD c1) c2],mk_Union l1 l2)) /\
  (free [Fn t loc _ num_args x1] =
     let (c1,l1) = free [x1] in
     let l2 = Shift num_args l1 in
       ([Fn t loc (SOME (vars_to_list l2)) num_args (HD c1)],l2)) /\
  (free [Letrec t loc _ fns x1] =
     let m = LENGTH fns in
     let res = MAP (\(n,x). let (c,l) = free [x] in
                              ((n,HD c),Shift (n + m) l)) fns in
     let c1 = MAP FST res in
     let l1 = list_mk_Union (MAP SND res) in
     let (c2,l2) = free [x1] in
       ([Letrec t loc (SOME (vars_to_list l1)) c1 (HD c2)],
        mk_Union l1 (Shift (LENGTH fns) l2))) /\
  (free [Handle t x1 x2] =
     let (c1,l1) = free [x1] in
     let (c2,l2) = free [x2] in
       ([Handle t (HD c1) (HD c2)],mk_Union l1 (Shift 1 l2))) /\
  (free [Call t ticks dest xs] =
     let (c1,l1) = free xs in
       ([Call t ticks dest c1],l1)) -/
def Aux.freeOne : exp → exp × db_var_set
  | .Var t v => (.Var t v, .Var v)
  | .If t x y z =>
    let (a,i) := Aux.freeOne x
    let (b,j) := Aux.freeOne y
    let (c,k) := Aux.freeOne z
    (.If t a b c, mk_Union i (mk_Union j k))
  | .Let t xs y =>
    let (b,j) := Aux.freeOne y
    let m := xs.length
    let (a,i) := free xs
    (.Let t a b, mk_Union i (Shift m j))
  | .Raise t x =>
    let (a,i) := Aux.freeOne x
    (.Raise t a,i)
  | .Tick t x =>
    let (a,i) := Aux.freeOne x
    (.Tick t a,i)
  | .Op t o xs =>
    let (a,i) := free xs
    (.Op t o a,i)
  | .App t l x xs =>
    let (a,i) := Aux.freeOne x
    let (b,j) := free xs
    (.App t l a b,mk_Union i j)
  | .Fn t l _ n x =>
    let (a,i) := Aux.freeOne x
    let j := Shift n i
    (.Fn t l (some (vars_to_list j)) n a,j)
  | .Letrec t l _ fs x =>
    let (a,i) := Aux.freeOne x
    let r := Aux.free_letrec fs.length fs
    let j := list_mk_Union (r.map Prod.snd)
    (.Letrec t l (some (vars_to_list j)) (r.map Prod.fst) a,mk_Union j (Shift fs.length i))
  | .Handle t x y =>
    let (a,i) := Aux.freeOne x
    let (b,j) := Aux.freeOne y
    (.Handle t a b,mk_Union i (Shift 1 j))
  | .Call t k l xs =>
    let (a,i) := free xs
    (.Call t k l a,i)
/- HOL4: free [] = ([],Empty) -/
def free : List exp → List exp × db_var_set
  | [] => ([],.Empty)
  | x::xs =>
    let (a,i) := Aux.freeOne x
    let (b,j) := free xs
    (a::b,mk_Union i j)
/- HOL4: MAP (λ(n,x). let (c,l) = free [x] in ((n,HD c),Shift (n + m) l)) fns -/
def Aux.free_letrec (m : Nat) : List (Nat × exp) → List ((Nat × exp) × db_var_set)
  | [] => []
  | (n,x)::xs =>
    let (a,i) := Aux.freeOne x
    ((n,a),Shift (n+m) i)::Aux.free_letrec m xs
end
/- HOL4: Definition closed_def:
  closed x = isEmpty (db_to_set (SND (free [x]))) -/
def closed (x : exp) := sptree.isEmpty (db_to_set (free [x]).2)

mutual
/- HOL4: Definition contains_closures_def:
  (contains_closures [] = F) /\
  (contains_closures (x::y::xs) =
    if contains_closures [x] then T else
      contains_closures (y::xs)) /\
  (contains_closures [Var t v] = F) /\
  (contains_closures [If t x1 x2 x3] =
     if contains_closures [x1] then T else
     if contains_closures [x2] then T else
       contains_closures [x3]) /\
  (contains_closures [Let t xs x2] =
     if contains_closures xs then T else
       contains_closures [x2]) /\
  (contains_closures [Raise t x1] = contains_closures [x1]) /\
  (contains_closures [Handle t x1 x2] =
     if contains_closures [x1] then T else
       contains_closures [x2]) /\
  (contains_closures [Op t op xs] = contains_closures xs) /\
  (contains_closures [Tick t x] = contains_closures [x]) /\
  (contains_closures [Call t ticks dest xs] = contains_closures xs) /\
  (contains_closures [Fn t loc_opt ws_opt num_args x1] = T) /\
  (contains_closures [Letrec t loc_opt ws_opt fns x1] = T) /\
  (contains_closures [App t loc_opt x1 xs] =
     if contains_closures [x1] then T else
       contains_closures xs) -/
def contains_closures : List exp → Prop
  | [] => False
  | x::xs => Aux.contains x ∨ contains_closures xs
/- HOL4: contains_closures [x] -/
def Aux.contains : exp → Prop
  | .Var .. => False
  | .If _ x y z => Aux.contains x ∨ Aux.contains y ∨ Aux.contains z
  | .Let _ xs y | .App _ _ y xs => contains_closures xs ∨ Aux.contains y
  | .Raise _ x | .Tick _ x => Aux.contains x
  | .Handle _ x y => Aux.contains x ∨ Aux.contains y
  | .Op _ _ xs | .Call _ _ _ xs => contains_closures xs
  | .Letrec .. | .Fn .. => True
end

/- HOL4: Datatype:
  val_approx =
    ClosNoInline num num        (* location in code table, arity *)
  | Clos num num exp num        (* loc, arity, body, body size *)
  | Tuple num (val_approx list) (* conses or tuples *)
  | Int int                     (* used to index tuples *)
  | Other                       (* unknown *)
  | Impossible                  (* value 'returned' by Raise *) -/
inductive val_approx where
  | ClosNoInline : Nat → Nat → val_approx
  | Clos : Nat → Nat → exp → Nat → val_approx
  | Tuple : Nat → List val_approx → val_approx
  | Int : _root_.Int → val_approx
  | Other
  | Impossible
  deriving Inhabited
export val_approx (ClosNoInline Clos Tuple Other Impossible)
/- HOL4: Datatype:
  val_approx =
    ClosNoInline num num        (* location in code table, arity *)
  | Clos num num exp num        (* loc, arity, body, body size *)
  | Tuple num (val_approx list) (* conses or tuples *)
  | Int int                     (* used to index tuples *)
  | Other                       (* unknown *)
  | Impossible                  (* value 'returned' by Raise *) -/
def val_approx_CASE {α : Type} (x : val_approx) (a : Nat → Nat → α) (b : Nat → Nat → exp → Nat → α)
    (c : Nat → List val_approx → α) (d : Int → α) (e f : α) : α :=
  match x with
  | .ClosNoInline m n => a m n
  | .Clos m n y s => b m n y s
  | .Tuple t l => c t l
  | .Int i => d i
  | .Other => e
  | .Impossible => f
mutual
/- HOL4: Datatype:
  val_approx =
    ClosNoInline num num        (* location in code table, arity *)
  | Clos num num exp num        (* loc, arity, body, body size *)
  | Tuple num (val_approx list) (* conses or tuples *)
  | Int int                     (* used to index tuples *)
  | Other                       (* unknown *)
  | Impossible                  (* value 'returned' by Raise *) -/
def val_approx_size : val_approx → Nat
  | .ClosNoInline m n => 1+m+n
  | .Clos m n x s => 1+m+n+exp_size x+s
  | .Tuple t xs => 1+t+Aux.valSizes xs
  | .Int _ => 1
  | _ => 0
/- HOL4: list_size val_approx_size -/
def Aux.valSizes : List val_approx → Nat
  | [] => 0
  | x::xs => 1 + val_approx_size x + Aux.valSizes xs
end
mutual
/- HOL4: Definition merge_def[nocompute]:
  (merge Impossible y = y) ∧
  (merge x Impossible = x) ∧
  (merge (Tuple tg1 xs) (Tuple tg2 ys) =
     if LENGTH xs = LENGTH ys ∧ tg1 = tg2 then Tuple tg1 (MAP2 merge xs ys)
     else Other) ∧
  (merge (ClosNoInline m1 n1) (ClosNoInline m2 n2) =
     if m1 = m2 ∧ n1 = n2
       then ClosNoInline m1 n1 else Other) ∧
  (merge (Clos m1 n1 e1 s1) (Clos m2 n2 e2 s2) =
     if m1 = m2 ∧ n1 = n2 /\ e1 = e2 /\ s1 = s2
       then Clos m1 n1 e1 s1 else Other) ∧
  (merge (Int i) (Int j) = if i = j then Int i else Other) ∧
  (merge _ _ = Other) -/
def merge : val_approx → val_approx → val_approx
  | .Impossible,y => y
  | x,.Impossible => x
  | .Tuple t xs,.Tuple u ys =>
    if xs.length = ys.length ∧ t = u then .Tuple t (Aux.merges xs ys) else .Other
  | x,y => if x = y then x else .Other
/- HOL4: MAP2 merge xs ys (equal lengths) -/
def Aux.merges : List val_approx → List val_approx → List val_approx
  | x::xs,y::ys => merge x y :: Aux.merges xs ys
  | _,_ => []
end
/- HOL4: Definition merge_tup_def:
  (merge_tup (Impossible,y) = y) ∧
  (merge_tup (x,Impossible) = x) ∧
  (merge_tup (Tuple tg1 xs,Tuple tg2 ys) =
     if LENGTH xs = LENGTH ys ∧ tg1 = tg2 then
       Tuple tg1 (MAP merge_tup (ZIP(xs,ys)))
     else Other) ∧
  (merge_tup (ClosNoInline m1 n1,ClosNoInline m2 n2) =
     if m1 = m2 ∧ n1 = n2
       then ClosNoInline m1 n1 else Other) ∧
  (merge_tup (Clos m1 n1 e1 s1,Clos m2 n2 e2 s2) =
     if m1 = m2 ∧ n1 = n2 /\ e1 = e2 /\ s1 = s2
       then Clos m1 n1 e1 s1 else Other) ∧
  (merge_tup (Int i,Int j) = if i = j then Int i else Other) ∧
  (merge_tup (_,_) = Other) -/
def merge_tup : val_approx × val_approx → val_approx
  | (.Impossible,y) => y
  | (x,.Impossible) => x
  | (.Tuple t xs,.Tuple u ys) =>
    if xs.length = ys.length ∧ t = u then
      .Tuple t ((xs.zip ys).attach.map fun p => merge_tup p.1)
    else .Other
  | (.ClosNoInline m n,.ClosNoInline k l) =>
    if m = k ∧ n = l then .ClosNoInline m n else .Other
  | (.Clos m n x s,.Clos k l y r) =>
    if m = k ∧ n = l ∧ x = y ∧ s = r then .Clos m n x s else .Other
  | (.Int i,.Int j) => if i = j then .Int i else .Other
  | _ => .Other
termination_by p => sizeOf p.1
decreasing_by
  have h := List.sizeOf_lt_of_mem (List.of_mem_zip p.property).1
  simp_wf
  change sizeOf p.val.fst < sizeOf xs at h
  exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
/- HOL4: Definition known_op_def:
  (known_op (GlobOp (Global n)) as g =
   if NULL as then
     case lookup n g of
       | NONE => (Other,g)
       | SOME x => (x,g)
   else (Other,g)) /\
  (known_op (GlobOp (SetGlobal n)) as g =
     case as of
     | [] => (Other,g)
     | (a::xs) =>
       case lookup n g of
       | NONE => (Other, insert n a g)
       | SOME other => (Other, insert n (merge other a) g)) /\
  (known_op (BlockOp (Cons tg)) as g = (Tuple tg as,g)) /\
  (known_op (IntOp (Const i)) as g = (Int i,g)) /\
  (known_op (MemOp El) as g =
     case as of
     | [Tuple _ xs; Int i] =>
         if 0 <= i /\ i < &LENGTH xs
         then (EL (Num i) xs,g)
         else (Other,g)
     | Impossible::xs => (Impossible,g)
     | _ :: Impossible :: xs => (Impossible,g)
     | _ => (Other,g)) /\
(known_op op as g = (Other,g)) -/
def known_op (o : op) (args : List val_approx) (g : spt val_approx) : val_approx × spt val_approx :=
  match o,args with
  | .GlobOp (.Global n),[] => ((sptree.lookup n g).getD Other,g)
  | .GlobOp (.SetGlobal n),a::_ =>
    (Other,sptree.insert n (match sptree.lookup n g with | none => a | some b => merge b a) g)
  | .BlockOp (.Cons t),xs => (.Tuple t xs,g)
  | .IntOp (.Const i),_ => (.Int i,g)
  | .MemOp .El,[.Tuple _ xs,.Int i] =>
    if 0 ≤ i ∧ i < Int.ofNat xs.length then (EL i.toNat xs,g) else (Other,g)
  | .MemOp .El,.Impossible::_ | .MemOp .El,_::.Impossible::_ => (Impossible,g)
  | _,_ => (Other,g)
/- HOL4: Definition clos_approx_def:
  clos_approx max_size loc num_args body =
    case get_size_sc max_size body of
      | NONE => ClosNoInline loc num_args
      | SOME body_size => Clos loc num_args body body_size -/
def clos_approx (m l n : Nat) (x : exp) :=
  match get_size_sc m x with
  | none => ClosNoInline l n
  | some s => Clos l n x s
/- HOL4: Definition clos_gen_noinline_def:
  (clos_gen_noinline n i [] = []) /\
  (clos_gen_noinline n i ((a,e)::xs) =
    ClosNoInline (n+2*i) a::clos_gen_noinline n (i+1) xs) -/
def clos_gen_noinline {α : Type} (n i : Nat) : List (Nat × α) → List val_approx
  | [] => []
  | (a,_)::xs => ClosNoInline (n+2*i) a :: clos_gen_noinline n (i+1) xs
/- HOL4: Datatype:
  globalOpt = gO_Int int | gO_NullTuple num | gO_None -/
inductive globalOpt where
  | gO_Int : Int → globalOpt
  | gO_NullTuple : Nat → globalOpt
  | gO_None
  deriving Inhabited
export globalOpt (gO_Int gO_NullTuple gO_None)
/- HOL4: Datatype:
  globalOpt = gO_Int int | gO_NullTuple num | gO_None -/
def globalOpt_CASE {α : Type} (x : globalOpt) (i : Int → α) (t : Nat → α) (n : α) :=
  match x with
  | .gO_Int a => i a
  | .gO_NullTuple b => t b
  | .gO_None => n
/- HOL4: Datatype:
  globalOpt = gO_Int int | gO_NullTuple num | gO_None -/
def globalOpt_size (x : globalOpt) := globalOpt_CASE x (fun _ => 1) (fun n => 1+n) 0
/- HOL4: Definition isGlobal_def:
  (isGlobal (GlobOp (Global _)) ⇔ T) ∧
  (isGlobal _ ⇔ F) -/
def isGlobal : op → Prop
  | .GlobOp (.Global _) => True
  | _ => False
/- HOL4: Definition gO_destApx_def:
  (gO_destApx (Int i) = gO_Int i) ∧
  (gO_destApx (Tuple tag args) = if NULL args then gO_NullTuple tag
                                 else gO_None) ∧
  (gO_destApx _ = gO_None) -/
def gO_destApx : val_approx → globalOpt
  | .Int i => gO_Int i
  | .Tuple t [] => gO_NullTuple t
  | _ => gO_None
/- HOL4: Definition mk_Ticks_def:
  mk_Ticks t tc n e =
    if n = 0n then e else mk_Ticks t (tc + 1) (n - 1) (Tick (t§tc) e) -/
def mk_Ticks (t : tra) (tc : Nat) : Nat → exp → exp
  | 0,e => e
  | n+1,e => mk_Ticks t (tc+1) n (Tick (t § tc) e)
/- HOL4: Datatype:
  inliningDecision = inlD_Nothing
                   | inlD_Annotate num
                   | inlD_LetInline exp -/
inductive inliningDecision where
  | inlD_Nothing
  | inlD_Annotate : Nat → inliningDecision
  | inlD_LetInline : exp → inliningDecision
  deriving Inhabited
export inliningDecision (inlD_Nothing inlD_Annotate inlD_LetInline)
/- HOL4: Datatype:
  inliningDecision = inlD_Nothing
                   | inlD_Annotate num
                   | inlD_LetInline exp -/
def inliningDecision_CASE {α : Type} (x : inliningDecision) (n : α) (a : Nat → α) (b : exp → α) :=
  match x with
  | .inlD_Nothing => n
  | .inlD_Annotate l => a l
  | .inlD_LetInline e => b e
/- HOL4: Datatype:
  inliningDecision = inlD_Nothing
                   | inlD_Annotate num
                   | inlD_LetInline exp -/
def inliningDecision_size (x : inliningDecision) :=
  inliningDecision_CASE x 0 (fun n => 1+n) (fun e => 1+exp_size e)
/- HOL4: Datatype:
  config = <| inline_max_body_size : num
            ; inline_factor : num (* As in 'Inline expansion: when and how?' by Manuel Serrano *)
            ; initial_inline_factor : num
            ; val_approx_spt : val_approx spt (* TODO: this could replace the explicit g argument in known_def *)
            |> -/
structure config where
  inline_max_body_size : Nat
  inline_factor : Nat
  initial_inline_factor : Nat
  val_approx_spt : spt val_approx
/- HOL4: Datatype:
  config = <| inline_max_body_size : num
            ; inline_factor : num (* As in 'Inline expansion: when and how?' by Manuel Serrano *)
            ; initial_inline_factor : num
            ; val_approx_spt : val_approx spt (* TODO: this could replace the explicit g argument in known_def *)
            |> -/
def config_CASE  {α : Type} (x : config) (f : (Nat) → (Nat) → (Nat) → (spt val_approx) → α) :=
  f x.inline_max_body_size x.inline_factor x.initial_inline_factor x.val_approx_spt
/- HOL4: Datatype:
  config = <| inline_max_body_size : num
            ; inline_factor : num (* As in 'Inline expansion: when and how?' by Manuel Serrano *)
            ; initial_inline_factor : num
            ; val_approx_spt : val_approx spt (* TODO: this could replace the explicit g argument in known_def *)
            |> -/
def config.inline_max_body_size_fupd  (f : (Nat) → Nat) (x : config) := { x with inline_max_body_size := f x.inline_max_body_size }
/- HOL4: Datatype:
  config = <| inline_max_body_size : num
            ; inline_factor : num (* As in 'Inline expansion: when and how?' by Manuel Serrano *)
            ; initial_inline_factor : num
            ; val_approx_spt : val_approx spt (* TODO: this could replace the explicit g argument in known_def *)
            |> -/
def config.inline_factor_fupd  (f : (Nat) → Nat) (x : config) := { x with inline_factor := f x.inline_factor }
/- HOL4: Datatype:
  config = <| inline_max_body_size : num
            ; inline_factor : num (* As in 'Inline expansion: when and how?' by Manuel Serrano *)
            ; initial_inline_factor : num
            ; val_approx_spt : val_approx spt (* TODO: this could replace the explicit g argument in known_def *)
            |> -/
def config.initial_inline_factor_fupd  (f : (Nat) → Nat) (x : config) := { x with initial_inline_factor := f x.initial_inline_factor }
/- HOL4: Datatype:
  config = <| inline_max_body_size : num
            ; inline_factor : num (* As in 'Inline expansion: when and how?' by Manuel Serrano *)
            ; initial_inline_factor : num
            ; val_approx_spt : val_approx spt (* TODO: this could replace the explicit g argument in known_def *)
            |> -/
def config.val_approx_spt_fupd  (f : (spt val_approx) → spt val_approx) (x : config) := { x with val_approx_spt := f x.val_approx_spt }
instance : Inhabited config := ⟨⟨0,0,0,LN⟩⟩
/- HOL4: Datatype:
  config = <| inline_max_body_size : num
            ; inline_factor : num (* As in 'Inline expansion: when and how?' by Manuel Serrano *)
            ; initial_inline_factor : num
            ; val_approx_spt : val_approx spt (* TODO: this could replace the explicit g argument in known_def *)
            |> -/
def config_size (c : config) := 1+c.inline_max_body_size+c.inline_factor+c.initial_inline_factor+
  sptree.spt_size val_approx_size c.val_approx_spt
/- HOL4: Definition default_inline_factor_def:
  default_inline_factor = 8n -/
def default_inline_factor := 8
/- HOL4: Definition default_max_body_size_def:
  default_max_body_size max_app inline_factor = (max_app + 1n) * inline_factor -/
def default_max_body_size (m f : Nat) := (m+1)*f
/- HOL4: Definition mk_config_def:
  mk_config max_body_size inline_factor = <|
      inline_max_body_size := max_body_size
    ; inline_factor := inline_factor
    ; initial_inline_factor := inline_factor
    ; val_approx_spt := LN
  |> -/
def mk_config (m f : Nat) : config := ⟨m,f,f,LN⟩
/- HOL4: Definition default_config_def:
  default_config max_app = mk_config (default_max_body_size max_app default_inline_factor) default_inline_factor -/
def default_config (m : Nat) := mk_config (default_max_body_size m default_inline_factor) default_inline_factor
/- HOL4: Definition dec_inline_factor_def:
  dec_inline_factor c = c with inline_factor := c.inline_factor DIV 2 -/
def dec_inline_factor (c : config) := { c with inline_factor := c.inline_factor / 2 }
/- HOL4: Definition reset_inline_factor_def:
  reset_inline_factor c = c with inline_factor := c.initial_inline_factor -/
def reset_inline_factor (c : config) := { c with inline_factor := c.initial_inline_factor }
/- HOL4: Definition decide_inline_def:
  decide_inline c fapx app_lopt app_arity =
    case fapx of
      | ClosNoInline loc arity =>
          if app_lopt = NONE /\ app_arity = arity
            then inlD_Annotate loc
            else inlD_Nothing
      | Clos loc arity body body_size =>
          if app_lopt = NONE /\ app_arity = arity then
            (if body_size < c.inline_factor * (1 + app_arity) /\
                ~contains_closures [body] /\
                closed (Fn «» NONE NONE app_arity body)
                (* Consider moving these checks to the point where Clos approximations
                   are created, and bake them into the val_approx_val relation. *)
               then inlD_LetInline body
               else inlD_Annotate loc)
          else inlD_Nothing
      | _ => inlD_Nothing -/
def decide_inline {α : Type} (c : config) (a : val_approx) (p : Option α) (n : Nat) : inliningDecision :=
  match a with
  | .ClosNoInline l m => if p = none ∧ n = m then inlD_Annotate l else inlD_Nothing
  | .Clos l m b s =>
    if p = none ∧ n = m then
      if s < c.inline_factor * (1+n) ∧ ¬contains_closures [b] ∧ closed (.Fn (mlstring.mlit "") none none n b)
      then inlD_LetInline b else inlD_Annotate l
    else inlD_Nothing
  | _ => inlD_Nothing

namespace Aux
abbrev G := spt val_approx
abbrev V := List val_approx
abbrev Inline := exp → V → G → exp × val_approx
mutual
/- HOL4: Definition known_def:
  (known c [] vs (g:val_approx spt) = ([],g)) /\
  (known c ((x:closLang$exp)::y::xs) vs g =
     let (eas1,g) = known c [x] vs g in
     let (eas2,g) = known c (y::xs) vs g in
       (eas1 ++ eas2,g)) /\
  (known c [Var t v] vs g =
     ([(Var t v,any_el v vs Other)],g)) /\
  (known c [If t x1 x2 x3] vs g =
     let (ea1,g) = known c [x1] vs g in
     let (ea2,g) = known c [x2] vs g in
     let (ea3,g) = known c [x3] vs g in
     let (e1,a1) = HD ea1 in
     let (e2,a2) = HD ea2 in
     let (e3,a3) = HD ea3 in
       ([(If t e1 e2 e3), merge a2 a3],g)) /\
  (known c [Let t xs x2] vs g =
     let (ea1,g) = known c xs vs g in
     let (ea2,g) = known c [x2] (MAP SND ea1 ++ vs) g in
     let (e2,a2) = HD ea2 in
       ([(Let t (MAP FST ea1) e2, a2)],g)) /\
  (known c [Raise t x1] vs g =
     let (ea1,g) = known c [x1] vs g in
     let (e1,a1) = HD ea1 in
       ([(Raise t e1,Impossible)],g)) /\
  (known c [Tick t x1] vs g =
     let (ea1,g) = known c [x1] vs g in
     let (e1,a1) = HD ea1 in
       ([(Tick t e1,a1)],g)) /\
  (known c [Handle t x1 x2] vs g =
     let (ea1,g) = known c [x1] vs g in
     let (ea2,g) = known c [x2] (Other::vs) g in
     let (e1,a1) = HD ea1 in
     let (e2,a2) = HD ea2 in
       ([(Handle t e1 e2,merge a1 a2)],g)) /\
  (known c [Call t ticks dest xs] vs g =
     let (ea1,g) = known c xs vs g in
       ([(Call t ticks dest (MAP FST ea1),Other)],g)) /\
  (known c [Op t op xs] vs g =
     let (ea1,g) = known c xs vs g in
     let (a,g) = known_op op (REVERSE (MAP SND ea1)) g in
     let e =
         (if isGlobal op then
           case gO_destApx a of
             | gO_None => SmartOp t op
             | gO_Int i => Op t (IntOp (Const i))
             | gO_NullTuple tag => Op t (BlockOp (Cons tag))
          else SmartOp t op) (MAP FST ea1)
     in
       ([(e,a)],g)) /\
  (known c [App t loc_opt x xs] vs g =
     let (ea2,g) = known c xs vs g in
     let (ea1,g) = known c [x] vs g in
     let (e1,a1) = HD ea1
     in
       case decide_inline c a1 loc_opt (LENGTH xs) of
         | inlD_Nothing => ([(App t loc_opt e1 (MAP FST ea2), Other)], g)
         | inlD_Annotate new_loc => ([(App t (SOME new_loc) e1 (MAP FST ea2), Other)], g)
         | inlD_LetInline body =>
             let (eabody,_) = known (dec_inline_factor c) [body] (MAP SND ea2) g in
             let (ebody, abody) = HD eabody in
               if pure x then
                 (* We don't have to evaluate x *)
                 ([(Let (t§0) (MAP FST ea2)
                              (mk_Ticks t 1 (LENGTH xs) ebody), abody)], g)
               else
                 (* We need to evaluate x for its side-effects,
                    but we must do so after evaluating the args. *)
                 ([(Let (t§0) (SNOC e1 (MAP FST ea2))
                              (mk_Ticks t 1 (LENGTH xs) ebody), abody)], g)) /\
  (known c [Fn t loc_opt ws_opt num_args x1] vs g =
     let (ea1,g) = known c [x1] (REPLICATE num_args Other ++ vs) g in
     let (body,a1) = HD ea1 in
       ([(Fn t loc_opt NONE num_args body,
          case loc_opt of
            | SOME loc => clos_approx c.inline_max_body_size loc num_args x1
            | NONE => Other)], g)) /\
  (known c [Letrec t loc_opt _ fns x1] vs g =
     let clos = case loc_opt of
                   NONE => REPLICATE (LENGTH fns) Other
                |  SOME loc => clos_gen_noinline loc 0 fns in
     (* The following ignores SetGlobal within fns, but it shouldn't
        appear there, and missing it just means this opt will do less. *)
     let new_fns = MAP (\(num_args,x).
                    let new_vs = REPLICATE num_args Other ++ clos ++ vs in
                    let res = known c [x] new_vs g in
                      (num_args,FST (HD (FST res)))) fns in
     let (ea1,g) = known c [x1] (clos ++ vs) g in
     let (e1,a1) = HD ea1 in
       ([(Letrec t loc_opt NONE new_fns e1,a1)],g)) -/
def one (c : config) (recBody : Inline) : exp → V → G → (exp × val_approx) × G
  | .Var t v,vs,g => ((.Var t v,misc.any_el v vs Other),g)
  | .If t x y z,vs,g =>
    let ((x,_),g) := one c recBody x vs g
    let ((y,a),g) := one c recBody y vs g
    let ((z,b),g) := one c recBody z vs g
    ((.If t x y z,merge a b),g)
  | .Let t xs y,vs,g =>
    let (es,g) := many c recBody xs vs g
    let ((y,a),g) := one c recBody y (es.map Prod.snd ++ vs) g
    ((.Let t (es.map Prod.fst) y,a),g)
  | .Raise t x,vs,g =>
    let ((x,_),g) := one c recBody x vs g
    ((.Raise t x,Impossible),g)
  | .Tick t x,vs,g =>
    let ((x,a),g) := one c recBody x vs g
    ((.Tick t x,a),g)
  | .Handle t x y,vs,g =>
    let ((x,a),g) := one c recBody x vs g
    let ((y,b),g) := one c recBody y (Other::vs) g
    ((.Handle t x y,merge a b),g)
  | .Call t k l xs,vs,g =>
    let (es,g) := many c recBody xs vs g
    ((.Call t k l (es.map Prod.fst),Other),g)
  | .Op t o xs,vs,g =>
    let (es,g) := many c recBody xs vs g
    let (a,g) := known_op o (es.map Prod.snd).reverse g
    let args := es.map Prod.fst
    let e := match (if isGlobal o then gO_destApx a else gO_None) with
      | .gO_None => clos_op.SmartOp t o args
      | .gO_Int i => Op t (IntOp (Const i)) args
      | .gO_NullTuple tag => Op t (BlockOp (Cons tag)) args
    ((e,a),g)
  | .App t l x xs,vs,g =>
    let (es,g) := many c recBody xs vs g
    let ((e,a),g) := one c recBody x vs g
    let args := es.map Prod.fst
    match decide_inline c a l xs.length with
    | .inlD_Nothing => ((.App t l e args,Other),g)
    | .inlD_Annotate p => ((.App t (some p) e args,Other),g)
    | .inlD_LetInline b =>
      let (y,d) := recBody b (es.map Prod.snd) g
      ((.Let (t § 0) (if closLang.pure x then args else args++[e]) (mk_Ticks t 1 xs.length y),d),g)
  | .Fn t l _ n x,vs,g =>
    let ((y,_),g) := one c recBody x (List.replicate n Other ++ vs) g
    ((.Fn t l none n y,(l.map fun p => clos_approx c.inline_max_body_size p n x).getD Other),g)
  | .Letrec t l _ fs x,vs,g =>
    let cs := (l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other)
    let ys := funs c recBody fs (cs++vs) g
    let ((e,a),g) := one c recBody x (cs++vs) g
    ((.Letrec t l none ys e,a),g)
/- HOL4: known c [] vs g = ([],g) -/
def many (c : config) (recBody : Inline) : List exp → V → G → List (exp × val_approx) × G
  | [],_,g => ([],g)
  | x::xs,vs,g =>
    let (a,g) := one c recBody x vs g
    let (b,g) := many c recBody xs vs g
    (a::b,g)
/- HOL4: known c [x] new_vs g -/
def funs (c : config) (recBody : Inline) : List (Nat × exp) → V → G → List (Nat × exp)
  | [],_,_ => []
  | (n,x)::fs,vs,g =>
    (n,(one c recBody x (List.replicate n Other ++ vs) g).1.1)::funs c recBody fs vs g
end
end Aux

/- HOL4: Definition known_def:
  (known c [] vs (g:val_approx spt) = ([],g)) /\
  (known c ((x:closLang$exp)::y::xs) vs g =
     let (eas1,g) = known c [x] vs g in
     let (eas2,g) = known c (y::xs) vs g in
       (eas1 ++ eas2,g)) /\
  (known c [Var t v] vs g =
     ([(Var t v,any_el v vs Other)],g)) /\
  (known c [If t x1 x2 x3] vs g =
     let (ea1,g) = known c [x1] vs g in
     let (ea2,g) = known c [x2] vs g in
     let (ea3,g) = known c [x3] vs g in
     let (e1,a1) = HD ea1 in
     let (e2,a2) = HD ea2 in
     let (e3,a3) = HD ea3 in
       ([(If t e1 e2 e3), merge a2 a3],g)) /\
  (known c [Let t xs x2] vs g =
     let (ea1,g) = known c xs vs g in
     let (ea2,g) = known c [x2] (MAP SND ea1 ++ vs) g in
     let (e2,a2) = HD ea2 in
       ([(Let t (MAP FST ea1) e2, a2)],g)) /\
  (known c [Raise t x1] vs g =
     let (ea1,g) = known c [x1] vs g in
     let (e1,a1) = HD ea1 in
       ([(Raise t e1,Impossible)],g)) /\
  (known c [Tick t x1] vs g =
     let (ea1,g) = known c [x1] vs g in
     let (e1,a1) = HD ea1 in
       ([(Tick t e1,a1)],g)) /\
  (known c [Handle t x1 x2] vs g =
     let (ea1,g) = known c [x1] vs g in
     let (ea2,g) = known c [x2] (Other::vs) g in
     let (e1,a1) = HD ea1 in
     let (e2,a2) = HD ea2 in
       ([(Handle t e1 e2,merge a1 a2)],g)) /\
  (known c [Call t ticks dest xs] vs g =
     let (ea1,g) = known c xs vs g in
       ([(Call t ticks dest (MAP FST ea1),Other)],g)) /\
  (known c [Op t op xs] vs g =
     let (ea1,g) = known c xs vs g in
     let (a,g) = known_op op (REVERSE (MAP SND ea1)) g in
     let e =
         (if isGlobal op then
           case gO_destApx a of
             | gO_None => SmartOp t op
             | gO_Int i => Op t (IntOp (Const i))
             | gO_NullTuple tag => Op t (BlockOp (Cons tag))
          else SmartOp t op) (MAP FST ea1)
     in
       ([(e,a)],g)) /\
  (known c [App t loc_opt x xs] vs g =
     let (ea2,g) = known c xs vs g in
     let (ea1,g) = known c [x] vs g in
     let (e1,a1) = HD ea1
     in
       case decide_inline c a1 loc_opt (LENGTH xs) of
         | inlD_Nothing => ([(App t loc_opt e1 (MAP FST ea2), Other)], g)
         | inlD_Annotate new_loc => ([(App t (SOME new_loc) e1 (MAP FST ea2), Other)], g)
         | inlD_LetInline body =>
             let (eabody,_) = known (dec_inline_factor c) [body] (MAP SND ea2) g in
             let (ebody, abody) = HD eabody in
               if pure x then
                 (* We don't have to evaluate x *)
                 ([(Let (t§0) (MAP FST ea2)
                              (mk_Ticks t 1 (LENGTH xs) ebody), abody)], g)
               else
                 (* We need to evaluate x for its side-effects,
                    but we must do so after evaluating the args. *)
                 ([(Let (t§0) (SNOC e1 (MAP FST ea2))
                              (mk_Ticks t 1 (LENGTH xs) ebody), abody)], g)) /\
  (known c [Fn t loc_opt ws_opt num_args x1] vs g =
     let (ea1,g) = known c [x1] (REPLICATE num_args Other ++ vs) g in
     let (body,a1) = HD ea1 in
       ([(Fn t loc_opt NONE num_args body,
          case loc_opt of
            | SOME loc => clos_approx c.inline_max_body_size loc num_args x1
            | NONE => Other)], g)) /\
  (known c [Letrec t loc_opt _ fns x1] vs g =
     let clos = case loc_opt of
                   NONE => REPLICATE (LENGTH fns) Other
                |  SOME loc => clos_gen_noinline loc 0 fns in
     (* The following ignores SetGlobal within fns, but it shouldn't
        appear there, and missing it just means this opt will do less. *)
     let new_fns = MAP (\(num_args,x).
                    let new_vs = REPLICATE num_args Other ++ clos ++ vs in
                    let res = known c [x] new_vs g in
                      (num_args,FST (HD (FST res)))) fns in
     let (ea1,g) = known c [x1] (clos ++ vs) g in
     let (e1,a1) = HD ea1 in
       ([(Letrec t loc_opt NONE new_fns e1,a1)],g)) -/
def known (c : config) (es : List exp) (vs : List val_approx) (g : spt val_approx) :
    List (exp × val_approx) × spt val_approx :=
  Aux.many c (fun b v s => if h : c.inline_factor = 0 then (b,Other)
    else HD (known (dec_inline_factor c) [b] v s).1) es vs g
termination_by c.inline_factor
decreasing_by simp only [dec_inline_factor]; omega
/- HOL4: Definition compile_def:
  compile NONE exps = (NONE, exps) /\
  compile (SOME c) exps =
    let exps = clos_fvs$compile exps in
    let (es, g) = known c exps [] LN in
    let es1 = remove_ticks (MAP FST es) in
    let es2 = let_op es1 in
      (SOME (c with val_approx_spt := g), es2) -/
def compile (kc : Option config) (xs : List exp) : Option config × List exp :=
  match kc with
  | none => (none,xs)
  | some c =>
    let (es,g) := known c (clos_fvs.compile xs) [] LN
    (some { c with val_approx_spt := g },clos_letop.let_op (clos_ticks.remove_ticks (es.map Prod.fst)))
/- HOL4: Definition compile_inc_def:
  compile_inc c g (es,xs) =
    let (eas, g') = known (reset_inline_factor c) es [] g in (g', MAP FST eas, xs) -/
def compile_inc {α : Type} (c : config) (g : spt val_approx) (p : List exp × α) :=
  let (es,h) := known (reset_inline_factor c) p.1 [] g
  (h,es.map Prod.fst,p.2)
/- HOL4: Definition known_static_conf_def:
  known_static_conf kc = (case kc of NONE => NONE
    | SOME kc => SOME (reset_inline_factor kc with val_approx_spt := LN)) -/
def known_static_conf (kc : Option config) := kc.map fun c => { reset_inline_factor c with val_approx_spt := LN }
/- HOL4: Definition known_compile_inc_def:
  known_compile_inc NONE spt p = (spt, p) /\
  known_compile_inc (SOME c) spt p =
    let (p : clos_prog) = clos_fvs$compile_inc p in
    let (spt, p) = clos_known$compile_inc c spt p in
    let (p : clos_prog) = clos_ticks$compile_inc p in
    let p = clos_letop$compile_inc p in
    (spt, p) -/
def known_compile_inc {α : Type} (kc : Option config) (g : spt val_approx) (p : List exp × List α) :
    spt val_approx × List exp × List α :=
  match kc with
  | none => (g,p)
  | some c =>
    let (h,q) := compile_inc c g (clos_fvs.compile_inc p : clos_prog)
    (h,clos_letop.compile_inc (clos_ticks.compile_inc q : clos_prog))
/- HOL4: Definition option_val_approx_spt_def:
  option_val_approx_spt kc = (case kc of NONE => LN
    | SOME kcfg => kcfg.val_approx_spt) -/
def option_val_approx_spt (kc : Option config) := (kc.map config.val_approx_spt).getD LN
/- HOL4: Definition option_upd_val_spt_def:
  option_upd_val_spt spt NONE = NONE /\
  option_upd_val_spt spt (SOME kc) = SOME (kc with val_approx_spt := spt) -/
def option_upd_val_spt (g : spt val_approx) (kc : Option config) := kc.map fun c => { c with val_approx_spt := g }

end clos_known

namespace Aux.M10PartB
open HOL closLang clos_known

mutual
theorem size_list (xs : List exp) (n : Nat) :
    get_size_sc_aux n xs = n - get_size_aux xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [get_size_sc_aux, get_size_aux, size_one x, size_list xs]
    repeat first | split | omega
termination_by sizeOf xs

theorem size_one (x : exp) (n : Nat) :
    clos_known.Aux.sizeOne n x = n - get_size x := by
  cases x with
  | Var t v => rfl
  | If t x y z =>
    simp only [clos_known.Aux.sizeOne, get_size, size_one x, size_one y, size_one z]
    repeat first | split | omega
  | Let t xs y =>
    simp only [clos_known.Aux.sizeOne, get_size, size_list xs, size_one y]
    repeat first | split | omega
  | Raise t x =>
    simp only [clos_known.Aux.sizeOne, get_size, size_one x]
    repeat first | split | omega
  | Tick t x => simp only [clos_known.Aux.sizeOne, get_size, size_one x]
  | Handle t x y =>
    simp only [clos_known.Aux.sizeOne, get_size, size_one x, size_one y]
    repeat first | split | omega
  | Op t o xs =>
    simp only [clos_known.Aux.sizeOne, get_size, size_list xs]
    repeat first | split | omega
  | Call t k l xs =>
    simp only [clos_known.Aux.sizeOne, get_size, size_list xs]
    repeat first | split | omega
  | App t l x xs =>
    simp only [clos_known.Aux.sizeOne, get_size, size_one x, size_list xs]
    repeat first | split | omega
  | Fn t l v a x =>
    simp only [clos_known.Aux.sizeOne, get_size, size_one x]
    repeat first | split | omega
  | Letrec t l v fs x =>
    simp only [clos_known.Aux.sizeOne, get_size, size_fns fs, size_one x]
    repeat first | split | omega
termination_by sizeOf x

theorem size_fns (fs : List (Nat × exp)) (n : Nat) :
    clos_known.Aux.sizeFns n fs = n - clos_known.Aux.fnSize fs := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    rcases f with ⟨a, x⟩
    simp only [clos_known.Aux.sizeFns, clos_known.Aux.fnSize, size_one x, size_fns fs]
    repeat first | split | omega
termination_by sizeOf fs
end

theorem merges_map2 (xs ys : List val_approx) :
    clos_known.Aux.merges xs ys = MAP2 clos_known.merge xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys <;> simp [clos_known.Aux.merges, MAP2, ih]

mutual
theorem merge_value (x y : val_approx) : clos_known.merge x y = merge_tup (x,y) := by
  cases x <;> cases y <;> simp [clos_known.merge, merge_tup]
  rename_i t xs u ys
  rw [merge_lists xs ys]
termination_by sizeOf x + sizeOf y

theorem merge_lists (xs ys : List val_approx) :
    clos_known.Aux.merges xs ys = (xs.zip ys).map merge_tup := by
  cases xs with
  | nil => simp [clos_known.Aux.merges]
  | cons x xs =>
    cases ys with
    | nil => simp [clos_known.Aux.merges]
    | cons y ys =>
      simp [clos_known.Aux.merges, merge_value x y, merge_lists xs ys]
termination_by sizeOf xs + sizeOf ys
end

end Aux.M10PartB

namespace clos_known
open HOL closLang backend_common clos_op sptree

/- HOL4: !xs limit n. get_size_sc_aux limit xs = limit - get_size_aux xs -/
theorem get_size_sc_aux_correct {α : Type} :
    ∀ xs limit (_n : α), get_size_sc_aux limit xs = limit - get_size_aux xs := by
  intro xs limit n
  exact _root_.Aux.M10PartB.size_list xs limit

/- HOL4: !exp limit n. get_size_sc limit exp = SOME n ==> get_size exp = n -/
theorem get_size_sc_SOME :
    ∀ e limit n, get_size_sc limit e = some n → get_size e = n := by
  intro e limit n h
  simp [get_size_sc, _root_.Aux.M10PartB.size_list, get_size_aux] at h
  omega

/- HOL4: (∀y. merge Impossible y = y) ∧ (∀v4 v3. merge (ClosNoInline v3 v4) Impossible = ClosNoInline v3 v4) ∧
  (∀v8 v7 v6 v5. merge (Clos v5 v6 v7 v8) Impossible = Clos v5 v6 v7 v8) ∧
  (∀v9 v10. merge (Tuple v9 v10) Impossible = Tuple v9 v10) ∧ (∀v11. merge (Int v11) Impossible = Int v11) ∧
  merge Other Impossible = Other ∧
  (∀ys xs tg2 tg1.
     merge (Tuple tg1 xs) (Tuple tg2 ys) =
     if LENGTH xs = LENGTH ys ∧ tg1 = tg2 then Tuple tg2 (MAP2 merge xs ys) else Other) ∧
  (∀n2 n1 m2 m1.
     merge (ClosNoInline m1 n1) (ClosNoInline m2 n2) = if m1 = m2 ∧ n1 = n2 then ClosNoInline m2 n2 else Other) ∧
  (∀s2 s1 n2 n1 m2 m1 e2 e1.
     merge (Clos m1 n1 e1 s1) (Clos m2 n2 e2 s2) =
     if m1 = m2 ∧ n1 = n2 ∧ e1 = e2 ∧ s1 = s2 then Clos m2 n2 e2 s2 else Other) ∧
  (∀j i. merge (Int i) (Int j) = if i = j then Int j else Other) ∧
  (∀v35 v34 v33 v32 v13 v12. merge (ClosNoInline v12 v13) (Clos v32 v33 v34 v35) = Other) ∧
  (∀v37 v36 v13 v12. merge (ClosNoInline v12 v13) (Tuple v36 v37) = Other) ∧
  (∀v38 v13 v12. merge (ClosNoInline v12 v13) (Int v38) = Other) ∧
  (∀v13 v12. merge (ClosNoInline v12 v13) Other = Other) ∧
  (∀v49 v48 v17 v16 v15 v14. merge (Clos v14 v15 v16 v17) (ClosNoInline v48 v49) = Other) ∧
  (∀v55 v54 v17 v16 v15 v14. merge (Clos v14 v15 v16 v17) (Tuple v54 v55) = Other) ∧
  (∀v56 v17 v16 v15 v14. merge (Clos v14 v15 v16 v17) (Int v56) = Other) ∧
  (∀v17 v16 v15 v14. merge (Clos v14 v15 v16 v17) Other = Other) ∧
  (∀v67 v66 v19 v18. merge (Tuple v18 v19) (ClosNoInline v66 v67) = Other) ∧
  (∀v71 v70 v69 v68 v19 v18. merge (Tuple v18 v19) (Clos v68 v69 v70 v71) = Other) ∧
  (∀v74 v19 v18. merge (Tuple v18 v19) (Int v74) = Other) ∧ (∀v19 v18. merge (Tuple v18 v19) Other = Other) ∧
  (∀v85 v84 v20. merge (Int v20) (ClosNoInline v84 v85) = Other) ∧
  (∀v89 v88 v87 v86 v20. merge (Int v20) (Clos v86 v87 v88 v89) = Other) ∧
  (∀v91 v90 v20. merge (Int v20) (Tuple v90 v91) = Other) ∧ (∀v20. merge (Int v20) Other = Other) ∧
  (∀v103 v102. merge Other (ClosNoInline v102 v103) = Other) ∧
  (∀v107 v106 v105 v104. merge Other (Clos v104 v105 v106 v107) = Other) ∧
  (∀v109 v108. merge Other (Tuple v108 v109) = Other) ∧ (∀v110. merge Other (Int v110) = Other) ∧
  merge Other Other = Other -/
theorem merge_def :
    (∀ y, merge Impossible y = y) ∧ (∀ v4 v3, merge (ClosNoInline v3 v4) Impossible = ClosNoInline v3 v4) ∧
    (∀ v8 v7 v6 v5, merge (Clos v5 v6 v7 v8) Impossible = Clos v5 v6 v7 v8) ∧
    (∀ v9 v10, merge (Tuple v9 v10) Impossible = Tuple v9 v10) ∧ (∀ v11, merge (.Int v11) Impossible = .Int v11) ∧
    merge Other Impossible = Other ∧
    (∀ ys xs tg2 tg1,
       merge (Tuple tg1 xs) (Tuple tg2 ys) =
       if LENGTH xs = LENGTH ys ∧ tg1 = tg2 then Tuple tg2 (MAP2 merge xs ys) else Other) ∧
    (∀ n2 n1 m2 m1,
       merge (ClosNoInline m1 n1) (ClosNoInline m2 n2) = if m1 = m2 ∧ n1 = n2 then ClosNoInline m2 n2 else Other) ∧
    (∀ s2 s1 n2 n1 m2 m1 e2 e1,
       merge (Clos m1 n1 e1 s1) (Clos m2 n2 e2 s2) =
       if m1 = m2 ∧ n1 = n2 ∧ e1 = e2 ∧ s1 = s2 then Clos m2 n2 e2 s2 else Other) ∧
    (∀ j i, merge (.Int i) (.Int j) = if i = j then .Int j else Other) ∧
    (∀ v35 v34 v33 v32 v13 v12, merge (ClosNoInline v12 v13) (Clos v32 v33 v34 v35) = Other) ∧
    (∀ v37 v36 v13 v12, merge (ClosNoInline v12 v13) (Tuple v36 v37) = Other) ∧
    (∀ v38 v13 v12, merge (ClosNoInline v12 v13) (.Int v38) = Other) ∧
    (∀ v13 v12, merge (ClosNoInline v12 v13) Other = Other) ∧
    (∀ v49 v48 v17 v16 v15 v14, merge (Clos v14 v15 v16 v17) (ClosNoInline v48 v49) = Other) ∧
    (∀ v55 v54 v17 v16 v15 v14, merge (Clos v14 v15 v16 v17) (Tuple v54 v55) = Other) ∧
    (∀ v56 v17 v16 v15 v14, merge (Clos v14 v15 v16 v17) (.Int v56) = Other) ∧
    (∀ v17 v16 v15 v14, merge (Clos v14 v15 v16 v17) Other = Other) ∧
    (∀ v67 v66 v19 v18, merge (Tuple v18 v19) (ClosNoInline v66 v67) = Other) ∧
    (∀ v71 v70 v69 v68 v19 v18, merge (Tuple v18 v19) (Clos v68 v69 v70 v71) = Other) ∧
    (∀ v74 v19 v18, merge (Tuple v18 v19) (.Int v74) = Other) ∧ (∀ v19 v18, merge (Tuple v18 v19) Other = Other) ∧
    (∀ v85 v84 v20, merge (.Int v20) (ClosNoInline v84 v85) = Other) ∧
    (∀ v89 v88 v87 v86 v20, merge (.Int v20) (Clos v86 v87 v88 v89) = Other) ∧
    (∀ v91 v90 v20, merge (.Int v20) (Tuple v90 v91) = Other) ∧ (∀ v20, merge (.Int v20) Other = Other) ∧
    (∀ v103 v102, merge Other (ClosNoInline v102 v103) = Other) ∧
    (∀ v107 v106 v105 v104, merge Other (Clos v104 v105 v106 v107) = Other) ∧
    (∀ v109 v108, merge Other (Tuple v108 v109) = Other) ∧ (∀ v110, merge Other (.Int v110) = Other) ∧
    merge Other Other = Other := by
  simp [merge, _root_.Aux.M10PartB.merges_map2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ys xs tg2 tg1
    split <;> simp_all
  · intro n2 n1 m2 m1
    split <;> simp_all
  · intro s2 s1 n2 n1 m2 m1 e2 e1
    split <;> simp_all
  · intro j i
    split <;> simp_all

/- HOL4: ∀x y.merge x y = merge_tup (x,y) -/
theorem merge_alt :
    ∀ x y, merge x y = merge_tup (x,y) := by
  exact _root_.Aux.M10PartB.merge_value

/- HOL4: !op as g.
known_op op as g =
  pmatch op of
    GlobOp (Global n) =>
     if NULL as then
       pmatch lookup n g of
         | NONE => (Other,g)
         | SOME x => (x,g)
     else (Other,g)
  | GlobOp (SetGlobal n) =>
    (pmatch as of
     | [] => (Other,g)
     | (a::xs) =>
       case lookup n g of
       | NONE => (Other, insert n a g)
       | SOME other => (Other, insert n (merge other a) g))
  | BlockOp (Cons tg) => (Tuple tg as,g)
  | IntOp (Const i) => (Int i,g)
  | MemOp El =>
    (pmatch as of
     | [Tuple _ xs; Int i] =>
         if 0 <= i /\ i < &LENGTH xs
         then (EL (Num i) xs,g)
         else (Other,g)
     | Impossible::xs => (Impossible,g)
     | _ :: Impossible :: xs => (Impossible,g)
     | _ => (Other,g))
  | _ => (Other,g) -/
theorem known_op_pmatch :
    ∀ o args g, known_op o args g =
      match o with
      | .GlobOp (.Global n) =>
        if NULL args then
          match sptree.lookup n g with
          | none => (Other,g)
          | some x => (x,g)
        else (Other,g)
      | .GlobOp (.SetGlobal n) =>
        match args with
        | [] => (Other,g)
        | a::_ =>
          match sptree.lookup n g with
          | none => (Other,sptree.insert n a g)
          | some b => (Other,sptree.insert n (merge b a) g)
      | .BlockOp (.Cons tg) => (Tuple tg args,g)
      | .IntOp (.Const i) => (.Int i,g)
      | .MemOp .El =>
        match args with
        | [.Tuple _ xs, .Int i] =>
          if 0 ≤ i ∧ i < Int.ofNat (LENGTH xs) then (EL i.toNat xs,g) else (Other,g)
        | .Impossible::_ => (Impossible,g)
        | _::.Impossible::_ => (Impossible,g)
        | _ => (Other,g)
      | _ => (Other,g) := by
  intro o args g
  cases o with
  | GlobOp o =>
    cases o <;> cases args <;> simp [known_op, NULL]
    all_goals split <;> simp_all
  | IntOp o => cases o <;> simp [known_op]
  | BlockOp o => cases o <;> simp [known_op]
  | MemOp o =>
    cases o <;> simp [known_op]
    cases args with
    | nil => rfl
    | cons a args =>
      cases args with
      | nil => cases a <;> rfl
      | cons b args =>
        cases args with
        | nil => cases a <;> cases b <;> rfl
        | cons d args => cases a <;> cases b <;> rfl
  | _ => simp [known_op]

/- HOL4: !xs i x. i < LENGTH xs /\ (x = EL i xs) ==> MEM x xs -/
theorem EL_MEM_LEMMA {α : Type} [Nonempty α] :
    ∀ (xs : List α) i x, i < LENGTH xs ∧ x = EL i xs → MEM x xs := by
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro i x h
    cases i with
    | zero => rw [h.2]; simp [EL, HD]
    | succ i =>
      simp [EL, TL, LENGTH] at h
      exact List.mem_cons_of_mem a (ih i x ⟨h.1, h.2⟩)

/- HOL4: ∀op.
    isGlobal op =
    pmatch op of
      GlobOp (Global _) => T
    | _ => F -/
theorem isGlobal_pmatch :
    ∀ o, isGlobal o ↔ (match o with | .GlobOp (.Global _) => True | _ => False) := by
  intro o
  cases o <;> simp [isGlobal]

/- HOL4: !c fapx lopt arity body.
     decide_inline c fapx lopt arity = inlD_LetInline body ==> 0 < c.inline_factor -/
theorem decide_inline_LetInline {α : Type} :
    ∀ c fapx (lopt : Option α) arity body,
      decide_inline c fapx lopt arity = inlD_LetInline body → 0 < c.inline_factor := by
  intro c fapx lopt arity body h
  cases fapx <;> simp [decide_inline] at h
  all_goals split at h <;> simp_all
  all_goals split at h <;> simp_all
  rename_i hs
  by_cases hf : c.inline_factor = 0
  · simp [hf] at hs
  · omega

/- HOL4: ∀limit es vs g. LENGTH (FST (known limit es vs g)) = LENGTH es -/
theorem known_LENGTH :
    ∀ limit es vs g, LENGTH (known limit es vs g).1 = LENGTH es := by
  intro c es vs g
  unfold known
  generalize (fun b v s => _) = recBody
  induction es generalizing g with
  | nil => rfl
  | cons e es ih => simp [Aux.many, ih]

/- HOL4: known limit es vs g0 = (alist, g) ⇒ LENGTH alist = LENGTH es -/
theorem known_LENGTH_EQ_E :
    ∀ limit es vs g0 alist g, known limit es vs g0 = (alist,g) → LENGTH alist = LENGTH es := by
  intro c es vs g0 alist g h
  have hl := known_LENGTH c es vs g0
  simpa [h] using hl

/- HOL4: ∀limit e vs g. ∃e' a g'. known limit [e] vs g = ([(e',a)], g') -/
theorem known_sing :
    ∀ limit e vs g, ∃ e' a g', known limit [e] vs g = ([(e',a)],g') := by
  intro c e vs g
  unfold known
  simp only [Aux.many]
  exact ⟨_, _, _, rfl⟩

/- HOL4: ∀limit e vs g0 all g. known limit [e] vs g0 = (all, g) ⇒ ∃e' apx. all = [(e',apx)] -/
theorem known_sing_EQ_E :
    ∀ limit e vs g0 all g, known limit [e] vs g0 = (all,g) → ∃ e' apx, all = [(e',apx)] := by
  intro c e vs g0 all g h
  obtain ⟨e', a, g', he⟩ := known_sing c e vs g0
  rw [he] at h
  exact ⟨e', a, (Prod.mk.inj h).1.symm⟩

end clos_known
