import CakeML.Prelude.M21LibraryB
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Scheme.SchemeAstDefs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_semantics
open HOL
open mlstring (implode mlstring)
open scheme_ast (cont exp lit_to_val prim val)

inductive store_entry where
  | Mut (_ : Option val)
  | Pair (_ : val × val)
  deriving Inhabited

/- HOL4: ∀v. mut_entry (Mut v) = v -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque mut_entry_unspecified : store_entry → Option val
def mut_entry : store_entry → Option val
  | store_entry.Mut v => v
  | x1 => mut_entry_unspecified x1

/- HOL4: ∀v. pair_entry (Pair v) = v -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque pair_entry_unspecified : store_entry → val × val
def pair_entry : store_entry → val × val
  | store_entry.Pair v => v
  | x1 => pair_entry_unspecified x1

inductive e_or_v where
  | Exp (_ : fmap mlstring Nat) (_ : exp)
  | Val (_ : val)
  | Exception (_ : mlstring)
  deriving Inhabited

/- HOL4: (∀n. sadd [] n = Val (SNum n)) ∧ (∀xs n m. sadd (SNum m::xs) n = sadd xs (m + n)) ∧
  (∀xs v5 v1. sadd (Prim v5::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v7 v1. sadd (Wrong v7::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v8 v1. sadd (SBool v8::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v9 v12 v11 v10 v1. sadd (Proc v9 v10 v11 v12::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v13 v1. sadd (Throw v13::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v14 v1. sadd (PairP v14::xs) v1 = Exception «Arith-op applied to non-number») ∧
  ∀xs v1. sadd (Null::xs) v1 = Exception «Arith-op applied to non-number» -/
def sadd : List val → Int → e_or_v
  | [], n => e_or_v.Val (val.SNum n)
  | val.SNum m :: xs, n => sadd xs (m + n)
  | val.Prim v5 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Wrong v7 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.SBool v8 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Proc v9 v10 v11 v12 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Throw v13 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.PairP v14 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Null :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))

/- HOL4: (∀n. smul [] n = Val (SNum n)) ∧ (∀xs n m. smul (SNum m::xs) n = smul xs (m * n)) ∧
  (∀xs v5 v1. smul (Prim v5::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v7 v1. smul (Wrong v7::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v8 v1. smul (SBool v8::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v9 v12 v11 v10 v1. smul (Proc v9 v10 v11 v12::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v13 v1. smul (Throw v13::xs) v1 = Exception «Arith-op applied to non-number») ∧
  (∀xs v14 v1. smul (PairP v14::xs) v1 = Exception «Arith-op applied to non-number») ∧
  ∀xs v1. smul (Null::xs) v1 = Exception «Arith-op applied to non-number» -/
def smul : List val → Int → e_or_v
  | [], n => e_or_v.Val (val.SNum n)
  | val.SNum m :: xs, n => smul xs (m * n)
  | val.Prim v5 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Wrong v7 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.SBool v8 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Proc v9 v10 v11 v12 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Throw v13 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.PairP v14 :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Null :: xs, v1 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))

/- HOL4: sminus [] = Exception «Arity mismatch» ∧
  sminus (SNum n::xs) =
  (case xs of
     [] => Val (SNum (-n))
   | v::v1 =>
     case sadd xs 0 of
       Exp v4 v5 => Exp v4 v5
     | Val (Prim v18) => Val (Prim v18)
     | Val (SNum m) => Val (SNum (n − m))
     | Val (Wrong v20) => Val (Wrong v20)
     | Val (SBool v21) => Val (SBool v21)
     | Val (Proc v22 v23 v24 v25) => Val (Proc v22 v23 v24 v25)
     | Val (Throw v26) => Val (Throw v26)
     | Val (PairP v27) => Val (PairP v27)
     | Val Null => Val Null
     | Exception v7 => Exception v7) ∧ sminus (Prim v10::v3) = Exception «Arith-op applied to non-number» ∧
  sminus (Wrong v12::v3) = Exception «Arith-op applied to non-number» ∧
  sminus (SBool v13::v3) = Exception «Arith-op applied to non-number» ∧
  sminus (Proc v14 v15 v16 v17::v3) = Exception «Arith-op applied to non-number» ∧
  sminus (Throw v19::v3) = Exception «Arith-op applied to non-number» ∧
  sminus (PairP v28::v3) = Exception «Arith-op applied to non-number» ∧
  sminus (Null::v3) = Exception «Arith-op applied to non-number» -/
def sminus : List val → e_or_v
  | [] => e_or_v.Exception (implode (lit "Arity mismatch"))
  | val.SNum n :: xs =>
    match xs with
    | [] => e_or_v.Val (val.SNum (-n))
    | _ :: _ =>
      match sadd xs (int_of_num 0) with
      | .Exp v4 v5 => e_or_v.Exp v4 v5
      | .Val v6 =>
        (match v6 with
        | .Prim v18 => e_or_v.Val (val.Prim v18)
        | .SNum m => e_or_v.Val (val.SNum (n - m))
        | .Wrong v20 => e_or_v.Val (val.Wrong v20)
        | .SBool v21 => e_or_v.Val (val.SBool v21)
        | .Proc v22 v23 v24 v25 => e_or_v.Val (val.Proc v22 v23 v24 v25)
        | .Throw v26 => e_or_v.Val (val.Throw v26)
        | .PairP v27 => e_or_v.Val (val.PairP v27)
        | .Null => e_or_v.Val val.Null)
      | .Exception v7 => e_or_v.Exception v7
  | val.Prim v10 :: v3 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Wrong v12 :: v3 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.SBool v13 :: v3 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Proc v14 v15 v16 v17 :: v3 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Throw v19 :: v3 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.PairP v28 :: v3 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))
  | val.Null :: v3 => e_or_v.Exception (implode (lit "Arith-op applied to non-number"))

/- HOL4: seqv [v1; v2] =
  Val
    (SBool
       (case v1 of
          Prim v21 => F
        | SNum n =>
          (case v2 of
             Prim v10 => F
           | SNum m => n = m
           | Wrong v12 => F
           | SBool v13 => F
           | Proc v14 v15 v16 v17 => F
           | Throw v18 => F
           | PairP v19 => F
           | Null => F)
        | Wrong v23 => F
        | SBool b =>
          (case v2 of
             Prim v10 => F
           | SNum v11 => F
           | Wrong v12 => F
           | SBool b' => b ⇔ b'
           | Proc v14 v15 v16 v17 => F
           | Throw v18 => F
           | PairP v19 => F
           | Null => F)
        | Proc v25 v26 v27 v28 => F
        | Throw v29 => F
        | PairP v30 => F
        | Null => F)) ∧ seqv [] = Exception «Arity mismatch» ∧ seqv [v] = Exception «Arity mismatch» ∧
  seqv (v::v6::v20::v22) = Exception «Arity mismatch» -/
def seqv : List val → e_or_v
  | [v1, v2] =>
    e_or_v.Val
      (val.SBool
        (match v1 with
        | .SNum n =>
          (match v2 with
          | .SNum m => n = m
          | _ => False)
        | .SBool b =>
          (match v2 with
          | .SBool b' => b = b'
          | _ => False)
        | _ => False))
  | [] => e_or_v.Exception (implode (lit "Arity mismatch"))
  | [v] => e_or_v.Exception (implode (lit "Arity mismatch"))
  | v :: v6 :: v20 :: v22 => e_or_v.Exception (implode (lit "Arity mismatch"))

/- HOL4: ∀stl ov. fresh_loc stl ov = (LENGTH stl,SNOC ov stl) -/
def fresh_loc {α : Type} (stl : List α) (ov : α) : Nat × List α := (LENGTH stl, SNOC ov stl)

/- HOL4: (∀store. allocate_list store [] = (store,Null)) ∧
  ∀store x xs.
    allocate_list store (x::xs) =
    (let (store',tail) = allocate_list store xs; (l,store'') = fresh_loc store' (Pair (x,tail)) in (store'',PairP l)) -/
def allocate_list : List store_entry → List val → List store_entry × val
  | store, [] => (store, val.Null)
  | store, x :: xs =>
    let (store', tail) := allocate_list store xs;
    let (l, store'') := fresh_loc store' (store_entry.Pair (x, tail));
    (store'', val.PairP l)

/- HOL4: (∀store env e. parameterize store env [] NONE e [] = (store,Exp env e)) ∧
  (∀xs store l env e.
     parameterize store env [] (SOME l) e xs =
     (let
        (store',listv) = allocate_list store xs;
        (n,store'') = fresh_loc store' (Mut (SOME listv))
      in
        (store'',Exp env⟨l ↦ n⟩ e))) ∧
  (∀xs x store ps p lp env e.
     parameterize store env (p::ps) lp e (x::xs) =
     (let (n,store') = fresh_loc store (Mut (SOME x)) in parameterize store' env⟨p ↦ n⟩ ps lp e xs)) ∧
  (∀v3 v21 v20 v0 store. parameterize store v0 [] NONE v3 (v20::v21) = (store,Exception «Wrong number of arguments»)) ∧
  ∀v3 v2 v15 v14 v0 store. parameterize store v0 (v14::v15) v2 v3 [] = (store,Exception «Wrong number of arguments») -/
def parameterize : List store_entry → fmap mlstring Nat → List mlstring → Option mlstring → exp → List val → List store_entry × e_or_v
  | store, env, [], none, e, [] => (store, e_or_v.Exp env e)
  | store, env, [], some l, e, xs =>
    let (store', listv) := allocate_list store xs;
    let (n, store'') := fresh_loc store' (store_entry.Mut (some listv));
    (store'', e_or_v.Exp (FUPDATE env (l, n)) e)
  | store, env, p :: ps, lp, e, x :: xs =>
    let (n, store') := fresh_loc store (store_entry.Mut (some x));
    parameterize store' (FUPDATE env (p, n)) ps lp e xs
  | store, v0, [], none, v3, v20 :: v21 =>
    (store, e_or_v.Exception (implode (lit "Wrong number of arguments")))
  | store, v0, v14 :: v15, v2, v3, [] =>
    (store, e_or_v.Exception (implode (lit "Wrong number of arguments")))

/- HOL4: application store ks (Prim p) xs =
  (case p of
     SAdd => (store,ks,sadd xs 0)
   | SMul => (store,ks,smul xs 1)
   | SMinus => (store,ks,sminus xs)
   | SEqv => (store,ks,seqv xs)
   | CallCC =>
     (case xs of
        [] => (store,ks,Exception «Arity mismatch»)
      | [v] => (store,(FEMPTY,ApplyK (SOME (v,[])) [])::ks,Val (Throw ks))
      | v::v7::v8 => (store,ks,Exception «Arity mismatch»))
   | Cons =>
     (case xs of
        [] => (store,ks,Exception «Arity mismatch»)
      | [v1] => (store,ks,Exception «Arity mismatch»)
      | [v1; v2] => (let (l,store') = fresh_loc store (Pair (v1,v2)) in (store',ks,Val (PairP l)))
      | v1::v2::v12::v13 => (store,ks,Exception «Arity mismatch»))
   | Car =>
     (case xs of
        [] => (store,ks,Exception «Arity mismatch»)
      | [Prim v10] => (store,ks,Exception «Can't take car of non-pair»)
      | [SNum v11] => (store,ks,Exception «Can't take car of non-pair»)
      | [Wrong v12] => (store,ks,Exception «Can't take car of non-pair»)
      | [SBool v13] => (store,ks,Exception «Can't take car of non-pair»)
      | [Proc v14 v15 v16 v17] => (store,ks,Exception «Can't take car of non-pair»)
      | [Throw v18] => (store,ks,Exception «Can't take car of non-pair»)
      | [PairP l] => (store,ks,Val (FST (pair_entry store❲l❳)))
      | [Null] => (store,ks,Exception «Can't take car of non-pair»)
      | v3::v7::v8 => (store,ks,Exception «Arity mismatch»))
   | Cdr =>
     (case xs of
        [] => (store,ks,Exception «Arity mismatch»)
      | [Prim v10] => (store,ks,Exception «Can't take cdr of non-pair»)
      | [SNum v11] => (store,ks,Exception «Can't take cdr of non-pair»)
      | [Wrong v12] => (store,ks,Exception «Can't take cdr of non-pair»)
      | [SBool v13] => (store,ks,Exception «Can't take cdr of non-pair»)
      | [Proc v14 v15 v16 v17] => (store,ks,Exception «Can't take cdr of non-pair»)
      | [Throw v18] => (store,ks,Exception «Can't take cdr of non-pair»)
      | [PairP l] => (store,ks,Val (SND (pair_entry store❲l❳)))
      | [Null] => (store,ks,Exception «Can't take cdr of non-pair»)
      | v3::v7::v8 => (store,ks,Exception «Arity mismatch»))
   | IsNull =>
     (case xs of
        [] => (store,ks,Exception «Arity mismatch»)
      | [Prim v10] => (store,ks,Val (SBool F))
      | [SNum v11] => (store,ks,Val (SBool F))
      | [Wrong v12] => (store,ks,Val (SBool F))
      | [SBool v13] => (store,ks,Val (SBool F))
      | [Proc v14 v15 v16 v17] => (store,ks,Val (SBool F))
      | [Throw v18] => (store,ks,Val (SBool F))
      | [PairP v19] => (store,ks,Val (SBool F))
      | [Null] => (store,ks,Val (SBool T))
      | v3::v7::v8 => (store,ks,Exception «Arity mismatch»))
   | IsPair =>
     case xs of
       [] => (store,ks,Exception «Arity mismatch»)
     | [Prim v10] => (store,ks,Val (SBool F))
     | [SNum v11] => (store,ks,Val (SBool F))
     | [Wrong v12] => (store,ks,Val (SBool F))
     | [SBool v13] => (store,ks,Val (SBool F))
     | [Proc v14 v15 v16 v17] => (store,ks,Val (SBool F))
     | [Throw v18] => (store,ks,Val (SBool F))
     | [PairP v19] => (store,ks,Val (SBool T))
     | [Null] => (store,ks,Val (SBool F))
     | v3::v7::v8 => (store,ks,Exception «Arity mismatch»)) ∧
  application store ks (Proc env ps lp e) xs = (let (store',e') = parameterize store env ps lp e xs in (store',ks,e')) ∧
  application store ks (Throw ks') xs =
  (case xs of
     [] => (store,ks,Exception «Arity mismatch»)
   | [v] => (store,ks',Val v)
   | v::v7::v8 => (store,ks,Exception «Arity mismatch»)) ∧
  application store ks (SNum v26) v3 = (store,ks,Exception «Not a procedure») ∧
  application store ks (Wrong v27) v3 = (store,ks,Exception «Not a procedure») ∧
  application store ks (SBool v28) v3 = (store,ks,Exception «Not a procedure») ∧
  application store ks (PairP v34) v3 = (store,ks,Exception «Not a procedure») ∧
  application store ks Null v3 = (store,ks,Exception «Not a procedure») -/
def application : List store_entry → List (fmap mlstring Nat × cont) → val → List val → List store_entry × List (fmap mlstring Nat × cont) × e_or_v
  | store, ks, val.Prim p, xs =>
    match p with
    | .SAdd => (store, ks, sadd xs (int_of_num 0))
    | .SMul => (store, ks, smul xs (int_of_num 1))
    | .SMinus => (store, ks, sminus xs)
    | .SEqv => (store, ks, seqv xs)
    | .CallCC =>
      (match xs with
      | [] => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
      | v :: v4 =>
        match v4 with
        | [] => (store, (FEMPTY, cont.ApplyK (some (v, [])) []) :: ks, e_or_v.Val (val.Throw ks))
        | _ :: _ => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch"))))
    | .Cons =>
      (match xs with
      | [] => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
      | v1 :: v5 =>
        match v5 with
        | [] => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
        | v2 :: v9 =>
          match v9 with
          | [] =>
            let (l, store') := fresh_loc store (store_entry.Pair (v1, v2));
            (store', ks, e_or_v.Val (val.PairP l))
          | _ :: _ => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch"))))
    | .Car =>
      (match xs with
      | [] => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
      | v3 :: v4 =>
        match v4 with
        | [] =>
          (match v3 with
          | .PairP l => (store, ks, e_or_v.Val (Prod.fst (pair_entry (EL l store))))
          | _ => (store, ks, e_or_v.Exception (implode (lit "Can't take car of non-pair"))))
        | _ :: _ => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch"))))
    | .Cdr =>
      (match xs with
      | [] => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
      | v3 :: v4 =>
        match v4 with
        | [] =>
          (match v3 with
          | .PairP l => (store, ks, e_or_v.Val (Prod.snd (pair_entry (EL l store))))
          | _ => (store, ks, e_or_v.Exception (implode (lit "Can't take cdr of non-pair"))))
        | _ :: _ => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch"))))
    | .IsNull =>
      (match xs with
      | [] => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
      | v3 :: v4 =>
        match v4 with
        | [] =>
          (match v3 with
          | .Null => (store, ks, e_or_v.Val (val.SBool True))
          | _ => (store, ks, e_or_v.Val (val.SBool False)))
        | _ :: _ => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch"))))
    | .IsPair =>
      match xs with
      | [] => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
      | v3 :: v4 =>
        match v4 with
        | [] =>
          (match v3 with
          | .PairP _ => (store, ks, e_or_v.Val (val.SBool True))
          | _ => (store, ks, e_or_v.Val (val.SBool False)))
        | _ :: _ => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
  | store, ks, val.Proc env ps lp e, xs =>
    let (store', e') := parameterize store env ps lp e xs;
    (store', ks, e')
  | store, ks, val.Throw ks', xs =>
    match xs with
    | [] => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
    | v :: v4 =>
      match v4 with
      | [] => (store, ks', e_or_v.Val v)
      | _ :: _ => (store, ks, e_or_v.Exception (implode (lit "Arity mismatch")))
  | store, ks, val.SNum v26, v3 => (store, ks, e_or_v.Exception (implode (lit "Not a procedure")))
  | store, ks, val.Wrong v27, v3 => (store, ks, e_or_v.Exception (implode (lit "Not a procedure")))
  | store, ks, val.SBool v28, v3 => (store, ks, e_or_v.Exception (implode (lit "Not a procedure")))
  | store, ks, val.PairP v34, v3 => (store, ks, e_or_v.Exception (implode (lit "Not a procedure")))
  | store, ks, val.Null, v3 => (store, ks, e_or_v.Exception (implode (lit "Not a procedure")))

/- HOL4: (∀store env. letinit store env [] = store) ∧
  ∀xvs x v store env. letinit store env ((x,v)::xvs) = letinit store❲env⟨x⟩ ↦ Mut (SOME v)❳ env xvs -/
def letinit : List store_entry → fmap mlstring Nat → List (mlstring × val) → List store_entry
  | store, env, [] => store
  | store, env, (x, v) :: xvs => letinit (LUPDATE (store_entry.Mut (some v)) (FAPPLY env x) store) env xvs

/- HOL4: return store [] v = (store,[],Val v) ∧
  return store ((env,ApplyK NONE eargs)::ks) v =
  (case eargs of [] => application store ks v [] | e::es => (store,(env,ApplyK (SOME (v,[])) es)::ks,Exp env e)) ∧
  return store ((env,ApplyK (SOME (vfn,vargs)) eargs)::ks) v =
  (case eargs of
     [] => application store ks vfn (REVERSE (v::vargs))
   | e::es => (store,(env,ApplyK (SOME (vfn,v::vargs)) es)::ks,Exp env e)) ∧
  return store ((env,LetinitK xvs x bs e)::ks) v =
  (case bs of
     [] => (letinit store env ((x,v)::xvs),ks,Exp env e)
   | (x',e')::bs' => (store,(env,LetinitK ((x,v)::xvs) x' bs' e)::ks,Exp env e')) ∧
  return store ((env,CondK t f)::ks) v = (if v = SBool F then (store,ks,Exp env f) else (store,ks,Exp env t)) ∧
  return store ((env,BeginK es e)::ks) v =
  (case es of [] => (store,ks,Exp env e) | e''::es' => (store,(env,BeginK es' e)::ks,Exp env e'')) ∧
  return store ((env,SetK x)::ks) v = (store❲env⟨x⟩ ↦ Mut (SOME v)❳,ks,Val (Wrong "Unspecified")) -/
def «return» : List store_entry → List (fmap mlstring Nat × cont) → val → List store_entry × List (fmap mlstring Nat × cont) × e_or_v
  | store, [], v => (store, [], e_or_v.Val v)
  | store, (env, cont.ApplyK none eargs) :: ks, v =>
    match eargs with
    | [] => application store ks v []
    | e :: es => (store, (env, cont.ApplyK (some (v, [])) es) :: ks, e_or_v.Exp env e)
  | store, (env, cont.ApplyK (some (vfn, vargs)) eargs) :: ks, v =>
    match eargs with
    | [] => application store ks vfn (REVERSE (v :: vargs))
    | e :: es => (store, (env, cont.ApplyK (some (vfn, v :: vargs)) es) :: ks, e_or_v.Exp env e)
  | store, (env, cont.LetinitK xvs x bs e) :: ks, v =>
    match bs with
    | [] => (letinit store env ((x, v) :: xvs), ks, e_or_v.Exp env e)
    | v1 :: bs' =>
      match v1 with
      | (x', e') => (store, (env, cont.LetinitK ((x, v) :: xvs) x' bs' e) :: ks, e_or_v.Exp env e')
  | store, (env, cont.CondK t f) :: ks, v =>
    if v = val.SBool False then (store, ks, e_or_v.Exp env f) else (store, ks, e_or_v.Exp env t)
  | store, (env, cont.BeginK es e) :: ks, v =>
    match es with
    | [] => (store, ks, e_or_v.Exp env e)
    | e'' :: es' => (store, (env, cont.BeginK es' e) :: ks, e_or_v.Exp env e'')
  | store, (env, cont.SetK x) :: ks, v =>
    (LUPDATE (store_entry.Mut (some v)) (FAPPLY env x) store, ks, e_or_v.Val (val.Wrong (lit "Unspecified")))

/- HOL4: (∀store env. letrec_preinit store env [] = (store,env)) ∧
  ∀store env x xs.
    letrec_preinit store env (x::xs) =
    (let (n,store') = fresh_loc store (Mut NONE) in letrec_preinit store' env⟨x ↦ n⟩ xs) -/
def letrec_preinit {α : Type} : List store_entry → fmap α Nat → List α → List store_entry × fmap α Nat
  | store, env, [] => (store, env)
  | store, env, x :: xs =>
    let (n, store') := fresh_loc store (store_entry.Mut none);
    letrec_preinit store' (FUPDATE env (x, n)) xs

/- HOL4: $step (store,ks,Val v) = return store ks v ∧ $step (store,ks,Exp env (Lit lit)) = (store,ks,Val (lit_to_val lit)) ∧
  $step (store,ks,Exp env (Apply fn args)) = (store,(env,ApplyK NONE args)::ks,Exp env fn) ∧
  $step (store,ks,Exp env (Cond c t f)) = (store,(env,CondK t f)::ks,Exp env c) ∧
  $step (store,ks,Exp env (Ident s)) =
  (let
     ev = case mut_entry store❲env⟨s⟩❳ of NONE => Exception «Letrec variable touched» | SOME v => Val v
   in
     (store,ks,ev)) ∧ $step (store,ks,Exp env (Lambda ps lp e)) = (store,ks,Val (Proc env ps lp e)) ∧
  $step (store,ks,Exp env (Begin es e)) =
  (case es of [] => (store,ks,Exp env e) | e''::es' => (store,(env,BeginK es' e)::ks,Exp env e'')) ∧
  $step (store,ks,Exp env (Set x e)) = (store,(env,SetK x)::ks,Exp env e) ∧
  $step (store,ks,Exp env (Letrec bs e)) =
  (case bs of
     [] => (store,ks,Exp env e)
   | (x,e')::bs' =>
     (let (store',env') = letrec_preinit store env (MAP FST bs) in (store',(env',LetinitK [] x bs' e)::ks,Exp env' e'))) ∧
  $step (store,ks,Exp env (Letrecstar bs e)) =
  (let (store',env') = letrec_preinit store env (MAP FST bs) in (store',ks,Exp env' (Begin (MAP (UNCURRY Set) bs) e))) ∧
  $step (store,ks,Exception ex) = (store,[],Exception ex) -/
def step : List store_entry × List (fmap mlstring Nat × cont) × e_or_v → List store_entry × List (fmap mlstring Nat × cont) × e_or_v
  | (store, ks, e_or_v.Val v) => «return» store ks v
  | (store, ks, e_or_v.Exp env (exp.Lit lit)) => (store, ks, e_or_v.Val (lit_to_val lit))
  | (store, ks, e_or_v.Exp env (exp.Apply fn args)) =>
    (store, (env, cont.ApplyK none args) :: ks, e_or_v.Exp env fn)
  | (store, ks, e_or_v.Exp env (exp.Cond c t f)) => (store, (env, cont.CondK t f) :: ks, e_or_v.Exp env c)
  | (store, ks, e_or_v.Exp env (exp.Ident s)) =>
    let ev :=
      match mut_entry (EL (FAPPLY env s) store) with
      | none => e_or_v.Exception (implode (lit "Letrec variable touched"))
      | some v => e_or_v.Val v;
    (store, ks, ev)
  | (store, ks, e_or_v.Exp env (exp.Lambda ps lp e)) => (store, ks, e_or_v.Val (val.Proc env ps lp e))
  | (store, ks, e_or_v.Exp env (exp.Begin es e)) =>
    match es with
    | [] => (store, ks, e_or_v.Exp env e)
    | e'' :: es' => (store, (env, cont.BeginK es' e) :: ks, e_or_v.Exp env e'')
  | (store, ks, e_or_v.Exp env (exp.Set x e)) => (store, (env, cont.SetK x) :: ks, e_or_v.Exp env e)
  | (store, ks, e_or_v.Exp env (exp.Letrec bs e)) =>
    match bs with
    | [] => (store, ks, e_or_v.Exp env e)
    | v :: bs' =>
      match v with
      | (x, e') =>
        let (store', env') := letrec_preinit store env (MAP Prod.fst bs);
        (store', (env', cont.LetinitK [] x bs' e) :: ks, e_or_v.Exp env' e')
  | (store, ks, e_or_v.Exp env (exp.Letrecstar bs e)) =>
    let (store', env') := letrec_preinit store env (MAP Prod.fst bs);
    (store', ks, e_or_v.Exp env' (exp.Begin (MAP (fun (x, x_1) => exp.Set x x_1) bs) e))
  | (store, ks, e_or_v.Exception ex) => (store, [], e_or_v.Exception ex)

/- HOL4: steps = FUNPOW $step -/
def steps : Nat →
  List store_entry × List (fmap mlstring Nat × cont) × e_or_v →
    List store_entry × List (fmap mlstring Nat × cont) × e_or_v :=
  FUNPOW step

/- HOL4: ∀st ks e. terminating_state (st,ks,e) ⇔ ks = [] ∧ (∃v. e = Val v) ∨ ∃ex. e = Exception ex -/
def terminating_state {α β : Type} : α × List β × e_or_v → Prop
  | (st, ks, e) => (ks = [] ∧ ∃ v, e = e_or_v.Val v) ∨ ∃ ex, e = e_or_v.Exception ex

inductive scheme_res where
  | STerminate (_ : val)
  | SDiverge
  | SError (_ : mlstring)
  deriving Inhabited

/- HOL4: (∀prog v. scheme_semantics_prog prog (STerminate v) ⇔ ∃n store. steps n ([],[],Exp FEMPTY prog) = (store,[],Val v)) ∧
  (∀prog. scheme_semantics_prog prog SDiverge ⇔ ∀n. ¬terminating_state (steps n ([],[],Exp FEMPTY prog))) ∧
  ∀prog s. scheme_semantics_prog prog (SError s) ⇔ ∃n store. steps n ([],[],Exp FEMPTY prog) = (store,[],Exception s) -/
def scheme_semantics_prog : exp → scheme_res → Prop
  | prog, scheme_res.STerminate v =>
    ∃ n store, steps n ([], [], e_or_v.Exp FEMPTY prog) = (store, [], e_or_v.Val v)
  | prog, scheme_res.SDiverge => ∀ (n : Nat), ¬terminating_state (steps n ([], [], e_or_v.Exp FEMPTY prog))
  | prog, scheme_res.SError s =>
    ∃ n store, steps n ([], [], e_or_v.Exp FEMPTY prog) = (store, [], e_or_v.Exception s)

end scheme_semantics
