/-
  HOL4 library: sptree (sparse binary trees indexed by numbers). The type is `HOL.spt`;
  the functions live in namespace `sptree` (e.g. `sptree.lookup`, `sptree.insert`) to avoid
  clashes with Lean names.
-/
import CakeML.Prelude.PredSet
open Classical

noncomputable section

namespace HOL

/- HOL4: sptree$spt: spt = LN | LS 'a | BN spt spt | BS spt 'a spt -/
inductive spt (α : Type) where
  | LN : spt α
  | LS : α → spt α
  | BN : spt α → spt α → spt α
  | BS : spt α → α → spt α → spt α
  deriving Inhabited

export spt (LN LS BN BS)

/- HOL4: sptree$num_map / num_set (type abbreviations) -/
abbrev num_map (α : Type) := spt α
abbrev num_set := spt Unit

end HOL

namespace sptree
open HOL

/- HOL4: sptree$isEmpty (overload): isEmpty t = (t = LN) -/
abbrev isEmpty {α : Type} (t : spt α) : Prop := t = LN

/- HOL4: sptree$wf -/
def wf {α : Type} : spt α → Prop
  | LN => True
  | LS _ => True
  | BN t1 t2 => wf t1 ∧ wf t2 ∧ ¬ (isEmpty t1 ∧ isEmpty t2)
  | BS t1 _ t2 => wf t1 ∧ wf t2 ∧ ¬ (isEmpty t1 ∧ isEmpty t2)

/- HOL4: sptree$lookup -/
def lookup {α : Type} (k : Nat) : spt α → Option α
  | LN => none
  | LS a => if k = 0 then some a else none
  | BN t1 t2 => if k = 0 then none else lookup ((k - 1) / 2) (if EVEN k then t1 else t2)
  | BS t1 a t2 => if k = 0 then some a else lookup ((k - 1) / 2) (if EVEN k then t1 else t2)

/- HOL4: sptree$insert -/
def insert {α : Type} (k : Nat) (a : α) : spt α → spt α
  | LN => if k = 0 then LS a
          else if EVEN k then BN (insert ((k - 1) / 2) a LN) LN
          else BN LN (insert ((k - 1) / 2) a LN)
  | LS a' => if k = 0 then LS a
             else if EVEN k then BS (insert ((k - 1) / 2) a LN) a' LN
             else BS LN a' (insert ((k - 1) / 2) a LN)
  | BN t1 t2 => if k = 0 then BS t1 a t2
                else if EVEN k then BN (insert ((k - 1) / 2) a t1) t2
                else BN t1 (insert ((k - 1) / 2) a t2)
  | BS t1 a' t2 => if k = 0 then BS t1 a t2
                   else if EVEN k then BS (insert ((k - 1) / 2) a t1) a' t2
                   else BS t1 a' (insert ((k - 1) / 2) a t2)
termination_by k
decreasing_by all_goals omega

/- HOL4: sptree$mk_BN: (mk_BN LN LN = LN) /\ (mk_BN t1 t2 = BN t1 t2) -/
def mk_BN {α : Type} : spt α → spt α → spt α
  | LN, LN => LN
  | t1, t2 => BN t1 t2
/- HOL4: sptree$mk_BS: (mk_BS LN x LN = LS x) /\ (mk_BS t1 x t2 = BS t1 x t2) -/
def mk_BS {α : Type} : spt α → α → spt α → spt α
  | LN, x, LN => LS x
  | t1, x, t2 => BS t1 x t2

/- HOL4: sptree$delete -/
def delete {α : Type} (k : Nat) : spt α → spt α
  | LN => LN
  | LS a => if k = 0 then LN else LS a
  | BN t1 t2 => if k = 0 then BN t1 t2
                else if EVEN k then mk_BN (delete ((k - 1) / 2) t1) t2
                else mk_BN t1 (delete ((k - 1) / 2) t2)
  | BS t1 a t2 => if k = 0 then BN t1 t2
                  else if EVEN k then mk_BS (delete ((k - 1) / 2) t1) a t2
                  else mk_BS t1 a (delete ((k - 1) / 2) t2)

/- HOL4: sptree$fromList: fromList l = SND (FOLDL (\(i,t) a. (i + 1, insert i a t)) (0,LN) l) -/
def fromList {α : Type} (l : List α) : spt α :=
  (l.foldl (fun (p : Nat × spt α) a => (p.1 + 1, insert p.1 a p.2)) (0, LN)).2

/- HOL4: sptree$size -/
def size {α : Type} : spt α → Nat
  | LN => 0
  | LS _ => 1
  | BN t1 t2 => size t1 + size t2
  | BS t1 _ t2 => size t1 + size t2 + 1

/- HOL4: sptree$union -/
def union {α : Type} : spt α → spt α → spt α
  | LN, t => t
  | LS a, t => match t with
    | LN => LS a
    | LS _ => LS a
    | BN t1 t2 => BS t1 a t2
    | BS t1 _ t2 => BS t1 a t2
  | BN t1 t2, t => match t with
    | LN => BN t1 t2
    | LS a => BS t1 a t2
    | BN t1' t2' => BN (union t1 t1') (union t2 t2')
    | BS t1' a t2' => BS (union t1 t1') a (union t2 t2')
  | BS t1 a t2, t => match t with
    | LN => BS t1 a t2
    | LS _ => BS t1 a t2
    | BN t1' t2' => BS (union t1 t1') a (union t2 t2')
    | BS t1' _ t2' => BS (union t1 t1') a (union t2 t2')

/- HOL4: sptree$inter -/
def inter {α β : Type} : spt α → spt β → spt α
  | LN, _ => LN
  | LS a, t => match t with
    | LN => LN
    | LS _ => LS a
    | BN _ _ => LN
    | BS _ _ _ => LS a
  | BN t1 t2, t => match t with
    | LN => LN
    | LS _ => LN
    | BN t1' t2' => mk_BN (inter t1 t1') (inter t2 t2')
    | BS t1' _ t2' => mk_BN (inter t1 t1') (inter t2 t2')
  | BS t1 a t2, t => match t with
    | LN => LN
    | LS _ => LS a
    | BN t1' t2' => mk_BN (inter t1 t1') (inter t2 t2')
    | BS t1' _ t2' => mk_BS (inter t1 t1') a (inter t2 t2')

/- HOL4: sptree$inter_eq -/
def inter_eq {α : Type} : spt α → spt α → spt α
  | LN, _ => LN
  | LS a, t => match t with
    | LN => LN
    | LS b => if a = b then LS a else LN
    | BN _ _ => LN
    | BS _ b _ => if a = b then LS a else LN
  | BN t1 t2, t => match t with
    | LN => LN
    | LS _ => LN
    | BN t1' t2' => mk_BN (inter_eq t1 t1') (inter_eq t2 t2')
    | BS t1' _ t2' => mk_BN (inter_eq t1 t1') (inter_eq t2 t2')
  | BS t1 a t2, t => match t with
    | LN => LN
    | LS a' => if a' = a then LS a else LN
    | BN t1' t2' => mk_BN (inter_eq t1 t1') (inter_eq t2 t2')
    | BS t1' a' t2' => if a' = a then mk_BS (inter_eq t1 t1') a (inter_eq t2 t2')
                       else mk_BN (inter_eq t1 t1') (inter_eq t2 t2')

/- HOL4: sptree$difference -/
def difference {α β : Type} : spt α → spt β → spt α
  | LN, _ => LN
  | LS a, t => match t with
    | LN => LS a
    | LS _ => LN
    | BN _ _ => LS a
    | BS _ _ _ => LN
  | BN t1 t2, t => match t with
    | LN => BN t1 t2
    | LS _ => BN t1 t2
    | BN t1' t2' => mk_BN (difference t1 t1') (difference t2 t2')
    | BS t1' _ t2' => mk_BN (difference t1 t1') (difference t2 t2')
  | BS t1 a t2, t => match t with
    | LN => BS t1 a t2
    | LS _ => BN t1 t2
    | BN t1' t2' => mk_BS (difference t1 t1') a (difference t2 t2')
    | BS t1' _ t2' => mk_BN (difference t1 t1') (difference t2 t2')

/- HOL4: sptree$lrnext: lrnext n = if n = 0 then 1 else 2 * lrnext ((n - 1) DIV 2) -/
def lrnext (n : Nat) : Nat := if h : n = 0 then 1 else 2 * lrnext ((n - 1) / 2)
termination_by n
decreasing_by omega

/- HOL4: sptree$domain -/
def domain {α : Type} : spt α → set Nat
  | LN => EMPTY
  | LS _ => INSERT 0 EMPTY
  | BN t1 t2 => UNION (IMAGE (fun n => 2 * n + 2) (domain t1)) (IMAGE (fun n => 2 * n + 1) (domain t2))
  | BS t1 _ t2 =>
    UNION (UNION (INSERT 0 EMPTY) (IMAGE (fun n => 2 * n + 2) (domain t1))) (IMAGE (fun n => 2 * n + 1) (domain t2))

/- HOL4: sptree$domain_list -/
def domain_list {α : Type} : spt α → List Nat
  | LN => []
  | LS _ => [0]
  | BN t1 t2 => (domain_list t1).map (fun n => 2 * n + 2) ++ (domain_list t2).map (fun n => 2 * n + 1)
  | BS t1 _ t2 => 0 :: ((domain_list t1).map (fun n => 2 * n + 2) ++ (domain_list t2).map (fun n => 2 * n + 1))

/- HOL4: sptree$foldi -/
def foldi {α β : Type} (f : Nat → α → β → β) (i : Nat) (acc : β) : spt α → β
  | LN => acc
  | LS a => f i a acc
  | BN t1 t2 => let inc := lrnext i; foldi f (i + inc) (foldi f (i + 2 * inc) acc t1) t2
  | BS t1 a t2 => let inc := lrnext i; foldi f (i + inc) (f i a (foldi f (i + 2 * inc) acc t1)) t2

/- HOL4: sptree$spt_acc -/
def spt_acc (i : Nat) : Nat → Nat
  | 0 => i
  | k + 1 => spt_acc (i + if EVEN (k + 1) then 2 * lrnext i else lrnext i) (k / 2)
termination_by k => k
decreasing_by omega

/- HOL4: sptree$mapi0 / mapi -/
def mapi0 {α β : Type} (f : Nat → α → β) (i : Nat) : spt α → spt β
  | LN => LN
  | LS a => LS (f i a)
  | BN t1 t2 => let inc := lrnext i; mk_BN (mapi0 f (i + 2 * inc) t1) (mapi0 f (i + inc) t2)
  | BS t1 a t2 => let inc := lrnext i; mk_BS (mapi0 f (i + 2 * inc) t1) (f i a) (mapi0 f (i + inc) t2)
def mapi {α β : Type} (f : Nat → α → β) (pt : spt α) : spt β := mapi0 f 0 pt

/- HOL4: sptree$toAList: toAList = foldi (\k v a. (k,v)::a) 0 [] -/
def toAList {α : Type} : spt α → List (Nat × α) := foldi (fun k v a => (k, v) :: a) 0 []

/- HOL4: sptree$toListA / toList -/
def toListA {α : Type} (acc : List α) : spt α → List α
  | LN => acc
  | LS a => a :: acc
  | BN t1 t2 => toListA (toListA acc t2) t1
  | BS t1 a t2 => toListA (a :: toListA acc t2) t1
def toList {α : Type} (m : spt α) : List α := toListA [] m

/- HOL4: sptree$mk_wf -/
def mk_wf {α : Type} : spt α → spt α
  | LN => LN
  | LS x => LS x
  | BN t1 t2 => mk_BN (mk_wf t1) (mk_wf t2)
  | BS t1 x t2 => mk_BS (mk_wf t1) x (mk_wf t2)

/- HOL4: sptree$fromAList -/
def fromAList {α : Type} : List (Nat × α) → spt α
  | [] => LN
  | (x, y) :: xs => insert x y (fromAList xs)

/- HOL4: sptree$map -/
def map {α β : Type} (f : α → β) : spt α → spt β
  | LN => LN
  | LS a => LS (f a)
  | BN t1 t2 => BN (map f t1) (map f t2)
  | BS t1 a t2 => BS (map f t1) (f a) (map f t2)

/- HOL4: sptree$spt_left / spt_right / spt_center -/
def spt_left {α : Type} : spt α → spt α
  | LN => LN
  | LS _ => LN
  | BN t1 _ => t1
  | BS t1 _ _ => t1
def spt_right {α : Type} : spt α → spt α
  | LN => LN
  | LS _ => LN
  | BN _ t2 => t2
  | BS _ _ t2 => t2
def spt_center {α : Type} : spt α → Option α
  | LS x => some x
  | BS _ x _ => some x
  | _ => none

/- HOL4: sptree$subspt (defined by the equations subspt_eq) -/
def subspt {α : Type} : spt α → spt α → Prop
  | LN, _ => True
  | LS x, t => spt_center t = some x
  | BN t1 t2, t => subspt t1 (spt_left t) ∧ subspt t2 (spt_right t)
  | BS t1 x t2, t => spt_center t = some x ∧ subspt t1 (spt_left t) ∧ subspt t2 (spt_right t)

/- HOL4: sptree$filter_v -/
def filter_v {α : Type} (f : α → Prop) : spt α → spt α
  | LN => LN
  | LS x => if f x then LS x else LN
  | BN l r => mk_BN (filter_v f l) (filter_v f r)
  | BS l x r => if f x then mk_BS (filter_v f l) x (filter_v f r) else mk_BN (filter_v f l) (filter_v f r)

/- HOL4: sptree$spt_fold -/
def spt_fold {α β : Type} (f : α → β → β) (acc : β) : spt α → β
  | LN => acc
  | LS a => f a acc
  | BN t1 t2 => spt_fold f (spt_fold f acc t1) t2
  | BS t1 a t2 => spt_fold f (f a (spt_fold f acc t1)) t2

/- HOL4: sptree$list_to_num_set / list_insert / alist_insert -/
def list_to_num_set : List Nat → num_set
  | [] => LN
  | n :: ns => insert n () (list_to_num_set ns)
def list_insert : List Nat → num_set → num_set
  | [], t => t
  | n :: ns, t => list_insert ns (insert n () t)
def alist_insert {α : Type} : List Nat → List α → spt α → spt α
  | [], _, t => t
  | _ :: _, [], t => t
  | v :: vs, x :: xs, t => insert v x (alist_insert vs xs t)

/- HOL4: sptree$spts_to_alist_add_pause -/
def spts_to_alist_add_pause {α : Type} (j : Nat) (q : List (Nat × spt α)) : List (Nat × spt α) :=
  match q with
  | [] => [(j, LN)]
  | (i, s) :: q => (i + j, s) :: q

/- HOL4: sptree$spts_to_alist_aux -/
def spts_to_alist_aux {α : Type} (i : Nat) (xs : List (Nat × spt α)) (acc_cent : List (Nat × α))
    (acc_right acc_left : List (Nat × spt α)) (rep : Prop) :
    Nat × List (Nat × spt α) × List (Nat × α) × Prop :=
  match xs with
  | [] => (i, acc_right.reverse ++ acc_left.reverse, acc_cent, rep)
  | (j, s) :: ys =>
    if isEmpty s then
      spts_to_alist_aux (i + j) ys acc_cent (spts_to_alist_add_pause j acc_right)
        (spts_to_alist_add_pause j acc_left) rep
    else
      spts_to_alist_aux (i + j) ys
        ((match spt_center s with | none => [] | some c => [(i, c)]) ++ acc_cent)
        ((j, spt_right s) :: acc_right) ((j, spt_left s) :: acc_left) True

end sptree

namespace Aux
open HOL sptree
/-- Fuelled iteration of the `spts_to_alist` recursion (used only to define `spts_to_alist`). -/
def spts_to_alist_fuel {α : Type} : Nat → Nat → List (Nat × spt α) → List (Nat × α) → Option (List (Nat × α))
  | 0, _, _, _ => none
  | fuel + 1, i, xs, acc_cent =>
    match spts_to_alist_aux i xs acc_cent [] [] False with
    | (i', xs', acc', rep) => if rep then spts_to_alist_fuel fuel i' xs' acc' else some acc'.reverse
end Aux

namespace sptree
open HOL

/- HOL4: sptree$spts_to_alist:
     spts_to_alist i xs acc_cent =
       let (i, xs, acc_cent, repeat) = spts_to_alist_aux i xs acc_cent [] [] F in
       if repeat then spts_to_alist i xs acc_cent else REVERSE acc_cent
   (HOL4 proves termination; here the value is the result of the recursion once it stops,
    obtained by choice over the number of rounds, and ARB-like if it never stopped) -/
def spts_to_alist {α : Type} (i : Nat) (xs : List (Nat × spt α)) (acc_cent : List (Nat × α)) : List (Nat × α) :=
  Classical.epsilon (fun r => ∃ fuel, Aux.spts_to_alist_fuel fuel i xs acc_cent = some r)

/- HOL4: sptree$gather_inclist_offsets -/
def gather_inclist_offsets {α : Type} : List (Nat × α) → List (Nat × α)
  | [] => []
  | (inc, x) :: xs => (0, x) :: (gather_inclist_offsets xs).map (fun p => (inc + p.1, p.2))

/- HOL4: sptree$toSortedAList: toSortedAList spt = spts_to_alist 0 [(1, spt)] [] -/
def toSortedAList {α : Type} (s : spt α) : List (Nat × α) := spts_to_alist 0 [(1, s)] []

end sptree

end
