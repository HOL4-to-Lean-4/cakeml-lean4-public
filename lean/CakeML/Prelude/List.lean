/-
  HOL4 library: list, rich_list, indexedLists, sorting, mergesort, ternaryComparisons (list part).
  Constants identical to Lean core functions are `abbrev`s of the core function.
  Underspecified HOL4 constants keep their unspecified part as an `opaque` constant
  (listed in ALLOW_OPAQUE.txt).
-/
import CakeML.Prelude.Core
open Classical

noncomputable section

namespace HOL

/- HOL4: list$NULL: NULL [] = T /\ NULL (h::t) = F -/
def NULL {α : Type} : List α → Prop
  | [] => True
  | _ :: _ => False

/-- Unspecified value of `HD []`. -/
opaque HD_nil {α : Type} [Nonempty α] : α
/- HOL4: list$HD: HD (h::t) = h -/
def HD {α : Type} [Nonempty α] : List α → α
  | h :: _ => h
  | [] => HD_nil
/- HOL4: list$TL: TL [] = [] /\ TL (h::t) = t -/
def TL {α : Type} : List α → List α
  | [] => []
  | _ :: t => t
/- HOL4: list$SUM: SUM [] = 0 /\ SUM (h::t) = h + SUM t -/
def SUM : List Nat → Nat
  | [] => 0
  | h :: t => h + SUM t
/- HOL4: list$APPEND (written ++) -/
abbrev APPEND {α : Type} (l1 l2 : List α) : List α := l1 ++ l2
/- HOL4: list$FLAT: FLAT [] = [] /\ FLAT (h::t) = h ++ FLAT t -/
def FLAT {α : Type} : List (List α) → List α
  | [] => []
  | h :: t => h ++ FLAT t
/- HOL4: list$LENGTH -/
abbrev LENGTH {α : Type} (l : List α) : Nat := l.length
/- HOL4: list$MAP -/
abbrev MAP {α β : Type} (f : α → β) (l : List α) : List β := l.map f
/- HOL4: list$MEM (overload of x IN LIST_TO_SET l) -/
abbrev MEM {α : Type} (x : α) (l : List α) : Prop := x ∈ l
/- HOL4: list$FILTER: FILTER P [] = [] /\ FILTER P (h::t) = if P h then h::FILTER P t else FILTER P t -/
def FILTER {α : Type} (P : α → Prop) : List α → List α
  | [] => []
  | h :: t => if P h then h :: FILTER P t else FILTER P t
/- HOL4: list$FOLDR -/
abbrev FOLDR {α β : Type} (f : α → β → β) (e : β) (l : List α) : β := l.foldr f e
/- HOL4: list$FOLDL -/
abbrev FOLDL {α β : Type} (f : β → α → β) (e : β) (l : List α) : β := l.foldl f e
/- HOL4: list$EVERY: EVERY P [] = T /\ EVERY P (h::t) = P h /\ EVERY P t -/
def EVERY {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | h :: t => P h ∧ EVERY P t
/- HOL4: list$EXISTS: EXISTS P [] = F /\ EXISTS P (h::t) = P h \/ EXISTS P t -/
def EXISTS {α : Type} (P : α → Prop) : List α → Prop
  | [] => False
  | h :: t => P h ∨ EXISTS P t
/- HOL4: list$EL: EL 0 l = HD l /\ EL (SUC n) l = EL n (TL l) -/
def EL {α : Type} [Nonempty α] : Nat → List α → α
  | 0, l => HD l
  | n + 1, l => EL n (TL l)
/- HOL4: list$MAP2: MAP2 f (h1::t1) (h2::t2) = f h1 h2::MAP2 f t1 t2 /\ MAP2 f x y = [] -/
def MAP2 {α β γ : Type} (f : α → β → γ) : List α → List β → List γ
  | h1 :: t1, h2 :: t2 => f h1 h2 :: MAP2 f t1 t2
  | _, _ => []
/- HOL4: list$MAP3 -/
def MAP3 {α β γ δ : Type} (f : α → β → γ → δ) : List α → List β → List γ → List δ
  | h1 :: t1, h2 :: t2, h3 :: t3 => f h1 h2 h3 :: MAP3 f t1 t2 t3
  | _, _, _ => []
/- HOL4: list$mapPartial -/
def mapPartial {α β : Type} (f : α → Option β) : List α → List β
  | [] => []
  | x :: xs => match f x with
    | none => mapPartial f xs
    | some y => y :: mapPartial f xs
/- HOL4: list$INDEX_FIND: INDEX_FIND i P [] = NONE /\
     INDEX_FIND i P (h::t) = if P h then SOME (i,h) else INDEX_FIND (SUC i) P t -/
def INDEX_FIND {α : Type} (i : Nat) (P : α → Prop) : List α → Option (Nat × α)
  | [] => none
  | h :: t => if P h then some (i, h) else INDEX_FIND (i + 1) P t
/- HOL4: list$FIND: FIND P = OPTION_MAP SND o INDEX_FIND 0 P -/
def FIND {α : Type} (P : α → Prop) (l : List α) : Option α := OPTION_MAP Prod.snd (INDEX_FIND 0 P l)
/- HOL4: list$INDEX_OF: INDEX_OF x = OPTION_MAP FST o INDEX_FIND 0 ($= x) -/
def INDEX_OF {α : Type} (x : α) (l : List α) : Option Nat :=
  OPTION_MAP Prod.fst (INDEX_FIND 0 (fun y => x = y) l)
/- HOL4: list$ZIP (curried in HOL4 on a pair): ZIP ([],l2) = [] /\ ZIP (l1,[]) = [] /\
     ZIP (x1::l1, x2::l2) = (x1,x2)::ZIP (l1,l2) -/
def ZIP {α β : Type} : List α × List β → List (α × β)
  | (x1 :: l1, x2 :: l2) => (x1, x2) :: ZIP (l1, l2)
  | _ => []
/- HOL4: list$UNZIP -/
def UNZIP {α β : Type} : List (α × β) → List α × List β
  | [] => ([], [])
  | x :: l => (x.1 :: (UNZIP l).1, x.2 :: (UNZIP l).2)
/- HOL4: list$REVERSE: REVERSE [] = [] /\ REVERSE (h::t) = REVERSE t ++ [h] -/
abbrev REVERSE {α : Type} (l : List α) : List α := l.reverse
/-- Unspecified value of `LAST []`. -/
opaque LAST_nil {α : Type} [Nonempty α] : α
/- HOL4: list$LAST: LAST (h::t) = if t = [] then h else LAST t -/
def LAST {α : Type} [Nonempty α] : List α → α
  | [] => LAST_nil
  | [h] => h
  | _ :: h :: t => LAST (h :: t)
/- HOL4: list$FRONT: FRONT [] = [] /\ FRONT (h::t) = if t = [] then [] else h :: FRONT t -/
def FRONT {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | h :: h' :: t => h :: FRONT (h' :: t)
/- HOL4: list$TAKE: TAKE n [] = [] /\ TAKE n (x::xs) = if n = 0 then [] else x :: TAKE (n - 1) xs -/
abbrev TAKE {α : Type} (n : Nat) (l : List α) : List α := l.take n
/- HOL4: list$DROP: DROP n [] = [] /\ DROP n (x::xs) = if n = 0 then x::xs else DROP (n - 1) xs -/
abbrev DROP {α : Type} (n : Nat) (l : List α) : List α := l.drop n
/- HOL4: list$FOLDL2 -/
def FOLDL2 {α β γ : Type} (f : α → β → γ → α) : α → List β → List γ → α
  | a, b :: bs, c :: cs => FOLDL2 f (f a b c) bs cs
  | a, _, _ => a
/- HOL4: list$ALL_DISTINCT: ALL_DISTINCT [] = T /\ ALL_DISTINCT (h::t) = ~MEM h t /\ ALL_DISTINCT t -/
def ALL_DISTINCT {α : Type} : List α → Prop
  | [] => True
  | h :: t => ¬ (h ∈ t) ∧ ALL_DISTINCT t
/- HOL4: list$LIST_REL (also EVERY2):
     LIST_REL R [] [] /\ (LIST_REL R (h1::t1) (h2::t2) <=> R h1 h2 /\ LIST_REL R t1 t2),
     false on lists of different length -/
def LIST_REL {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | h1 :: t1, h2 :: t2 => R h1 h2 ∧ LIST_REL R t1 t2
  | _, _ => False
/- HOL4: list$EVERY2 (overload of LIST_REL) -/
abbrev EVERY2 {α β : Type} (R : α → β → Prop) (l1 : List α) (l2 : List β) : Prop := LIST_REL R l1 l2
/- HOL4: list$LRC: LRC R [] x y = (x = y) /\ LRC R (h::t) x y = (x = h /\ ?z. R x z /\ LRC R t z y) -/
def LRC {α : Type} (R : α → α → Prop) : List α → α → α → Prop
  | [], x, y => x = y
  | h :: t, x, y => x = h ∧ ∃ z, R x z ∧ LRC R t z y
/- HOL4: list$isPREFIX (written <<= or ≼):
     isPREFIX [] l = T /\ isPREFIX (h::t) l = case l of [] => F | h'::t' => h = h' /\ isPREFIX t t' -/
def isPREFIX {α : Type} : List α → List α → Prop
  | [], _ => True
  | _ :: _, [] => False
  | h :: t, h' :: t' => h = h' ∧ isPREFIX t t'
/- HOL4: rich_list$IS_PREFIX (overload: IS_PREFIX x y = isPREFIX y x) -/
abbrev IS_PREFIX {α : Type} (x y : List α) : Prop := isPREFIX y x
/- HOL4: list$SNOC: SNOC x [] = [x] /\ SNOC x (x'::l) = x'::SNOC x l -/
def SNOC {α : Type} (x : α) : List α → List α
  | [] => [x]
  | x' :: l => x' :: SNOC x l
/- HOL4: list$GENLIST: GENLIST f 0 = [] /\ GENLIST f (SUC n) = SNOC (f n) (GENLIST f n) -/
def GENLIST {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => SNOC (f n) (GENLIST f n)
/- HOL4: list$REV: REV [] acc = acc /\ REV (h::t) acc = REV t (h::acc) -/
def REV {α : Type} : List α → List α → List α
  | [], acc => acc
  | h :: t, acc => REV t (h :: acc)
/- HOL4: list$LUPDATE (written l⟦n ↦ e⟧):
     LUPDATE e n [] = [] /\ LUPDATE e n (x::l) = if n = 0 then e :: l else x :: LUPDATE e (PRE n) l -/
def LUPDATE {α : Type} (e : α) : Nat → List α → List α
  | _, [] => []
  | 0, _ :: l => e :: l
  | n + 1, x :: l => x :: LUPDATE e n l
/- HOL4: list$LIST_BIND: LIST_BIND l f = FLAT (MAP f l) -/
def LIST_BIND {α β : Type} (l : List α) (f : α → List β) : List β := FLAT (l.map f)
/- HOL4: list$LLEX -/
def LLEX {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | [], l2 => l2 ≠ []
  | _ :: _, [] => False
  | h1 :: t1, h2 :: t2 => if R h1 h2 then True else if h1 = h2 then LLEX R t1 t2 else False
/- HOL4: list$nub: nub [] = [] /\ nub (x::l) = if MEM x l then nub l else x :: nub l -/
def nub {α : Type} : List α → List α
  | [] => []
  | x :: l => if x ∈ l then nub l else x :: nub l
/- HOL4: list$dropWhile -/
def dropWhile {α : Type} (P : α → Prop) : List α → List α
  | [] => []
  | h :: t => if P h then dropWhile P t else h :: t
/- HOL4: list$OPT_MMAP: OPT_MMAP f [] = SOME [] /\
     OPT_MMAP f (h0::t0) = OPTION_BIND (f h0) (\h. OPTION_BIND (OPT_MMAP f t0) (\t. SOME (h::t))) -/
def OPT_MMAP {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | h0 :: t0 => OPTION_BIND (f h0) (fun h => OPTION_BIND (OPT_MMAP f t0) (fun t => some (h :: t)))
/- HOL4: list$oHD: oHD l = case l of [] => NONE | h::_ => SOME h -/
def oHD {α : Type} : List α → Option α
  | [] => none
  | h :: _ => some h
/- HOL4: list$oEL: oEL n [] = NONE /\ oEL n (x::xs) = if n = 0 then SOME x else oEL (n - 1) xs -/
def oEL {α : Type} : Nat → List α → Option α
  | _, [] => none
  | 0, x :: _ => some x
  | n + 1, _ :: xs => oEL n xs
/- HOL4: list$list_CASE -/
def list_CASE {α β : Type} (l : List α) (n : β) (c : α → List α → β) : β :=
  match l with | [] => n | h :: t => c h t
/- HOL4: list$list_size: list_size f [] = 0 /\ list_size f (x::xs) = 1 + f x + list_size f xs -/
def list_size {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => 1 + f x + list_size f xs

/-! rich_list -/

/- HOL4: rich_list$REPLICATE: REPLICATE 0 x = [] /\ REPLICATE (SUC n) x = x :: REPLICATE n x -/
def REPLICATE {α : Type} : Nat → α → List α
  | 0, _ => []
  | n + 1, x => x :: REPLICATE n x
/- HOL4: rich_list$SPLITP:
     SPLITP P [] = ([],[]) /\
     SPLITP P (x::l) = if P x then ([], x::l) else (x :: FST (SPLITP P l), SND (SPLITP P l)) -/
def SPLITP {α : Type} (P : α → Prop) : List α → List α × List α
  | [] => ([], [])
  | x :: l => if P x then ([], x :: l) else (x :: (SPLITP P l).1, (SPLITP P l).2)
/- HOL4: rich_list$SPLITL: SPLITL P = SPLITP ((~) o P) -/
def SPLITL {α : Type} (P : α → Prop) (l : List α) : List α × List α := SPLITP (fun x => ¬ P x) l
/- HOL4: rich_list$SPLITR -/
def SPLITR {α : Type} (P : α → Prop) (l : List α) : List α × List α :=
  let ab := SPLITP (fun x => ¬ P x) l.reverse
  (ab.2.reverse, ab.1.reverse)
/-- Unspecified value of `SEG (SUC m) k []`. -/
opaque SEG_unspec {α : Type} : Nat → Nat → List α
/- HOL4: rich_list$SEG (a specification):
     SEG 0 k l = [] /\ SEG (SUC m) 0 (x::l) = x :: SEG m 0 l /\
     SEG (SUC m) (SUC k) (x::l) = SEG (SUC m) k l     (SEG (SUC m) k [] is unspecified) -/
def SEG {α : Type} : Nat → Nat → List α → List α
  | 0, _, _ => []
  | m + 1, 0, x :: l => x :: SEG m 0 l
  | m + 1, k + 1, _ :: l => SEG (m + 1) k l
  | m + 1, k, [] => SEG_unspec m k
/- HOL4: rich_list$COUNT_LIST: COUNT_LIST 0 = [] /\ COUNT_LIST (SUC n) = 0::MAP SUC (COUNT_LIST n) -/
def COUNT_LIST : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: (COUNT_LIST n).map Nat.succ
/- HOL4: rich_list$LASTN: LASTN n xs = REVERSE (TAKE n (REVERSE xs)) -/
def LASTN {α : Type} (n : Nat) (xs : List α) : List α := (xs.reverse.take n).reverse
/- HOL4: rich_list$BUTLASTN: BUTLASTN n xs = REVERSE (DROP n (REVERSE xs)) -/
def BUTLASTN {α : Type} (n : Nat) (xs : List α) : List α := (xs.reverse.drop n).reverse
/- HOL4: rich_list$MAX_LIST: MAX_LIST [] = 0 /\ MAX_LIST (h::t) = MAX h (MAX_LIST t) -/
def MAX_LIST : List Nat → Nat
  | [] => 0
  | h :: t => MAX h (MAX_LIST t)
/- HOL4: rich_list$PREFIX: PREFIX P l = FST (SPLITP ($~ o P) l) -/
def PREFIX {α : Type} (P : α → Prop) (l : List α) : List α := (SPLITP (fun x => ¬ P x) l).1
/- HOL4: rich_list$ELL: ELL 0 l = LAST l /\ ELL (SUC n) l = ELL n (FRONT l) -/
def ELL {α : Type} [Nonempty α] : Nat → List α → α
  | 0, l => LAST l
  | n + 1, l => ELL n (FRONT l)

/-! indexedLists -/

/- HOL4: indexedLists$MAPi: MAPi f [] = [] /\ MAPi f (h::t) = f 0 h :: MAPi (f o SUC) t -/
def MAPi {α β : Type} (f : Nat → α → β) : List α → List β
  | [] => []
  | h :: t => f 0 h :: MAPi (fun n => f (n + 1)) t
/- HOL4: indexedLists$FOLDRi: FOLDRi f a [] = a /\ FOLDRi f a (h::t) = f 0 h (FOLDRi (f o SUC) a t) -/
def FOLDRi {α β : Type} (f : Nat → α → β → β) (a : β) : List α → β
  | [] => a
  | h :: t => f 0 h (FOLDRi (fun n => f (n + 1)) a t)
/- HOL4: indexedLists$findi: findi x [] = 0 /\ findi x (h::t) = if x = h then 0 else 1 + findi x t -/
def findi {α : Type} (x : α) : List α → Nat
  | [] => 0
  | h :: t => if x = h then 0 else 1 + findi x t
/- HOL4: indexedLists$delN -/
def delN {α : Type} : Nat → List α → List α
  | _, [] => []
  | i, h :: t => if i = 0 then t else h :: delN (i - 1) t

/-! sorting -/

/- HOL4: sorting$PERM: PERM L1 L2 = !x. FILTER ($= x) L1 = FILTER ($= x) L2 -/
def PERM {α : Type} (L1 L2 : List α) : Prop := ∀ x, FILTER (fun y => x = y) L1 = FILTER (fun y => x = y) L2
/- HOL4: sorting$SORTED: SORTED R [] = T /\ SORTED R [x] = T /\ SORTED R (x::y::rst) = R x y /\ SORTED R (y::rst) -/
def SORTED {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rst => R x y ∧ SORTED R (y :: rst)
/- HOL4: sorting$SORTS: SORTS f R = !l. PERM l (f R l) /\ SORTED R (f R l) -/
def SORTS {α : Type} (f : (α → α → Prop) → List α → List α) (R : α → α → Prop) : Prop :=
  ∀ l, PERM l (f R l) ∧ SORTED R (f R l)
/- HOL4: sorting$PART -/
def PART {α : Type} (P : α → Prop) : List α → List α → List α → List α × List α
  | [], l1, l2 => (l1, l2)
  | h :: rst, l1, l2 => if P h then PART P rst (h :: l1) l2 else PART P rst l1 (h :: l2)
/- HOL4: sorting$PARTITION: PARTITION P l = PART P l [] [] -/
def PARTITION {α : Type} (P : α → Prop) (l : List α) : List α × List α := PART P l [] []

/-! mergesort -/

/- HOL4: mergesort$sort2 -/
def sort2 {α : Type} (R : α → α → Prop) (x y : α) : List α := if R x y then [x, y] else [y, x]
/- HOL4: mergesort$sort3 -/
def sort3 {α : Type} (R : α → α → Prop) (x y z : α) : List α :=
  if R x y then
    (if R y z then [x, y, z] else if R x z then [x, z, y] else [z, x, y])
  else if R y z then
    (if R x z then [y, x, z] else [y, z, x])
  else [z, y, x]
/- HOL4: mergesort$merge -/
def merge {α : Type} (R : α → α → Prop) : List α → List α → List α
  | [], [] => []
  | l, [] => l
  | [], l => l
  | x :: l1, y :: l2 => if R x y then x :: merge R l1 (y :: l2) else y :: merge R (x :: l1) l2
/- HOL4: mergesort$sort2_tail -/
def sort2_tail {α : Type} (neg : Prop) (R : α → α → Prop) (x y : α) : List α :=
  if R x y ≠ neg then [x, y] else [y, x]
/- HOL4: mergesort$sort3_tail -/
def sort3_tail {α : Type} (neg : Prop) (R : α → α → Prop) (x y z : α) : List α :=
  if R x y ≠ neg then
    (if R y z ≠ neg then [x, y, z] else if R x z ≠ neg then [x, z, y] else [z, x, y])
  else if R y z ≠ neg then
    (if R x z ≠ neg then [y, x, z] else [y, z, x])
  else [z, y, x]
/- HOL4: mergesort$merge_tail -/
def merge_tail {α : Type} (negate : Prop) (R : α → α → Prop) : List α → List α → List α → List α
  | [], [], acc => acc
  | l, [], acc => REV l acc
  | [], l, acc => REV l acc
  | x :: l1, y :: l2, acc =>
    if R x y ≠ negate then merge_tail negate R l1 (y :: l2) (x :: acc)
    else merge_tail negate R (x :: l1) l2 (y :: acc)
/- HOL4: mergesort$mergesortN_tail (see the HOL4 source; the general clause applies to n ≥ 4) -/
def mergesortN_tail {α : Type} (negate : Prop) (R : α → α → Prop) (n : Nat) (l : List α) : List α :=
  match n, l with
  | 0, _ => []
  | 1, x :: _ => [x]
  | 1, [] => []
  | 2, x :: y :: _ => sort2_tail negate R x y
  | 2, [x] => [x]
  | 2, [] => []
  | 3, x :: y :: z :: _ => sort3_tail negate R x y z
  | 3, [x, y] => sort2_tail negate R x y
  | 3, [x] => [x]
  | 3, [] => []
  | n + 4, l =>
    let len1 := DIV2 (n + 4)
    merge_tail (¬ negate) R (mergesortN_tail (¬ negate) R (DIV2 (n + 4)) l)
      (mergesortN_tail (¬ negate) R (n + 4 - len1) (l.drop len1)) []
termination_by n
decreasing_by all_goals (simp only [DIV2]; omega)
/- HOL4: mergesort$mergesort_tail: mergesort_tail R l = mergesortN_tail F R (LENGTH l) l -/
def mergesort_tail {α : Type} (R : α → α → Prop) (l : List α) : List α := mergesortN_tail False R l.length l
/- HOL4: mergesort$mergesortN -/
def mergesortN {α : Type} (R : α → α → Prop) (n : Nat) (l : List α) : List α :=
  match n, l with
  | 0, _ => []
  | 1, x :: _ => [x]
  | 1, [] => []
  | 2, x :: y :: _ => sort2 R x y
  | 2, [x] => [x]
  | 2, [] => []
  | 3, x :: y :: z :: _ => sort3 R x y z
  | 3, [x, y] => sort2 R x y
  | 3, [x] => [x]
  | 3, [] => []
  | n + 4, l =>
    let len1 := DIV2 (n + 4)
    merge R (mergesortN R (DIV2 (n + 4)) l) (mergesortN R (n + 4 - len1) (l.drop len1))
termination_by n
decreasing_by all_goals (simp only [DIV2]; omega)
/- HOL4: mergesort$mergesort: mergesort R l = mergesortN R (LENGTH l) l -/
def mergesort {α : Type} (R : α → α → Prop) (l : List α) : List α := mergesortN R l.length l

end HOL

/-! Termination support (not HOL4 constants): these let well-founded recursion through
    `EVERY`, `EXISTS`, `MAP` and `OPT_MMAP` see list membership, as Lean does for `List.map`. -/
namespace Aux
open HOL

@[wf_preprocess] theorem EVERY_wfParam {α : Type} {xs : List α} {P : α → Prop} :
    EVERY P (wfParam xs) = EVERY P xs.attach.unattach := by simp [wfParam]
@[wf_preprocess] theorem EVERY_unattach {α : Type} {Q : α → Prop} {xs : List (Subtype Q)} {P : α → Prop} :
    EVERY P xs.unattach =
      EVERY (fun ⟨x, h⟩ => binderNameHint x P <| binderNameHint h () <| P (wfParam x)) xs := by
  induction xs with
  | nil => simp [EVERY, List.unattach]
  | cons a l ih => simp [EVERY, wfParam, ih]
@[wf_preprocess] theorem EXISTS_wfParam {α : Type} {xs : List α} {P : α → Prop} :
    EXISTS P (wfParam xs) = EXISTS P xs.attach.unattach := by simp [wfParam]
@[wf_preprocess] theorem EXISTS_unattach {α : Type} {Q : α → Prop} {xs : List (Subtype Q)} {P : α → Prop} :
    EXISTS P xs.unattach =
      EXISTS (fun ⟨x, h⟩ => binderNameHint x P <| binderNameHint h () <| P (wfParam x)) xs := by
  induction xs with
  | nil => simp [EXISTS, List.unattach]
  | cons a l ih => simp [EXISTS, wfParam, ih]
@[wf_preprocess] theorem MAP_wfParam {α β : Type} {xs : List α} {f : α → β} :
    MAP f (wfParam xs) = MAP f xs.attach.unattach := by simp [wfParam]
@[wf_preprocess] theorem MAP_unattach {α β : Type} {Q : α → Prop} {xs : List (Subtype Q)} {f : α → β} :
    MAP f xs.unattach =
      MAP (fun ⟨x, h⟩ => binderNameHint x f <| binderNameHint h () <| f (wfParam x)) xs := by
  simp [MAP, wfParam]
@[wf_preprocess] theorem OPT_MMAP_wfParam {α β : Type} {xs : List α} {f : α → Option β} :
    OPT_MMAP f (wfParam xs) = OPT_MMAP f xs.attach.unattach := by simp [wfParam]
@[wf_preprocess] theorem OPT_MMAP_unattach {α β : Type} {Q : α → Prop} {xs : List (Subtype Q)}
    {f : α → Option β} :
    OPT_MMAP f xs.unattach =
      OPT_MMAP (fun ⟨x, h⟩ => binderNameHint x f <| binderNameHint h () <| f (wfParam x)) xs := by
  induction xs with
  | nil => simp [OPT_MMAP, List.unattach]
  | cons a l ih => simp [OPT_MMAP, wfParam, ih]

theorem sizeOf_lt_of_mem_fst {α β : Type} [SizeOf α] [SizeOf β] {p : α × β} {l : List (α × β)}
    (h : p ∈ l) : sizeOf p.1 < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; cases p; simp at *; omega
theorem sizeOf_lt_of_mem_snd {α β : Type} [SizeOf α] [SizeOf β] {p : α × β} {l : List (α × β)}
    (h : p ∈ l) : sizeOf p.2 < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; cases p; simp at *; omega
theorem sizeOf_lt_of_mem_snd_snd {α β γ : Type} [SizeOf α] [SizeOf β] [SizeOf γ] {p : α × β × γ}
    {l : List (α × β × γ)} (h : p ∈ l) : sizeOf p.2.2 < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; obtain ⟨a, b, c⟩ := p; simp at *; omega
theorem sizeOf_lt_of_mem_snd_fst {α β γ : Type} [SizeOf α] [SizeOf β] [SizeOf γ] {p : α × β × γ}
    {l : List (α × β × γ)} (h : p ∈ l) : sizeOf p.2.1 < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; obtain ⟨a, b, c⟩ := p; simp at *; omega

/-- Decreasing tactic for recursion through lists of (pairs or triples of) subterms. -/
macro "hol_decr" : tactic => `(tactic| (
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
    | (have := Aux.sizeOf_lt_of_mem_snd ‹_ ∈ _›; omega)
    | (have := Aux.sizeOf_lt_of_mem_fst ‹_ ∈ _›; omega)
    | (have := Aux.sizeOf_lt_of_mem_snd_snd ‹_ ∈ _›; omega)
    | (have := Aux.sizeOf_lt_of_mem_snd_fst ‹_ ∈ _›; omega)))

end Aux

end
