import CakeML.Prelude.M21LibraryB
import CakeML.Prelude.SptClosure

/-! Constants of HOL4 theories outside CakeML that milestone 23 uses first. Written by a program and compared with HOL4 by the kernel. -/
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace integer
open HOL

/- HOL4: ∀i j. ediv i j = if 0 < j then i / j else -(i / -j) -/
def ediv (i : Int) (j : Int) : Int := if int_of_num 0 < j then int_div i j else -int_div i (-j)

/- HOL4: ∀i j. emod i j = i % ABS j -/
def emod (i : Int) (j : Int) : Int := int_mod i (ABS j)

end integer


namespace list
open HOL

/- HOL4: (∀R l2. SHORTLEX R [] l2 ⇔ l2 ≠ []) ∧
  ∀R h1 t1 l2.
    SHORTLEX R (h1::t1) l2 ⇔
    case l2 of
      [] => F
    | h2::t2 =>
      if LENGTH t1 < LENGTH t2 then T
      else if LENGTH t1 = LENGTH t2 then if R h1 h2 then T else if h1 = h2 then SHORTLEX R t1 t2 else F
      else F -/
def SHORTLEX {α : Type} : (α → α → Prop) → List α → List α → Prop
  | R, [], l2 => ¬l2 = []
  | R, h1 :: t1, l2 =>
    match l2 with
    | [] => False
    | h2 :: t2 =>
      if LENGTH t1 < LENGTH t2 then True
      else if LENGTH t1 = LENGTH t2 then if R h1 h2 then True else if h1 = h2 then SHORTLEX R t1 t2 else False else False

end list


namespace topological_sort
open HOL
open spt_closure (closure_spt)
open sptree (fromAList insert lookup map)

/- HOL4: (∀b. isEmpty (to_nums b [])) ∧
  ∀b x xs. to_nums b (x::xs) = case ALOOKUP b x of NONE => to_nums b xs | SOME n => insert n () (to_nums b xs) -/
def to_nums {α : Type} : List (α × Nat) → List α → spt Unit
  | b, [] => LN
  | b, x :: xs =>
    match ALOOKUP b x with
    | none => to_nums b xs
    | some n => sptree.insert n () (to_nums b xs)

/- HOL4: ∀n m reach. needs n m reach ⇔ case lookup n reach of NONE => F | SOME s => IS_SOME (lookup m s) -/
def needs (n : Nat) (m : Nat) (reach : spt (spt Unit)) : Prop :=
  match lookup n reach with
  | none => False
  | some s => IS_SOME (lookup m s)

/- HOL4: (∀reach n acc. partition n [] reach acc = acc) ∧
  ∀zs ys xs reach n ks k.
    partition n (k::ks) reach (xs,ys,zs) =
    if needs k n reach then
      if needs n k reach then partition n ks reach (xs,k::ys,zs) else partition n ks reach (xs,ys,k::zs)
    else partition n ks reach (k::xs,ys,zs) -/
def partition : Nat → List Nat → spt (spt Unit) → List Nat × List Nat × List Nat → List Nat × List Nat × List Nat
  | n, [], reach, acc => acc
  | n, k :: ks, reach, (xs, ys, zs) =>
    if needs k n reach then
      if needs n k reach then partition n ks reach (xs, k :: ys, zs) else partition n ks reach (xs, ys, k :: zs)
    else partition n ks reach (k :: xs, ys, zs)

/- HOL4: (∀reach acc. top_sort_aux [] reach acc = acc) ∧
  ∀reach ns n acc.
    top_sort_aux (n::ns) reach acc =
    (let (xs,ys,zs) = partition n ns reach ([],[],[]) in top_sort_aux xs reach ((n::ys)::top_sort_aux zs reach acc)) -/
theorem Aux.partition_length (n : Nat) (ks : List Nat) (reach : spt (spt Unit)) : ∀ acc : List Nat × List Nat × List Nat,
    (partition n ks reach acc).1.length + (partition n ks reach acc).2.1.length + (partition n ks reach acc).2.2.length
      = ks.length + (acc.1.length + acc.2.1.length + acc.2.2.length) := by
  induction ks with
  | nil => intro acc; simp [partition]
  | cons k ks ih =>
    rintro ⟨xs, ys, zs⟩
    unfold partition
    repeat' split
    all_goals (rw [ih]; simp only [List.length_cons]; omega)
@[wf_preprocess] theorem Aux.pm_triple {γ : Type} (p : List Nat × List Nat × List Nat) (f : List Nat → List Nat → List Nat → γ) :
    (match p with | (a, (b, c)) => f a b c) = f p.1 p.2.1 p.2.2 := rfl
def top_sort_aux : List Nat → spt (spt Unit) → List (List Nat) → List (List Nat)
  | [], reach, acc => acc
  | n :: ns, reach, acc =>
    let (xs, (ys, zs)) := partition n ns reach ([], [], []);
    top_sort_aux xs reach ((n :: ys) :: top_sort_aux zs reach acc)
  termination_by l _ _ => l.length
  decreasing_by
    all_goals
      have := Aux.partition_length n ns reach ([], [], [])
      simp only [List.length_nil, List.length_cons] at *
      omega

/- HOL4: ∀nexts. trans_clos nexts = map (λx. closure_spt x nexts) nexts -/
def trans_clos (nexts : spt (spt Unit)) : spt (spt Unit) := map (fun x => closure_spt x nexts) nexts

/- HOL4: ∀let_bindings.
    top_sort let_bindings =
    (let
       roots = MAP FST let_bindings;
       nexts = fromAList let_bindings;
       reach = trans_clos nexts
     in
       top_sort_aux roots reach []) -/
def top_sort (let_bindings : List (Nat × spt Unit)) : List (List Nat) :=
  let roots := MAP Prod.fst let_bindings;
  let nexts := fromAList let_bindings;
  let reach := trans_clos nexts;
  top_sort_aux roots reach []

/- HOL4: ∀lets.
    top_sort_any lets =
    if NULL lets then []
    else
      (let
         names = MAP FST lets;
         to_num = MAPi (λi n. (n,i)) names;
         from_num = fromAList (MAPi (λi n. (i,n)) names);
         nesting = top_sort (MAPi (λi (n,ns). (i,to_nums to_num ns)) lets)
       in
         MAP (MAP (λn. case lookup n from_num of NONE => HD names | SOME m => m)) nesting) -/
def top_sort_any {α : Type} [Nonempty α] (lets : List (α × List α)) : List (List α) :=
  if NULL lets then []
  else
    let names := MAP Prod.fst lets;
    let to_num := MAPi (fun i n => (n, i)) names;
    let from_num := fromAList (MAPi (fun i n => (i, n)) names);
    let nesting := top_sort (MAPi (fun i (_, ns) => (i, to_nums to_num ns)) lets);
    MAP
      (MAP fun n =>
        match lookup n from_num with
        | none => HD names
        | some m => m)
      nesting

end topological_sort
