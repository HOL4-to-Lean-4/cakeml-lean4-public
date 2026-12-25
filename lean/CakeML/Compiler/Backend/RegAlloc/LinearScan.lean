import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Prelude.Translator

open Classical
noncomputable section
namespace linear_scan
open HOL ml_monadBase reg_alloc

/- HOL4:
  live_tree = Writes (num list) | Reads (num list) | Branch live_tree live_tree | Seq live_tree live_tree
-/
inductive live_tree where
  | Writes : List Nat → live_tree
  | Reads : List Nat → live_tree
  | Branch : live_tree → live_tree → live_tree
  | Seq : live_tree → live_tree → live_tree
  deriving Inhabited
export live_tree (Writes Reads Branch Seq)

/- HOL4:
  (numset_list_insert [] t = t) ∧
  (numset_list_insert (x::xs) t = numset_list_insert xs (insert x () t))
-/
def numset_list_insert : List Nat → num_set → num_set
  | [], t => t
  | x :: xs, t => numset_list_insert xs (sptree.insert x () t)
/- HOL4:
  (numset_list_insert_nottailrec [] t = t) ∧
  (numset_list_insert_nottailrec (x::xs) t = insert x () (numset_list_insert_nottailrec xs t))
-/
def numset_list_insert_nottailrec : List Nat → num_set → num_set
  | [], t => t
  | x :: xs, t => sptree.insert x () (numset_list_insert_nottailrec xs t)

/- HOL4:
  get_live_tree (reg_alloc$Delta wr rd) = Seq (Reads rd) (Writes wr) /\
  get_live_tree (reg_alloc$Set cutset) = let cutlist = MAP FST (toAList cutset) in Reads cutlist /\
  get_live_tree (reg_alloc$Branch optcutset ct1 ct2) =
    let lt1 = get_live_tree ct1 in let lt2 = get_live_tree ct2 in case optcutset of
    | SOME cutset => let cutlist = MAP FST (toAList cutset) in Seq (Reads cutlist) (Branch lt1 lt2)
    | NONE => Branch lt1 lt2 /\
  get_live_tree (reg_alloc$Seq ct1 ct2) =
    let lt2 = get_live_tree ct2 in let lt1 = get_live_tree ct1 in Seq lt1 lt2
-/
def get_live_tree : reg_alloc.clash_tree → live_tree
  | .Delta wr rd => Seq (Reads rd) (Writes wr)
  | .Set cut => Reads (MAP Prod.fst (sptree.toAList cut))
  | .Branch opt ct1 ct2 =>
      let lt1 := get_live_tree ct1
      let lt2 := get_live_tree ct2
      match opt with
      | some cut => Seq (Reads (MAP Prod.fst (sptree.toAList cut))) (Branch lt1 lt2)
      | none => Branch lt1 lt2
  | .Seq ct1 ct2 => Seq (get_live_tree ct1) (get_live_tree ct2)

/- HOL4:
  check_live_tree f (Writes l) live flive =
    (case check_partial_col f l live flive of NONE => NONE | SOME _ =>
      let livein = numset_list_delete l live in
      let flivein = numset_list_delete (MAP f l) flive in SOME (livein, flivein)) /\
  check_live_tree f (Reads l) live flive = check_partial_col f l live flive /\
  check_live_tree f (Branch lt1 lt2) live flive =
    (case check_live_tree f lt1 live flive of NONE => NONE | SOME (livein1, flivein1) =>
     case check_live_tree f lt2 live flive of NONE => NONE | SOME (livein2, flivein2) =>
     check_partial_col f (MAP FST (toAList (difference livein2 livein1))) livein1 flivein1) /\
  check_live_tree f (Seq lt1 lt2) live flive =
    (case check_live_tree f lt2 live flive of NONE => NONE | SOME (livein2, flivein2) =>
      check_live_tree f lt1 livein2 flivein2)
-/
def check_live_tree (f : Nat → Nat) : live_tree → num_set → num_set → Option (num_set × num_set)
  | .Writes l, live, flive => match reg_alloc.check_partial_col f l live flive with
      | none => none
      | some _ => some (reg_alloc.numset_list_delete l live, reg_alloc.numset_list_delete (MAP f l) flive)
  | .Reads l, live, flive => reg_alloc.check_partial_col f l live flive
  | .Branch lt1 lt2, live, flive => match check_live_tree f lt1 live flive with
      | none => none
      | some (l1, f1) => match check_live_tree f lt2 live flive with
          | none => none
          | some (l2, _) => reg_alloc.check_partial_col f
              (MAP Prod.fst (sptree.toAList (sptree.difference l2 l1))) l1 f1
  | .Seq lt1 lt2, live, flive => match check_live_tree f lt2 live flive with
      | none => none
      | some (l2, f2) => check_live_tree f lt1 l2 f2

/- HOL4:
  get_live_backward (Writes l) live = numset_list_delete l live /\
  get_live_backward (Reads l) live = numset_list_insert l live /\
  get_live_backward (Branch lt1 lt2) live =
    (let live1 = get_live_backward lt1 live in let live2 = get_live_backward lt2 live in
     numset_list_insert (MAP FST (toAList (difference live2 live1))) live1) /\
  get_live_backward (Seq lt1 lt2) live = get_live_backward lt1 (get_live_backward lt2 live)
-/
def get_live_backward : live_tree → num_set → num_set
  | .Writes l, live => reg_alloc.numset_list_delete l live
  | .Reads l, live => numset_list_insert l live
  | .Branch lt1 lt2, live =>
      let l1 := get_live_backward lt1 live
      let l2 := get_live_backward lt2 live
      numset_list_insert (MAP Prod.fst (sptree.toAList (sptree.difference l2 l1))) l1
  | .Seq lt1 lt2, live => get_live_backward lt1 (get_live_backward lt2 live)

/- HOL4:
  fix_domination lt = let live = get_live_backward lt LN in
    if live = LN then lt else Seq (Writes (MAP FST (toAList live))) lt
-/
def fix_domination (lt : live_tree) : live_tree :=
  let live := get_live_backward lt .LN
  if live = .LN then lt else Seq (Writes (MAP Prod.fst (sptree.toAList live))) lt

/- HOL4:
  numset_list_add_if [] (v:int) s P = s /\
  numset_list_add_if (x::xs) v s P =
    (case lookup x s of SOME v' =>
      if P v v' then numset_list_add_if xs v (insert x v s) P else numset_list_add_if xs v s P
    | NONE => numset_list_add_if xs v (insert x v s) P)
-/
def numset_list_add_if : List Nat → Int → spt Int → (Int → Int → Prop) → spt Int
  | [], _, s, _ => s
  | x :: xs, v, s, P => match sptree.lookup x s with
      | some v' => if P v v' then numset_list_add_if xs v (sptree.insert x v s) P
          else numset_list_add_if xs v s P
      | none => numset_list_add_if xs v (sptree.insert x v s) P
/- HOL4: numset_list_add_if_lt l (v:int) s = numset_list_add_if l v s $<= -/
def numset_list_add_if_lt (l : List Nat) (v : Int) (s : spt Int) := numset_list_add_if l v s (· ≤ ·)
/- HOL4: numset_list_add_if_gt l (v:int) s = numset_list_add_if l v s (\a b. b <= a) -/
def numset_list_add_if_gt (l : List Nat) (v : Int) (s : spt Int) := numset_list_add_if l v s (fun a b => b ≤ a)

/- HOL4:
  size_of_live_tree (Writes l) = 1:int /\ size_of_live_tree (Reads l) = 1:int /\
  size_of_live_tree (Branch lt1 lt2) = size_of_live_tree lt1 + size_of_live_tree lt2 /\
  size_of_live_tree (Seq lt1 lt2) = size_of_live_tree lt1 + size_of_live_tree lt2
-/
def size_of_live_tree : live_tree → Int
  | .Writes _ | .Reads _ => 1
  | .Branch lt1 lt2 | .Seq lt1 lt2 => size_of_live_tree lt1 + size_of_live_tree lt2

/- HOL4:
  get_intervals (Writes l) (n:int) int_beg int_end =
    (n-1, numset_list_add_if_lt l n int_beg, numset_list_add_if_gt l n int_end) /\
  get_intervals (Reads l) (n:int) int_beg int_end = (n-1, int_beg, numset_list_add_if_gt l n int_end) /\
  get_intervals (Branch lt1 lt2) (n:int) int_beg int_end =
    (let (n2, int_beg2, int_end2) = get_intervals lt2 n int_beg int_end in
     get_intervals lt1 n2 int_beg2 int_end2) /\
  get_intervals (Seq lt1 lt2) (n:int) int_beg int_end =
    (let (n2, int_beg2, int_end2) = get_intervals lt2 n int_beg int_end in
     get_intervals lt1 n2 int_beg2 int_end2)
-/
def get_intervals : live_tree → Int → spt Int → spt Int → Int × spt Int × spt Int
  | .Writes l, n, b, e => (n - 1, numset_list_add_if_lt l n b, numset_list_add_if_gt l n e)
  | .Reads l, n, b, e => (n - 1, b, numset_list_add_if_gt l n e)
  | .Branch lt1 lt2, n, b, e | .Seq lt1 lt2, n, b, e =>
      let (n2, b2, e2) := get_intervals lt2 n b e
      get_intervals lt1 n2 b2 e2

/- HOL4:
  get_intervals_withlive (Writes l) (n:int) int_beg int_end live =
    (n-1, numset_list_add_if_lt l n int_beg, numset_list_add_if_gt l n int_end) /\
  get_intervals_withlive (Reads l) (n:int) int_beg int_end live =
    (n-1, numset_list_delete l int_beg, numset_list_add_if_gt l n int_end) /\
  get_intervals_withlive (Branch lt1 lt2) (n:int) int_beg int_end live =
    (let (n2, int_beg2, int_end2) = get_intervals_withlive lt2 n int_beg int_end live in
     let (n1, int_beg1, int_end1) = get_intervals_withlive lt1 n2 (difference int_beg2 live) int_end2 live in
     (n1, difference int_beg1 (union (get_live_backward lt1 live) (get_live_backward lt2 live)), int_end1)) /\
  get_intervals_withlive (Seq lt1 lt2) (n:int) int_beg int_end live =
    (let (n2, int_beg2, int_end2) = get_intervals_withlive lt2 n int_beg int_end live in
     let (n1, int_beg1, int_end1) = get_intervals_withlive lt1 n2 int_beg2 int_end2 (get_live_backward lt2 live) in
     (n1, int_beg1, int_end1))
-/
def get_intervals_withlive : live_tree → Int → spt Int → spt Int → num_set → Int × spt Int × spt Int
  | .Writes l, n, b, e, _ => (n - 1, numset_list_add_if_lt l n b, numset_list_add_if_gt l n e)
  | .Reads l, n, b, e, _ => (n - 1, reg_alloc.numset_list_delete l b, numset_list_add_if_gt l n e)
  | .Branch lt1 lt2, n, b, e, live =>
      let (n2, b2, e2) := get_intervals_withlive lt2 n b e live
      let (n1, b1, e1) := get_intervals_withlive lt1 n2 (sptree.difference b2 live) e2 live
      (n1, sptree.difference b1 (sptree.union (get_live_backward lt1 live) (get_live_backward lt2 live)), e1)
  | .Seq lt1 lt2, n, b, e, live =>
      let (n2, b2, e2) := get_intervals_withlive lt2 n b e live
      get_intervals_withlive lt1 n2 b2 e2 (get_live_backward lt2 live)

/- HOL4:
  check_number_property (P:int -> num_set -> bool) (Writes l) n live =
    (let n_out = n-1 in let live_out = numset_list_delete l live in P n_out live_out) /\
  check_number_property P (Reads l) n live =
    (let n_out = n-1 in let live_out = numset_list_insert l live in P n_out live_out) /\
  check_number_property P (Branch lt1 lt2) n live =
    (let r2 = check_number_property P lt2 n live in
     let r1 = check_number_property P lt1 (n-size_of_live_tree lt2) live in r1 /\ r2) /\
  check_number_property P (Seq lt1 lt2) n live =
    (let r2 = check_number_property P lt2 n live in
     let r1 = check_number_property P lt1 (n-size_of_live_tree lt2) (get_live_backward lt2 live) in r1 /\ r2)
-/
def check_number_property (P : Int → num_set → Prop) : live_tree → Int → num_set → Prop
  | .Writes l, n, live => P (n - 1) (reg_alloc.numset_list_delete l live)
  | .Reads l, n, live => P (n - 1) (numset_list_insert l live)
  | .Branch lt1 lt2, n, live =>
      check_number_property P lt1 (n - size_of_live_tree lt2) live ∧ check_number_property P lt2 n live
  | .Seq lt1 lt2, n, live => check_number_property P lt1 (n - size_of_live_tree lt2)
      (get_live_backward lt2 live) ∧ check_number_property P lt2 n live

/- HOL4:
  check_number_property_strong has the same clauses as check_number_property and, on a
  Branch, additionally checks the state after both branches.
-/
def check_number_property_strong (P : Int → num_set → Prop) : live_tree → Int → num_set → Prop
  | .Writes l, n, live => P (n - 1) (reg_alloc.numset_list_delete l live)
  | .Reads l, n, live => P (n - 1) (numset_list_insert l live)
  | .Branch lt1 lt2, n, live =>
      check_number_property_strong P lt1 (n - size_of_live_tree lt2) live ∧
      check_number_property_strong P lt2 n live ∧
      P (n - size_of_live_tree (.Branch lt1 lt2)) (get_live_backward (.Branch lt1 lt2) live)
  | .Seq lt1 lt2, n, live =>
      check_number_property_strong P lt1 (n - size_of_live_tree lt2) (get_live_backward lt2 live) ∧
      check_number_property_strong P lt2 n live

/- HOL4: check_startlive_prop, with the quantified live-register condition on Writes. -/
def check_startlive_prop : live_tree → Int → spt Int → spt Int → Int → Prop
  | .Writes l, n, beg, end_, ndef =>
      ∀ r, r ∈ l → (match sptree.lookup r beg with | none => ndef | some x => x) ≤ n ∧
        ∃ v, sptree.lookup r end_ = some v ∧ n ≤ v
  | .Reads _, _, _, _, _ => True
  | .Branch lt1 lt2, n, beg, end_, ndef =>
      check_startlive_prop lt1 (n - size_of_live_tree lt2) beg end_ ndef ∧
      check_startlive_prop lt2 n beg end_ ndef
  | .Seq lt1 lt2, n, beg, end_, ndef =>
      check_startlive_prop lt1 (n - size_of_live_tree lt2) beg end_ ndef ∧
      check_startlive_prop lt2 n beg end_ ndef

/- HOL4: live_tree_registers (Writes l) = set l, and unions for Branch and Seq. -/
def live_tree_registers : live_tree → HOL.set Nat
  | .Writes l | .Reads l => HOL.LIST_TO_SET l
  | .Branch a b | .Seq a b => HOL.UNION (live_tree_registers a) (live_tree_registers b)

/- HOL4: interval_intersect (l1,r1) (l2,r2) = l1 <= r2 /\ l2 <= r1 -/
def interval_intersect (a b : Int × Int) : Prop := a.1 ≤ b.2 ∧ b.1 ≤ a.2

/- HOL4: point_inside_interval (l,r) n = l <= n /\ n <= r -/
def point_inside_interval (a : Int × Int) (n : Int) : Prop := a.1 ≤ n ∧ n ≤ a.2

/- HOL4: check_intervals f int_beg int_end = the pairwise non-overlap condition. -/
def check_intervals {α : Type} (f : Nat → α) (int_beg int_end : spt Int) : Prop :=
  ∀ r1 r2, r1 ∈ sptree.domain int_beg → r2 ∈ sptree.domain int_beg →
    interval_intersect
      (THE (sptree.lookup r1 int_beg), THE (sptree.lookup r1 int_end))
      (THE (sptree.lookup r2 int_beg), THE (sptree.lookup r2 int_end)) →
    f r1 = f r2 → r1 = r2

/- HOL4: get_intervals_ct_aux clauses for the four clash tree constructors. -/
def get_intervals_ct_aux : reg_alloc.clash_tree → Int → spt Int → spt Int → num_set →
    Int × spt Int × spt Int × num_set
  | .Delta wr rd, n, beg, end_, live =>
      (n - 2, numset_list_add_if_lt wr n beg,
        numset_list_add_if_gt rd (n - 1) (numset_list_add_if_gt wr n end_),
        numset_list_insert rd (reg_alloc.numset_list_delete wr live))
  | .Set cut, n, beg, end_, live =>
      (n - 1, beg, numset_list_add_if_gt (MAP Prod.fst (sptree.toAList cut)) n end_,
        sptree.union cut live)
  | .Branch opt ct1 ct2, n, beg, end_, live =>
      let (n2, b2, e2, l2) := get_intervals_ct_aux ct2 n beg end_ live
      let (n1, b1, e1, l1) := get_intervals_ct_aux ct1 n2 b2 e2 live
      match opt with
      | none => (n1, b1, e1, sptree.union l1 l2)
      | some cut => (n1 - 1, b1,
          numset_list_add_if_gt (MAP Prod.fst (sptree.toAList cut)) n1 e1,
          sptree.union cut (sptree.union l1 l2))
  | .Seq ct1 ct2, n, beg, end_, live =>
      let (n2, b2, e2, l2) := get_intervals_ct_aux ct2 n beg end_ live
      get_intervals_ct_aux ct1 n2 b2 e2 l2

/- HOL4: get_intervals_ct ct = finalize the live set produced by get_intervals_ct_aux. -/
def get_intervals_ct (ct : reg_alloc.clash_tree) :=
  let (n, beg, end_, live) := get_intervals_ct_aux ct 0 .LN .LN .LN
  let ls := MAP Prod.fst (sptree.toAList live)
  (n - 1, numset_list_add_if_lt ls n beg, numset_list_add_if_gt ls n end_)

/- HOL4: linear_scan_state record. -/
structure linear_scan_state where
  active : List (Int × Nat)
  colorpool : List Nat
  phyregs : num_set
  colornum : Nat
  colormax : Nat
  stacknum : Nat
  deriving Inhabited

/- HOL4: linear_scan_hidden_state record. -/
structure linear_scan_hidden_state where
  colors : List Nat
  int_beg : List Int
  int_end : List Int
  sorted_regs : List Nat
  sorted_moves : List (Nat × Nat × Nat)
  deriving Inhabited

/- HOL4: i_linear_scan_hidden_state is the replicated-array record used by define_run. -/
abbrev i_linear_scan_hidden_state :=
  (Nat × Nat) × (Nat × Int) × (Nat × Int) × (Nat × Nat) × (Nat × (Nat × Nat × Nat))

/- HOL4: ∀a0 a1 a2 a3 a4 f.
    i_linear_scan_hidden_state_CASE (i_linear_scan_hidden_state a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
def i_linear_scan_hidden_state.mk (colors : Nat × Nat) (int_beg int_end : Nat × Int)
    (sorted_regs : Nat × Nat) (sorted_moves : Nat × (Nat × Nat × Nat)) :
    i_linear_scan_hidden_state :=
  (colors, int_beg, int_end, sorted_regs, sorted_moves)

/- HOL4: state_exn = Fail string | Subscript, and the generated exception helpers. -/
abbrev state_exn := reg_alloc.state_exn

def raise_Fail {α : Type} (e : HOL.string) : M linear_scan_hidden_state α state_exn :=
  fun s => (.M_failure (state_exn.Fail e), s)
def raise_Subscript {α : Type} : M linear_scan_hidden_state α state_exn :=
  fun s => (.M_failure state_exn.Subscript, s)

/- HOL4: handle_Subscript x f = (λstate. case x state of
    (M_success y,state) => (M_success y,state)
  | (M_failure (Fail e1),state) => (M_failure (Fail e1),state)
  | (M_failure Subscript,state) => f state) -/
def handle_Subscript {α : Type} (x f : M linear_scan_hidden_state α state_exn) :
    M linear_scan_hidden_state α state_exn := fun s =>
  match x s with
  | (.M_failure .Subscript, s') => f s'
  | res => res

/- HOL4: handle_Fail x f = (λstate. case x state of
    (M_success y,state) => (M_success y,state)
  | (M_failure (Fail e1),state) => f e1 state
  | (M_failure Subscript,state) => (M_failure Subscript,state)) -/
def handle_Fail {α : Type} (x : M linear_scan_hidden_state α state_exn)
    (f : HOL.string → M linear_scan_hidden_state α state_exn) :
    M linear_scan_hidden_state α state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail e), s') => f e s'
  | res => res

def get_colors {ε : Type} : M linear_scan_hidden_state (List Nat) ε := fun s => (.M_success s.colors, s)
def set_colors {ε : Type} (x : List Nat) : M linear_scan_hidden_state Unit ε := fun s => (.M_success (), {s with colors := x})
def get_int_beg {ε : Type} : M linear_scan_hidden_state (List Int) ε := fun s => (.M_success s.int_beg, s)
def set_int_beg {ε : Type} (x : List Int) : M linear_scan_hidden_state Unit ε := fun s => (.M_success (), {s with int_beg := x})
def get_int_end {ε : Type} : M linear_scan_hidden_state (List Int) ε := fun s => (.M_success s.int_end, s)
def set_int_end {ε : Type} (x : List Int) : M linear_scan_hidden_state Unit ε := fun s => (.M_success (), {s with int_end := x})
def get_sorted_regs {ε : Type} : M linear_scan_hidden_state (List Nat) ε := fun s => (.M_success s.sorted_regs, s)
def set_sorted_regs {ε : Type} (x : List Nat) : M linear_scan_hidden_state Unit ε := fun s => (.M_success (), {s with sorted_regs := x})
def get_sorted_moves {ε : Type} : M linear_scan_hidden_state (List (Nat × Nat × Nat)) ε := fun s => (.M_success s.sorted_moves, s)
def set_sorted_moves {ε : Type} (x : List (Nat × Nat × Nat)) : M linear_scan_hidden_state Unit ε := fun s => (.M_success (), {s with sorted_moves := x})

def colors_length {ε : Type} : M linear_scan_hidden_state Nat ε := Marray_length linear_scan_hidden_state.colors
def colors_sub : Nat → M linear_scan_hidden_state Nat state_exn := Marray_sub linear_scan_hidden_state.colors state_exn.Subscript
def update_colors : Nat → Nat → M linear_scan_hidden_state Unit state_exn := Marray_update linear_scan_hidden_state.colors (fun x s => {s with colors := x}) state_exn.Subscript
def int_beg_length {ε : Type} : M linear_scan_hidden_state Nat ε := Marray_length linear_scan_hidden_state.int_beg
def int_beg_sub : Nat → M linear_scan_hidden_state Int state_exn := Marray_sub linear_scan_hidden_state.int_beg state_exn.Subscript
def update_int_beg : Nat → Int → M linear_scan_hidden_state Unit state_exn := Marray_update linear_scan_hidden_state.int_beg (fun x s => {s with int_beg := x}) state_exn.Subscript
def int_end_length {ε : Type} : M linear_scan_hidden_state Nat ε := Marray_length linear_scan_hidden_state.int_end
def int_end_sub : Nat → M linear_scan_hidden_state Int state_exn := Marray_sub linear_scan_hidden_state.int_end state_exn.Subscript
def update_int_end : Nat → Int → M linear_scan_hidden_state Unit state_exn := Marray_update linear_scan_hidden_state.int_end (fun x s => {s with int_end := x}) state_exn.Subscript
def sorted_regs_length {ε : Type} : M linear_scan_hidden_state Nat ε := Marray_length linear_scan_hidden_state.sorted_regs
def sorted_regs_sub : Nat → M linear_scan_hidden_state Nat state_exn := Marray_sub linear_scan_hidden_state.sorted_regs state_exn.Subscript
def update_sorted_regs : Nat → Nat → M linear_scan_hidden_state Unit state_exn := Marray_update linear_scan_hidden_state.sorted_regs (fun x s => {s with sorted_regs := x}) state_exn.Subscript
def sorted_moves_length {ε : Type} : M linear_scan_hidden_state Nat ε := Marray_length linear_scan_hidden_state.sorted_moves
def sorted_moves_sub : Nat → M linear_scan_hidden_state (Nat × Nat × Nat) state_exn := Marray_sub linear_scan_hidden_state.sorted_moves state_exn.Subscript
def update_sorted_moves : Nat → (Nat × Nat × Nat) → M linear_scan_hidden_state Unit state_exn := Marray_update linear_scan_hidden_state.sorted_moves (fun x s => {s with sorted_moves := x}) state_exn.Subscript

abbrev LSM (α : Type) := M linear_scan_hidden_state α state_exn
instance : Monad (fun (α : Type) => M linear_scan_hidden_state α state_exn) where
  pure := fun x => st_ex_return x
  bind := fun x f => st_ex_bind x f

/- HOL4: numset_list_add_if_lt_monad and numset_list_add_if_gt_monad. -/
def numset_list_add_if_lt_monad : List Nat → Int → LSM Unit
  | [], _ => st_ex_return ()
  | r :: rs, v => do
      let begr ← int_beg_sub r
      if 0 < begr then
        update_int_beg r v
        numset_list_add_if_lt_monad rs v
      else if v ≤ begr then
        update_int_beg r v
        numset_list_add_if_lt_monad rs v
      else numset_list_add_if_lt_monad rs v

def numset_list_add_if_gt_monad : List Nat → Int → LSM Unit
  | [], _ => st_ex_return ()
  | r :: rs, v => do
      let endv ← int_end_sub r
      if 0 < endv then
        update_int_end r v
        numset_list_add_if_gt_monad rs v
      else if endv ≤ v then
        update_int_end r v
        numset_list_add_if_gt_monad rs v
      else numset_list_add_if_gt_monad rs v

/- HOL4: monadic traversal of a clash tree for interval endpoints. -/
def get_intervals_ct_monad_aux : reg_alloc.clash_tree → Int → num_set →
    LSM (Int × num_set)
  | .Delta wr rd, n, live => do
      numset_list_add_if_lt_monad wr n
      numset_list_add_if_gt_monad wr n
      numset_list_add_if_gt_monad rd (n - 1)
      pure (n - 2, numset_list_insert rd (reg_alloc.numset_list_delete wr live))
  | .Set cut, n, live => do
      numset_list_add_if_gt_monad (MAP Prod.fst (sptree.toAList cut)) n
      pure (n - 1, sptree.union cut live)
  | .Branch opt ct1 ct2, n, live => do
      let (n2, live2) ← get_intervals_ct_monad_aux ct2 n live
      let (n1, live1) ← get_intervals_ct_monad_aux ct1 n2 live
      match opt with
      | none => pure (n1, sptree.union live1 live2)
      | some cut => do
          numset_list_add_if_gt_monad (MAP Prod.fst (sptree.toAList cut)) n1
          pure (n1 - 1, sptree.union cut (sptree.union live1 live2))
  | .Seq ct1 ct2, n, live => do
      let (n2, live2) ← get_intervals_ct_monad_aux ct2 n live
      get_intervals_ct_monad_aux ct1 n2 live2

def get_intervals_ct_monad (ct : reg_alloc.clash_tree) : LSM Int := do
  let (n, live) ← get_intervals_ct_monad_aux ct 0 .LN
  let ls := MAP Prod.fst (sptree.toAList live)
  numset_list_add_if_lt_monad ls n
  numset_list_add_if_gt_monad ls n
  pure (n - 1)

/- HOL4: remove_inactive_intervals removes expired active intervals and returns their colours. -/
def remove_inactive_intervals (beg : Int) : linear_scan_state → LSM linear_scan_state :=
  fun st =>
    match st with
    | { active := [], .. } => st_ex_return st
    | { active := (e, r) :: tail, .. } =>
        if e < beg then do
          let col ← colors_sub r
          remove_inactive_intervals beg {st with active := tail, colorpool := col :: st.colorpool}
        else st_ex_return st
termination_by st => st.active.length
decreasing_by simp_all

/- HOL4: add_active_interval inserts an interval in increasing end order. -/
def add_active_interval (v : Int × Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => [v]
  | x :: xs => if v.1 ≤ x.1 then v :: x :: xs else x :: add_active_interval v xs

def find_color_in_list : List Nat → num_set → Option (Nat × List Nat)
  | [], _ => none
  | r :: rs, forbidden =>
      if sptree.lookup r forbidden = none then some (r, rs)
      else match find_color_in_list rs forbidden with
        | none => none
        | some (col, rest) => some (col, r :: rest)

def find_color_in_colornum (st : linear_scan_state) (_ : num_set) : linear_scan_state × Option Nat :=
  if st.colormax ≤ st.colornum then (st, none)
  else ({st with colornum := st.colornum + 1}, some st.colornum)

def find_color (st : linear_scan_state) (forbidden : num_set) : linear_scan_state × Option Nat :=
  match find_color_in_list st.colorpool forbidden with
  | some (col, rest) => ({st with colorpool := rest}, some col)
  | none => find_color_in_colornum st forbidden

def spill_register (st : linear_scan_state) (reg : Nat) : LSM linear_scan_state := do
  update_colors reg st.stacknum
  pure {st with stacknum := st.stacknum + 1}

def color_register (st : linear_scan_state) (reg col : Nat) (rend : Int) : LSM linear_scan_state := do
  update_colors reg col
  if reg_alloc.is_phy_var reg then
    let st' := {st with active := add_active_interval (rend, reg) st.active}
    pure {st' with phyregs := sptree.insert col () st.phyregs}
  else pure {st with active := add_active_interval (rend, reg) st.active}

def find_last_stealable {α : Type} : List (α × Nat) → num_set → LSM (Option ((α × Nat) × List (α × Nat)))
  | [], _ => pure none
  | x :: xs, forbidden => do
      let recres ← find_last_stealable xs forbidden
      match recres with
      | some (steal, rest) => pure (some (steal, x :: rest))
      | none => do
          let xcol ← colors_sub x.2
          if ¬ reg_alloc.is_phy_var x.2 ∧ sptree.lookup xcol forbidden = none then pure (some (x, xs)) else pure none

def find_spill (st : linear_scan_state) (forbidden : num_set) (reg : Nat) (rend : Int) (force : Prop) : LSM linear_scan_state := do
  let stealable ← find_last_stealable st.active forbidden
  match stealable with
  | none => spill_register st reg
  | some ((stealend, stealreg), newactive) =>
      if force ∨ rend < stealend then do
        let stealcolor ← colors_sub stealreg
        let st' ← spill_register {st with active := newactive} stealreg
        color_register st' reg stealcolor rend
      else spill_register st reg

def linear_reg_alloc_step_aux (st : linear_scan_state) (forbidden : num_set) (preferred : List Nat)
    (reg : Nat) (rend : Int) (force : Prop) : LSM linear_scan_state :=
  let preferred_filtered := FILTER (fun c => c ∈ st.colorpool) preferred
  match find_color_in_list preferred_filtered forbidden with
  | some (col, _) => color_register {st with colorpool := FILTER (· ≠ col) st.colorpool} reg col rend
  | none => let (st', col) := find_color st forbidden
    match col with | some c => color_register st' reg c rend | none => find_spill st' forbidden reg rend force

def linear_reg_alloc_step_pass1 (forced moves : spt (List Nat))
    (st : linear_scan_state) (reg : Nat) : LSM linear_scan_state := do
  let rbeg ← int_beg_sub reg
  let rend ← int_end_sub reg
  let st' ← remove_inactive_intervals rbeg st
  if reg_alloc.is_stack_var reg then spill_register st' reg else do
    let forced_list ← st_ex_MAP colors_sub (match sptree.lookup reg forced with | none => [] | some x => x)
    let forced_forbidden := sptree.fromAList (MAP (fun c => (c, ())) forced_list)
    if reg_alloc.is_phy_var reg then
      if reg < 2 * st'.colormax then
        linear_reg_alloc_step_aux st' (sptree.union st'.phyregs forced_forbidden) [] reg rend True
      else spill_register st' reg
    else do
      let moves_preferred ← st_ex_MAP colors_sub (match sptree.lookup reg moves with | none => [] | some x => x)
      linear_reg_alloc_step_aux st' forced_forbidden moves_preferred reg rend False

def linear_reg_alloc_step_pass2 (forced moves : spt (List Nat))
    (st : linear_scan_state) (reg : Nat) : LSM linear_scan_state := do
  let rbeg ← int_beg_sub reg
  let rend ← int_end_sub reg
  let st' ← remove_inactive_intervals rbeg st
  let forced_list ← st_ex_MAP colors_sub (match sptree.lookup reg forced with | none => [] | some x => x)
  let forced_forbidden := sptree.fromAList (MAP (fun c => (c, ())) forced_list)
  let moves_preferred ← st_ex_MAP colors_sub (match sptree.lookup reg moves with | none => [] | some x => x)
  if reg_alloc.is_phy_var reg then
    linear_reg_alloc_step_aux st' (sptree.union st'.phyregs forced_forbidden) [] reg rend False
  else linear_reg_alloc_step_aux st' forced_forbidden moves_preferred reg rend False

def linear_reg_alloc_pass1_initial_state (k : Nat) : linear_scan_state :=
  { active := [], colorpool := [], colornum := 0, colormax := k, phyregs := .LN, stacknum := k }
def linear_reg_alloc_pass2_initial_state (k nreg : Nat) : linear_scan_state :=
  { active := [], colorpool := [], colornum := k, colormax := k + nreg, phyregs := .LN, stacknum := k + nreg }

def find_reg_exchange : List Nat → spt Nat → spt Nat → LSM (spt Nat × spt Nat)
  | [], exch, invexch => pure (exch, invexch)
  | r :: rs, exch, invexch => do
      let col1 ← colors_sub r
      let fcol1 := r / 2
      let col2 := match sptree.lookup fcol1 invexch with | none => fcol1 | some x => x
      let fcol2 := match sptree.lookup col1 exch with | none => col1 | some x => x
      find_reg_exchange rs (sptree.insert col1 fcol1 (sptree.insert col2 fcol2 exch))
        (sptree.insert fcol1 col1 (sptree.insert fcol2 col2 invexch))

def MAP_colors (f : Nat → Nat) : Nat → LSM Unit
  | 0 => pure ()
  | n + 1 => do
      let col ← colors_sub n
      update_colors n (f col)
      MAP_colors f n

def apply_reg_exchange (phyregs : List Nat) : LSM Unit := do
  let (exch, _) ← find_reg_exchange phyregs .LN .LN
  let col_size ← colors_length
  MAP_colors (fun c => match sptree.lookup c exch with | none => c | some x => x) col_size

/- HOL4:
  (st_ex_FOLDL f e [] = return e) /\
  (st_ex_FOLDL f e (x::xs) = do e' <- f e x; st_ex_FOLDL f e' xs od)
-/
def st_ex_FOLDL {σ α β ε : Type} (f : β → α → M σ β ε)
    (e : β) : List α → M σ β ε
  | [] => st_ex_return e
  | x :: xs => st_ex_bind (f e x) (fun e' => st_ex_FOLDL f e' xs)

/- HOL4:
  (st_ex_FILTER_good P [] = return []) /\
  (st_ex_FILTER_good P (x::xs) = do Px <- P x;
    if Px then do filter_xs <- st_ex_FILTER_good P xs; return (x::filter_xs) od
    else st_ex_FILTER_good P xs od)
-/
def st_ex_FILTER_good {σ α ε : Type} (P : α → M σ Prop ε) :
    List α → M σ (List α) ε
  | [] => st_ex_return []
  | x :: xs => st_ex_bind (P x) (fun px =>
      if px then st_ex_bind (st_ex_FILTER_good P xs) (fun ys => st_ex_return (x :: ys))
      else st_ex_FILTER_good P xs)

def edges_to_adjlist : List (Nat × Nat) → spt (List Nat) → LSM (spt (List Nat))
  | [], acc => pure acc
  | (a, b) :: es, acc =>
      if a = b then edges_to_adjlist es acc else do
        let ba ← int_beg_sub a
        let bb ← int_beg_sub b
        if ba < bb ∨ (ba = bb ∧ a ≤ b) then
          edges_to_adjlist es (sptree.insert b (a :: (match sptree.lookup b acc with | none => [] | some x => x)) acc)
        else edges_to_adjlist es (sptree.insert a (b :: (match sptree.lookup a acc with | none => [] | some x => x)) acc)

def sort_moves_rev {α : Type} (ls : List (Nat × α)) :=
  mllist.sort (fun x y => x.1 < y.1) ls

def swap_regs (i1 i2 : Nat) : LSM Unit := do
  let r1 ← sorted_regs_sub i1
  let r2 ← sorted_regs_sub i2
  update_sorted_regs i1 r2
  update_sorted_regs i2 r1

def partition_regs (l rpiv : Nat) (begrpiv : Int) (r : Nat) : LSM Nat :=
  if r ≤ l then pure l else do
    let reg ← sorted_regs_sub l
    let begreg ← int_beg_sub reg
    if begreg < begrpiv ∨ (begreg = begrpiv ∧ reg ≤ rpiv) then
      partition_regs (l + 1) rpiv begrpiv r
    else do
      swap_regs l (r - 1)
      partition_regs l rpiv begrpiv (r - 1)
termination_by r - l
decreasing_by
  simp_wf
  all_goals
    have hl : l < r := Nat.lt_of_not_ge (by omega)
    have hr1 : 1 ≤ r := by omega
    first
    | exact Nat.sub_lt_sub_left hl (by omega)
    | exact Nat.sub_lt_sub_right (Nat.le_pred_of_lt hl) (Nat.sub_lt_self (by decide) hr1)

def sort_regs (l r : Nat) : LSM Unit :=
  if r ≤ l + 1 then pure () else do
    let rpiv ← sorted_regs_sub l
    let begrpiv ← int_beg_sub rpiv
    let m ← partition_regs (l + 1) rpiv begrpiv r
    swap_regs l (m - 1)
    if m ≤ l ∨ r < m then pure () else do
      sort_regs l (m - 1)
      sort_regs m r
termination_by r - l
decreasing_by
  simp_wf
  all_goals
    have hlr : l < r := by omega
    have hlm : l < m := by omega
    first
    | exact Nat.sub_lt_sub_left hlr hlm
    | have hml : l ≤ m - 1 := Nat.le_pred_of_lt hlm
      have hmr1 : m - 1 < r := by omega
      exact Nat.sub_lt_sub_right hml hmr1

def list_to_sorted_regs : List Nat → Nat → LSM Unit
  | [], _ => pure ()
  | r :: rs, n => do
      update_sorted_regs n r
      list_to_sorted_regs rs (n + 1)

def sorted_regs_to_list (n last : Nat) : LSM (List Nat) :=
  if last ≤ n then pure [] else do
    let r ← sorted_regs_sub n
    let l ← sorted_regs_to_list (n + 1) last
    pure (r :: l)
termination_by last - n
decreasing_by
  have hnlast : n < last := by omega
  exact Nat.sub_lt_sub_left hnlast (by omega)

def swap_moves (i1 i2 : Nat) : LSM Unit := do
  let r1 ← sorted_moves_sub i1
  let r2 ← sorted_moves_sub i2
  update_sorted_moves i1 r2
  update_sorted_moves i2 r1

def partition_moves (l ppiv r : Nat) : LSM Nat :=
  if r ≤ l then pure l else do
    let move ← sorted_moves_sub l
    if move.1 < ppiv then partition_moves (l + 1) ppiv r
    else do
      swap_moves l (r - 1)
      partition_moves l ppiv (r - 1)
termination_by r - l
decreasing_by
  all_goals
    have hl : l < r := by omega
    have hr1 : 1 ≤ r := by omega
    first
    | exact Nat.sub_lt_sub_left hl (by omega)
    | exact Nat.sub_lt_sub_right (Nat.le_pred_of_lt hl) (Nat.sub_lt_self (by decide) hr1)

def sort_moves (l r : Nat) : LSM Unit :=
  if r ≤ l + 1 then pure () else do
    let piv ← sorted_moves_sub l
    let m ← partition_moves (l + 1) piv.1 r
    swap_moves l (m - 1)
    if m ≤ l ∨ r < m then pure () else do
      sort_moves l (m - 1)
      sort_moves m r
termination_by r - l
decreasing_by
  all_goals
    have hlr : l < r := by omega
    have hlm : l < m := by omega
    first
    | exact Nat.sub_lt_sub_left hlr hlm
    | have hml : l ≤ m - 1 := Nat.le_pred_of_lt hlm
      have hmr1 : m - 1 < r := by omega
      exact Nat.sub_lt_sub_right hml hmr1

def list_to_sorted_moves : List (Nat × Nat × Nat) → Nat → LSM Unit
  | [], _ => pure ()
  | r :: rs, n => do
      update_sorted_moves n r
      list_to_sorted_moves rs (n + 1)

def sorted_moves_to_list (n len : Nat) : LSM (List (Nat × Nat × Nat)) :=
  if len ≤ n then pure [] else do
    let r ← sorted_moves_sub n
    let l ← sorted_moves_to_list (n + 1) len
    pure (r :: l)
termination_by len - n
decreasing_by simp_wf; omega

/- HOL4: linear_reg_alloc_intervals k forced moves reglist_unsorted =
    the complete two-pass interval allocator pipeline -/
def linear_reg_alloc_intervals (k : Nat) (forced : List (Nat × Nat))
    (moves : List (Nat × Nat × Nat)) (reglist_unsorted : List Nat) : LSM Unit := do
  let lenreg := LENGTH reglist_unsorted
  let lenmoves := LENGTH moves
  let st_init_pass1 := linear_reg_alloc_pass1_initial_state k
  list_to_sorted_regs reglist_unsorted 0
  sort_regs 0 lenreg
  let reglist ← sorted_regs_to_list 0 lenreg
  let phyregs := FILTER reg_alloc.is_phy_var reglist
  let phyphyregs := FILTER (fun r => r < 2 * k) phyregs
  let stackphyregs := FILTER (fun r => 2 * k ≤ r) phyregs
  list_to_sorted_moves moves 0
  sort_moves 0 lenmoves
  let smoves ← sorted_moves_to_list 0 lenmoves
  let moves_adjlist ← edges_to_adjlist (MAP (fun p => (p.2.1, p.2.2)) smoves) .LN
  let forced_adjlist ← edges_to_adjlist forced .LN
  let st_end_pass1 ← st_ex_FOLDL
    (linear_reg_alloc_step_pass1 forced_adjlist moves_adjlist) st_init_pass1 reglist
  apply_reg_exchange phyphyregs
  let stacklist ← st_ex_FILTER_good (fun r => (do
    let col ← colors_sub r
    pure (reg_alloc.is_stack_var r ∨ k ≤ col) : LSM Prop)) reglist
  let st_init_pass2 := linear_reg_alloc_pass2_initial_state k (LENGTH stacklist)
  let stackset := sptree.fromAList (MAP (fun r => (r, ())) stacklist)
  let forced_adjlist' := sptree.map (fun xs => FILTER (fun r => sptree.lookup r stackset ≠ none) xs) forced_adjlist
  let moves_adjlist' := sptree.map (fun xs => FILTER (fun r => sptree.lookup r stackset ≠ none) xs) moves_adjlist
  let _st_end_pass2 ← st_ex_FOLDL
    (linear_reg_alloc_step_pass2 forced_adjlist' moves_adjlist') st_init_pass2 stacklist
  apply_reg_exchange stackphyregs

/- HOL4: extract_coloration invbij [] acc = return acc /\
    extract_coloration invbij (r::rs) acc = do col <- colors_sub r;
      extract_coloration invbij rs (insert (the 0 (lookup r invbij)) col acc) od -/
def extract_coloration (invbij : spt Nat) : List Nat → spt Nat → LSM (spt Nat)
  | [], acc => pure acc
  | r :: rs, acc => do
      let col ← colors_sub r
      extract_coloration invbij rs
        (sptree.insert ((sptree.lookup r invbij).getD 0) col acc)

/- HOL4: bijection_state = <| bij : num num_map; invbij : num num_map;
    nmax : num; nstack : num; nalloc : num |>
-/
structure bijection_state where
  bij : spt Nat
  invbij : spt Nat
  nmax : Nat
  nstack : Nat
  nalloc : Nat
  deriving Inhabited

/- HOL4: find_bijection_init = <| bij := LN; invbij := LN; nmax := 0; nstack := 3; nalloc := 1 |> -/
def find_bijection_init : bijection_state :=
  { bij := .LN, invbij := .LN, nmax := 0, nstack := 3, nalloc := 1 }

/- HOL4: find_bijection_step state r = the three-way physical, stack and allocation renaming -/
def find_bijection_step (state : bijection_state) (r : Nat) : bijection_state :=
  if sptree.lookup r state.bij ≠ none then state
  else if reg_alloc.is_phy_var r then
    { state with
      bij := sptree.insert r r state.bij
      invbij := sptree.insert r r state.invbij
      nmax := HOL.MAX r state.nmax }
  else if reg_alloc.is_stack_var r then
    { state with
      bij := sptree.insert r state.nstack state.bij
      invbij := sptree.insert state.nstack r state.invbij
      nmax := HOL.MAX state.nstack state.nmax
      nstack := state.nstack + 4 }
  else
    { state with
      bij := sptree.insert r state.nalloc state.bij
      invbij := sptree.insert state.nalloc r state.invbij
      nmax := HOL.MAX state.nalloc state.nmax
      nalloc := state.nalloc + 4 }

/- HOL4: find_bijection_clash_tree traverses every register in a clash tree -/
def find_bijection_clash_tree (state : bijection_state) : reg_alloc.clash_tree → bijection_state
  | .Delta wr rd => FOLDL find_bijection_step (FOLDL find_bijection_step state rd) wr
  | .Set cutset => sptree.foldi (fun r _ acc => find_bijection_step acc r) 0 state cutset
  | .Branch optcutset ct1 ct2 =>
      let state1 := find_bijection_clash_tree state ct1
      let state2 := find_bijection_clash_tree state1 ct2
      match optcutset with
      | none => state2
      | some cutset => sptree.foldi (fun r _ acc => find_bijection_step acc r) 0 state2 cutset
  | .Seq ct1 ct2 => find_bijection_clash_tree (find_bijection_clash_tree state ct1) ct2

/- HOL4: apply_bijection bij (interval : int num_map) =
    foldi (\r i acc. insert (the 0 (lookup r bij)) i acc) 0 LN interval -/
def apply_bijection (bij : spt Nat) (interval : spt Int) : spt Int :=
  sptree.foldi (fun r i acc => sptree.insert ((sptree.lookup r bij).getD 0) i acc)
    0 .LN interval

/- HOL4: apply_bij_on_clash_tree maps all register numbers through a bijection -/
def apply_bij_on_clash_tree (ct : reg_alloc.clash_tree) (bij : spt Nat) : reg_alloc.clash_tree :=
  match ct with
  | .Delta wr rd =>
      .Delta (MAP (fun r => (sptree.lookup r bij).getD 0) wr)
        (MAP (fun r => (sptree.lookup r bij).getD 0) rd)
  | .Set cutset =>
      .Set (sptree.foldi (fun r _ acc => sptree.insert ((sptree.lookup r bij).getD 0) () acc)
        0 .LN cutset)
  | .Branch optcutset ct1 ct2 =>
      .Branch (optcutset.map (fun cutset =>
        sptree.foldi (fun r _ acc => sptree.insert ((sptree.lookup r bij).getD 0) () acc)
          0 .LN cutset))
        (apply_bij_on_clash_tree ct1 bij) (apply_bij_on_clash_tree ct2 bij)
  | .Seq ct1 ct2 => .Seq (apply_bij_on_clash_tree ct1 bij) (apply_bij_on_clash_tree ct2 bij)

/- HOL4: run_i_linear_scan_hidden_state x state = run x on replicated array fields -/
def run_i_linear_scan_hidden_state {α ε : Type} (x : M linear_scan_hidden_state α ε)
    (state : i_linear_scan_hidden_state) : exc α ε :=
  run x
    { colors := List.replicate state.1.1 state.1.2
      int_beg := List.replicate state.2.1.1 state.2.1.2
      int_end := List.replicate state.2.2.1.1 state.2.2.1.2
      sorted_regs := List.replicate state.2.2.2.1.1 state.2.2.2.1.2
      sorted_moves := List.replicate state.2.2.2.2.1 state.2.2.2.2.2 }

/- HOL4: linear_reg_alloc_and_extract_coloration runs interval construction,
    allocation and coloration extraction in sequence -/
def linear_reg_alloc_and_extract_coloration {α : Type} (ct : reg_alloc.clash_tree) (k : Nat)
    (forced : List (Nat × Nat)) (moves : List (Nat × Nat × Nat)) (reglist_unsorted : List Nat)
    (invbij : spt Nat) (_nmax : α) : LSM (spt Nat) := do
  let _ ← get_intervals_ct_monad ct
  linear_reg_alloc_intervals k forced moves reglist_unsorted
  extract_coloration invbij reglist_unsorted .LN

/- HOL4: size_of_clash_tree gives the integer size used by the allocator clock -/
def size_of_clash_tree : reg_alloc.clash_tree → Int
  | .Delta _ _ => 2
  | .Set _ => 1
  | .Branch opt ct1 ct2 => (if opt.isSome then 1 else 0) + size_of_clash_tree ct1 + size_of_clash_tree ct2
  | .Seq ct1 ct2 => size_of_clash_tree ct1 + size_of_clash_tree ct2

/- HOL4: run_linear_reg_alloc_intervals initializes the hidden state arrays and runs the allocator -/
def run_linear_reg_alloc_intervals (ct : reg_alloc.clash_tree) (k : Nat)
    (forced : List (Nat × Nat)) (moves : List (Nat × Nat × Nat)) (reglist_unsorted : List Nat)
    (invbij : spt Nat) (nmax : Nat) : exc (spt Nat) state_exn :=
  run_i_linear_scan_hidden_state
    (linear_reg_alloc_and_extract_coloration ct k forced moves reglist_unsorted invbij nmax)
    ((nmax + 1, 0), (nmax + 1, 1), (nmax + 1, 1), (nmax + 1, 0), (LENGTH moves, (0, (0, 0))))

/- HOL4: linear_scan_reg_alloc k moves ct forced = renamed-tree linear scan allocation -/
def linear_scan_reg_alloc (k : Nat) (moves : List (Nat × Nat × Nat))
    (ct : reg_alloc.clash_tree) (forced : List (Nat × Nat)) : exc (spt Nat) state_exn :=
  let bijstate := find_bijection_clash_tree find_bijection_init ct
  let ct' := apply_bij_on_clash_tree ct bijstate.bij
  let forced' := MAP (fun p => ((sptree.lookup p.1 bijstate.bij).getD 0,
      (sptree.lookup p.2 bijstate.bij).getD 0)) forced
  let moves' := MAP (fun p => (p.1,
      (sptree.lookup p.2.1 bijstate.bij).getD 0,
      (sptree.lookup p.2.2 bijstate.bij).getD 0)) moves
  let reglist_unsorted := MAP Prod.snd (sptree.toAList bijstate.bij)
  run_linear_reg_alloc_intervals ct' k forced' moves' reglist_unsorted bijstate.invbij bijstate.nmax

/- HOL4: live_tree_CASE x f f0 f1 f2 = case x of
    Writes l => f l | Reads l => f0 l | Branch l r => f1 l r | Seq l r => f2 l r -/
def live_tree_CASE {α : Type} (x : live_tree)
    (f : List Nat → α) (f0 : List Nat → α)
    (f1 : live_tree → live_tree → α) (f2 : live_tree → live_tree → α) : α :=
  match x with
  | .Writes l => f l
  | .Reads l => f0 l
  | .Branch l r => f1 l r
  | .Seq l r => f2 l r

/- HOL4: linear_scan$live_tree_CONS -/
opaque live_tree_CONS : (List Nat ⊕ List Nat ⊕ (live_tree × live_tree) ⊕ (live_tree × live_tree)) → live_tree := fun
  | .inl l => .Writes l
  | .inr (.inl l) => .Reads l
  | .inr (.inr (.inl p)) => .Branch p.1 p.2
  | .inr (.inr (.inr p)) => .Seq p.1 p.2

/- HOL4: live_tree_size (Writes l) = 1 + list_size (λx. x) l /\
  live_tree_size (Reads l) = 1 + list_size (λx. x) l /\
  live_tree_size (Branch l r) = 1 + live_tree_size l + live_tree_size r /\
  live_tree_size (Seq l r) = 1 + live_tree_size l + live_tree_size r -/
def live_tree_size : live_tree → Nat
  | .Writes l => 1 + list_size id l
  | .Reads l => 1 + list_size id l
  | .Branch l r => 1 + (live_tree_size l + live_tree_size r)
  | .Seq l r => 1 + (live_tree_size l + live_tree_size r)

namespace Aux
abbrev linear_scan_state_fields :=
  (List (Int × Nat)) × List Nat × num_set × Nat × Nat × Nat
abbrev linear_scan_hidden_state_fields :=
  List Nat × List Int × List Int × List Nat × List (Nat × Nat × Nat)
abbrev bijection_state_fields := spt Nat × spt Nat × Nat × Nat × Nat
end Aux

/- HOL4: the representation bijection for linear_scan_state, with its two inverse laws. -/
opaque Aux.linear_scan_state_bij : HOL.Aux.DatatypeBijection Aux.linear_scan_state_fields linear_scan_state := {
  abs := fun ⟨a0, a1, a2, a3, a4, a5⟩ => ⟨a0, a1, a2, a3, a4, a5⟩
  rep := fun s => (s.active, s.colorpool, s.phyregs, s.colornum, s.colormax, s.stacknum)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro s; rcases s with ⟨a0, a1, a2, a3, a4, a5⟩; rfl
}

/- HOL4: the representation bijection for linear_scan_hidden_state, with its two inverse laws. -/
opaque Aux.linear_scan_hidden_state_bij : HOL.Aux.DatatypeBijection Aux.linear_scan_hidden_state_fields linear_scan_hidden_state := {
  abs := fun ⟨a0, a1, a2, a3, a4⟩ => ⟨a0, a1, a2, a3, a4⟩
  rep := fun s => (s.colors, s.int_beg, s.int_end, s.sorted_regs, s.sorted_moves)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro s; rcases s with ⟨a0, a1, a2, a3, a4⟩; rfl
}

/- HOL4: the representation bijection for i_linear_scan_hidden_state. -/
opaque Aux.i_linear_scan_hidden_state_bij : HOL.Aux.DatatypeBijection i_linear_scan_hidden_state i_linear_scan_hidden_state := {
  abs := id
  rep := id
  abs_rep := by intro s; rfl
  rep_abs := by intro s; rfl
}

/- HOL4: the representation bijection for bijection_state, with its two inverse laws. -/
opaque Aux.bijection_state_bij : HOL.Aux.DatatypeBijection Aux.bijection_state_fields bijection_state := {
  abs := fun ⟨a0, a1, a2, a3, a4⟩ => ⟨a0, a1, a2, a3, a4⟩
  rep := fun s => (s.bij, s.invbij, s.nmax, s.nstack, s.nalloc)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro s; rcases s with ⟨a0, a1, a2, a3, a4⟩; rfl
}

/- HOL4: linear_scan_state_ABS and linear_scan_state_REP are the datatype representation maps. -/
def linear_scan_state_ABS := Aux.linear_scan_state_bij.abs
def linear_scan_state_REP := Aux.linear_scan_state_bij.rep
abbrev linear_scan_state_CONS := linear_scan_state_ABS

/- HOL4: linear_scan_state_CASE (linear_scan_state a0 a1 a2 a3 a4 a5) f = f a0 a1 a2 a3 a4 a5 -/
def linear_scan_state_CASE {α : Type} (s : linear_scan_state)
    (f : List (Int × Nat) → List Nat → num_set → Nat → Nat → Nat → α) : α :=
  f s.active s.colorpool s.phyregs s.colornum s.colormax s.stacknum

/- HOL4: linear_scan_state_size (linear_scan_state a0 a1 a2 a3 a4 a5) =
  1 + (list_size (pair_size (λv. 0) (λx. x)) a0 +
    (list_size (λx. x) a1 + (spt_size one_size a2 + (a3 + (a4 + a5))))) -/
def linear_scan_state_size (s : linear_scan_state) : Nat :=
  1 + (list_size (pair_size (fun _ => 0) id) s.active +
    (list_size id s.colorpool + (sptree.spt_size HOL.one_size s.phyregs +
      (s.colornum + (s.colormax + s.stacknum)))))

/- HOL4: linear_scan_hidden_state_ABS and linear_scan_hidden_state_REP are the datatype representation maps. -/
def linear_scan_hidden_state_ABS := Aux.linear_scan_hidden_state_bij.abs
def linear_scan_hidden_state_REP := Aux.linear_scan_hidden_state_bij.rep
abbrev linear_scan_hidden_state_CONS := linear_scan_hidden_state_ABS

/- HOL4: linear_scan_hidden_state_CASE (linear_scan_hidden_state a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
def linear_scan_hidden_state_CASE {α : Type} (s : linear_scan_hidden_state)
    (f : List Nat → List Int → List Int → List Nat → List (Nat × Nat × Nat) → α) : α :=
  f s.colors s.int_beg s.int_end s.sorted_regs s.sorted_moves

/- HOL4: linear_scan_hidden_state_size (linear_scan_hidden_state a0 a1 a2 a3 a4) =
  1 + (list_size (λx. x) a0 + (list_size (λv. 0) a1 +
    (list_size (λv. 0) a2 + (list_size (λx. x) a3 +
      list_size (pair_size (λx. x) (pair_size (λx. x) (λx. x))) a4)))) -/
def linear_scan_hidden_state_size (s : linear_scan_hidden_state) : Nat :=
  1 + (list_size id s.colors +
    (list_size (fun _ => 0) s.int_beg +
      (list_size (fun _ => 0) s.int_end +
        (list_size id s.sorted_regs +
          list_size (pair_size id (pair_size id id)) s.sorted_moves))))

/- HOL4: i_linear_scan_hidden_state_CASE and its generated representation maps. -/
def i_linear_scan_hidden_state_ABS := Aux.i_linear_scan_hidden_state_bij.abs
def i_linear_scan_hidden_state_REP := Aux.i_linear_scan_hidden_state_bij.rep
abbrev i_linear_scan_hidden_state_CONS := i_linear_scan_hidden_state_ABS
def i_linear_scan_hidden_state_CASE {α : Type} (s : i_linear_scan_hidden_state)
    (f : (Nat × Nat) → (Nat × Int) → (Nat × Int) → (Nat × Nat) →
      (Nat × (Nat × Nat × Nat)) → α) : α :=
  f s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

/- HOL4: generated accessors for i_linear_scan_hidden_state. -/
def i_linear_scan_hidden_state.colors (s : i_linear_scan_hidden_state) := s.1
def i_linear_scan_hidden_state.int_beg (s : i_linear_scan_hidden_state) := s.2.1
def i_linear_scan_hidden_state.int_end (s : i_linear_scan_hidden_state) := s.2.2.1
def i_linear_scan_hidden_state.sorted_regs (s : i_linear_scan_hidden_state) := s.2.2.2.1
def i_linear_scan_hidden_state.sorted_moves (s : i_linear_scan_hidden_state) := s.2.2.2.2
def i_linear_scan_hidden_state.colors_fupd (f : Nat × Nat → Nat × Nat) (s : i_linear_scan_hidden_state) :=
  (f s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)
def i_linear_scan_hidden_state.int_beg_fupd (f : Nat × Int → Nat × Int) (s : i_linear_scan_hidden_state) :=
  (s.1, f s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)
def i_linear_scan_hidden_state.int_end_fupd (f : Nat × Int → Nat × Int) (s : i_linear_scan_hidden_state) :=
  (s.1, s.2.1, f s.2.2.1, s.2.2.2.1, s.2.2.2.2)
def i_linear_scan_hidden_state.sorted_regs_fupd (f : Nat × Nat → Nat × Nat) (s : i_linear_scan_hidden_state) :=
  (s.1, s.2.1, s.2.2.1, f s.2.2.2.1, s.2.2.2.2)
def i_linear_scan_hidden_state.sorted_moves_fupd
    (f : Nat × (Nat × Nat × Nat) → Nat × (Nat × Nat × Nat)) (s : i_linear_scan_hidden_state) :=
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, f s.2.2.2.2)

/- HOL4: i_linear_scan_hidden_state_size is the generated size of the five array descriptors. -/
def i_linear_scan_hidden_state_size (s : i_linear_scan_hidden_state) : Nat :=
  1 + (pair_size id id s.1 +
    (pair_size id (fun _ => 0) s.2.1 +
      (pair_size id (fun _ => 0) s.2.2.1 +
        (pair_size id id s.2.2.2.1 +
          pair_size id (pair_size id (pair_size id id)) s.2.2.2.2))))

/- HOL4: bijection_state_ABS and bijection_state_REP are the datatype representation maps. -/
def bijection_state_ABS := Aux.bijection_state_bij.abs
def bijection_state_REP := Aux.bijection_state_bij.rep
abbrev bijection_state_CONS := bijection_state_ABS

/- HOL4: bijection_state_CASE (bijection_state a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
def bijection_state_CASE {α : Type} (s : bijection_state)
    (f : spt Nat → spt Nat → Nat → Nat → Nat → α) : α :=
  f s.bij s.invbij s.nmax s.nstack s.nalloc

/- HOL4: bijection_state_size (bijection_state a0 a1 a2 a3 a4) =
  1 + (spt_size (λx. x) a0 + (spt_size (λx. x) a1 + (a2 + (a3 + a4)))) -/
def bijection_state_size (s : bijection_state) : Nat :=
  1 + (sptree.spt_size id s.bij +
    (sptree.spt_size id s.invbij + (s.nmax + (s.nstack + s.nalloc))))

/- HOL4: generated record update functions for linear_scan_state. -/
def linear_scan_state.active_fupd (f : List (Int × Nat) → List (Int × Nat)) (s : linear_scan_state) := {s with active := f s.active}
def linear_scan_state.colorpool_fupd (f : List Nat → List Nat) (s : linear_scan_state) := {s with colorpool := f s.colorpool}
def linear_scan_state.phyregs_fupd (f : num_set → num_set) (s : linear_scan_state) := {s with phyregs := f s.phyregs}
def linear_scan_state.colornum_fupd (f : Nat → Nat) (s : linear_scan_state) := {s with colornum := f s.colornum}
def linear_scan_state.colormax_fupd (f : Nat → Nat) (s : linear_scan_state) := {s with colormax := f s.colormax}
def linear_scan_state.stacknum_fupd (f : Nat → Nat) (s : linear_scan_state) := {s with stacknum := f s.stacknum}

/- HOL4: generated record update functions for linear_scan_hidden_state. -/
def linear_scan_hidden_state.colors_fupd (f : List Nat → List Nat) (s : linear_scan_hidden_state) := {s with colors := f s.colors}
def linear_scan_hidden_state.int_beg_fupd (f : List Int → List Int) (s : linear_scan_hidden_state) := {s with int_beg := f s.int_beg}
def linear_scan_hidden_state.int_end_fupd (f : List Int → List Int) (s : linear_scan_hidden_state) := {s with int_end := f s.int_end}
def linear_scan_hidden_state.sorted_regs_fupd (f : List Nat → List Nat) (s : linear_scan_hidden_state) := {s with sorted_regs := f s.sorted_regs}
def linear_scan_hidden_state.sorted_moves_fupd (f : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)) (s : linear_scan_hidden_state) := {s with sorted_moves := f s.sorted_moves}

/- HOL4: generated record update functions for bijection_state. -/
def bijection_state.bij_fupd (f : spt Nat → spt Nat) (s : bijection_state) := {s with bij := f s.bij}
def bijection_state.invbij_fupd (f : spt Nat → spt Nat) (s : bijection_state) := {s with invbij := f s.invbij}
def bijection_state.nmax_fupd (f : Nat → Nat) (s : bijection_state) := {s with nmax := f s.nmax}
def bijection_state.nstack_fupd (f : Nat → Nat) (s : bijection_state) := {s with nstack := f s.nstack}
def bijection_state.nalloc_fupd (f : Nat → Nat) (s : bijection_state) := {s with nalloc := f s.nalloc}

/- HOL4: get_colors = (λstate. (M_success state.colors,state)) ∧
  (∀x. set_colors x = (λstate. (M_success (),state with colors := x))) ∧
  colors_length = Marray_length (λstate. state.colors) ∧ colors_sub = Marray_sub (λstate. state.colors) Subscript ∧
  update_colors = Marray_update (λstate. state.colors) (λx state. state with colors := x) Subscript -/
theorem colors_accessor {ε : Type} :
    (get_colors (ε := ε)) = (fun s => (M_success s.colors, s)) ∧
    (∀ x, (set_colors (ε := ε) x) = (fun s => (M_success (), {s with colors := x}))) ∧
    (colors_length (ε := ε)) = Marray_length (fun s => s.colors) ∧
    colors_sub = Marray_sub (fun s => s.colors) state_exn.Subscript ∧
    update_colors = Marray_update (fun s => s.colors) (fun x s => {s with colors := x}) state_exn.Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4: get_int_beg = (λstate. (M_success state.int_beg,state)) ∧
  (∀x. set_int_beg x = (λstate. (M_success (),state with int_beg := x))) ∧
  int_beg_length = Marray_length (λstate. state.int_beg) ∧ int_beg_sub = Marray_sub (λstate. state.int_beg) Subscript ∧
  update_int_beg = Marray_update (λstate. state.int_beg) (λx state. state with int_beg := x) Subscript -/
theorem int_beg_accessor {ε : Type} :
    (get_int_beg (ε := ε)) = (fun s => (M_success s.int_beg, s)) ∧
    (∀ x, (set_int_beg (ε := ε) x) = (fun s => (M_success (), {s with int_beg := x}))) ∧
    (int_beg_length (ε := ε)) = Marray_length (fun s => s.int_beg) ∧
    int_beg_sub = Marray_sub (fun s => s.int_beg) state_exn.Subscript ∧
    update_int_beg = Marray_update (fun s => s.int_beg) (fun x s => {s with int_beg := x}) state_exn.Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4: get_int_end = (λstate. (M_success state.int_end,state)) ∧
  (∀x. set_int_end x = (λstate. (M_success (),state with int_end := x))) ∧
  int_end_length = Marray_length (λstate. state.int_end) ∧ int_end_sub = Marray_sub (λstate. state.int_end) Subscript ∧
  update_int_end = Marray_update (λstate. state.int_end) (λx state. state with int_end := x) Subscript -/
theorem int_end_accessor {ε : Type} :
    (get_int_end (ε := ε)) = (fun s => (M_success s.int_end, s)) ∧
    (∀ x, (set_int_end (ε := ε) x) = (fun s => (M_success (), {s with int_end := x}))) ∧
    (int_end_length (ε := ε)) = Marray_length (fun s => s.int_end) ∧
    int_end_sub = Marray_sub (fun s => s.int_end) state_exn.Subscript ∧
    update_int_end = Marray_update (fun s => s.int_end) (fun x s => {s with int_end := x}) state_exn.Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4: get_sorted_regs = (λstate. (M_success state.sorted_regs,state)) ∧
  (∀x. set_sorted_regs x = (λstate. (M_success (),state with sorted_regs := x))) ∧
  sorted_regs_length = Marray_length (λstate. state.sorted_regs) ∧ sorted_regs_sub = Marray_sub (λstate. state.sorted_regs) Subscript ∧
  update_sorted_regs = Marray_update (λstate. state.sorted_regs) (λx state. state with sorted_regs := x) Subscript -/
theorem sorted_regs_accessor {ε : Type} :
    (get_sorted_regs (ε := ε)) = (fun s => (M_success s.sorted_regs, s)) ∧
    (∀ x, (set_sorted_regs (ε := ε) x) = (fun s => (M_success (), {s with sorted_regs := x}))) ∧
    (sorted_regs_length (ε := ε)) = Marray_length (fun s => s.sorted_regs) ∧
    sorted_regs_sub = Marray_sub (fun s => s.sorted_regs) state_exn.Subscript ∧
    update_sorted_regs = Marray_update (fun s => s.sorted_regs) (fun x s => {s with sorted_regs := x}) state_exn.Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4: get_sorted_moves = (λstate. (M_success state.sorted_moves,state)) ∧
  (∀x. set_sorted_moves x = (λstate. (M_success (),state with sorted_moves := x))) ∧
  sorted_moves_length = Marray_length (λstate. state.sorted_moves) ∧ sorted_moves_sub = Marray_sub (λstate. state.sorted_moves) Subscript ∧
  update_sorted_moves = Marray_update (λstate. state.sorted_moves) (λx state. state with sorted_moves := x) Subscript -/
theorem sorted_moves_accessor {ε : Type} :
    (get_sorted_moves (ε := ε)) = (fun s => (M_success s.sorted_moves, s)) ∧
    (∀ x, (set_sorted_moves (ε := ε) x) = (fun s => (M_success (), {s with sorted_moves := x}))) ∧
    (sorted_moves_length (ε := ε)) = Marray_length (fun s => s.sorted_moves) ∧
    sorted_moves_sub = Marray_sub (fun s => s.sorted_moves) state_exn.Subscript ∧
    update_sorted_moves = Marray_update (fun s => s.sorted_moves) (fun x s => {s with sorted_moves := x}) state_exn.Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

end linear_scan
