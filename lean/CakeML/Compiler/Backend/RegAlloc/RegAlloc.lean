import CakeML.Basis.Pure.Mllist
import CakeML.Prelude.StateTransformer
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Prelude.Sptree
import CakeML.Prelude.WordLangSizes

open Classical
noncomputable section
namespace reg_alloc
open HOL ml_monadBase mllist

/- HOL4: tag = Fixed num | Atemp | Stemp -/
inductive tag where
  | Fixed : Nat → tag
  | Atemp | Stemp
  deriving Inhabited
export tag (Fixed Atemp Stemp)

/- HOL4:
  ra_state = <| adj_ls : (num list) list ; node_tag : tag list ; degrees : num list ; dim : num ;
    simp_wl : num list ; spill_wl : num list ; freeze_wl : num list ;
    avail_moves_wl : (num,(num # num)) alist ; unavail_moves_wl : (num,(num # num)) alist ;
    coalesced : num list ; move_related : bool list ; stack : num list |>
-/
structure ra_state where
  adj_ls : List (List Nat)
  node_tag : List tag
  degrees : List Nat
  dim : Nat
  simp_wl : List Nat
  spill_wl : List Nat
  freeze_wl : List Nat
  avail_moves_wl : List (Nat × Nat × Nat)
  unavail_moves_wl : List (Nat × Nat × Nat)
  coalesced : List Nat
  move_related : List Prop
  stack : List Nat
  deriving Inhabited

/- HOL4: state_exn = Fail string | Subscript -/
inductive state_exn where
  | Fail : HOL.string → state_exn
  | Subscript
  deriving Inhabited
export state_exn (Fail Subscript)

/- HOL4: raise_Fail e1 = (λstate. (M_failure (Fail e1),state)) -/
def raise_Fail {α : Type} (e : HOL.string) : M ra_state α state_exn :=
  fun s => (.M_failure (.Fail e), s)
/- HOL4: raise_Subscript = (λstate. (M_failure Subscript,state)) -/
def raise_Subscript {α : Type} : M ra_state α state_exn := fun s => (.M_failure .Subscript, s)

/- HOL4: get_adj_ls = (λstate. (M_success state.adj_ls,state)) -/
def get_adj_ls {ε : Type} : M ra_state (List (List Nat)) ε := fun s => (.M_success s.adj_ls, s)
/- HOL4: set_adj_ls x = (λstate. (M_success (),state with adj_ls := x)) -/
def set_adj_ls {ε : Type} (x : List (List Nat)) : M ra_state Unit ε := fun s => (.M_success (), {s with adj_ls := x})
/- HOL4: get_node_tag = (λstate. (M_success state.node_tag,state)) -/
def get_node_tag {ε : Type} : M ra_state (List tag) ε := fun s => (.M_success s.node_tag, s)
/- HOL4: set_node_tag x = (λstate. (M_success (),state with node_tag := x)) -/
def set_node_tag {ε : Type} (x : List tag) : M ra_state Unit ε := fun s => (.M_success (), {s with node_tag := x})
/- HOL4: get_degrees = (λstate. (M_success state.degrees,state)) -/
def get_degrees {ε : Type} : M ra_state (List Nat) ε := fun s => (.M_success s.degrees, s)
/- HOL4: set_degrees x = (λstate. (M_success (),state with degrees := x)) -/
def set_degrees {ε : Type} (x : List Nat) : M ra_state Unit ε := fun s => (.M_success (), {s with degrees := x})
/- HOL4: get_dim = (λstate. (M_success state.dim,state)) -/
def get_dim {ε : Type} : M ra_state Nat ε := fun s => (.M_success s.dim, s)
/- HOL4: set_dim x = (λstate. (M_success (),state with dim := x)) -/
def set_dim {ε : Type} (x : Nat) : M ra_state Unit ε := fun s => (.M_success (), {s with dim := x})
/- HOL4: get_simp_wl = (λstate. (M_success state.simp_wl,state)) -/
def get_simp_wl {ε : Type} : M ra_state (List Nat) ε := fun s => (.M_success s.simp_wl, s)
/- HOL4: set_simp_wl x = (λstate. (M_success (),state with simp_wl := x)) -/
def set_simp_wl {ε : Type} (x : List Nat) : M ra_state Unit ε := fun s => (.M_success (), {s with simp_wl := x})
/- HOL4: get_spill_wl = (λstate. (M_success state.spill_wl,state)) -/
def get_spill_wl {ε : Type} : M ra_state (List Nat) ε := fun s => (.M_success s.spill_wl, s)
/- HOL4: set_spill_wl x = (λstate. (M_success (),state with spill_wl := x)) -/
def set_spill_wl {ε : Type} (x : List Nat) : M ra_state Unit ε := fun s => (.M_success (), {s with spill_wl := x})
/- HOL4: get_freeze_wl = (λstate. (M_success state.freeze_wl,state)) -/
def get_freeze_wl {ε : Type} : M ra_state (List Nat) ε := fun s => (.M_success s.freeze_wl, s)
/- HOL4: set_freeze_wl x = (λstate. (M_success (),state with freeze_wl := x)) -/
def set_freeze_wl {ε : Type} (x : List Nat) : M ra_state Unit ε := fun s => (.M_success (), {s with freeze_wl := x})
/- HOL4: get_avail_moves_wl = (λstate. (M_success state.avail_moves_wl,state)) -/
def get_avail_moves_wl {ε : Type} : M ra_state (List (Nat × Nat × Nat)) ε := fun s => (.M_success s.avail_moves_wl, s)
/- HOL4: set_avail_moves_wl x = (λstate. (M_success (),state with avail_moves_wl := x)) -/
def set_avail_moves_wl {ε : Type} (x : List (Nat × Nat × Nat)) : M ra_state Unit ε := fun s => (.M_success (), {s with avail_moves_wl := x})
/- HOL4: get_unavail_moves_wl = (λstate. (M_success state.unavail_moves_wl,state)) -/
def get_unavail_moves_wl {ε : Type} : M ra_state (List (Nat × Nat × Nat)) ε := fun s => (.M_success s.unavail_moves_wl, s)
/- HOL4: set_unavail_moves_wl x = (λstate. (M_success (),state with unavail_moves_wl := x)) -/
def set_unavail_moves_wl {ε : Type} (x : List (Nat × Nat × Nat)) : M ra_state Unit ε := fun s => (.M_success (), {s with unavail_moves_wl := x})
/- HOL4: get_coalesced = (λstate. (M_success state.coalesced,state)) -/
def get_coalesced {ε : Type} : M ra_state (List Nat) ε := fun s => (.M_success s.coalesced, s)
/- HOL4: set_coalesced x = (λstate. (M_success (),state with coalesced := x)) -/
def set_coalesced {ε : Type} (x : List Nat) : M ra_state Unit ε := fun s => (.M_success (), {s with coalesced := x})
/- HOL4: get_move_related = (λstate. (M_success state.move_related,state)) -/
def get_move_related {ε : Type} : M ra_state (List Prop) ε := fun s => (.M_success s.move_related, s)
/- HOL4: set_move_related x = (λstate. (M_success (),state with move_related := x)) -/
def set_move_related {ε : Type} (x : List Prop) : M ra_state Unit ε := fun s => (.M_success (), {s with move_related := x})
/- HOL4: get_stack = (λstate. (M_success state.stack,state)) -/
def get_stack {ε : Type} : M ra_state (List Nat) ε := fun s => (.M_success s.stack, s)
/- HOL4: set_stack x = (λstate. (M_success (),state with stack := x)) -/
def set_stack {ε : Type} (x : List Nat) : M ra_state Unit ε := fun s => (.M_success (), {s with stack := x})

/- HOL4: adj_ls_length = Marray_length (λstate. state.adj_ls) -/
def adj_ls_length {ε : Type} : M ra_state Nat ε := Marray_length ra_state.adj_ls
/- HOL4: adj_ls_sub = Marray_sub (λstate. state.adj_ls) Subscript -/
def adj_ls_sub := Marray_sub ra_state.adj_ls Subscript
/- HOL4: update_adj_ls = Marray_update (λstate. state.adj_ls) (λx state. state with adj_ls := x) Subscript -/
def update_adj_ls := Marray_update ra_state.adj_ls (fun x s => {s with adj_ls := x}) Subscript
/- HOL4: node_tag_length = Marray_length (λstate. state.node_tag) -/
def node_tag_length {ε : Type} : M ra_state Nat ε := Marray_length ra_state.node_tag
/- HOL4: node_tag_sub = Marray_sub (λstate. state.node_tag) Subscript -/
def node_tag_sub := Marray_sub ra_state.node_tag Subscript
/- HOL4: update_node_tag = Marray_update (λstate. state.node_tag) (λx state. state with node_tag := x) Subscript -/
def update_node_tag := Marray_update ra_state.node_tag (fun x s => {s with node_tag := x}) Subscript
/- HOL4: degrees_length = Marray_length (λstate. state.degrees) -/
def degrees_length {ε : Type} : M ra_state Nat ε := Marray_length ra_state.degrees
/- HOL4: degrees_sub = Marray_sub (λstate. state.degrees) Subscript -/
def degrees_sub := Marray_sub ra_state.degrees Subscript
/- HOL4: update_degrees = Marray_update (λstate. state.degrees) (λx state. state with degrees := x) Subscript -/
def update_degrees := Marray_update ra_state.degrees (fun x s => {s with degrees := x}) Subscript
/- HOL4: coalesced_length = Marray_length (λstate. state.coalesced) -/
def coalesced_length {ε : Type} : M ra_state Nat ε := Marray_length ra_state.coalesced
/- HOL4: coalesced_sub = Marray_sub (λstate. state.coalesced) Subscript -/
def coalesced_sub := Marray_sub ra_state.coalesced Subscript
/- HOL4: update_coalesced = Marray_update (λstate. state.coalesced) (λx state. state with coalesced := x) Subscript -/
def update_coalesced := Marray_update ra_state.coalesced (fun x s => {s with coalesced := x}) Subscript
/- HOL4: move_related_length = Marray_length (λstate. state.move_related) -/
def move_related_length {ε : Type} : M ra_state Nat ε := Marray_length ra_state.move_related
/- HOL4: move_related_sub = Marray_sub (λstate. state.move_related) Subscript -/
def move_related_sub := Marray_sub ra_state.move_related Subscript
/- HOL4: update_move_related = Marray_update (λstate. state.move_related) (λx state. state with move_related := x) Subscript -/
def update_move_related := Marray_update ra_state.move_related (fun x s => {s with move_related := x}) Subscript

/- HOL4: get_adj_ls = (λstate. (M_success state.adj_ls,state)) ∧
  (∀x. set_adj_ls x = (λstate. (M_success (),state with adj_ls := x))) ∧
  adj_ls_length = Marray_length (λstate. state.adj_ls) ∧ adj_ls_sub = Marray_sub (λstate. state.adj_ls) Subscript ∧
  update_adj_ls = Marray_update (λstate. state.adj_ls) (λx state. state with adj_ls := x) Subscript -/
theorem adj_ls_accessor {c : Type} :
  get_adj_ls (ε := c) = (fun state : ra_state => (M_success state.adj_ls, state)) ∧
  (∀ x, set_adj_ls (ε := c) x = (fun state : ra_state => (M_success (), {state with adj_ls := x}))) ∧
  adj_ls_length (ε := c) = Marray_length (ε := c) (fun state : ra_state => state.adj_ls) ∧
  adj_ls_sub = Marray_sub (fun state : ra_state => state.adj_ls) Subscript ∧
  update_adj_ls = Marray_update (fun state : ra_state => state.adj_ls) (fun x state => {state with adj_ls := x}) Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4: get_node_tag = (λstate. (M_success state.node_tag,state)) ∧
  (∀x. set_node_tag x = (λstate. (M_success (),state with node_tag := x))) ∧
  node_tag_length = Marray_length (λstate. state.node_tag) ∧ node_tag_sub = Marray_sub (λstate. state.node_tag) Subscript ∧
  update_node_tag = Marray_update (λstate. state.node_tag) (λx state. state with node_tag := x) Subscript -/
theorem node_tag_accessor {c : Type} :
  get_node_tag (ε := c) = (fun state : ra_state => (M_success state.node_tag, state)) ∧
  (∀ x, set_node_tag (ε := c) x = (fun state : ra_state => (M_success (), {state with node_tag := x}))) ∧
  node_tag_length (ε := c) = Marray_length (ε := c) (fun state : ra_state => state.node_tag) ∧
  node_tag_sub = Marray_sub (fun state : ra_state => state.node_tag) Subscript ∧
  update_node_tag = Marray_update (fun state : ra_state => state.node_tag) (fun x state => {state with node_tag := x}) Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4: get_degrees = (λstate. (M_success state.degrees,state)) ∧
  (∀x. set_degrees x = (λstate. (M_success (),state with degrees := x))) ∧
  degrees_length = Marray_length (λstate. state.degrees) ∧ degrees_sub = Marray_sub (λstate. state.degrees) Subscript ∧
  update_degrees = Marray_update (λstate. state.degrees) (λx state. state with degrees := x) Subscript -/
theorem degrees_accessor {c : Type} :
  get_degrees (ε := c) = (fun state : ra_state => (M_success state.degrees, state)) ∧
  (∀ x, set_degrees (ε := c) x = (fun state : ra_state => (M_success (), {state with degrees := x}))) ∧
  degrees_length (ε := c) = Marray_length (ε := c) (fun state : ra_state => state.degrees) ∧
  degrees_sub = Marray_sub (fun state : ra_state => state.degrees) Subscript ∧
  update_degrees = Marray_update (fun state : ra_state => state.degrees) (fun x state => {state with degrees := x}) Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4: get_coalesced = (λstate. (M_success state.coalesced,state)) ∧
  (∀x. set_coalesced x = (λstate. (M_success (),state with coalesced := x))) ∧
  coalesced_length = Marray_length (λstate. state.coalesced) ∧ coalesced_sub = Marray_sub (λstate. state.coalesced) Subscript ∧
  update_coalesced = Marray_update (λstate. state.coalesced) (λx state. state with coalesced := x) Subscript -/
theorem coalesced_accessor {c : Type} :
  get_coalesced (ε := c) = (fun state : ra_state => (M_success state.coalesced, state)) ∧
  (∀ x, set_coalesced (ε := c) x = (fun state : ra_state => (M_success (), {state with coalesced := x}))) ∧
  coalesced_length (ε := c) = Marray_length (ε := c) (fun state : ra_state => state.coalesced) ∧
  coalesced_sub = Marray_sub (fun state : ra_state => state.coalesced) Subscript ∧
  update_coalesced = Marray_update (fun state : ra_state => state.coalesced) (fun x state => {state with coalesced := x}) Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4: get_move_related = (λstate. (M_success state.move_related,state)) ∧
  (∀x. set_move_related x = (λstate. (M_success (),state with move_related := x))) ∧
  move_related_length = Marray_length (λstate. state.move_related) ∧ move_related_sub = Marray_sub (λstate. state.move_related) Subscript ∧
  update_move_related = Marray_update (λstate. state.move_related) (λx state. state with move_related := x) Subscript -/
theorem move_related_accessor {c : Type} :
  get_move_related (ε := c) = (fun state : ra_state => (M_success state.move_related, state)) ∧
  (∀ x, set_move_related (ε := c) x = (fun state : ra_state => (M_success (), {state with move_related := x}))) ∧
  move_related_length (ε := c) = Marray_length (ε := c) (fun state : ra_state => state.move_related) ∧
  move_related_sub = Marray_sub (fun state : ra_state => state.move_related) Subscript ∧
  update_move_related = Marray_update (fun state : ra_state => state.move_related) (fun x state => {state with move_related := x}) Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4:
  (st_ex_FOREACH [] a = return ()) ∧
  (st_ex_FOREACH (x::xs) a = do a x; st_ex_FOREACH xs a od)
-/
def st_ex_FOREACH {σ α β ε : Type} : List α → (α → M σ β ε) → M σ Unit ε
  | [], _ => st_ex_return ()
  | x :: xs, f => st_ex_ignore_bind (f x) (st_ex_FOREACH xs f)
/- HOL4:
  (st_ex_MAP f [] = return []) ∧
  (st_ex_MAP f (x::xs) = do fx <- f x; fxs <- st_ex_MAP f xs; return (fx::fxs) od)
-/
def st_ex_MAP {σ α β ε : Type} (f : α → M σ β ε) : List α → M σ (List β) ε
  | [] => st_ex_return []
  | x :: xs => st_ex_bind (f x) (fun y => st_ex_bind (st_ex_MAP f xs) (fun ys => st_ex_return (y :: ys)))
/- HOL4:
  (st_ex_PARTITION P [] tt ff = return (tt,ff)) ∧
  (st_ex_PARTITION P (x::xs) tt ff = do Px <- P x;
    if Px then st_ex_PARTITION P xs (x::tt) ff else st_ex_PARTITION P xs tt (x::ff) od)
-/
def st_ex_PARTITION {σ α ε : Type} (P : α → M σ Prop ε) :
    List α → List α → List α → M σ (List α × List α) ε
  | [], tt, ff => st_ex_return (tt, ff)
  | x :: xs, tt, ff => st_ex_bind (P x) (fun b =>
      if b then st_ex_PARTITION P xs (x :: tt) ff else st_ex_PARTITION P xs tt (x :: ff))
/- HOL4:
  (st_ex_FILTER P [] acc = return acc) ∧
  (st_ex_FILTER P (x::xs) acc = do Px <- P x;
    if Px then st_ex_FILTER P xs (x::acc) else st_ex_FILTER P xs acc od)
-/
def st_ex_FILTER {σ α ε : Type} (P : α → M σ Prop ε) : List α → List α → M σ (List α) ε
  | [], acc => st_ex_return acc
  | x :: xs, acc => st_ex_bind (P x) (fun b =>
      if b then st_ex_FILTER P xs (x :: acc) else st_ex_FILTER P xs acc)

/- HOL4:
  (sorted_insert (x:num) acc [] = REVERSE (x::acc)) ∧
  (sorted_insert x acc (y::ys) = if x = y then REVERSE acc ++ y::ys
    else if x > y then REVERSE acc ++ x::y::ys else sorted_insert x (y::acc) ys)
-/
def sorted_insert (x : Nat) : List Nat → List Nat → List Nat
  | acc, [] => (x :: acc).reverse
  | acc, y :: ys => if x = y then acc.reverse ++ y :: ys
      else if x > y then acc.reverse ++ x :: y :: ys else sorted_insert x (y :: acc) ys
/- HOL4:
  (sorted_mem (x:num) [] = F) ∧
  (sorted_mem x (y::ys) = if x = y then T else if x > y then F else sorted_mem x ys)
-/
def sorted_mem (x : Nat) : List Nat → Prop
  | [] => False
  | y :: ys => if x = y then True else if x > y then False else sorted_mem x ys

/- HOL4:
  clash_tree = Delta (num list) (num list) | Set num_set |
    Branch (num_set option) clash_tree clash_tree | Seq clash_tree clash_tree
-/
inductive clash_tree where
  | Delta : List Nat → List Nat → clash_tree
  | Set : num_set → clash_tree
  | Branch : Option num_set → clash_tree → clash_tree → clash_tree
  | Seq : clash_tree → clash_tree → clash_tree
  deriving Inhabited
export clash_tree (Delta Set Branch Seq)

/- HOL4:
  (numset_list_delete [] (t:'a num_map) = t) ∧
  (numset_list_delete (x::xs) t = numset_list_delete xs (delete x t))
-/
def numset_list_delete {α : Type} : List Nat → spt α → spt α
  | [], t => t
  | x :: xs, t => numset_list_delete xs (sptree.delete x t)
/- HOL4:
  check_col f t = let names = MAP (f o FST) (toAList t) in
    if ALL_DISTINCT names then SOME (t,fromAList (MAP (λx. (x,())) names)) else NONE
-/
def check_col {α : Type} (f : Nat → Nat) (t : spt α) : Option (spt α × num_set) :=
  let names := MAP (fun p => f p.1) (sptree.toAList t)
  if ALL_DISTINCT names then some (t, sptree.fromAList (MAP (fun x => (x, ())) names)) else none
/- HOL4:
  (check_partial_col f [] t ft = SOME (t,ft)) ∧
  (check_partial_col f (x::xs) t ft = case lookup x t of
      SOME () => check_partial_col f xs t ft | NONE =>
    case lookup (f x) ft of
      NONE => check_partial_col f xs (insert x () t) (insert (f x) () ft) | SOME () => NONE)
-/
def check_partial_col (f : Nat → Nat) : List Nat → num_set → num_set → Option (num_set × num_set)
  | [], t, ft => some (t, ft)
  | x :: xs, t, ft => match sptree.lookup x t with
      | some _ => check_partial_col f xs t ft
      | none => match sptree.lookup (f x) ft with
          | none => check_partial_col f xs (sptree.insert x () t) (sptree.insert (f x) () ft)
          | some _ => none
/- HOL4:
  (check_clash_tree f (Delta w r) live flive =
    case check_partial_col f w live flive of NONE => NONE | SOME _ =>
    let del_w = numset_list_delete w live in
    let fdel_w = numset_list_delete (MAP f w) flive in check_partial_col f r del_w fdel_w) ∧
  (check_clash_tree f (Set t) live flive = check_col f t) ∧
  (check_clash_tree f (Branch topt t1 t2) live flive =
    case check_clash_tree f t1 live flive of NONE => NONE | SOME (t1_out,ft1_out) =>
    case check_clash_tree f t2 live flive of NONE => NONE | SOME (t2_out,ft2_out) =>
    case topt of NONE =>
      check_partial_col f (MAP FST (toAList (difference t2_out t1_out))) t1_out ft1_out
    | SOME t => check_col f t) ∧
  (check_clash_tree f (Seq t1 t2) live flive =
    case check_clash_tree f t2 live flive of NONE => NONE | SOME (t2_out,ft2_out) =>
      check_clash_tree f t1 t2_out ft2_out)
-/
def check_clash_tree (f : Nat → Nat) : clash_tree → num_set → num_set → Option (num_set × num_set)
  | .Delta w r, live, flive => match check_partial_col f w live flive with
      | none => none
      | some _ => check_partial_col f r (numset_list_delete w live) (numset_list_delete (MAP f w) flive)
  | .Set t, _, _ => check_col f t
  | .Branch topt t1 t2, live, flive => match check_clash_tree f t1 live flive with
      | none => none
      | some (t1out, ft1out) => match check_clash_tree f t2 live flive with
          | none => none
          | some (t2out, _) => match topt with
              | none => check_partial_col f (MAP Prod.fst (sptree.toAList (sptree.difference t2out t1out))) t1out ft1out
              | some t => check_col f t
  | .Seq t1 t2, live, flive => match check_clash_tree f t2 live flive with
      | none => none
      | some (t, ft) => check_clash_tree f t1 t ft

/- HOL4:
  (list_remap [] (ta,fa,nv) = (ta,fa,nv)) ∧
  (list_remap (x::xs) (ta,fa,nv) = case lookup x ta of
    SOME v => list_remap xs (ta,fa,nv) | NONE =>
      list_remap xs (insert x nv ta,insert nv x fa,nv+1))
-/
def list_remap : List Nat → spt Nat × spt Nat × Nat → spt Nat × spt Nat × Nat
  | [], t => t
  | x :: xs, (ta, fa, nv) => match sptree.lookup x ta with
      | some _ => list_remap xs (ta, fa, nv)
      | none => list_remap xs (sptree.insert x nv ta, sptree.insert nv x fa, nv + 1)
/- HOL4:
  (mk_bij_aux (Delta writes reads) tfn = list_remap writes (list_remap reads tfn)) ∧
  (mk_bij_aux (Set t) tfn = list_remap (MAP FST (toAList t)) tfn) ∧
  (mk_bij_aux (Branch topt t1 t2) tfn = let tfn' = mk_bij_aux t2 (mk_bij_aux t1 tfn) in
    case topt of NONE => tfn' | SOME ts => list_remap (MAP FST (toAList ts)) tfn') ∧
  (mk_bij_aux (Seq t1 t2) tfn = mk_bij_aux t1 (mk_bij_aux t2 tfn))
-/
def mk_bij_aux : clash_tree → spt Nat × spt Nat × Nat → spt Nat × spt Nat × Nat
  | .Delta w r, t => list_remap w (list_remap r t)
  | .Set s, t => list_remap (MAP Prod.fst (sptree.toAList s)) t
  | .Branch opt t1 t2, t =>
      let t' := mk_bij_aux t2 (mk_bij_aux t1 t)
      match opt with | none => t' | some s => list_remap (MAP Prod.fst (sptree.toAList s)) t'
  | .Seq t1 t2, t => mk_bij_aux t1 (mk_bij_aux t2 t)
/- HOL4: mk_bij t = let (ta,fa,n) = mk_bij_aux t (LN,LN,0n) in (ta,fa,n) -/
def mk_bij (t : clash_tree) := mk_bij_aux t (.LN, .LN, 0)

/- HOL4: is_stack_var (n:num) = (n MOD 4 = 3) -/
def is_stack_var (n : Nat) : Prop := n % 4 = 3
/- HOL4: is_phy_var (n:num) = (n MOD 2 = 0) -/
def is_phy_var (n : Nat) : Prop := n % 2 = 0
/- HOL4: is_alloc_var (n:num) = (n MOD 4 = 1) -/
def is_alloc_var (n : Nat) : Prop := n % 4 = 1

/- HOL4: insert_edge x y = do adjx <- adj_ls_sub x; adjy <- adj_ls_sub y;
  update_adj_ls x (sorted_insert y [] adjx); update_adj_ls y (sorted_insert x [] adjy) od -/
def insert_edge (x y : Nat) : M ra_state Unit state_exn :=
  st_ex_bind (adj_ls_sub x) (fun adjx => st_ex_bind (adj_ls_sub y) (fun adjy =>
    st_ex_ignore_bind (update_adj_ls x (sorted_insert y [] adjx))
      (update_adj_ls y (sorted_insert x [] adjy))))

/- HOL4: list_insert_edge equations -/
def list_insert_edge (x : Nat) : List Nat → M ra_state Unit state_exn
  | [] => st_ex_return ()
  | y :: ys => st_ex_ignore_bind (insert_edge x y) (list_insert_edge x ys)

/- HOL4: clique_insert_edge equations -/
def clique_insert_edge : List Nat → M ra_state Unit state_exn
  | [] => st_ex_return ()
  | x :: xs => st_ex_ignore_bind (list_insert_edge x xs) (clique_insert_edge xs)

/- HOL4: extend_clique equations -/
def extend_clique : List Nat → List Nat → M ra_state (List Nat) state_exn
  | [], cli => st_ex_return cli
  | x :: xs, cli => if MEM x cli then extend_clique xs cli else
      st_ex_bind (list_insert_edge x cli) (fun _ => extend_clique xs (x :: cli))

/- HOL4: dec_deg n = do cd <- degrees_sub n; update_degrees n (cd-1) od -/
def dec_deg (n : Nat) : M ra_state Unit state_exn :=
  st_ex_bind (degrees_sub n) (fun cd => update_degrees n (cd - 1))

/- HOL4: dec_degree equations -/
def dec_degree (n : Nat) : M ra_state Unit state_exn :=
  st_ex_bind get_dim (fun d => if n < d then st_ex_bind (adj_ls_sub n) (fun adjs => st_ex_FOREACH adjs dec_deg) else st_ex_return ())

/- HOL4: add_simp_wl ls = do swl <- get_simp_wl; set_simp_wl (ls ++ swl) od -/
def add_simp_wl {ε : Type} (ls : List Nat) : M ra_state Unit ε := st_ex_bind get_simp_wl (fun swl => set_simp_wl (ls ++ swl))
/- HOL4: add_spill_wl ls = do swl <- get_spill_wl; set_spill_wl (ls ++ swl) od -/
def add_spill_wl {ε : Type} (ls : List Nat) : M ra_state Unit ε := st_ex_bind get_spill_wl (fun swl => set_spill_wl (ls ++ swl))
/- HOL4: add_freeze_wl ls = do fwl <- get_freeze_wl; set_freeze_wl (ls ++ fwl) od -/
def add_freeze_wl {ε : Type} (ls : List Nat) : M ra_state Unit ε := st_ex_bind get_freeze_wl (fun fwl => set_freeze_wl (ls ++ fwl))
/- HOL4: push_stack x = do swl <- get_stack; update_degrees x 0; update_move_related x F; set_stack (x::swl) od -/
def push_stack (x : Nat) : M ra_state Unit state_exn :=
  st_ex_bind get_stack (fun swl => st_ex_ignore_bind (update_degrees x 0)
    (st_ex_ignore_bind (update_move_related x False) (set_stack (x :: swl))))
/- HOL4: add_unavail_moves_wl ls = do swl <- get_unavail_moves_wl; set_unavail_moves_wl (ls ++ swl) od -/
def add_unavail_moves_wl {ε : Type} (ls : List (Nat × Nat × Nat)) : M ra_state Unit ε :=
  st_ex_bind get_unavail_moves_wl (fun swl => set_unavail_moves_wl (ls ++ swl))
/- HOL4: is_not_coalesced d = do dt <- coalesced_sub d; return (d = dt) od -/
def is_not_coalesced (d : Nat) : M ra_state Prop state_exn := st_ex_bind (coalesced_sub d) (fun dt => st_ex_return (d = dt))
/- HOL4: split_degree d k v -/
def split_degree (d k v : Nat) : M ra_state Prop state_exn :=
  if v < d then st_ex_bind (degrees_sub v) (fun vd => st_ex_bind (is_not_coalesced v) (fun b => st_ex_return (vd < k ∧ b))) else st_ex_return True
/- HOL4: sort_moves ls = sort (λp,x p',x'. p>p') ls -/
def sort_moves {α : Type} (ls : List (Nat × α)) : List (Nat × α) :=
  mllist.sort (fun a b => a.1 > b.1) ls
/- HOL4: smerge equations -/
def smerge {α : Type} : List (Nat × α) → List (Nat × α) → List (Nat × α)
  | [], ys => ys
  | xs, [] => xs
  | (p,x) :: xs, (p',x') :: ys => if p ≥ p' then (p,x) :: smerge xs ((p',x') :: ys) else (p',x') :: smerge ((p,x) :: xs) ys

/- HOL4: revive_moves vs = do nbs <- st_ex_MAP adj_ls_sub vs; ... od -/
def revive_moves (vs : List Nat) : M ra_state Unit state_exn :=
  st_ex_bind (st_ex_MAP adj_ls_sub vs) (fun nbs =>
    st_ex_bind get_unavail_moves_wl (fun uam =>
      st_ex_bind get_avail_moves_wl (fun am =>
        let (rev, unavail) := PARTITION
          (fun p => EXISTS (fun ls => sorted_mem p.2.1 ls ∨ sorted_mem p.2.2 ls) nbs) uam
        st_ex_ignore_bind (set_avail_moves_wl (smerge (sort_moves rev) am))
          (set_unavail_moves_wl unavail))))

/- HOL4: unspill equations -/
def unspill (k : Nat) : M ra_state Unit state_exn :=
  st_ex_bind get_dim (fun d => st_ex_bind get_spill_wl (fun swl =>
    st_ex_bind (st_ex_PARTITION (split_degree d k) swl [] []) (fun p =>
      st_ex_ignore_bind (revive_moves p.1) (st_ex_bind (st_ex_PARTITION move_related_sub p.1 [] []) (fun q =>
        st_ex_ignore_bind (set_spill_wl p.2) (st_ex_ignore_bind (add_simp_wl q.2) (add_freeze_wl q.1)))))))

/- HOL4: do_simplify equations -/
def do_simplify (k : Nat) : M ra_state Prop state_exn :=
  st_ex_bind get_simp_wl (fun simps => if simps = [] then st_ex_return False else
    st_ex_ignore_bind (st_ex_FOREACH simps dec_degree) (st_ex_ignore_bind (st_ex_FOREACH simps push_stack)
      (st_ex_ignore_bind (set_simp_wl []) (st_ex_bind (unspill k) (fun _ => st_ex_return True)))))

/- HOL4: inc_deg n d = do cd <- degrees_sub n; update_degrees n (cd+d) od -/
def inc_deg (n d : Nat) : M ra_state Unit state_exn := st_ex_bind (degrees_sub n) (fun cd => update_degrees n (cd + d))

/- HOL4: is_Fixed x = do xt <- node_tag_sub x; return (case xt of Fixed n => T | _ => F) od -/
def is_Fixed (x : Nat) : M ra_state Prop state_exn :=
  st_ex_bind (node_tag_sub x) (fun xt => st_ex_return (match xt with | .Fixed _ => True | _ => False))
/- HOL4: is_Atemp d = do dt <- node_tag_sub d; return (dt = Atemp) od -/
def is_Atemp (d : Nat) : M ra_state Prop state_exn := st_ex_bind (node_tag_sub d) (fun dt => st_ex_return (dt = .Atemp))
/- HOL4: is_Fixed_k k x = do xt <- node_tag_sub x; return (case xt of Fixed n => n < k | _ => F) od -/
def is_Fixed_k (k x : Nat) : M ra_state Prop state_exn :=
  st_ex_bind (node_tag_sub x) (fun xt => st_ex_return (match xt with | .Fixed n => n < k | _ => False))
/- HOL4: considered_var k x = do bx <- is_Atemp x; fx <- is_Fixed_k k x; return (bx ∨ fx) od -/
def considered_var (k x : Nat) : M ra_state Prop state_exn :=
  st_ex_bind (is_Atemp x) (fun bx => st_ex_bind (is_Fixed_k k x) (fun fx => st_ex_return (bx ∨ fx)))
/- HOL4: deg_or_inf k x = do bx <- is_Fixed_k k x; if bx then return k else degrees_sub x od -/
def deg_or_inf (k x : Nat) : M ra_state Nat state_exn :=
  st_ex_bind (is_Fixed_k k x) (fun bx => if bx then st_ex_return k else degrees_sub x)
/- HOL4: safe_div x v = if v = 0 then 0 else x DIV v -/
def safe_div (x v : Nat) : Nat := if v = 0 then 0 else x / v

namespace Aux
abbrev RA (α : Type) := M ra_state α state_exn
end Aux

local instance : Monad Aux.RA where
  pure := st_ex_return
  bind := st_ex_bind

/- HOL4:
  do_coalesce_real x y case1 case2 =
    do
      
      update_coalesced y x;
      
      bx <- is_Fixed x;
      if bx then return () else inc_deg x (LENGTH case2);
      
      list_insert_edge x case2;
      st_ex_FOREACH case1 dec_deg;
      push_stack y
    od
-/
def do_coalesce_real (x y : Nat) (case1 case2 : List Nat) : Aux.RA Unit := do
  update_coalesced y x
  let bx ← is_Fixed x
  if bx then pure () else inc_deg x case2.length
  list_insert_edge x case2
  st_ex_FOREACH case1 dec_deg
  push_stack y

/- HOL4:
  bg_ok k x y =
    do
      adjx <- adj_ls_sub x;
      adjy <- adj_ls_sub y;
      
      let (case1,case2) = PARTITION (λv. sorted_mem v adjx) adjy in
      do
        
        case1 <- st_ex_FILTER (considered_var k) case1 [];
        case2 <- st_ex_FILTER (considered_var k) case2 [];
        
        case2degs <- st_ex_MAP (deg_or_inf k) case2;
        let c2len = LENGTH (FILTER (λx. x >= k) case2degs) in
        if c2len = 0 then return (SOME (case1,case2)) 
        else
        let case3 = FILTER (λv. ¬sorted_mem v adjy) adjx in
        do
          case3 <- st_ex_FILTER (considered_var k) case3 [];
          case1degs <- st_ex_MAP (deg_or_inf (k+1)) case1; 
          case3degs <- st_ex_MAP (deg_or_inf k) case3;
          c1len <- return (LENGTH (FILTER (λx. x-1 >= k) case1degs));
          c3len <- return (LENGTH (FILTER (λx. x >= k) case3degs));
          if c1len+c2len+c3len < k then
            return (SOME(case1,case2))
          else
            return NONE
        od
      od
    od
-/
def bg_ok (k x y : Nat) : Aux.RA (Option (List Nat × List Nat)) := do
  let adjx ← adj_ls_sub x
  let adjy ← adj_ls_sub y
  let (case1, case2) := PARTITION (fun v => sorted_mem v adjx) adjy
  let case1 ← st_ex_FILTER (considered_var k) case1 []
  let case2 ← st_ex_FILTER (considered_var k) case2 []
  let case2degs ← st_ex_MAP (deg_or_inf k) case2
  let c2len := LENGTH (FILTER (fun x => x ≥ k) case2degs)
  if c2len = 0 then return some (case1, case2)
  else
    let case3 := FILTER (fun v => ¬ sorted_mem v adjy) adjx
    let case3 ← st_ex_FILTER (considered_var k) case3 []
    let case1degs ← st_ex_MAP (deg_or_inf (k + 1)) case1
    let case3degs ← st_ex_MAP (deg_or_inf k) case3
    let c1len := LENGTH (FILTER (fun x => x - 1 ≥ k) case1degs)
    let c3len := LENGTH (FILTER (fun x => x ≥ k) case3degs)
    if c1len + c2len + c3len < k then return some (case1, case2)
    else return none

/- HOL4:
  consistency_ok x y =
    if x = y then
      return F 
    else
    do
      adjy <- adj_ls_sub y; 
      if sorted_mem x adjy then return F
      else
      do
        bx <- is_Fixed x;
        by <- is_Fixed y;
        movrelx <- move_related_sub x;
        movrely <- move_related_sub y;
        return ((bx ∨ movrelx) ∧ (by ∨ movrely) ∧ ¬(bx ∧ by) );
      od
    od
-/
def consistency_ok (x y : Nat) : Aux.RA Prop :=
  if x = y then pure False else do
    let adjy ← adj_ls_sub y
    if sorted_mem x adjy then return False else
      let bx ← is_Fixed x
      let byFixed ← is_Fixed y
      let movrelx ← move_related_sub x
      let movrely ← move_related_sub y
      return (bx ∨ movrelx) ∧ (byFixed ∨ movrely) ∧ ¬ (bx ∧ byFixed)

/- HOL4:
  coalesce_parent x =
    do
      xt <- coalesced_sub x;
      bx <- is_Fixed xt;
      
      if bx then
        return xt
      else
        if x <= xt then
          return x
        else
        do
          anc <- coalesce_parent xt;
          update_coalesced x anc;
          return anc
        od
    od
-/
def coalesce_parent (x : Nat) : Aux.RA Nat := do
  let xt ← coalesced_sub x
  let bx ← is_Fixed xt
  if bx then return xt
  else if x ≤ xt then return x
  else
    let anc ← coalesce_parent xt
    update_coalesced x anc
    return anc
termination_by x
decreasing_by omega

/- HOL4:
  canonize_move x y =
    do
      bx <- is_Fixed x;
      by <- is_Fixed y;
      if by then return (y,x)
      else if bx then return (x,y)
      else
        if x < y then return (x,y)
        else return (y,x)
    od
-/
def canonize_move (x y : Nat) : Aux.RA (Nat × Nat) := do
  let bx ← is_Fixed x
  let byFixed ← is_Fixed y
  if byFixed then return (y, x)
  else if bx then return (x, y)
  else if x < y then return (x, y) else return (y, x)

/- HOL4:
  (st_ex_FIRST P Q [] unavail = return (NONE,unavail)) ∧
    (st_ex_FIRST P Q (m::ms) unavail =
      let (p,(x,y)) = m in
      do
        x <- coalesce_parent x;
        y <- coalesce_parent y;
        b1 <- P x y;
        if ¬b1 then
          st_ex_FIRST P Q ms unavail
        else
        do
          (x,y) <- canonize_move x y;
          optb2 <- Q x y;
          case optb2 of
            NONE => st_ex_FIRST P Q ms ((p,(x,y))::unavail)
          | SOME pr =>
            return (SOME ((x,y),pr,ms),unavail)
        od
      od)
-/
def st_ex_FIRST {α β : Type} (P : Nat → Nat → Aux.RA Prop)
    (Q : Nat → Nat → Aux.RA (Option β)) :
    List (α × Nat × Nat) → List (α × Nat × Nat) →
    Aux.RA (Option ((Nat × Nat) × β × List (α × Nat × Nat)) × List (α × Nat × Nat))
  | [], unavail => pure (none, unavail)
  | (p, x, y) :: ms, unavail => do
      let x ← coalesce_parent x
      let y ← coalesce_parent y
      let b1 ← P x y
      if ¬ b1 then st_ex_FIRST P Q ms unavail else
        let (x, y) ← canonize_move x y
        let optb2 ← Q x y
        match optb2 with
        | none => st_ex_FIRST P Q ms ((p, x, y) :: unavail)
        | some pr => return (some ((x, y), pr, ms), unavail)

/- HOL4:
  respill k x =
    do
      xd <- degrees_sub x;
      if xd < k then return ()
      else
      do
        freeze <- get_freeze_wl;
        if MEM x freeze then
        do
          add_spill_wl [x];
          set_freeze_wl (FILTER (λy. y≠x) freeze)
        od
        else return ()
      od
    od
-/
def respill (k x : Nat) : Aux.RA Unit := do
  let xd ← degrees_sub x
  if xd < k then pure () else
    let freeze ← get_freeze_wl
    if MEM x freeze then
      add_spill_wl [x]
      set_freeze_wl (FILTER (fun y => y ≠ x) freeze)
    else pure ()

/- HOL4:
  do_coalesce k =
    do
      am <- get_avail_moves_wl;
      (ores,unavail) <- st_ex_FIRST consistency_ok (bg_ok k) am [];
      add_unavail_moves_wl unavail;
      case ores of
        NONE =>
          do
            set_avail_moves_wl [];
            return F
          od
      | SOME ((x,y),(case1,case2),ms) =>
      do
        set_avail_moves_wl ms;
        
        do_coalesce_real x y case1 case2;
        unspill k;
        respill k x;
        return T
      od
    od
-/
def do_coalesce (k : Nat) : Aux.RA Prop := do
  let am ← get_avail_moves_wl
  let (ores, unavail) ← st_ex_FIRST consistency_ok (bg_ok k) am []
  add_unavail_moves_wl unavail
  match ores with
  | none =>
      set_avail_moves_wl []
      return False
  | some ((x, y), (case1, case2), ms) =>
      set_avail_moves_wl ms
      do_coalesce_real x y case1 case2
      unspill k
      respill k x
      return True

/- HOL4:
  reset_move_related ls =
    do
      d <- get_dim;
      
      st_ex_FOREACH (COUNT_LIST d) (λx. update_move_related x F);
      
      st_ex_FOREACH ls (λ(_,(x,y)).
          do
            
            bx <- is_Fixed x;
            by <- is_Fixed y;
            update_move_related x (~bx);
            update_move_related y (~by)
          od)
    od
-/
def reset_move_related {α : Type} (ls : List (α × Nat × Nat)) : Aux.RA Unit := do
  let d ← get_dim
  st_ex_FOREACH (COUNT_LIST d) (fun x => update_move_related x False)
  st_ex_FOREACH ls (fun (_, x, y) => (do
    let bx ← is_Fixed x
    let byFixed ← is_Fixed y
    update_move_related x (¬ bx)
    update_move_related y (¬ byFixed) : Aux.RA Unit))

/- HOL4:
  do_prefreeze k =
    do
      fwl_pre <- get_freeze_wl;
      fwl <- st_ex_FILTER is_not_coalesced fwl_pre [];
  
      swl_pre <- get_spill_wl;
      swl <- st_ex_FILTER is_not_coalesced swl_pre [];
      set_spill_wl swl;
  
      uam_pre <- get_unavail_moves_wl;
      uam <- st_ex_FILTER (λ(_,(x,y)).consistency_ok x y) uam_pre [];
      reset_move_related uam;
      uam <- set_unavail_moves_wl uam;
  
      (ltkfreeze,ltksimp) <- st_ex_PARTITION (move_related_sub) fwl [] [];
      add_simp_wl ltksimp;
      set_freeze_wl ltkfreeze;
      do_simplify k
    od
-/
def do_prefreeze (k : Nat) : Aux.RA Prop := do
  let fwl_pre ← get_freeze_wl
  let fwl ← st_ex_FILTER is_not_coalesced fwl_pre []
  let swl_pre ← get_spill_wl
  let swl ← st_ex_FILTER is_not_coalesced swl_pre []
  set_spill_wl swl
  let uam_pre ← get_unavail_moves_wl
  let uam ← st_ex_FILTER (fun (_, x, y) => consistency_ok x y) uam_pre []
  reset_move_related uam
  set_unavail_moves_wl uam
  let (ltkfreeze, ltksimp) ← st_ex_PARTITION move_related_sub fwl [] []
  add_simp_wl ltksimp
  set_freeze_wl ltkfreeze
  do_simplify k

/- HOL4:
  do_freeze k =
    do
      freeze <- get_freeze_wl;
      case freeze of
        [] => return F
      | x::xs =>
        do
          dec_degree x;
          push_stack x;
          set_freeze_wl xs;
          unspill k;
          return T
        od
    od
-/
def do_freeze (k : Nat) : Aux.RA Prop := do
  let freeze ← get_freeze_wl
  match freeze with
  | [] => return False
  | x :: xs =>
      dec_degree x
      push_stack x
      set_freeze_wl xs
      unspill k
      return True

/- HOL4:
  (st_ex_list_MIN_cost scost [] d k v acc = return (k,acc)) ∧
    (st_ex_list_MIN_cost scost (x::xs) d k v acc =
    if x < d then
      do
        xv <- degrees_sub x;
        cost <- return (safe_div (lookup_any x scost 0n) xv);
        if v > cost then
          st_ex_list_MIN_cost scost xs d x cost (k::acc)
        else
          st_ex_list_MIN_cost scost xs d k v (x::acc)
      od
    else
      st_ex_list_MIN_cost scost xs d k v acc)
-/
def st_ex_list_MIN_cost (scost : spt Nat) :
    List Nat → Nat → Nat → Nat → List Nat → Aux.RA (Nat × List Nat)
  | [], _, k, _, acc => pure (k, acc)
  | x :: xs, d, k, v, acc =>
      if x < d then do
        let xv ← degrees_sub x
        let cost := safe_div (misc.lookup_any x scost 0) xv
        if v > cost then st_ex_list_MIN_cost scost xs d x cost (k :: acc)
        else st_ex_list_MIN_cost scost xs d k v (x :: acc)
      else st_ex_list_MIN_cost scost xs d k v acc

/- HOL4:
  (st_ex_list_MAX_deg [] d k v acc = return (k,acc)) ∧
    (st_ex_list_MAX_deg (x::xs) d k v acc =
    if x < d then
      do
        xv <- degrees_sub x;
        if v < xv then
          st_ex_list_MAX_deg xs d x xv (k::acc)
        else
          st_ex_list_MAX_deg xs d k v (x::acc)
      od
    else
    st_ex_list_MAX_deg xs d k v acc)
-/
def st_ex_list_MAX_deg :
    List Nat → Nat → Nat → Nat → List Nat → Aux.RA (Nat × List Nat)
  | [], _, k, _, acc => pure (k, acc)
  | x :: xs, d, k, v, acc =>
      if x < d then do
        let xv ← degrees_sub x
        if v < xv then st_ex_list_MAX_deg xs d x xv (k :: acc)
        else st_ex_list_MAX_deg xs d k v (x :: acc)
      else st_ex_list_MAX_deg xs d k v acc

/- HOL4:
  do_spill scostopt k =
    do
      spills <- get_spill_wl;
      d <- get_dim;
      case spills of
        [] => return F
      | (x::xs) =>
        do
          xv <- degrees_sub x;
          (y,ys) <- case scostopt of
                NONE => st_ex_list_MAX_deg xs d x xv []
              | SOME scost => st_ex_list_MIN_cost scost xs d x (safe_div (lookup_any x scost 0n) xv) [];
          dec_degree y;
          push_stack y;
          set_spill_wl ys;
          unspill k;
          return T
        od
    od
-/
def do_spill (scostopt : Option (spt Nat)) (k : Nat) : Aux.RA Prop := do
  let spills ← get_spill_wl
  let d ← get_dim
  match spills with
  | [] => return False
  | x :: xs =>
      let xv ← degrees_sub x
      let (y, ys) ← match scostopt with
        | none => st_ex_list_MAX_deg xs d x xv []
        | some scost => st_ex_list_MIN_cost scost xs d x (safe_div (misc.lookup_any x scost 0) xv) []
      dec_degree y
      push_stack y
      set_spill_wl ys
      unspill k
      return True

/- HOL4:
  do_step scost k =
    do
      b <- do_simplify k;
      if b then return b
      else
      do
        b <- do_coalesce k;
        if b then return b
        else
        do
          b <- do_prefreeze k;
          if b then return b
          else
          do
            b <- do_freeze k;
            if b then
              return b
            else
              do
                b <- do_spill scost k;
                return b
              od
          od
        od
      od
    od
-/
def do_step (scost : Option (spt Nat)) (k : Nat) : Aux.RA Prop := do
  let b ← do_simplify k
  if b then return b else
    let b ← do_coalesce k
    if b then return b else
      let b ← do_prefreeze k
      if b then return b else
        let b ← do_freeze k
        if b then return b else do_spill scost k

/- HOL4:
  (rpt_do_step scost k 0 = return ()) ∧
    (rpt_do_step scost k (SUC c) =
    do
      b <- do_step scost k;
      if b then rpt_do_step scost k c else return ()
    od)
-/
def rpt_do_step (scost : Option (spt Nat)) (k : Nat) : Nat → Aux.RA Unit
  | 0 => pure ()
  | c + 1 => do
      let b ← do_step scost k
      if b then rpt_do_step scost k c else pure ()

/- HOL4:
  (remove_colours (ls:num list) [] = return []) ∧
    
    (remove_colours [] (ks:num list) = return ks) ∧
    
    (remove_colours (x::xs) ks =
      do
        cx <- node_tag_sub x;
        r <-
        (case cx of
          Fixed c =>
            remove_colours xs (FILTER (λx.x ≠ c) ks)
        | _ =>
            remove_colours xs ks);
        return r
      od)
-/
def remove_colours : List Nat → List Nat → Aux.RA (List Nat)
  | _, [] => pure []
  | [], ks => pure ks
  | x :: xs, ks => do
      let cx ← node_tag_sub x
      match cx with
      | .Fixed c => remove_colours xs (FILTER (fun x => x ≠ c) ks)
      | _ => remove_colours xs ks

/- HOL4:
  assign_Atemp_tag ks prefs n =
    do
      ntag <- node_tag_sub n;
      case ntag of
        Atemp =>
        do
          adjs <- adj_ls_sub n;
          ks <- remove_colours adjs ks;
          case ks of
            [] => update_node_tag n Stemp
          | (x::_) =>
            do
              c <- prefs n ks; 
              case c of
                NONE =>
                update_node_tag n (Fixed x)
              | SOME y =>
                update_node_tag n (Fixed y)
            od
        od
      | _ => return ()
    od
-/
def assign_Atemp_tag (ks : List Nat) (prefs : Nat → List Nat → Aux.RA (Option Nat))
    (n : Nat) : Aux.RA Unit := do
  let ntag ← node_tag_sub n
  match ntag with
  | .Atemp =>
      let adjs ← adj_ls_sub n
      let ks ← remove_colours adjs ks
      match ks with
      | [] => update_node_tag n .Stemp
      | x :: _ =>
          let c ← prefs n ks
          match c with
          | none => update_node_tag n (.Fixed x)
          | some y => update_node_tag n (.Fixed y)
  | _ => pure ()

/- HOL4:
  assign_Atemps k ls prefs =
    do
      d <- get_dim;
      ls <- return (FILTER (λn. n < d) ls);
      ks <- return (GENLIST (\x.x) k);
      cs <- return (GENLIST (\x.x) d); 
      
      st_ex_FOREACH ls (assign_Atemp_tag ks prefs);
      
      st_ex_FOREACH cs (assign_Atemp_tag ks prefs)
    od
-/
def assign_Atemps (k : Nat) (ls : List Nat) (prefs : Nat → List Nat → Aux.RA (Option Nat)) :
    Aux.RA Unit := do
  let d ← get_dim
  let ls := FILTER (fun n => n < d) ls
  let ks := GENLIST id k
  let cs := GENLIST id d
  st_ex_FOREACH ls (assign_Atemp_tag ks prefs)
  st_ex_FOREACH cs (assign_Atemp_tag ks prefs)

/- HOL4:
  (tag_col (Fixed n) = n) ∧
    (tag_col _ = 0n)
-/
def tag_col : tag → Nat
  | .Fixed n => n
  | _ => 0

/- HOL4:
  (unbound_colour col [] = col) ∧
    (unbound_colour col ((x:num)::xs) =
      if col < x then
        col
      else if x = col then
        unbound_colour (col+1) xs
      else
        unbound_colour col xs)
-/
def unbound_colour : Nat → List Nat → Nat
  | col, [] => col
  | col, x :: xs => if col < x then col
      else if x = col then unbound_colour (col + 1) xs else unbound_colour col xs

/- HOL4:
  assign_Stemp_tag k prefs n =
    do
      ntag <- node_tag_sub n;
      case ntag of
        Stemp =>
        do
          adjs <- adj_ls_sub n;
          tags <- st_ex_MAP node_tag_sub adjs;
          let bads = sort (λx y. x≤y) (MAP tag_col tags) in
          do
            c <- prefs n bads;
            case c of
              NONE =>
                update_node_tag n (Fixed (unbound_colour k bads))
            | SOME y =>
                update_node_tag n (Fixed y)
          od
        od
      | _ => return ()
    od
-/
def assign_Stemp_tag (k : Nat) (prefs : Nat → List Nat → Aux.RA (Option Nat)) (n : Nat) :
    Aux.RA Unit := do
  let ntag ← node_tag_sub n
  match ntag with
  | .Stemp =>
      let adjs ← adj_ls_sub n
      let tags ← st_ex_MAP node_tag_sub adjs
      let bads := mllist.sort (fun x y => x ≤ y) (MAP tag_col tags)
      let c ← prefs n bads
      match c with
      | none => update_node_tag n (.Fixed (unbound_colour k bads))
      | some y => update_node_tag n (.Fixed y)
  | _ => pure ()

/- HOL4:
  assign_Stemps k prefs =
    do
      d <- get_dim;
      cs <- return (GENLIST (\x.x) d);
      st_ex_FOREACH cs (assign_Stemp_tag k prefs)
    od
-/
def assign_Stemps (k : Nat) (prefs : Nat → List Nat → Aux.RA (Option Nat)) : Aux.RA Unit := do
  let d ← get_dim
  let cs := GENLIST id d
  st_ex_FOREACH cs (assign_Stemp_tag k prefs)

/- HOL4:
  (first_match_col ks [] = return NONE) ∧
    (first_match_col ks (x::xs) =
      do
        c <- node_tag_sub x;
        case c of
          Fixed m =>
            if MEM m ks then return (SOME m) else first_match_col ks xs
        | _ => first_match_col ks xs
      od)
-/
def first_match_col (ks : List Nat) : List Nat → Aux.RA (Option Nat)
  | [] => pure none
  | x :: xs => do
      let c ← node_tag_sub x
      match c with
      | .Fixed m => if MEM m ks then pure (some m) else first_match_col ks xs
      | _ => first_match_col ks xs

/- HOL4: algorithm = Simple | IRC -/
inductive algorithm where
  | Simple | IRC
  deriving Inhabited
export algorithm (Simple IRC)

/- HOL4:
  handle_Subscript x f = (λstate. case x state of
    (M_success y,state) => (M_success y,state)
  | (M_failure (Fail e1),state) => (M_failure (Fail e1),state)
  | (M_failure Subscript,state) => f state)
-/
def handle_Subscript {α : Type} (x f : Aux.RA α) : Aux.RA α := fun s =>
  match x s with
  | (.M_failure .Subscript, s') => f s'
  | res => res

/- HOL4:
  handle_Fail x f = (λstate. case x state of
    (M_success y,state) => (M_success y,state)
  | (M_failure (Fail e1),state) => f e1 state
  | (M_failure Subscript,state) => (M_failure Subscript,state))
-/
def handle_Fail {α : Type} (x : Aux.RA α) (f : HOL.string → Aux.RA α) : Aux.RA α := fun s =>
  match x s with
  | (.M_failure (.Fail e), s') => f e s'
  | res => res

/- HOL4:
  ira_state = <| adj_ls : num # num list; node_tag : num # tag; degrees : num # num;
    dim : num; simp_wl : num list; spill_wl : num list; freeze_wl : num list;
    avail_moves_wl : (num # num # num) list; unavail_moves_wl : (num # num # num) list;
    coalesced : num # num; move_related : num # bool; stack : num list |>
-/
structure ira_state where
  adj_ls : Nat × List Nat
  node_tag : Nat × tag
  degrees : Nat × Nat
  dim : Nat
  simp_wl : List Nat
  spill_wl : List Nat
  freeze_wl : List Nat
  avail_moves_wl : List (Nat × Nat × Nat)
  unavail_moves_wl : List (Nat × Nat × Nat)
  coalesced : Nat × Nat
  move_related : Nat × Prop
  stack : List Nat
  deriving Inhabited

/- HOL4:
  run_ira_state x state =
    run x (ra_state (REPLICATE (FST state.adj_ls) (SND state.adj_ls))
      (REPLICATE (FST state.node_tag) (SND state.node_tag))
      (REPLICATE (FST state.degrees) (SND state.degrees)) state.dim state.simp_wl
      state.spill_wl state.freeze_wl state.avail_moves_wl state.unavail_moves_wl
      (REPLICATE (FST state.coalesced) (SND state.coalesced))
      (REPLICATE (FST state.move_related) (SND state.move_related)) state.stack)
-/
def run_ira_state {α ε : Type} (x : M ra_state α ε) (s : ira_state) : exc α ε :=
  run x (ra_state.mk (REPLICATE s.adj_ls.1 s.adj_ls.2)
    (REPLICATE s.node_tag.1 s.node_tag.2)
    (REPLICATE s.degrees.1 s.degrees.2) s.dim s.simp_wl s.spill_wl s.freeze_wl
    s.avail_moves_wl s.unavail_moves_wl
    (REPLICATE s.coalesced.1 s.coalesced.2)
    (REPLICATE s.move_related.1 s.move_related.2) s.stack)

/- HOL4:
  mk_tags n fs fa =
    do
      inds <- return (GENLIST (\x.x) n);
      st_ex_FOREACH inds
      (λi.
        let v = fa i in
        let remainder = v MOD 4 in
        if remainder = 1 then
          (case lookup v fs of
            NONE => update_node_tag i Atemp
          | SOME () => update_node_tag i Stemp)
        else if remainder = 3 then
          update_node_tag i Stemp
        else
          update_node_tag i (Fixed (v DIV 2)))
    od
-/
def mk_tags (n : Nat) (fs : num_set) (fa : Nat → Nat) : Aux.RA Unit :=
  st_ex_FOREACH (GENLIST id n) (fun i =>
    let v := fa i
    let remainder := v % 4
    if remainder = 1 then
      match sptree.lookup v fs with
      | none => update_node_tag i .Atemp
      | some () => update_node_tag i .Stemp
    else if remainder = 3 then update_node_tag i .Stemp
    else update_node_tag i (.Fixed (v / 2)))

/- HOL4:
  (mk_graph ta (Delta w r) liveout =
      do
        wta  <- return(MAP ta w);
        rta  <- return(MAP ta r);
        live <- extend_clique wta liveout;
        live <- return (FILTER (λx. ¬MEM x wta) live);
        livein <- extend_clique rta live;
        return livein
      od) ∧
    (mk_graph ta (Set t) liveout =
      do
        live <- return(MAP ta (MAP FST (toAList t)));
        clique_insert_edge live;
        return live
      od) ∧
    (mk_graph ta (Branch topt t1 t2) liveout =
      do
        t1_live <- mk_graph ta t1 liveout;
        t2_live <- mk_graph ta t2 liveout;
        (case topt of
          NONE =>
          do
            livein <- extend_clique t1_live t2_live;
            return livein
          od
        | SOME t =>
          do
            clashes <- return (MAP ta (MAP FST (toAList t)));
            clique_insert_edge clashes;
            return clashes
          od)
      od) ∧
    (mk_graph ta (Seq t1 t2) liveout =
      do
        live <- mk_graph ta t2 liveout;
        mk_graph ta t1 live
      od)
-/
def mk_graph (ta : Nat → Nat) : clash_tree → List Nat → Aux.RA (List Nat)
  | .Delta w r, liveout => do
      let wta := MAP ta w
      let rta := MAP ta r
      let live ← extend_clique wta liveout
      let live := FILTER (fun x => ¬ MEM x wta) live
      extend_clique rta live
  | .Set t, _ => do
      let live := MAP ta (MAP Prod.fst (sptree.toAList t))
      clique_insert_edge live
      return live
  | .Branch topt t1 t2, liveout => do
      let t1_live ← mk_graph ta t1 liveout
      let t2_live ← mk_graph ta t2 liveout
      match topt with
      | none => extend_clique t1_live t2_live
      | some t =>
          let clashes := MAP ta (MAP Prod.fst (sptree.toAList t))
          clique_insert_edge clashes
          return clashes
  | .Seq t1 t2, liveout => do
      let live ← mk_graph ta t2 liveout
      mk_graph ta t1 live

/- HOL4:
  sp_default t i =
    (case lookup i t of NONE => if is_phy_var i then i DIV 2 else 0 | SOME x => x)
-/
def sp_default (t : spt Nat) (i : Nat) : Nat :=
  match sptree.lookup i t with
  | none => if is_phy_var i then i / 2 else 0
  | some x => x

/- HOL4:
  (extend_graph ta [] = return ()) ∧
    (extend_graph ta ((x,y)::xs) =
    do
      insert_edge (ta x) (ta y);
      extend_graph ta xs
    od)
-/
def extend_graph {α : Type} (ta : α → Nat) : List (α × α) → Aux.RA Unit
  | [] => pure ()
  | (x, y) :: xs => do
      insert_edge (ta x) (ta y)
      extend_graph ta xs

/- HOL4:
  init_ra_state ct forced fs (ta,fa,n) =
    do
      mk_graph (sp_default ta) ct []; 
      extend_graph (sp_default ta) forced;
      mk_tags n fs (sp_default fa);
    od
-/
def init_ra_state (ct : clash_tree) (forced : List (Nat × Nat)) (fs : num_set)
    (bij : spt Nat × spt Nat × Nat) : Aux.RA Unit := do
  let (ta, fa, n) := bij
  let _ ← mk_graph (sp_default ta) ct []
  extend_graph (sp_default ta) forced
  mk_tags n fs (sp_default fa)

/- HOL4:
  do_upd_coalesce i =
    update_coalesced i (0+i)
-/
def do_upd_coalesce (i : Nat) : Aux.RA Unit := update_coalesced i (0 + i)

/- HOL4:
  init_alloc1_heu moves d k =
    do
      ds <- return (COUNT_LIST d);
  
      
      allocs <- st_ex_FILTER is_Atemp ds []; 
  
      st_ex_FOREACH ds 
        (λi.
        do
          adjls <- adj_ls_sub i;
          fills <- st_ex_FILTER (λv. considered_var k v) adjls [];
          update_degrees i (LENGTH fills);
        od
        );
  
      st_ex_FOREACH ds do_upd_coalesce;
      set_avail_moves_wl (sort_moves moves);
      reset_move_related moves;
  
      (ltk,gtk) <- st_ex_PARTITION (split_degree d k) allocs [] [];
      (ltkfreeze,ltksimp) <- st_ex_PARTITION (move_related_sub) ltk [] [];
      set_spill_wl gtk;
      set_simp_wl ltksimp;
      set_freeze_wl ltkfreeze;
  
      return (LENGTH allocs)
    od
-/
def init_alloc1_heu (moves : List (Nat × Nat × Nat)) (d k : Nat) : Aux.RA Nat := do
  let ds := COUNT_LIST d
  let allocs ← st_ex_FILTER is_Atemp ds []
  st_ex_FOREACH ds (fun i => (do
    let adjls ← adj_ls_sub i
    let fills ← st_ex_FILTER (considered_var k) adjls []
    update_degrees i (LENGTH fills) : Aux.RA Unit))
  st_ex_FOREACH ds do_upd_coalesce
  set_avail_moves_wl (sort_moves moves)
  reset_move_related moves
  let (ltk, gtk) ← st_ex_PARTITION (split_degree d k) allocs [] []
  let (ltkfreeze, ltksimp) ← st_ex_PARTITION move_related_sub ltk [] []
  set_spill_wl gtk
  set_simp_wl ltksimp
  set_freeze_wl ltkfreeze
  return LENGTH allocs

/- HOL4:
  do_alloc1 moves scost k =
    do
      d <- get_dim;
      l <- init_alloc1_heu moves d k;
      rpt_do_step scost k l;
      st <- get_stack;
      return st
    od
-/
def do_alloc1 (moves : List (Nat × Nat × Nat)) (scost : Option (spt Nat)) (k : Nat) :
    Aux.RA (List Nat) := do
  let d ← get_dim
  let l ← init_alloc1_heu moves d k
  rpt_do_step scost k l
  get_stack

/- HOL4:
  (extract_tag t = case t of
      Fixed m => m
    | _ => 0)
-/
def extract_tag : tag → Nat
  | .Fixed m => m
  | _ => 0

/- HOL4:
  extract_color ta =
    do
      taa <- return (toAList ta);
      itags <- st_ex_MAP (λ(k,v).
        do
          t <- node_tag_sub v;
          return (k,extract_tag t)
        od) taa; 
      return (fromAList itags)
    od
-/
def extract_color (ta : spt Nat) : Aux.RA (spt Nat) := do
  let taa := sptree.toAList ta
  let itags ← st_ex_MAP (fun (k, v) => (do
    let t ← node_tag_sub v
    return (k, extract_tag t) : Aux.RA (Nat × Nat))) taa
  return sptree.fromAList itags

/- HOL4:
  pri_move_insert p x y acc =
    case lookup x acc of
      NONE =>
        insert x [(p,y)] acc
    | SOME ls =>
        insert x ((p,y)::ls) acc
-/
def pri_move_insert {α β : Type} (p : α) (x : Nat) (y : β) (acc : spt (List (α × β))) :
    spt (List (α × β)) :=
  match sptree.lookup x acc with
  | none => sptree.insert x [(p, y)] acc
  | some ls => sptree.insert x ((p, y) :: ls) acc

/- HOL4:
  undir_move_insert p x y acc =
      pri_move_insert p x y (pri_move_insert p y x acc)
-/
def undir_move_insert {α : Type} (p : α) (x y : Nat) (acc : spt (List (α × Nat))) :
    spt (List (α × Nat)) := pri_move_insert p x y (pri_move_insert p y x acc)

/- HOL4:
  (moves_to_sp [] acc = acc) ∧
    (moves_to_sp (move::xs) acc =
      let (p,x,y) = move in
      moves_to_sp xs (undir_move_insert p x y acc))
-/
def moves_to_sp {α : Type} : List (α × Nat × Nat) → spt (List (α × Nat)) → spt (List (α × Nat))
  | [], acc => acc
  | (p, x, y) :: xs, acc => moves_to_sp xs (undir_move_insert p x y acc)

/- HOL4:
  resort_moves acc =
    map (λls. MAP SND (sort_moves ls)) acc
-/
def resort_moves {α : Type} (acc : spt (List (Nat × α))) : spt (List α) :=
  sptree.map (fun ls => MAP Prod.snd (sort_moves ls)) acc

/- HOL4:
  coalesce_root x =
    do
      xt <- coalesced_sub x;
      bx <- is_Fixed xt;
      if bx then
        return xt
      else
        if x <= xt then
          return x
        else
          coalesce_root xt
    od
-/
def coalesce_root (x : Nat) : Aux.RA Nat := do
  let xt ← coalesced_sub x
  let bx ← is_Fixed xt
  if bx then return xt
  else if x ≤ xt then return x else coalesce_root xt
termination_by x
decreasing_by omega

/- HOL4:
  biased_pref mtable n ks =
    do
      d <- get_dim;
      if n < d then
      do
        v <- coalesce_root n;
        let vs = case lookup n mtable of NONE => [] | SOME vs => vs in
        handle_Subscript (first_match_col ks (v::vs)) (return NONE)
      od
      else
        return NONE
    od
-/
def biased_pref (mtable : spt (List Nat)) (n : Nat) (ks : List Nat) : Aux.RA (Option Nat) := do
  let d ← get_dim
  if n < d then
    let v ← coalesce_root n
    let vs := match sptree.lookup n mtable with | none => [] | some vs => vs
    handle_Subscript (first_match_col ks (v :: vs)) (pure none)
  else pure none

/- HOL4:
  full_consistency_ok k x y =
    if x = y then
      return F 
    else
    do
      d <- get_dim;
      if x ≥ d ∨ y ≥ d then return F
      else
      do
        adjy <- adj_ls_sub y; 
        if sorted_mem x adjy then return F
        else
        do
          bx <- is_Fixed_k k x;
          by <- is_Fixed_k k y;
          ax <- is_Atemp x;
          ay <- is_Atemp y;
          return ((bx ∨ ax) ∧ (by ∨ ay) ∧ ¬(bx ∧ by) );
        od
      od
    od
-/
def full_consistency_ok (k x y : Nat) : Aux.RA Prop :=
  if x = y then pure False else do
    let d ← get_dim
    if x ≥ d ∨ y ≥ d then pure False else
      let adjy ← adj_ls_sub y
      if sorted_mem x adjy then pure False else
        let bx ← is_Fixed_k k x
        let byFixed ← is_Fixed_k k y
        let ax ← is_Atemp x
        let ay ← is_Atemp y
        return (bx ∨ ax) ∧ (byFixed ∨ ay) ∧ ¬ (bx ∧ byFixed)

/- HOL4:
  update_move spta (p:num,(x:num,y:num)) =
    let spx:num = spta x in
    let spy:num = spta y in
    if spx ≤ spy then
      (p, (spx,spy))
    else
      (p, (spy,spx))
-/
def update_move (spta : Nat → Nat) (move : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (p, x, y) := move
  let spx := spta x
  let spy := spta y
  if spx ≤ spy then (p, spx, spy) else (p, spy, spx)

/- HOL4:
  (neg_first_match_col k bads [] = return NONE) ∧
    (neg_first_match_col k bads (x::xs) =
      do
        c <- node_tag_sub x;
        case c of
          Fixed m =>
            if MEM m bads ∨ m < k
            then neg_first_match_col k bads xs
            else return (SOME m)
        | _ => neg_first_match_col k bads xs
      od)
-/
def neg_first_match_col (k : Nat) (bads : List Nat) : List Nat → Aux.RA (Option Nat)
  | [] => pure none
  | x :: xs => do
      let c ← node_tag_sub x
      match c with
      | .Fixed m =>
          if MEM m bads ∨ m < k then neg_first_match_col k bads xs else pure (some m)
      | _ => neg_first_match_col k bads xs

/- HOL4:
  neg_biased_pref k mtable n bads =
    do
      d <- get_dim;
      if n < d then
      do
        let vs = case lookup n mtable of NONE => [] | SOME vs => vs in
        handle_Subscript (neg_first_match_col k bads vs) (return NONE)
      od
      else
        return NONE
    od
-/
def neg_biased_pref (k : Nat) (mtable : spt (List Nat)) (n : Nat) (bads : List Nat) :
    Aux.RA (Option Nat) := do
  let d ← get_dim
  if n < d then
    let vs := match sptree.lookup n mtable with | none => [] | some vs => vs
    handle_Subscript (neg_first_match_col k bads vs) (pure none)
  else pure none

/- HOL4:
  do_reg_alloc alg scost k moves ct forced fs (ta,fa,n) =
    do
      init_ra_state ct forced fs (ta,fa,n);
      moves0 <- return (MAP (update_move (sp_default ta)) moves);
      moves <- st_ex_FILTER (λ(_,(x,y)).full_consistency_ok k x y) moves0 [];
      ls <- do_alloc1 (if alg = Simple then [] else moves) scost k;
      mvs <- return (resort_moves (moves_to_sp moves0 LN));
      assign_Atemps k ls (biased_pref mvs);
      assign_Stemps k (neg_biased_pref k mvs);
      spcol <- extract_color ta;
      return spcol 
    od
-/
def do_reg_alloc (alg : algorithm) (scost : Option (spt Nat)) (k : Nat)
    (moves : List (Nat × Nat × Nat)) (ct : clash_tree) (forced : List (Nat × Nat))
    (fs : num_set) (bij : spt Nat × spt Nat × Nat) : Aux.RA (spt Nat) := do
  let (ta, _, _) := bij
  init_ra_state ct forced fs bij
  let moves0 := MAP (update_move (sp_default ta)) moves
  let moves ← st_ex_FILTER (fun (_, x, y) => full_consistency_ok k x y) moves0 []
  let ls ← do_alloc1 (if alg = Simple then [] else moves) scost k
  let mvs := resort_moves (moves_to_sp moves0 .LN)
  assign_Atemps k ls (biased_pref mvs)
  assign_Stemps k (neg_biased_pref k mvs)
  extract_color ta

/- HOL4:
  reg_alloc_aux alg scost k moves ct forced fs (ta,fa,n) =
      run_ira_state (do_reg_alloc alg scost k moves ct forced fs (ta,fa,n))
                        <| adj_ls    := (n, [])
                         ; node_tag  := (n, Atemp)
                         ; degrees   := (n, 0)
                         ; dim       := n
                         ; simp_wl   := []
                         ; spill_wl  := []
                         ; freeze_wl := []
                         ; avail_moves_wl   := []
                         ; unavail_moves_wl := []
                         ; coalesced := (n,0)
                         ; move_related := (n,F)
                         ; stack     := [] |>
-/
def reg_alloc_aux (alg : algorithm) (scost : Option (spt Nat)) (k : Nat)
    (moves : List (Nat × Nat × Nat)) (ct : clash_tree) (forced : List (Nat × Nat))
    (fs : num_set) (bij : spt Nat × spt Nat × Nat) : exc (spt Nat) state_exn :=
  let n := bij.2.2
  run_ira_state (do_reg_alloc alg scost k moves ct forced fs bij)
    { adj_ls := (n, []), node_tag := (n, .Atemp), degrees := (n, 0), dim := n,
      simp_wl := [], spill_wl := [], freeze_wl := [], avail_moves_wl := [],
      unavail_moves_wl := [], coalesced := (n, 0), move_related := (n, False), stack := [] }

/- HOL4:
  reg_alloc alg scost k moves ct forced fs =
      reg_alloc_aux alg scost k moves ct forced fs (mk_bij ct)
-/
def reg_alloc (alg : algorithm) (scost : Option (spt Nat)) (k : Nat)
    (moves : List (Nat × Nat × Nat)) (ct : clash_tree) (forced : List (Nat × Nat))
    (fs : num_set) : exc (spt Nat) state_exn :=
  reg_alloc_aux alg scost k moves ct forced fs (mk_bij ct)

/- HOL4: tag_CASE x f v v0 = case x of Fixed n => f n | Atemp => v | Stemp => v0 -/
def tag_CASE {α : Type} (x : tag) (f : Nat → α) (v v0 : α) : α :=
  match x with
  | .Fixed n => f n
  | .Atemp => v
  | .Stemp => v0

/- HOL4: clash_tree_CASE x f f0 f1 f2 = case x of
    Delta w r => f w r | Set s => f0 s | Branch o t1 t2 => f1 o t1 t2 | Seq t1 t2 => f2 t1 t2 -/
def clash_tree_CASE {α : Type} (x : clash_tree)
    (f : List Nat → List Nat → α) (f0 : num_set → α)
    (f1 : Option num_set → clash_tree → clash_tree → α)
    (f2 : clash_tree → clash_tree → α) : α :=
  match x with
  | .Delta w r => f w r
  | .Set s => f0 s
  | .Branch o t1 t2 => f1 o t1 t2
  | .Seq t1 t2 => f2 t1 t2


/- HOL4: (∀a0. tag_size (Fixed a0) = 1 + a0) ∧ tag_size Atemp = 0 ∧ tag_size Stemp = 0 -/
def tag_size : tag → Nat
  | .Fixed n => 1 + n
  | .Atemp | .Stemp => 0

/- HOL4: (∀a0. state_exn_size (Fail a0) = 1 + list_size char_size a0) ∧ state_exn_size Subscript = 0 -/
def state_exn_size : state_exn → Nat
  | .Fail s => 1 + list_size char_size s
  | .Subscript => 0

/- HOL4: (∀a0 f v. state_exn_CASE (Fail a0) f v = f a0) ∧ ∀f v. state_exn_CASE Subscript f v = v -/
def state_exn_CASE {α : Type} (x : state_exn) (f : HOL.string → α) (v : α) : α :=
  match x with | .Fail s => f s | .Subscript => v

/- HOL4: ∀x. algorithm_size x = 0 -/
def algorithm_size (_ : algorithm) : Nat := 0

/- HOL4: ∀x v0 v1. (case x of Simple => v0 | IRC => v1) = (λm. if m = 0 then v0 else v1) (algorithm2num x) -/
def algorithm_CASE {α : Type} (x : algorithm) (v0 v1 : α) : α :=
  match x with | .Simple => v0 | .IRC => v1

/- HOL4: algorithm2num Simple = 0 ∧ algorithm2num IRC = 1 -/
def algorithm2num : algorithm → Nat
  | .Simple => 0
  | .IRC => 1

/- HOL4: num2algorithm 0 = Simple ∧ num2algorithm 1 = IRC -/
opaque Aux.num2algorithm_unspecified (_ : Nat) : algorithm := .Simple

/- HOL4: num2algorithm 0 = Simple ∧ num2algorithm 1 = IRC -/
def num2algorithm (n : Nat) : algorithm :=
  if n = 0 then .Simple else if n = 1 then .IRC else Aux.num2algorithm_unspecified n

/- HOL4: (∀a0 a1. clash_tree_size (Delta a0 a1) = 1 + (list_size (λx. x) a0 + list_size (λx. x) a1)) ∧
  (∀a0. clash_tree_size (Set a0) = 1 + spt_size one_size a0) ∧
  (∀a0 a1 a2.
     clash_tree_size (Branch a0 a1 a2) =
     1 + (option_size (spt_size one_size) a0 + (clash_tree_size a1 + clash_tree_size a2))) ∧
  ∀a0 a1. clash_tree_size (Seq a0 a1) = 1 + (clash_tree_size a0 + clash_tree_size a1) -/
def clash_tree_size : clash_tree → Nat
  | .Delta w r => 1 + (list_size id w + list_size id r)
  | .Set s => 1 + sptree.spt_size one_size s
  | .Branch o l r => 1 + (option_size (sptree.spt_size one_size) o + (clash_tree_size l + clash_tree_size r))
  | .Seq l r => 1 + (clash_tree_size l + clash_tree_size r)

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with adj_ls updated_by f = ra_state (f l) l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 -/
def ra_state.adj_ls_fupd (f : (List (List Nat)) → (List (List Nat))) (s : ra_state) : ra_state :=
  {s with adj_ls := f s.adj_ls}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with node_tag updated_by f =
    ra_state l (f l0) l1 n l2 l3 l4 l5 l6 l7 l8 l9 -/
def ra_state.node_tag_fupd (f : (List tag) → (List tag)) (s : ra_state) : ra_state :=
  {s with node_tag := f s.node_tag}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with degrees updated_by f =
    ra_state l l0 (f l1) n l2 l3 l4 l5 l6 l7 l8 l9 -/
def ra_state.degrees_fupd (f : (List Nat) → (List Nat)) (s : ra_state) : ra_state :=
  {s with degrees := f s.degrees}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with dim updated_by f = ra_state l l0 l1 (f n) l2 l3 l4 l5 l6 l7 l8 l9 -/
def ra_state.dim_fupd (f : (Nat) → (Nat)) (s : ra_state) : ra_state :=
  {s with dim := f s.dim}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with simp_wl updated_by f =
    ra_state l l0 l1 n (f l2) l3 l4 l5 l6 l7 l8 l9 -/
def ra_state.simp_wl_fupd (f : (List Nat) → (List Nat)) (s : ra_state) : ra_state :=
  {s with simp_wl := f s.simp_wl}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with spill_wl updated_by f =
    ra_state l l0 l1 n l2 (f l3) l4 l5 l6 l7 l8 l9 -/
def ra_state.spill_wl_fupd (f : (List Nat) → (List Nat)) (s : ra_state) : ra_state :=
  {s with spill_wl := f s.spill_wl}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with freeze_wl updated_by f =
    ra_state l l0 l1 n l2 l3 (f l4) l5 l6 l7 l8 l9 -/
def ra_state.freeze_wl_fupd (f : (List Nat) → (List Nat)) (s : ra_state) : ra_state :=
  {s with freeze_wl := f s.freeze_wl}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with avail_moves_wl updated_by f =
    ra_state l l0 l1 n l2 l3 l4 (f l5) l6 l7 l8 l9 -/
def ra_state.avail_moves_wl_fupd (f : (List (Nat × Nat × Nat)) → (List (Nat × Nat × Nat))) (s : ra_state) : ra_state :=
  {s with avail_moves_wl := f s.avail_moves_wl}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with unavail_moves_wl updated_by f =
    ra_state l l0 l1 n l2 l3 l4 l5 (f l6) l7 l8 l9 -/
def ra_state.unavail_moves_wl_fupd (f : (List (Nat × Nat × Nat)) → (List (Nat × Nat × Nat))) (s : ra_state) : ra_state :=
  {s with unavail_moves_wl := f s.unavail_moves_wl}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with coalesced updated_by f =
    ra_state l l0 l1 n l2 l3 l4 l5 l6 (f l7) l8 l9 -/
def ra_state.coalesced_fupd (f : (List Nat) → (List Nat)) (s : ra_state) : ra_state :=
  {s with coalesced := f s.coalesced}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with move_related updated_by f =
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 (f l8) l9 -/
def ra_state.move_related_fupd (f : (List Prop) → (List Prop)) (s : ra_state) : ra_state :=
  {s with move_related := f s.move_related}

/- HOL4: ∀f l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9.
    ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 l9 with stack updated_by f = ra_state l l0 l1 n l2 l3 l4 l5 l6 l7 l8 (f l9) -/
def ra_state.stack_fupd (f : (List Nat) → (List Nat)) (s : ra_state) : ra_state :=
  {s with stack := f s.stack}

namespace Aux
abbrev ra_state_fields := (List (List Nat)) × (List tag) × (List Nat) × (Nat) × (List Nat) × (List Nat) × (List Nat) × (List (Nat × Nat × Nat)) × (List (Nat × Nat × Nat)) × (List Nat) × (List Prop) × (List Nat)
end Aux

/- HOL4: (∀a. ra_state_ABS (ra_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ra_state_REP (ra_state_ABS r) = r -/
opaque Aux.ra_state_bij : HOL.Aux.DatatypeBijection Aux.ra_state_fields ra_state := {
  abs := fun ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  rep := fun s => (s.adj_ls, s.node_tag, s.degrees, s.dim, s.simp_wl, s.spill_wl, s.freeze_wl, s.avail_moves_wl, s.unavail_moves_wl, s.coalesced, s.move_related, s.stack)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro s; rcases s with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩; rfl
}

/- HOL4: (∀a. ra_state_ABS (ra_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ra_state_REP (ra_state_ABS r) = r -/
def ra_state_ABS := Aux.ra_state_bij.abs

/- HOL4: (∀a. ra_state_ABS (ra_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ra_state_REP (ra_state_ABS r) = r -/
def ra_state_REP := Aux.ra_state_bij.rep

/- HOL4: ra_state_CONS = ra_state_ABS -/
abbrev ra_state_CONS := ra_state_ABS

/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 f.
    ra_state_CASE (ra_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) f = f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 -/
def ra_state_CASE {α : Type} (s : ra_state)
    (f : (List (List Nat)) → (List tag) → (List Nat) → (Nat) → (List Nat) → (List Nat) → (List Nat) → (List (Nat × Nat × Nat)) → (List (Nat × Nat × Nat)) → (List Nat) → (List Prop) → (List Nat) → α) : α :=
  f s.adj_ls s.node_tag s.degrees s.dim s.simp_wl s.spill_wl s.freeze_wl s.avail_moves_wl s.unavail_moves_wl s.coalesced s.move_related s.stack

/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11.
    ra_state_size (ra_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
    1 +
    (list_size (list_size (λx. x)) a0 +
     (list_size tag_size a1 +
      (list_size (λx. x) a2 +
       (a3 +
        (list_size (λx. x) a4 +
         (list_size (λx. x) a5 +
          (list_size (λx. x) a6 +
           (list_size (pair_size (λx. x) (pair_size (λx. x) (λx. x))) a7 +
            (list_size (pair_size (λx. x) (pair_size (λx. x) (λx. x))) a8 +
             (list_size (λx. x) a9 + (list_size bool_size a10 + list_size (λx. x) a11))))))))))) -/
def ra_state_size (s : ra_state) : Nat :=
  1 + (list_size (list_size id) s.adj_ls +
    list_size tag_size s.node_tag +
    list_size id s.degrees +
    s.dim +
    list_size id s.simp_wl +
    list_size id s.spill_wl +
    list_size id s.freeze_wl +
    list_size (pair_size id (pair_size id id)) s.avail_moves_wl +
    list_size (pair_size id (pair_size id id)) s.unavail_moves_wl +
    list_size id s.coalesced +
    list_size bool_size s.move_related +
    list_size id s.stack)

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with adj_ls updated_by f = ira_state (f p) p0 p1 n l l0 l1 l2 l3 p2 p3 l4 -/
def ira_state.adj_ls_fupd (f : (Nat × List Nat) → (Nat × List Nat)) (s : ira_state) : ira_state :=
  {s with adj_ls := f s.adj_ls}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with node_tag updated_by f =
    ira_state p (f p0) p1 n l l0 l1 l2 l3 p2 p3 l4 -/
def ira_state.node_tag_fupd (f : (Nat × tag) → (Nat × tag)) (s : ira_state) : ira_state :=
  {s with node_tag := f s.node_tag}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with degrees updated_by f =
    ira_state p p0 (f p1) n l l0 l1 l2 l3 p2 p3 l4 -/
def ira_state.degrees_fupd (f : (Nat × Nat) → (Nat × Nat)) (s : ira_state) : ira_state :=
  {s with degrees := f s.degrees}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with dim updated_by f = ira_state p p0 p1 (f n) l l0 l1 l2 l3 p2 p3 l4 -/
def ira_state.dim_fupd (f : (Nat) → (Nat)) (s : ira_state) : ira_state :=
  {s with dim := f s.dim}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with simp_wl updated_by f =
    ira_state p p0 p1 n (f l) l0 l1 l2 l3 p2 p3 l4 -/
def ira_state.simp_wl_fupd (f : (List Nat) → (List Nat)) (s : ira_state) : ira_state :=
  {s with simp_wl := f s.simp_wl}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with spill_wl updated_by f =
    ira_state p p0 p1 n l (f l0) l1 l2 l3 p2 p3 l4 -/
def ira_state.spill_wl_fupd (f : (List Nat) → (List Nat)) (s : ira_state) : ira_state :=
  {s with spill_wl := f s.spill_wl}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with freeze_wl updated_by f =
    ira_state p p0 p1 n l l0 (f l1) l2 l3 p2 p3 l4 -/
def ira_state.freeze_wl_fupd (f : (List Nat) → (List Nat)) (s : ira_state) : ira_state :=
  {s with freeze_wl := f s.freeze_wl}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with avail_moves_wl updated_by f =
    ira_state p p0 p1 n l l0 l1 (f l2) l3 p2 p3 l4 -/
def ira_state.avail_moves_wl_fupd (f : (List (Nat × Nat × Nat)) → (List (Nat × Nat × Nat))) (s : ira_state) : ira_state :=
  {s with avail_moves_wl := f s.avail_moves_wl}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with unavail_moves_wl updated_by f =
    ira_state p p0 p1 n l l0 l1 l2 (f l3) p2 p3 l4 -/
def ira_state.unavail_moves_wl_fupd (f : (List (Nat × Nat × Nat)) → (List (Nat × Nat × Nat))) (s : ira_state) : ira_state :=
  {s with unavail_moves_wl := f s.unavail_moves_wl}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with coalesced updated_by f =
    ira_state p p0 p1 n l l0 l1 l2 l3 (f p2) p3 l4 -/
def ira_state.coalesced_fupd (f : (Nat × Nat) → (Nat × Nat)) (s : ira_state) : ira_state :=
  {s with coalesced := f s.coalesced}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with move_related updated_by f =
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 (f p3) l4 -/
def ira_state.move_related_fupd (f : (Nat × Prop) → (Nat × Prop)) (s : ira_state) : ira_state :=
  {s with move_related := f s.move_related}

/- HOL4: ∀f p p0 p1 n l l0 l1 l2 l3 p2 p3 l4.
    ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 l4 with stack updated_by f = ira_state p p0 p1 n l l0 l1 l2 l3 p2 p3 (f l4) -/
def ira_state.stack_fupd (f : (List Nat) → (List Nat)) (s : ira_state) : ira_state :=
  {s with stack := f s.stack}

namespace Aux
abbrev ira_state_fields := (Nat × List Nat) × (Nat × tag) × (Nat × Nat) × (Nat) × (List Nat) × (List Nat) × (List Nat) × (List (Nat × Nat × Nat)) × (List (Nat × Nat × Nat)) × (Nat × Nat) × (Nat × Prop) × (List Nat)
end Aux

/- HOL4: (∀a. ira_state_ABS (ira_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ira_state_REP (ira_state_ABS r) = r -/
opaque Aux.ira_state_bij : HOL.Aux.DatatypeBijection Aux.ira_state_fields ira_state := {
  abs := fun ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  rep := fun s => (s.adj_ls, s.node_tag, s.degrees, s.dim, s.simp_wl, s.spill_wl, s.freeze_wl, s.avail_moves_wl, s.unavail_moves_wl, s.coalesced, s.move_related, s.stack)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro s; rcases s with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩; rfl
}

/- HOL4: (∀a. ira_state_ABS (ira_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ira_state_REP (ira_state_ABS r) = r -/
def ira_state_ABS := Aux.ira_state_bij.abs

/- HOL4: (∀a. ira_state_ABS (ira_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ira_state_REP (ira_state_ABS r) = r -/
def ira_state_REP := Aux.ira_state_bij.rep

/- HOL4: ira_state_CONS = ira_state_ABS -/
abbrev ira_state_CONS := ira_state_ABS

/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 f.
    ira_state_CASE (ira_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) f = f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 -/
def ira_state_CASE {α : Type} (s : ira_state)
    (f : (Nat × List Nat) → (Nat × tag) → (Nat × Nat) → (Nat) → (List Nat) → (List Nat) → (List Nat) → (List (Nat × Nat × Nat)) → (List (Nat × Nat × Nat)) → (Nat × Nat) → (Nat × Prop) → (List Nat) → α) : α :=
  f s.adj_ls s.node_tag s.degrees s.dim s.simp_wl s.spill_wl s.freeze_wl s.avail_moves_wl s.unavail_moves_wl s.coalesced s.move_related s.stack

/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11.
    ira_state_size (ira_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
    1 +
    (pair_size (λx. x) (list_size (λx. x)) a0 +
     (pair_size (λx. x) tag_size a1 +
      (pair_size (λx. x) (λx. x) a2 +
       (a3 +
        (list_size (λx. x) a4 +
         (list_size (λx. x) a5 +
          (list_size (λx. x) a6 +
           (list_size (pair_size (λx. x) (pair_size (λx. x) (λx. x))) a7 +
            (list_size (pair_size (λx. x) (pair_size (λx. x) (λx. x))) a8 +
             (pair_size (λx. x) (λx. x) a9 + (pair_size (λx. x) bool_size a10 + list_size (λx. x) a11))))))))))) -/
def ira_state_size (s : ira_state) : Nat :=
  1 + (pair_size id (list_size id) s.adj_ls +
    pair_size id tag_size s.node_tag +
    pair_size id id s.degrees +
    s.dim +
    list_size id s.simp_wl +
    list_size id s.spill_wl +
    list_size id s.freeze_wl +
    list_size (pair_size id (pair_size id id)) s.avail_moves_wl +
    list_size (pair_size id (pair_size id id)) s.unavail_moves_wl +
    pair_size id id s.coalesced +
    pair_size id bool_size s.move_related +
    list_size id s.stack)

/- HOL4: (∀a. tag_ABS (tag_REP a) = a) ∧ ∀r. (λx. T) r ⇔ tag_REP (tag_ABS r) = r -/
opaque Aux.tag_bij : HOL.Aux.DatatypeBijection (Nat ⊕ Unit ⊕ Unit) tag := {
  abs := fun | .inl n => .Fixed n | .inr (.inl _) => .Atemp | .inr (.inr _) => .Stemp
  rep := fun | .Fixed n => .inl n | .Atemp => .inr (.inl ()) | .Stemp => .inr (.inr ())
  abs_rep := by intro t; cases t <;> rfl
  rep_abs := by
    intro t
    cases t with
    | inl n => rfl
    | inr tail =>
      cases tail with
      | inl u => cases u; rfl
      | inr u => cases u; rfl
}

/- HOL4: (∀a. tag_ABS (tag_REP a) = a) ∧ ∀r. (λx. T) r ⇔ tag_REP (tag_ABS r) = r -/
def tag_ABS := Aux.tag_bij.abs

/- HOL4: (∀a. tag_ABS (tag_REP a) = a) ∧ ∀r. (λx. T) r ⇔ tag_REP (tag_ABS r) = r -/
def tag_REP := Aux.tag_bij.rep

/- HOL4: tag_CONS = tag_ABS -/
abbrev tag_CONS := tag_ABS

/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
opaque Aux.state_exn_bij : HOL.Aux.DatatypeBijection (HOL.string ⊕ Unit) state_exn := {
  abs := fun | .inl s => .Fail s | .inr _ => .Subscript
  rep := fun | .Fail s => .inl s | .Subscript => .inr ()
  abs_rep := by intro e; cases e <;> rfl
  rep_abs := by intro e; rcases e with s | u; rfl; cases u; rfl
}

/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
def state_exn_ABS := Aux.state_exn_bij.abs

/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
def state_exn_REP := Aux.state_exn_bij.rep

/- HOL4: state_exn_CONS = state_exn_ABS -/
abbrev state_exn_CONS := state_exn_ABS

/- HOL4: reg_alloc$clash_tree_CONS -/
opaque clash_tree_CONS : (List Nat × List Nat) ⊕ num_set ⊕
    (Option num_set × clash_tree × clash_tree) ⊕ (clash_tree × clash_tree) → clash_tree :=
  fun | .inl (w, r) => .Delta w r
      | .inr (.inl s) => .Set s
      | .inr (.inr (.inl (o, l, r))) => .Branch o l r
      | .inr (.inr (.inr (l, r))) => .Seq l r

/- HOL4: ∀n. (is_stack_var n ⇔ ¬is_phy_var n ∧ ¬is_alloc_var n) ∧ (is_phy_var n ⇔ ¬is_stack_var n ∧ ¬is_alloc_var n) ∧
      (is_alloc_var n ⇔ ¬is_phy_var n ∧ ¬is_stack_var n) -/
theorem convention_partitions : ∀ n, (is_stack_var n ↔ ¬ is_phy_var n ∧ ¬ is_alloc_var n) ∧
  (is_phy_var n ↔ ¬ is_stack_var n ∧ ¬ is_alloc_var n) ∧
  (is_alloc_var n ↔ ¬ is_phy_var n ∧ ¬ is_stack_var n) := by
  intro n
  unfold is_stack_var is_phy_var is_alloc_var
  omega

end reg_alloc
