/-
  Translation of CakeML `misc/miscScript.sml` (milestone 1).
  Everything of HOL4 theory `misc` is in namespace `misc`.
-/
import CakeML.Prelude.Core
import CakeML.Prelude.List
import CakeML.Prelude.PredSet
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Toto
import CakeML.Prelude.String
import CakeML.Prelude.Int
import CakeML.Prelude.Words
import CakeML.Prelude.Sptree
import CakeML.Prelude.Llist
import CakeML.Prelude.SetSep
import CakeML.Prelude.Real
import CakeML.Prelude.Ieee
import CakeML.Aux.PartA.Basic
import CakeML.Aux.PartA.Spt
open Classical

noncomputable section

namespace misc
open HOL

/- HOL4: Definition the_def:
  the _ (SOME x) = x ∧
  the x NONE =  x -/
def the {α : Type} : α → Option α → α
  | _, some x => x
  | x, none => x

/- HOL4: Definition opt_bind_def:
 opt_bind n v e =
   case n of
   | NONE => e
   | SOME n' => (n',v)::e -/
def opt_bind {α β : Type} (n : Option α) (v : β) (e : List (α × β)) : List (α × β) :=
  match n with
  | none => e
  | some n' => (n', v) :: e

/- HOL4: Definition read_bytearray_def:
  (read_bytearray a 0 get_byte = SOME []) /\
  (read_bytearray a (SUC n) get_byte =
     case get_byte a of
     | NONE => NONE
     | SOME b => case read_bytearray (a+1w) n get_byte of
                 | NONE => NONE
                 | SOME bs => SOME (b::bs)) -/
def read_bytearray {α β : Type} (a : word α) : Nat → (word α → Option β) → Option (List β)
  | 0, _ => some []
  | n + 1, get_byte =>
    match get_byte a with
    | none => none
    | some b =>
      match read_bytearray (a + 1) n get_byte with
      | none => none
      | some bs => some (b :: bs)

/- HOL4: Definition shift_seq_def:
  shift_seq k s = \i. s (i + k:num) -/
def shift_seq {α : Type} (k : Nat) (s : Nat → α) : Nat → α := fun i => s (i + k)

/- HOL4: Overload LLOOKUP = “λl n. oEL n l” -/
abbrev LLOOKUP {α : Type} (l : List α) (n : Nat) : Option α := oEL n l

/- HOL4: Datatype:
  app_list = List ('a list) | Append app_list app_list | Nil
  (constructors are not exported: write app_list.List, app_list.Append, app_list.Nil) -/
inductive app_list (α : Type) where
  | List : _root_.List α → app_list α
  | Append : app_list α → app_list α → app_list α
  | Nil : app_list α
  deriving Inhabited

/- HOL4: Definition append_aux_def:
  (append_aux Nil aux = aux) /\
  (append_aux (List xs) aux = xs ++ aux) /\
  (append_aux (Append l1 l2) aux = append_aux l1 (append_aux l2 aux)) -/
def append_aux {α : Type} : app_list α → List α → List α
  | .Nil, aux => aux
  | .List xs, aux => xs ++ aux
  | .Append l1 l2, aux => append_aux l1 (append_aux l2 aux)

/- HOL4: Definition append_def:
  append l = append_aux l [] -/
def append {α : Type} (l : app_list α) : List α := append_aux l []

/- HOL4: Definition SmartAppend_def[simp]:
  (SmartAppend Nil l2 = l2) ∧
  (SmartAppend l1 Nil = l1) ∧
  (SmartAppend l1 l2 = Append l1 l2) -/
def SmartAppend {α : Type} : app_list α → app_list α → app_list α
  | .Nil, l2 => l2
  | l1, .Nil => l1
  | l1, l2 => .Append l1 l2

/- HOL4: Definition lookup_any_def:
  lookup_any x sp d =
    case lookup x sp of
    | NONE => d
    | SOME m => m -/
def lookup_any {α : Type} (x : Nat) (sp : spt α) (d : α) : α :=
  match sptree.lookup x sp with
  | none => d
  | some m => m

/- HOL4: Definition fromList2_def:
  fromList2 l = SND (FOLDL (\(i,t) a. (i + 2,insert i a t)) (0,LN) l) -/
def fromList2 {α : Type} (l : List α) : spt α :=
  (FOLDL (fun (p : Nat × spt α) a => (p.1 + 2, sptree.insert p.1 a p.2)) (0, LN) l).2

/- HOL4: Definition zlookup_def:
  zlookup m k = case lookup k m of NONE => 0n | SOME k => k -/
def zlookup (m : spt Nat) (k : Nat) : Nat :=
  match sptree.lookup k m with
  | none => 0
  | some k => k

/- HOL4: Definition tlookup_def:
  tlookup m k = case lookup k m of NONE => k | SOME k => k -/
def tlookup (m : spt Nat) (k : Nat) : Nat :=
  match sptree.lookup k m with
  | none => k
  | some k => k

/- HOL4: Definition any_el_def:
  (any_el n [] d = d) /\
  (any_el n (x::xs) d = if n = 0 then x else any_el (n-1:num) xs d) -/
def any_el {α : Type} : Nat → List α → α → α
  | _, [], d => d
  | n, x :: xs, d => if n = 0 then x else any_el (n - 1) xs d

/- HOL4: Definition update_resize_def:
  update_resize ls default v n =
    if n < LENGTH ls then
      LUPDATE v n ls
    else
      LUPDATE v n (ls ++ REPLICATE (n * 2 + 1 - LENGTH ls) default) -/
def update_resize {α : Type} (ls : List α) (default : α) (v : α) (n : Nat) : List α :=
  if n < LENGTH ls then LUPDATE v n ls
  else LUPDATE v n (ls ++ REPLICATE (n * 2 + 1 - LENGTH ls) default)

/- HOL4: Definition list_inter_def:
  list_inter xs ys = FILTER (\y. MEM y xs) ys -/
def list_inter {α : Type} (xs ys : List α) : List α := FILTER (fun y => MEM y xs) ys

/- HOL4: Definition max3_def[simp]:
  max3 (x:num) y z = if x > y then (if z > x then z else x)
                     else (if z > y then z else y) -/
def max3 (x y z : Nat) : Nat :=
  if x > y then (if z > x then z else x) else (if z > y then z else y)

/- HOL4: Definition anub_def:
  (anub [] acc = []) ∧
  (anub ((k,v)::ls) acc =
   if MEM k acc then anub ls acc else
   (k,v)::(anub ls (k::acc))) -/
def anub {α β : Type} : List (α × β) → List α → List (α × β)
  | [], _ => []
  | (k, v) :: ls, acc => if MEM k acc then anub ls acc else (k, v) :: anub ls (k :: acc)

/- HOL4: Type num_set = ``:unit spt`` -/
abbrev num_set := spt Unit
/- HOL4: Type num_map = ``:'a spt`` -/
abbrev num_map (α : Type) := spt α

/- HOL4: Definition least_from_def:
  least_from P n = if (∃x. P x ∧ n ≤ x) then $LEAST (λx. P x ∧ n ≤ x) else $LEAST P -/
def least_from (P : Nat → Prop) (n : Nat) : Nat :=
  if ∃ x, P x ∧ n ≤ x then LEAST (fun x => P x ∧ n ≤ x) else LEAST P

/- HOL4: Definition UPDATE_LIST_def:
  UPDATE_LIST = FOLDL (combin$C (UNCURRY UPDATE))
  (infix =++) -/
def UPDATE_LIST {α β : Type} : (α → β) → List (α × β) → (α → β) := FOLDL (C (UNCURRY UPDATE))

/- HOL4: Definition find_index_def:
  (find_index _ [] _ = NONE) ∧
  (find_index y (x::xs) n = if x = y then SOME n else find_index y xs (n+1)) -/
def find_index {α : Type} : α → List α → Nat → Option Nat
  | _, [], _ => none
  | y, x :: xs, n => if x = y then some n else find_index y xs (n + 1)

/- HOL4: Definition between_def:
  between x y z ⇔ x:num ≤ z ∧ z < y -/
def between (x y z : Nat) : Prop := x ≤ z ∧ z < y

/- HOL4: Definition word_list_def:
  (word_list a [] = emp) /\
  (word_list a (x::xs) = set_sep$one (a,x) * word_list (a + bytes_in_word) xs) -/
def word_list {α β : Type} : word α → List β → set (set (word α × β))
  | _, [] => set_sep.emp
  | a, x :: xs => set_sep.STAR (set_sep.one (a, x)) (word_list (a + bytes_in_word) xs)

/- HOL4: Definition word_list_exists_def:
  word_list_exists a n =
    SEP_EXISTS xs. word_list a xs * cond (LENGTH xs = n) -/
def word_list_exists {α β : Type} (a : word α) (n : Nat) : set (set (word α × β)) :=
  set_sep.SEP_EXISTS (fun xs : List β => set_sep.STAR (word_list a xs) (set_sep.cond (LENGTH xs = n)))

/- HOL4: Definition lookup_vars_def:
  (lookup_vars [] env = SOME []) /\
  (lookup_vars (v::vs) env =
     if v < LENGTH env then
       case lookup_vars vs env of
       | SOME xs => SOME (EL v env :: xs)
       | NONE => NONE
     else NONE) -/
def lookup_vars {α : Type} [Nonempty α] : List Nat → List α → Option (List α)
  | [], _ => some []
  | v :: vs, env =>
    if v < LENGTH env then
      match lookup_vars vs env with
      | some xs => some (EL v env :: xs)
      | none => none
    else none

/- HOL4: Definition enumerate_def:
  (enumerate n [] = []) ∧
  (enumerate n (x::xs) = (n,x)::enumerate (n+1n) xs) -/
def enumerate {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | n, x :: xs => (n, x) :: enumerate (n + 1) xs

/- HOL4: Definition option_fold_def:
  (option_fold f x NONE = x) ∧
  (option_fold f x (SOME y) = f y x) -/
def option_fold {α β : Type} (f : α → β → β) (x : β) : Option α → β
  | none => x
  | some y => f y x

/- HOL4: Definition shift_left_def:
  shift_left (a : 'a word) n =
  if n = 0 then a
  else if (a = 0w) \/ n > dimindex(:'a) then 0w
  else if n > 32 then shift_left (a << 32) (n - 32)
  else if n > 16 then shift_left (a << 16) (n - 16)
  else if n > 8 then shift_left (a << 8) (n - 8)
  else shift_left (a << 1) (n - 1) -/
def shift_left {α : Type} (a : word α) (n : Nat) : word α :=
  if h0 : n = 0 then a
  else if a = 0 ∨ n > dimindex α then 0
  else if h1 : n > 32 then shift_left (a <<< 32) (n - 32)
  else if h2 : n > 16 then shift_left (a <<< 16) (n - 16)
  else if h3 : n > 8 then shift_left (a <<< 8) (n - 8)
  else shift_left (a <<< 1) (n - 1)
termination_by n
decreasing_by all_goals omega

/- HOL4: Definition shift_right_def:
  shift_right (a : 'a word) n =
  if n = 0 then a
  else if (a = 0w) \/ n > dimindex(:'a) then 0w
  else if n > 32 then shift_right (a >>> 32) (n - 32)
  else if n > 16 then shift_right (a >>> 16) (n - 16)
  else if n > 8 then shift_right (a >>> 8) (n - 8)
  else shift_right (a >>> 1) (n - 1) -/
def shift_right {α : Type} (a : word α) (n : Nat) : word α :=
  if h0 : n = 0 then a
  else if a = 0 ∨ n > dimindex α then 0
  else if h1 : n > 32 then shift_right (a >>> 32) (n - 32)
  else if h2 : n > 16 then shift_right (a >>> 16) (n - 16)
  else if h3 : n > 8 then shift_right (a >>> 8) (n - 8)
  else shift_right (a >>> 1) (n - 1)
termination_by n
decreasing_by all_goals omega

/- HOL4: Definition arith_shift_right_def:
  arith_shift_right (a : 'a word) n =
  if n = 0 then a
  else if (a = 0w) \/ n > dimindex(:'a) /\ ~word_msb a then 0w
  else if (a = -1w) \/ n > dimindex(:'a) /\ word_msb a then -1w
  else if n > 32 then arith_shift_right (a >> 32) (n - 32)
  else if n > 16 then arith_shift_right (a >> 16) (n - 16)
  else if n > 8 then arith_shift_right (a >> 8) (n - 8)
  else arith_shift_right (a >> 1) (n - 1) -/
def arith_shift_right {α : Type} (a : word α) (n : Nat) : word α :=
  if h0 : n = 0 then a
  else if a = 0 ∨ n > dimindex α ∧ ¬ word_msb a then 0
  else if a = -1 ∨ n > dimindex α ∧ word_msb a then -1
  else if h1 : n > 32 then arith_shift_right (word_asr a 32) (n - 32)
  else if h2 : n > 16 then arith_shift_right (word_asr a 16) (n - 16)
  else if h3 : n > 8 then arith_shift_right (word_asr a 8) (n - 8)
  else arith_shift_right (word_asr a 1) (n - 1)
termination_by n
decreasing_by all_goals omega

/- HOL4: Definition any_word64_ror_def:
  any_word64_ror (w:word64) (n:num) =
    if 64 <= n then any_word64_ror w (n - 64) else
    if 32 <= n then any_word64_ror (word_ror w 32) (n - 32) else
    if 16 <= n then any_word64_ror (word_ror w 16) (n - 16) else
    if 8 <= n then any_word64_ror (word_ror w 8) (n - 8) else
    if 4 <= n then any_word64_ror (word_ror w 4) (n - 4) else
    if 2 <= n then any_word64_ror (word_ror w 2) (n - 2) else
    if 1 <= n then word_ror w 1 else w -/
def any_word64_ror (w : word64) (n : Nat) : word64 :=
  if h1 : 64 ≤ n then any_word64_ror w (n - 64) else
  if h2 : 32 ≤ n then any_word64_ror (word_ror w 32) (n - 32) else
  if h3 : 16 ≤ n then any_word64_ror (word_ror w 16) (n - 16) else
  if h4 : 8 ≤ n then any_word64_ror (word_ror w 8) (n - 8) else
  if h5 : 4 ≤ n then any_word64_ror (word_ror w 4) (n - 4) else
  if h6 : 2 ≤ n then any_word64_ror (word_ror w 2) (n - 2) else
  if 1 ≤ n then word_ror w 1 else w
termination_by n
decreasing_by all_goals omega

/- HOL4: Definition splitlines_def:
  splitlines ls =
  let lines = FIELDS ((=) #"\n") ls in
  (* discard trailing newline *)
  if NULL (LAST lines) then FRONT lines else lines -/
def splitlines (ls : string) : List string :=
  let lines := FIELDS (fun c => chr '\n' = c) ls
  if NULL (LAST lines) then FRONT lines else lines

/- HOL4: Definition list_subset_def:
  list_subset l1 l2 = EVERY (\x. MEM x l2) l1 -/
def list_subset {α : Type} (l1 l2 : List α) : Prop := EVERY (fun x => MEM x l2) l1

/- HOL4: Definition list_set_eq_def:
  list_set_eq l1 l2 ⇔ list_subset l1 l2 ∧ list_subset l2 l1 -/
def list_set_eq {α : Type} (l1 l2 : List α) : Prop := list_subset l1 l2 ∧ list_subset l2 l1

end misc

namespace Aux
open HOL
/-- Fuelled unfolding of the `Lnext` recursion (used only to define `misc.Lnext`). -/
def Lnext_fuel {α : Type} (P : llist α → Prop) : Nat → llist α → Option Nat
  | 0, _ => none
  | fuel + 1, ll => if P ll then some 0 else OPTION_MAP (fun n => n + 1) (Lnext_fuel P fuel (THE (LTL ll)))
end Aux

namespace misc
open HOL

/- HOL4: Definition Lnext_def:
  Lnext P ll = if eventually P ll then
                        if P ll then 0
                        else SUC(Lnext P (THE (LTL ll)))
                     else ARB
  (HOL4 proves the recursion well-founded on `eventually P`; here, when `eventually P ll` holds,
   the value is the result of unfolding the recursion until `P` holds, obtained by choice over
   the number of unfoldings) -/
def Lnext {α : Type} (P : llist α → Prop) (ll : llist α) : Nat :=
  if eventually P ll then Classical.epsilon (fun n => ∃ fuel, Aux.Lnext_fuel P fuel ll = some n)
  else ARB

/- HOL4: Definition Lnext_pos_def:
  Lnext_pos (ll :num llist) = Lnext (λll. ∃k. LHD ll = SOME k ∧ k ≠ 0) ll -/
def Lnext_pos (ll : llist Nat) : Nat := Lnext (fun ll => ∃ k, LHD ll = some k ∧ k ≠ 0) ll

/- HOL4: Definition insert_atI_def:
  insert_atI l1 n l2 =
    TAKE n l2 ++ l1 ++ DROP (n + LENGTH l1) l2 -/
def insert_atI {α : Type} (l1 : List α) (n : Nat) (l2 : List α) : List α :=
  TAKE n l2 ++ l1 ++ DROP (n + LENGTH l1) l2

/- HOL4: Definition is_subseq_def:
  (is_subseq ls [] ⇔ T) ∧
  (is_subseq [] (x::xs) ⇔ F) ∧
  (is_subseq (y::ys) (x::xs) ⇔
   (x = y ∧ is_subseq ys xs) ∨
   (is_subseq ys (x::xs))) -/
def is_subseq {α : Type} : List α → List α → Prop
  | _, [] => True
  | [], _ :: _ => False
  | y :: ys, x :: xs => (x = y ∧ is_subseq ys xs) ∨ is_subseq ys (x :: xs)

/- HOL4: Definition make_even_def:
  make_even n = if EVEN n then n else n+1 -/
def make_even (n : Nat) : Nat := if EVEN n then n else n + 1

/- HOL4: Definition steps_def:
  (steps f x [] = []) ∧
  (steps f x (j::js) =
   let y = f x j in
   let tr = steps f y js in
     ((j,y)::tr)) -/
def steps {α β : Type} (f : α → β → α) : α → List β → List (β × α)
  | _, [] => []
  | x, j :: js =>
    let y := f x j
    let tr := steps f y js
    (j, y) :: tr

/- HOL4: Definition steps_rel_def:
  (steps_rel R x [] ⇔ T) ∧
  (steps_rel R x ((j,y)::tr) ⇔
    R x j y ∧
    steps_rel R y tr) -/
def steps_rel {α β : Type} (R : α → β → α → Prop) : α → List (β × α) → Prop
  | _, [] => True
  | x, (j, y) :: tr => R x j y ∧ steps_rel R y tr

/- HOL4: Definition all_words_def:
  (all_words base 0 = ∅) /\
  (all_words base (SUC n) = base INSERT (all_words (base + 1w) n)) -/
def all_words {α : Type} : word α → Nat → set (word α)
  | _, 0 => EMPTY
  | base, n + 1 => INSERT base (all_words (base + 1) n)

/- HOL4: Definition asm_write_bytearray_def:
  (asm_write_bytearray a [] (m:'a word -> word8) = m) /\
  (asm_write_bytearray a (x::xs) m = (a =+ x) (asm_write_bytearray (a+1w) xs m)) -/
def asm_write_bytearray {α : Type} : word α → List word8 → (word α → word8) → (word α → word8)
  | _, [], m => m
  | a, x :: xs, m => UPDATE a x (asm_write_bytearray (a + 1) xs m)

/- HOL4: Definition eq_shape_def:
  eq_shape LN LN = T /\
  eq_shape (LS _) (LS _) = T /\
  eq_shape (BN t1 t2) (BN u1 u2) = (eq_shape t1 u1 /\ eq_shape t2 u2) /\
  eq_shape (BS t1 _ t2) (BS u1 _ u2) = (eq_shape t1 u1 /\ eq_shape t2 u2) /\
  eq_shape _ _ = F -/
def eq_shape {α β : Type} : spt α → spt β → Prop
  | .LN, .LN => True
  | .LS _, .LS _ => True
  | .BN t1 t2, .BN u1 u2 => eq_shape t1 u1 ∧ eq_shape t2 u2
  | .BS t1 _ t2, .BS u1 _ u2 => eq_shape t1 u1 ∧ eq_shape t2 u2
  | _, _ => False

/- HOL4: Definition copy_shape_def:
  copy_shape LN LN = LN /\
  copy_shape LN (LS y) = LN /\
  copy_shape LN (BN t1 t2) = BN (copy_shape LN t1) (copy_shape LN t2) /\
  copy_shape LN (BS t1 y t2) = LN /\
  copy_shape (LS x) LN = LS x /\
  copy_shape (LS x) (LS y) = LS x /\
  copy_shape (LS x) (BN t1 t2) = LS x /\
  copy_shape (LS x) (BS t1 y t2) = BS (copy_shape LN t1) x (copy_shape LN t2) /\
  copy_shape (BN u1 u2) LN = (if domain (BN u1 u2) = {} then LN else BN u1 u2) /\
  copy_shape (BN u1 u2) (LS y) = BN u1 u2 /\
  copy_shape (BN u1 u2) (BN t1 t2) = BN (copy_shape u1 t1) (copy_shape u2 t2) /\
  copy_shape (BN u1 u2) (BS t1 y t2) = BN u1 u2 /\
  copy_shape (BS u1 x u2) LN = BS u1 x u2 /\
  copy_shape (BS u1 x u2) (LS y) =
     (if domain (BN u1 u2) = {} then LS x else BS u1 x u2) /\
  copy_shape (BS u1 x u2) (BN t1 t2) = BS u1 x u2 /\
  copy_shape (BS u1 x u2) (BS t1 y t2) = BS (copy_shape u1 t1) x (copy_shape u2 t2) -/
def copy_shape {α β : Type} : spt α → spt β → spt α
  | .LN, .LN => .LN
  | .LN, .LS _ => .LN
  | .LN, .BN t1 t2 => .BN (copy_shape .LN t1) (copy_shape .LN t2)
  | .LN, .BS _ _ _ => .LN
  | .LS x, .LN => .LS x
  | .LS x, .LS _ => .LS x
  | .LS x, .BN _ _ => .LS x
  | .LS x, .BS t1 _ t2 => .BS (copy_shape .LN t1) x (copy_shape .LN t2)
  | .BN u1 u2, .LN => if sptree.domain (.BN u1 u2) = EMPTY then .LN else .BN u1 u2
  | .BN u1 u2, .LS _ => .BN u1 u2
  | .BN u1 u2, .BN t1 t2 => .BN (copy_shape u1 t1) (copy_shape u2 t2)
  | .BN u1 u2, .BS _ _ _ => .BN u1 u2
  | .BS u1 x u2, .LN => .BS u1 x u2
  | .BS u1 x u2, .LS _ => if sptree.domain (.BN u1 u2) = EMPTY then .LS x else .BS u1 x u2
  | .BS u1 x u2, .BN _ _ => .BS u1 x u2
  | .BS u1 x u2, .BS t1 _ t2 => .BS (copy_shape u1 t1) x (copy_shape u2 t2)

/- HOL4: Definition range_def:
  range s = {v | ∃n. lookup n s = SOME v} -/
def range {α : Type} (s : spt α) : set α := fun v => ∃ n, sptree.lookup n s = some v

/- HOL4: Definition bytes_in_memory_def:
  (bytes_in_memory a [] m dm <=> T) /\
  (bytes_in_memory a ((x:word8)::xs) m dm <=>
     (m a = x) /\ a IN dm /\ bytes_in_memory (a + 1w) xs m dm) -/
def bytes_in_memory {α : Type} : word α → List word8 → (word α → word8) → set (word α) → Prop
  | _, [], _, _ => True
  | a, x :: xs, m, dm => m a = x ∧ dm a ∧ bytes_in_memory (a + 1) xs m dm

/- HOL4: Definition bytes_in_mem_def:
  (bytes_in_mem a [] m md k <=> T) /\
  (bytes_in_mem a (b::bs) m md k <=>
     a IN md /\ ~(a IN k) /\ (m a = b) /\
     bytes_in_mem (a+1w) bs m md k) -/
def bytes_in_mem {α β : Type} : word α → List β → (word α → β) → set (word α) → set (word α) → Prop
  | _, [], _, _, _ => True
  | a, b :: bs, m, md, k => md a ∧ ¬ k a ∧ m a = b ∧ bytes_in_mem (a + 1) bs m md k

/- HOL4: Definition good_dimindex_def:
  good_dimindex (:'a) ⇔ dimindex (:'a) = 32 ∨ dimindex (:'a) = 64 -/
def good_dimindex (α : Type) : Prop := dimindex α = 32 ∨ dimindex α = 64

/- HOL4: Definition fmap_update_def[simp]:
  fmap_update f k v = f |+ (k,v) -/
def fmap_update {α β : Type} (f : fmap α β) (k : α) (v : β) : fmap α β := FUPDATE f (k, v)

/- HOL4: Definition sum_cmp_def:
  sum_cmp c1 c2 x1 x2 =
    case x1 of
    | INL n1 =>
        (case x2 of
         | INL n2 => c1 n1 n2
         | INR _ => LESS)
    | INR n1 =>
        (case x2 of
         | INL _ => GREATER
         | INR n2 => c2 n1 n2) -/
def sum_cmp {α β γ δ : Type} (c1 : α → β → ordering) (c2 : γ → δ → ordering)
    (x1 : α ⊕ γ) (x2 : β ⊕ δ) : ordering :=
  match x1 with
  | .inl n1 => match x2 with
    | .inl n2 => c1 n1 n2
    | .inr _ => .LESS
  | .inr n1 => match x2 with
    | .inl _ => .GREATER
    | .inr n2 => c2 n1 n2

end misc

/-! Auxiliary lemmas (part A) about the definitions of this theory. -/
namespace Aux
open HOL misc

theorem find_index_cons {α : Type} (y x : α) (xs : List α) (n : Nat) :
    find_index y (x :: xs) n = if x = y then some n else find_index y xs (n + 1) := rfl

theorem find_index_none_iff {α : Type} (y : α) :
    ∀ (xs : List α) (n : Nat), find_index y xs n = none ↔ y ∉ xs
  | [], n => by simp [find_index]
  | x :: xs, n => by
    rw [find_index_cons]
    by_cases h : x = y
    · subst h; simp
    · simp [h, find_index_none_iff y xs (n + 1), Ne.symm h]

theorem find_index_shift {α : Type} (y : α) :
    ∀ (xs : List α) (n k : Nat), find_index y xs (n + k) = (find_index y xs n).map (· + k)
  | [], n, k => by simp [find_index]
  | x :: xs, n, k => by
    rw [find_index_cons, find_index_cons]
    by_cases h : x = y
    · simp [h]
    · simp only [h, if_false]
      rw [show n + k + 1 = (n + 1) + k by omega]; exact find_index_shift y xs (n + 1) k

theorem find_index_some {α : Type} (y : α) :
    ∀ (xs : List α) (n i : Nat), find_index y xs n = some i →
      n ≤ i ∧ ∃ h : i - n < xs.length, xs[i - n] = y ∧ ∀ j (hj : j < i - n), xs[j]'(by omega) ≠ y
  | [], n, i, h => by simp [find_index] at h
  | x :: xs, n, i, h => by
    rw [find_index_cons] at h
    by_cases hx : x = y
    · rw [if_pos hx] at h; cases h
      exact ⟨Nat.le_refl _, by simp, by simp [hx], fun j hj => by omega⟩
    · rw [if_neg hx] at h
      obtain ⟨h1, h2, h3, h4⟩ := find_index_some y xs (n + 1) i h
      have e : i - n = (i - (n + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_, ?_⟩
      · simp only [e, List.getElem_cons_succ]; exact h3
      · intro j hj
        cases j with
        | zero => simpa using hx
        | succ j => simp only [List.getElem_cons_succ]; exact h4 j (by omega)

theorem find_index_mem {α : Type} (y : α) (xs : List α) (n : Nat) (h : y ∈ xs) :
    ∃ i, find_index y xs n = some i := by
  cases hf : find_index y xs n with
  | none => exact absurd h ((find_index_none_iff y xs n).1 hf)
  | some i => exact ⟨i, rfl⟩

theorem find_index_append {α : Type} (x : α) (l2 : List α) :
    ∀ (l1 : List α) (n : Nat), find_index x (l1 ++ l2) n =
      match find_index x l1 n with
      | none => find_index x l2 (n + l1.length)
      | some x => some x
  | [], n => by simp [find_index]
  | a :: l1, n => by
    rw [List.cons_append, find_index_cons, find_index_cons]
    by_cases h : a = x
    · simp [h]
    · simp only [h, if_false]; rw [find_index_append x l2 l1 (n + 1)]
      simp only [List.length_cons]; rw [show n + 1 + l1.length = n + (l1.length + 1) by omega]

end Aux

/-!
  Theorems of `misc/miscScript.sml`, in HOL4 source order.
  HOL4 free variables are universally quantified (explicit binders here); HOL4 type variables are
  implicit Lean type variables. `[Nonempty α]` is added where `EL`, `HD`, `LAST`, `FAPPLY`, ... need it.
-/
namespace misc
open HOL

/- HOL4: Theorem IMP_IMP (stored statement):
  P ∧ (Q ⇒ R) ⇒ (P ⇒ Q) ⇒ R -/
theorem IMP_IMP (P Q R : Prop) : P ∧ (Q → R) → (P → Q) → R := by
  intro ⟨hp, hqr⟩ hpq; exact hqr (hpq hp)

/- HOL4: Theorem SUBSET_IMP:
   s SUBSET t ==> (x IN s ==> x IN t) -/
theorem SUBSET_IMP {α : Type} (s t : set α) (x : α) : SUBSET s t → (x ∈ s → x ∈ t) := by
  intro h hx; exact h x hx

/- HOL4: Theorem DROP_NIL:
  ∀n xs. DROP n xs = [] ⇔ LENGTH xs ≤ n -/
theorem DROP_NIL {α : Type} : ∀ (n : Nat) (xs : List α), DROP n xs = [] ↔ LENGTH xs ≤ n := by
  intro n xs; simp [List.drop_eq_nil_iff]

/- HOL4: Theorem revdroprev:
   ∀l n.
     n ≤ LENGTH l ⇒ (REVERSE (DROP n (REVERSE l)) = TAKE (LENGTH l - n) l) -/
theorem revdroprev {α : Type} :
    ∀ (l : List α) (n : Nat), n ≤ LENGTH l → REVERSE (DROP n (REVERSE l)) = TAKE (LENGTH l - n) l := by
  intro l n _; simp [List.drop_reverse]

/- HOL4: Theorem revtakerev:
   ∀n l. n ≤ LENGTH l ⇒ REVERSE (TAKE n (REVERSE l)) = DROP (LENGTH l - n) l -/
theorem revtakerev {α : Type} :
    ∀ (n : Nat) (l : List α), n ≤ LENGTH l → REVERSE (TAKE n (REVERSE l)) = DROP (LENGTH l - n) l := by
  intro n l _; simp [List.take_reverse]

/- HOL4: Theorem times_add_o:
   (λn:num. k * n + x) = ($+ x) o ($* k) -/
theorem times_add_o (k x : Nat) :
    (fun n : Nat => k * n + x) = (fun m : Nat => x + m) ∘ (fun m : Nat => k * m) := by
  funext n; show k * n + x = x + k * n; omega

/- HOL4: Theorem SORTED_inv_image_LESS_PLUS:
   SORTED (inv_image $< (arithmetic$+ k)) = SORTED $< -/
theorem SORTED_inv_image_LESS_PLUS (k : Nat) :
    SORTED (inv_image (fun a b : Nat => a < b) (fun m : Nat => k + m)) = SORTED (fun a b : Nat => a < b) := by
  have : inv_image (fun a b : Nat => a < b) (fun m : Nat => k + m) = (fun a b : Nat => a < b) := by
    funext a b; simp only [inv_image]; apply propext; omega
  rw [this]

/- HOL4: Theorem SORTED_GENLIST_TIMES:
   0 < k ⇒ ∀n. SORTED prim_rec$< (GENLIST ($* k) n) -/
theorem SORTED_GENLIST_TIMES (k : Nat) :
    0 < k → ∀ n, SORTED (fun a b : Nat => a < b) (GENLIST (fun m : Nat => k * m) n) := by
  intro hk n
  rw [Aux.SORTED_iff, Aux.GENLIST_eq]
  intro i hi
  simp only [List.getElem_map, List.getElem_range]
  rw [Nat.mul_succ]; omega

/- HOL4: Theorem read_bytearray_LENGTH:
   !n a f x.
      (read_bytearray a n f = SOME x) ==> (LENGTH x = n) -/
theorem read_bytearray_LENGTH {α β : Type} :
    ∀ (n : Nat) (a : word α) (f : word α → Option β) (x : List β),
      read_bytearray a n f = some x → LENGTH x = n := by
  intro n
  induction n with
  | zero => intro a f x h; simp [read_bytearray] at h; subst h; rfl
  | succ n ih =>
    intro a f x h
    simp only [read_bytearray] at h
    cases hg : f a with
    | none => rw [hg] at h; simp at h
    | some b =>
      cases hr : read_bytearray (a + 1) n f with
      | none => rw [hg, hr] at h; simp at h
      | some bs =>
        rw [hg, hr] at h; simp at h; subst h; simp [ih _ _ _ hr]

/- HOL4: Theorem SUM_SET_IN_LT:
   !s x y. FINITE s /\ x IN s /\ y < x ==> y < SUM_SET s -/
theorem SUM_SET_IN_LT : ∀ (s : set Nat) (x y : Nat), FINITE s ∧ x ∈ s ∧ y < x → y < SUM_SET s := by
  rintro s x y ⟨hf, hx, hy⟩
  obtain ⟨l, hn, hl⟩ := Aux.FINITE_list hf
  rw [SUM_SET, Aux.SUM_IMAGE_eq _ s l hn hl]
  have := Aux.le_SUM_of_mem (x := x) (l := l.map (fun x => x)) (by simpa using (hl x).1 hx)
  omega

/- HOL4: Theorem CARD_IMAGE_ID_BIJ:
   ∀s. FINITE s ⇒ (∀x. x ∈ s ⇒ f x ∈ s) ∧ CARD (IMAGE f s) = CARD s ⇒ BIJ f s s -/
theorem CARD_IMAGE_ID_BIJ {α : Type} (f : α → α) :
    ∀ (s : set α), FINITE s → (∀ x, x ∈ s → f x ∈ s) ∧ CARD (IMAGE f s) = CARD s → BIJ f s s := by
  rintro s hf ⟨hmap, hcard⟩
  obtain ⟨l, hn, hl⟩ := Aux.FINITE_list hf
  have hfi : FINITE (IMAGE f s) := (Aux.FINITE_iff _).2 ⟨l.map f, fun y => by
    simp only [IMAGE, List.mem_map]; constructor
    · rintro ⟨x, rfl, hx⟩; exact ⟨x, (hl x).1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, rfl, (hl x).2 hx⟩⟩
  obtain ⟨l', hn', hl'⟩ := Aux.FINITE_list hfi
  rw [Aux.CARD_eq _ l hn hl, Aux.CARD_eq _ l' hn' hl'] at hcard
  have hsub : ∀ y ∈ l', y ∈ l.map f := fun y hy => by
    obtain ⟨x, rfl, hx⟩ := (hl' y).2 hy; exact List.mem_map_of_mem ((hl x).1 hx)
  have hperm := Aux.perm_of_nodup_subset_length hn' hsub (by simp [hcard])
  have hnm : (l.map f).Nodup := hperm.nodup hn'
  have hinj : ∀ x y, s x → s y → f x = f y → x = y := fun x y hx hy e =>
    Aux.inj_of_nodup_map f hnm x y ((hl x).1 hx) ((hl y).1 hy) e
  have hsub2 : ∀ y ∈ l.map f, y ∈ l := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (hl _).1 (hmap x ((hl x).2 hx))
  have hperm2 := Aux.perm_of_nodup_subset_length hnm hsub2 (by simp)
  refine ⟨⟨hmap, hinj⟩, hmap, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hperm2.mem_iff.2 ((hl y).1 hy))
  exact ⟨x, (hl x).2 hx, rfl⟩

/- HOL4: Theorem CARD_IMAGE_EQ_BIJ:
   ∀s. FINITE s ⇒ CARD (IMAGE f s) = CARD s ⇒ BIJ f s (IMAGE f s) -/
theorem CARD_IMAGE_EQ_BIJ {α β : Type} (f : α → β) :
    ∀ (s : set α), FINITE s → CARD (IMAGE f s) = CARD s → BIJ f s (IMAGE f s) := by
  intro s hf hcard
  obtain ⟨l, hn, hl⟩ := Aux.FINITE_list hf
  have hfi : FINITE (IMAGE f s) := (Aux.FINITE_iff _).2 ⟨l.map f, fun y => by
    simp only [IMAGE, List.mem_map]; constructor
    · rintro ⟨x, rfl, hx⟩; exact ⟨x, (hl x).1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, rfl, (hl x).2 hx⟩⟩
  obtain ⟨l', hn', hl'⟩ := Aux.FINITE_list hfi
  rw [Aux.CARD_eq _ l hn hl, Aux.CARD_eq _ l' hn' hl'] at hcard
  have hsub : ∀ y ∈ l', y ∈ l.map f := fun y hy => by
    obtain ⟨x, rfl, hx⟩ := (hl' y).2 hy; exact List.mem_map_of_mem ((hl x).1 hx)
  have hperm := Aux.perm_of_nodup_subset_length hn' hsub (by simp [hcard])
  have hnm : (l.map f).Nodup := hperm.nodup hn'
  have hinj : ∀ x y, s x → s y → f x = f y → x = y := fun x y hx hy e =>
    Aux.inj_of_nodup_map f hnm x y ((hl x).1 hx) ((hl y).1 hy) e
  exact ⟨⟨fun x hx => ⟨x, rfl, hx⟩, hinj⟩, fun x hx => ⟨x, rfl, hx⟩, fun y ⟨x, hy, hx⟩ => ⟨x, hx, hy.symm⟩⟩

/- HOL4: Theorem DISJOINT_IMAGE_SUC:
   DISJOINT (IMAGE SUC x) (IMAGE SUC y) <=> DISJOINT x y -/
theorem DISJOINT_IMAGE_SUC (x y : set Nat) :
    DISJOINT (IMAGE Nat.succ x) (IMAGE Nat.succ y) ↔ DISJOINT x y := by
  rw [Aux.DISJOINT_iff, Aux.DISJOINT_iff]
  constructor
  · intro h z ⟨hx, hy⟩; exact h (z + 1) ⟨⟨z, rfl, hx⟩, ⟨z, rfl, hy⟩⟩
  · rintro h z ⟨⟨a, rfl, ha⟩, ⟨b, hb, hb'⟩⟩
    have : a = b := by omega
    subst this; exact h a ⟨ha, hb'⟩

/- HOL4: Theorem IMAGE_SUC_SUBSET_UNION:
   IMAGE SUC x SUBSET IMAGE SUC y UNION IMAGE SUC z <=>
    x SUBSET y UNION z -/
theorem IMAGE_SUC_SUBSET_UNION (x y z : set Nat) :
    SUBSET (IMAGE Nat.succ x) (UNION (IMAGE Nat.succ y) (IMAGE Nat.succ z)) ↔ SUBSET x (UNION y z) := by
  constructor
  · intro h a ha
    rcases h (a + 1) ⟨a, rfl, ha⟩ with ⟨b, hb, hb'⟩ | ⟨b, hb, hb'⟩
    · have : a = b := by omega
      subst this; exact Or.inl hb'
    · have : a = b := by omega
      subst this; exact Or.inr hb'
  · rintro h _ ⟨a, rfl, ha⟩
    rcases h a ha with h1 | h1
    · exact Or.inl ⟨a, rfl, h1⟩
    · exact Or.inr ⟨a, rfl, h1⟩

/- HOL4: Theorem LLOOKUP_def (stored statement):
  (∀n. LLOOKUP [] n = NONE) ∧ ∀n x xs. LLOOKUP (x::xs) n = if n = 0 then SOME x else LLOOKUP xs (n − 1) -/
theorem LLOOKUP_def {α : Type} :
    (∀ n, LLOOKUP ([] : List α) n = none) ∧
    ∀ n (x : α) (xs : List α), LLOOKUP (x :: xs) n = if n = 0 then some x else LLOOKUP xs (n - 1) := by
  refine ⟨fun n => by simp [LLOOKUP, oEL], fun n x xs => ?_⟩
  cases n <;> simp [LLOOKUP, oEL]

/- HOL4: Theorem LLOOKUP_EQ_EL (stored statement):
  ∀xs n y. LLOOKUP xs n = SOME y ⇔ n < LENGTH xs ∧ y = EL n xs -/
theorem LLOOKUP_EQ_EL {α : Type} [Nonempty α] :
    ∀ (xs : List α) (n : Nat) (y : α), LLOOKUP xs n = some y ↔ n < LENGTH xs ∧ y = EL n xs := by
  intro xs n y
  simp only [LLOOKUP, Aux.oEL_eq, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h, (Aux.EL_eq n xs h).symm⟩
  · rintro ⟨h, rfl⟩; exact ⟨h, (Aux.EL_eq n xs h).symm⟩

/- HOL4: Theorem LLOOKUP_THM (stored statement):
  ∀xs n. LLOOKUP xs n = if n < LENGTH xs then SOME (EL n xs) else NONE -/
theorem LLOOKUP_THM {α : Type} [Nonempty α] :
    ∀ (xs : List α) (n : Nat), LLOOKUP xs n = if n < LENGTH xs then some (EL n xs) else none := by
  intro xs n
  simp only [LLOOKUP, Aux.oEL_eq]
  by_cases h : n < xs.length
  · simp [h, Aux.EL_eq n xs h]
  · simp [h]

/- HOL4: Theorem LLOOKUP_DROP (stored statement):
  LLOOKUP (DROP m xs) n = LLOOKUP xs (m + n) -/
theorem LLOOKUP_DROP {α : Type} (m n : Nat) (xs : List α) : LLOOKUP (DROP m xs) n = LLOOKUP xs (m + n) := by
  simp [LLOOKUP, Aux.oEL_eq, List.getElem?_drop]

/- HOL4: Theorem LLOOKUP_TAKE_IMP (stored statement):
  LLOOKUP (TAKE m xs) n = SOME x ⇒ LLOOKUP xs n = SOME x -/
theorem LLOOKUP_TAKE_IMP {α : Type} (m n : Nat) (xs : List α) (x : α) :
    LLOOKUP (TAKE m xs) n = some x → LLOOKUP xs n = some x := by
  simp only [LLOOKUP, Aux.oEL_eq, List.getElem?_take]
  intro h; split at h <;> simp_all

/- HOL4: Theorem LLOOKUP_LUPDATE (stored statement):
  ∀xs i n x. LLOOKUP (LUPDATE x i xs) n = if i ≠ n then LLOOKUP xs n else if i < LENGTH xs then SOME x else NONE -/
theorem LLOOKUP_LUPDATE {α : Type} :
    ∀ (xs : List α) (i n : Nat) (x : α),
      LLOOKUP (LUPDATE x i xs) n = if i ≠ n then LLOOKUP xs n else if i < LENGTH xs then some x else none := by
  intro xs i n x
  simp only [LLOOKUP, Aux.oEL_eq, Aux.LUPDATE_eq]
  by_cases h : i = n
  · subst h; simp [List.getElem?_set]
  · simp [h]

/- HOL4: Theorem append_aux_thm:
   !l xs. append_aux l xs = append_aux l [] ++ xs -/
theorem append_aux_thm {α : Type} : ∀ (l : app_list α) (xs : List α), append_aux l xs = append_aux l [] ++ xs := by
  intro l
  induction l with
  | List ys => intro xs; simp [append_aux]
  | Append l1 l2 ih1 ih2 =>
    intro xs; simp only [append_aux]
    rw [ih2 xs, ih1 (append_aux l2 [] ++ xs), ih1 (append_aux l2 [])]; simp
  | Nil => intro xs; simp [append_aux]

/- HOL4: Theorem append_thm[simp]:
   append (Append l1 l2) = append l1 ++ append l2 /\
    append (List xs) = xs /\
    append Nil = []
  (three independent type variables, as stored in HOL4) -/
theorem append_thm {α β γ : Type} (l1 l2 : app_list α) (xs : List β) :
    append (app_list.Append l1 l2) = append l1 ++ append l2 ∧
    append (app_list.List xs) = xs ∧
    append (app_list.Nil : app_list γ) = [] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [append, append_aux]; rw [append_aux_thm]
  · simp [append, append_aux]
  · simp [append, append_aux]

/- HOL4: Theorem SmartAppend_thm:
   ∀l1 l2.
    SmartAppend l1 l2 =
      if l1 = Nil then l2 else
      if l2 = Nil then l1 else Append l1 l2 -/
theorem SmartAppend_thm {α : Type} :
    ∀ (l1 l2 : app_list α),
      SmartAppend l1 l2 =
        if l1 = app_list.Nil then l2 else
        if l2 = app_list.Nil then l1 else app_list.Append l1 l2 := by
  intro l1 l2; cases l1 <;> cases l2 <;> simp [SmartAppend]

/- HOL4: Theorem SmartAppend_Nil:
  SmartAppend l Nil = l ∧
  SmartAppend Nil l = l -/
theorem SmartAppend_Nil {α : Type} (l : app_list α) :
    SmartAppend l app_list.Nil = l ∧ SmartAppend app_list.Nil l = l := by
  cases l <;> simp [SmartAppend]

/- HOL4: Theorem append_SmartAppend[simp]:
   append (SmartAppend l1 l2) = append l1 ++ append l2 -/
theorem append_SmartAppend {α : Type} (l1 l2 : app_list α) :
    append (SmartAppend l1 l2) = append l1 ++ append l2 := by
  have h1 := fun (a b : app_list α) => (append_thm (γ := α) a b ([] : List α)).1
  have h3 := (append_thm (γ := α) l1 l2 ([] : List α)).2.2
  cases l1 <;> cases l2 <;> simp [SmartAppend, h1, h3]

/- HOL4: Theorem GENLIST_eq_MAP:
   GENLIST f n = MAP g ls ⇔
   LENGTH ls = n ∧ ∀m. m < n ⇒ f m = g (EL m ls) -/
theorem GENLIST_eq_MAP {α β : Type} [Nonempty α] (f : Nat → β) (n : Nat) (g : α → β) (ls : List α) :
    GENLIST f n = MAP g ls ↔ LENGTH ls = n ∧ ∀ m, m < n → f m = g (EL m ls) := by
  rw [Aux.GENLIST_eq]
  constructor
  · intro h
    have hl : ls.length = n := by simpa using (congrArg List.length h).symm
    refine ⟨hl, fun m hm => ?_⟩
    have := congrArg (fun l => l[m]?) h
    rw [Aux.EL_eq m ls (by omega)]
    simpa [List.getElem?_map, hm, List.getElem?_eq_getElem (by omega : m < ls.length)] using this
  · rintro ⟨hl, h⟩
    simp only [LENGTH] at hl
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h1
    rw [h i h1, Aux.EL_eq i ls (by omega)]

/- HOL4: Theorem MAP_REVERSE_STEP:
   ∀x f. x ≠ [] ⇒ MAP f (REVERSE x) = f (LAST x) :: MAP f (REVERSE (FRONT x)) -/
theorem MAP_REVERSE_STEP {α β : Type} [Nonempty α] :
    ∀ (x : List α) (f : α → β), x ≠ [] → MAP f (REVERSE x) = f (LAST x) :: MAP f (REVERSE (FRONT x)) := by
  intro x f hx
  rcases Aux.eq_nil_or_snoc x with rfl | ⟨ys, z, rfl⟩
  · exact absurd rfl hx
  · rw [Aux.LAST_eq _ hx, Aux.FRONT_eq]; simp

/- HOL4: Theorem LENGTH_TAKE_EQ_MIN:
   !n xs. LENGTH (TAKE n xs) = MIN n (LENGTH xs) -/
theorem LENGTH_TAKE_EQ_MIN {α : Type} : ∀ (n : Nat) (xs : List α), LENGTH (TAKE n xs) = MIN n (LENGTH xs) := by
  intro n xs; simp [Aux.MIN_eq]

/- HOL4: Theorem LIST_REL_MEM:
   !xs ys P. LIST_REL P xs ys <=>
              LIST_REL (\x y. MEM x xs /\ MEM y ys ==> P x y) xs ys -/
theorem LIST_REL_MEM {α β : Type} :
    ∀ (xs : List α) (ys : List β) (P : α → β → Prop),
      LIST_REL P xs ys ↔ LIST_REL (fun x y => MEM x xs ∧ MEM y ys → P x y) xs ys := by
  intro xs ys P
  rw [Aux.LIST_REL_iff, Aux.LIST_REL_iff]
  constructor
  · rintro ⟨h, hr⟩; exact ⟨h, fun i hi _ => hr i hi⟩
  · rintro ⟨h, hr⟩; exact ⟨h, fun i hi => hr i hi ⟨List.getElem_mem _, List.getElem_mem _⟩⟩

/- HOL4: Theorem LIST_REL_GENLIST_I:
   !xs. LIST_REL P (GENLIST I (LENGTH xs)) xs =
         !n. n < LENGTH xs ==> P n (EL n xs) -/
theorem LIST_REL_GENLIST_I {α : Type} [Nonempty α] (P : Nat → α → Prop) :
    ∀ (xs : List α), LIST_REL P (GENLIST I (LENGTH xs)) xs ↔ ∀ n, n < LENGTH xs → P n (EL n xs) := by
  intro xs
  rw [Aux.LIST_REL_iff, Aux.GENLIST_eq]
  constructor
  · rintro ⟨_, hr⟩ n hn
    have := hr n (by simpa using hn)
    simp only [List.getElem_map, List.getElem_range, I] at this
    rw [Aux.EL_eq n xs hn]; exact this
  · intro hr
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.length_map, List.length_range] at hi
    have := hr i hi
    rw [Aux.EL_eq i xs hi] at this
    simpa [I] using this

/- HOL4: Theorem LIST_REL_lookup_fromList_MAP:
   LIST_REL (λv x. ∃z. lookup v (fromList args) = SOME z ∧ x = f z)
    (GENLIST I (LENGTH args)) (MAP f args) -/
theorem LIST_REL_lookup_fromList_MAP {α β : Type} (args : List α) (f : α → β) :
    LIST_REL (fun v x => ∃ z, sptree.lookup v (sptree.fromList args) = some z ∧ x = f z)
      (GENLIST I (LENGTH args)) (MAP f args) := by
  rw [Aux.LIST_REL_iff, Aux.GENLIST_eq]
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [List.length_map, List.length_range] at hi
  refine ⟨args[i], ?_, ?_⟩
  · simp [I, Aux.lookup_fromList, hi]
  · simp

/- HOL4: Theorem LIST_REL_FRONT_LAST:
   l1 <> [] /\ l2 <> [] ==>
    (LIST_REL A l1 l2 <=>
     LIST_REL A (FRONT l1) (FRONT l2) /\ A (LAST l1) (LAST l2)) -/
theorem LIST_REL_FRONT_LAST {α β : Type} [Nonempty α] [Nonempty β] (l1 : List α) (l2 : List β)
    (A : α → β → Prop) :
    l1 ≠ [] ∧ l2 ≠ [] →
      (LIST_REL A l1 l2 ↔ LIST_REL A (FRONT l1) (FRONT l2) ∧ A (LAST l1) (LAST l2)) := by
  rintro ⟨h1, h2⟩
  rw [Aux.FRONT_eq, Aux.FRONT_eq, Aux.LAST_eq l1 h1, Aux.LAST_eq l2 h2]
  rcases Aux.eq_nil_or_snoc l1 with rfl | ⟨ys, z, rfl⟩
  · exact absurd rfl h1
  rcases Aux.eq_nil_or_snoc l2 with rfl | ⟨ys', z', rfl⟩
  · exact absurd rfl h2
  simp only [List.dropLast_concat, List.getLast_concat]
  exact Aux.LIST_REL_snoc A _ _ _ _

/- HOL4: Theorem EVEN_fromList2_lemma[local]:
  !l n t.
      EVEN n /\ (!x. x IN domain t ==> EVEN x) ==>
      !x. x IN domain (SND (FOLDL (\(i,t) a. (i + 2,insert i a t)) (n,t) l)) ==> EVEN x -/
theorem EVEN_fromList2_lemma {α : Type} :
    ∀ (l : List α) (n : Nat) (t : spt α),
      EVEN n ∧ (∀ x, x ∈ sptree.domain t → EVEN x) →
      ∀ x, x ∈ sptree.domain
        (Prod.snd (FOLDL (fun (p : Nat × spt α) a => (p.1 + 2, sptree.insert p.1 a p.2)) (n, t) l)) →
        EVEN x := by
  intro l
  induction l with
  | nil => rintro n t ⟨_, ht⟩ x hx; exact ht x hx
  | cons a l ih =>
    rintro n t ⟨hn, ht⟩ x hx
    refine ih (n + 2) (sptree.insert n a t) ⟨?_, ?_⟩ x hx
    · rw [Aux.EVEN_iff] at hn ⊢; omega
    · intro y hy
      rw [Aux.mem_domain, Aux.lookup_insert] at hy
      by_cases h : y = n
      · subst h; exact hn
      · rw [if_neg h] at hy; exact ht y ((Aux.mem_domain _ _).2 hy)

/- HOL4: Theorem EVEN_fromList2:
   !l n. n IN domain (fromList2 l) ==> EVEN n -/
theorem EVEN_fromList2 {α : Type} : ∀ (l : List α) (n : Nat), n ∈ sptree.domain (fromList2 l) → EVEN n := by
  intro l n hn
  refine EVEN_fromList2_lemma l 0 LN ⟨by simp [EVEN], fun x hx => ?_⟩ n hn
  rw [Aux.mem_domain] at hx; simp [Aux.lookup_LN] at hx

/- HOL4: Theorem SUBMAP_mono_FUPDATE_LIST:
   ∀ls f g.
   DRESTRICT f (COMPL (set (MAP FST ls))) ⊑
   DRESTRICT g (COMPL (set (MAP FST ls)))
   ⇒ f |++ ls ⊑ g |++ ls -/
theorem SUBMAP_mono_FUPDATE_LIST {α β : Type} [Nonempty β] :
    ∀ (ls : List (α × β)) (f g : fmap α β),
      SUBMAP (DRESTRICT f (COMPL (LIST_TO_SET (MAP Prod.fst ls))))
        (DRESTRICT g (COMPL (LIST_TO_SET (MAP Prod.fst ls)))) →
      SUBMAP (FUPDATE_LIST f ls) (FUPDATE_LIST g ls) := by
  intro ls f g h
  rw [Aux.SUBMAP_iff] at h ⊢
  intro x v hv
  rw [Aux.look_FUPDATE_LIST] at hv ⊢
  cases ha : ALOOKUP ls.reverse x with
  | some w => rw [ha] at hv; simpa using hv
  | none =>
    rw [ha] at hv; simp only [Option.none_or] at hv ⊢
    have hx : ¬ x ∈ ls.map Prod.fst := by
      have := (Aux.ALOOKUP_none_iff _ _).1 ha; simpa using this
    have hx' : COMPL (LIST_TO_SET (MAP Prod.fst ls)) x := hx
    have := h x v (by rw [Aux.look_DRESTRICT, if_pos hx']; exact hv)
    rwa [Aux.look_DRESTRICT, if_pos hx'] at this

/- HOL4: Theorem INJ_FAPPLY_FUPDATE:
   INJ ($' f) (FDOM f) (FRANGE f) ∧
   s = k INSERT FDOM f ∧ v ∉ FRANGE f ∧
   t = v INSERT FRANGE f
  ⇒
   INJ ($' (f |+ (k,v))) s t -/
theorem INJ_FAPPLY_FUPDATE {α β : Type} [Nonempty β] (f : fmap α β) (s : set α) (k : α) (v : β)
    (t : set β) :
    INJ (FAPPLY f) (FDOM f) (FRANGE f) ∧ s = INSERT k (FDOM f) ∧ v ∉ FRANGE f ∧ t = INSERT v (FRANGE f) →
      INJ (FAPPLY (FUPDATE f (k, v))) s t := by
  rintro ⟨⟨hm, hi⟩, rfl, hv, rfl⟩
  have hap : ∀ y, FAPPLY (FUPDATE f (k, v)) y = if y = k then v else FAPPLY f y := by
    intro y; by_cases h : y = k
    · subst h; simp [FAPPLY, Aux.look_FUPDATE]
    · simp [FAPPLY, Aux.look_FUPDATE, h]
  refine ⟨fun y hy => ?_, fun y1 y2 h1 h2 he => ?_⟩
  · rw [hap]; by_cases h : y = k
    · rw [if_pos h]; exact Or.inl rfl
    · rw [if_neg h]; rcases hy with hy | hy
      · exact absurd hy h
      · exact Or.inr (hm y hy)
  · rw [hap, hap] at he
    by_cases e1 : y1 = k <;> by_cases e2 : y2 = k
    · rw [e1, e2]
    · rw [if_pos e1, if_neg e2] at he
      rcases h2 with h2 | h2
      · exact absurd h2 e2
      · exact absurd ⟨y2, h2, he.symm⟩ hv
    · rw [if_neg e1, if_pos e2] at he
      rcases h1 with h1 | h1
      · exact absurd h1 e1
      · exact absurd ⟨y1, h1, he⟩ hv
    · rw [if_neg e1, if_neg e2] at he
      rcases h1 with h1 | h1
      · exact absurd h1 e1
      rcases h2 with h2 | h2
      · exact absurd h2 e2
      exact hi y1 y2 h1 h2 he

/- HOL4: Theorem BIJ_FLOOKUP_MAP_KEYS:
   BIJ bij UNIV UNIV ==>
    FLOOKUP (MAP_KEYS (LINV bij UNIV) f) n = FLOOKUP f (bij n) -/
theorem BIJ_FLOOKUP_MAP_KEYS {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (bij : α → β)
    (f : fmap β γ) (n : α) :
    BIJ bij UNIV UNIV → FLOOKUP (MAP_KEYS (LINV bij UNIV) f) n = FLOOKUP f (bij n) := by
  rintro ⟨⟨_, hinj⟩, _, hsurj⟩
  have hg : ∀ y, bij (LINV bij UNIV y) = y := by
    intro y
    have hy : IMAGE bij UNIV y := by
      obtain ⟨x, _, hx⟩ := hsurj y trivial; exact ⟨x, hx.symm, trivial⟩
    have hex : ∃ x, UNIV x ∧ bij x = y := by
      obtain ⟨x, _, hx⟩ := hsurj y trivial; exact ⟨x, trivial, hx⟩
    simp only [LINV, LINV_OPT, if_pos hy, THE]
    exact (Classical.epsilon_spec hex).2
  have hgb : ∀ x, LINV bij UNIV (bij x) = x := fun x => hinj _ _ trivial trivial (hg (bij x))
  have hginj : INJ (LINV bij UNIV) (FDOM f) UNIV := ⟨fun _ _ => trivial, fun x y _ _ h => by
    rw [← hg x, ← hg y, h]⟩
  have himg : IMAGE (LINV bij UNIV) (FDOM f) n ↔ FDOM f (bij n) := by
    constructor
    · rintro ⟨x, hx, hd⟩; rw [hx, hg]; exact hd
    · intro hd; exact ⟨bij n, (hgb n).symm, hd⟩
  simp only [FLOOKUP, MAP_KEYS]
  by_cases hd : FDOM f (bij n)
  · rw [if_pos (himg.2 hd), if_pos hginj]
    have hex : ∃ x, FDOM f x ∧ LINV bij UNIV x = n := ⟨bij n, hd, hgb n⟩
    have hsp := Classical.epsilon_spec hex
    have : Classical.epsilon (fun x => FDOM f x ∧ LINV bij UNIV x = n) = bij n := by
      have h2 := congrArg bij hsp.2; rw [hg] at h2; exact h2
    rw [this]
    obtain ⟨w, hw⟩ := (Aux.FDOM_iff _ _).1 hd
    rw [hw, Aux.FAPPLY_of_look _ _ _ hw]
  · rw [if_neg (fun h => hd (himg.1 h))]
    unfold FDOM at hd; cases h : f.look (bij n) <;> simp_all

/- HOL4: Theorem SPLIT_LIST:
   !xs.
      ?ys zs. (xs = ys ++ zs) /\
              (LENGTH xs DIV 2 = LENGTH ys) -/
theorem SPLIT_LIST {α : Type} : ∀ (xs : List α), ∃ ys zs, xs = ys ++ zs ∧ LENGTH xs / 2 = LENGTH ys := by
  intro xs
  refine ⟨xs.take (xs.length / 2), xs.drop (xs.length / 2), by simp, ?_⟩
  simp only [LENGTH, List.length_take]; omega

/- HOL4: Theorem EVERY_ZIP:
   !l f. EVERY (\(x,y). f x) l = EVERY f (MAP FST l) -/
theorem EVERY_ZIP {α β : Type} :
    ∀ (l : List (α × β)) (f : α → Prop), EVERY (fun (x, _y) => f x) l ↔ EVERY f (MAP Prod.fst l) := by
  intro l f; simp [Aux.EVERY_iff]

/- HOL4: Theorem every_zip_split:
   !l1 l2 P Q.
    LENGTH l1 = LENGTH l2 ⇒
    (EVERY (\(x,y). P x ∧ Q y) (ZIP (l1, l2)) ⇔ EVERY P l1 ∧ EVERY Q l2) -/
theorem every_zip_split {α β : Type} :
    ∀ (l1 : List α) (l2 : List β) (P : α → Prop) (Q : β → Prop),
      LENGTH l1 = LENGTH l2 →
      (EVERY (fun (x, y) => P x ∧ Q y) (ZIP (l1, l2)) ↔ EVERY P l1 ∧ EVERY Q l2) := by
  intro l1
  induction l1 with
  | nil => intro l2 P Q h; cases l2 <;> simp_all [EVERY, ZIP]
  | cons a l1 ih =>
    intro l2 P Q h
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      simp only [LENGTH, List.length_cons] at h
      simp only [ZIP, EVERY, ih l2 P Q (by simp only [LENGTH]; omega)]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩, fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

/- HOL4: Theorem every_shim:
 !l P. EVERY (\(x,y). P y) l = EVERY P (MAP SND l) -/
theorem every_shim {α β : Type} :
    ∀ (l : List (α × β)) (P : β → Prop), EVERY (fun (_x, y) => P y) l ↔ EVERY P (MAP Prod.snd l) := by
  intro l P; simp [Aux.EVERY_iff]
  exact ⟨fun h b a hm => h a b hm, fun h a b hm => h b a hm⟩

/- HOL4: Theorem every_shim2:
 !l P Q. EVERY (\(x,y). P x ∧ Q y) l = (EVERY (\x. P (FST x)) l ∧ EVERY (\x. Q (SND x)) l) -/
theorem every_shim2 {α β : Type} :
    ∀ (l : List (α × β)) (P : α → Prop) (Q : β → Prop),
      EVERY (fun (x, y) => P x ∧ Q y) l ↔ (EVERY (fun x => P x.1) l ∧ EVERY (fun x => Q x.2) l) := by
  intro l P Q; simp only [Aux.EVERY_iff]
  constructor
  · intro h; exact ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩
  · intro h x hx; exact ⟨h.1 x hx, h.2 x hx⟩

/- HOL4: Theorem MEM_ZIP2:
    ∀l1 l2 x.
  MEM x (ZIP (l1,l2)) ⇒
  ∃n. n < LENGTH l1 ∧ n < LENGTH l2 ∧ x = (EL n l1,EL n l2) -/
theorem MEM_ZIP2 {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (l1 : List α) (l2 : List β) (x : α × β),
      MEM x (ZIP (l1, l2)) → ∃ n, n < LENGTH l1 ∧ n < LENGTH l2 ∧ x = (EL n l1, EL n l2) := by
  intro l1 l2 x h
  simp only [MEM, LENGTH, Aux.ZIP_eq] at h ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  simp only [List.length_zip] at hi
  refine ⟨i, by omega, by omega, ?_⟩
  rw [Aux.EL_eq i l1 (by omega), Aux.EL_eq i l2 (by omega)]
  simp

/- HOL4: Theorem ZIP_MAP_FST_SND_EQ:
   ∀ls. ZIP (MAP FST ls,MAP SND ls) = ls -/
theorem ZIP_MAP_FST_SND_EQ {α β : Type} :
    ∀ (ls : List (α × β)), ZIP (MAP Prod.fst ls, MAP Prod.snd ls) = ls := by
  intro ls
  induction ls with
  | nil => simp [ZIP]
  | cons p ls ih => simp only [MAP, List.map_cons, ZIP] at ih ⊢; rw [ih]

/- HOL4: Theorem MAP_FST_I_PAIR_MAP[simp]:
   !xs. MAP FST (MAP (I ## f) xs) = MAP FST xs -/
theorem MAP_FST_I_PAIR_MAP {α β γ : Type} (f : β → γ) :
    ∀ (xs : List (α × β)), MAP Prod.fst (MAP (PAIR_MAP I f) xs) = MAP Prod.fst xs := by
  intro xs; simp [PAIR_MAP, I]

/- HOL4: Theorem EVERY_FST_SND:
   EVERY (λ(a,b). P a ∧ Q b) ls ⇔ EVERY P (MAP FST ls) ∧ EVERY Q (MAP SND ls) -/
theorem EVERY_FST_SND {α β : Type} (P : α → Prop) (Q : β → Prop) (ls : List (α × β)) :
    EVERY (fun (a, b) => P a ∧ Q b) ls ↔ EVERY P (MAP Prod.fst ls) ∧ EVERY Q (MAP Prod.snd ls) := by
  simp only [Aux.EVERY_iff, MAP, List.forall_mem_map]
  constructor
  · intro h; exact ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩
  · intro h x hx; exact ⟨h.1 x hx, h.2 x hx⟩

/- HOL4: Theorem tlookup_bij_suff:
   set (toList names) = domain names ⇒
   BIJ (tlookup names) UNIV UNIV -/
theorem tlookup_bij_suff (names : spt Nat) :
    LIST_TO_SET (sptree.toList names) = sptree.domain names → BIJ (tlookup names) UNIV UNIV := by
  intro hV
  have hVD : ∀ v, (∃ k, sptree.lookup k names = some v) ↔ ∃ w, sptree.lookup v names = some w := by
    intro v
    have h := Iff.of_eq (congrFun hV v)
    rw [Aux.LIST_TO_SET_mem, Aux.mem_toList, Aux.domain_iff] at h
    exact h
  have hs : ∀ k v, sptree.lookup k names = some v → tlookup names k = v := by
    intro k v h; simp [tlookup, h]
  have hn : ∀ k, sptree.lookup k names = none → tlookup names k = k := by
    intro k h; simp [tlookup, h]
  obtain ⟨L0, hL0⟩ := Aux.keys_list names
  obtain ⟨L, hLn, hL⟩ := Aux.FINITE_list (Aux.FINITE_of_list L0 (fun k => k ∈ L0) (fun _ => Iff.rfl))
  have hkey : ∀ k, k ∈ L ↔ ∃ v, sptree.lookup k names = some v := fun k => by
    rw [← hL k]; exact hL0 k
  have hsub : ∀ y ∈ L, y ∈ L.map (tlookup names) := by
    intro y hy
    obtain ⟨k, hk⟩ := (hVD y).2 ((hkey y).1 hy)
    exact List.mem_map.2 ⟨k, (hkey k).2 ⟨y, hk⟩, hs k y hk⟩
  have hperm := Aux.perm_of_nodup_subset_length hLn hsub (by simp)
  have hnm := hperm.nodup hLn
  have hinjL := Aux.inj_of_nodup_map (tlookup names) hnm
  refine ⟨⟨fun _ _ => trivial, fun x y _ _ hxy => ?_⟩, fun _ _ => trivial, fun y _ => ?_⟩
  · cases hx : sptree.lookup x names with
    | none =>
      cases hy : sptree.lookup y names with
      | none => rw [hn x hx, hn y hy] at hxy; exact hxy
      | some w =>
        rw [hn x hx, hs y w hy] at hxy
        subst hxy
        obtain ⟨u, hu⟩ := (hVD x).1 ⟨y, hy⟩
        rw [hx] at hu; cases hu
    | some v =>
      cases hy : sptree.lookup y names with
      | none =>
        rw [hs x v hx, hn y hy] at hxy
        subst hxy
        obtain ⟨u, hu⟩ := (hVD v).1 ⟨x, hx⟩
        rw [hy] at hu; cases hu
      | some w =>
        exact hinjL x y ((hkey x).2 ⟨v, hx⟩) ((hkey y).2 ⟨w, hy⟩) hxy
  · cases hy : sptree.lookup y names with
    | none => exact ⟨y, trivial, hn y hy⟩
    | some w =>
      obtain ⟨k, hk⟩ := (hVD y).2 ⟨w, hy⟩
      exact ⟨k, trivial, hs k y hk⟩

/- HOL4: Theorem tlookup_bij_iff:
   BIJ (tlookup names) UNIV UNIV ⇔
   set (toList names) = domain names -/
theorem tlookup_bij_iff (names : spt Nat) :
    BIJ (tlookup names) UNIV UNIV ↔ LIST_TO_SET (sptree.toList names) = sptree.domain names := by
  have hs : ∀ k v, sptree.lookup k names = some v → tlookup names k = v := by
    intro k v h; simp [tlookup, h]
  have hn : ∀ k, sptree.lookup k names = none → tlookup names k = k := by
    intro k h; simp [tlookup, h]
  constructor
  · intro ⟨⟨_, hinj⟩, _, hsurj⟩
    funext v; apply propext
    rw [Aux.LIST_TO_SET_mem, Aux.mem_toList, Aux.domain_iff]
    constructor
    · rintro ⟨k, hk⟩
      cases hv : sptree.lookup v names with
      | some w => exact ⟨w, rfl⟩
      | none =>
        have e : tlookup names k = tlookup names v := by rw [hs k v hk, hn v hv]
        have := hinj k v trivial trivial e
        subst this; rw [hk] at hv; cases hv
    · rintro ⟨w, hw⟩
      obtain ⟨y, _, hy⟩ := hsurj v trivial
      cases hly : sptree.lookup y names with
      | none => rw [hn y hly] at hy; subst hy; rw [hly] at hw; cases hw
      | some u => rw [hs y u hly] at hy; subst hy; exact ⟨y, hly⟩
  · exact tlookup_bij_suff names

/- HOL4: Theorem MAX_LIST_APPEND[simp]:
   MAX_LIST (xs++ys) = MAX (MAX_LIST xs) (MAX_LIST ys) -/
theorem MAX_LIST_APPEND (xs ys : List Nat) : MAX_LIST (xs ++ ys) = MAX (MAX_LIST xs) (MAX_LIST ys) := by
  induction xs with
  | nil => simp [MAX_LIST, Aux.MAX_eq]
  | cons a xs ih => simp only [List.cons_append, MAX_LIST, ih, Aux.MAX_eq]; omega

/- HOL4: Theorem MAX_LIST_SNOC[simp]:
   MAX_LIST (SNOC x xs) = MAX (MAX_LIST xs) x -/
theorem MAX_LIST_SNOC (x : Nat) (xs : List Nat) : MAX_LIST (SNOC x xs) = MAX (MAX_LIST xs) x := by
  rw [Aux.SNOC_eq, MAX_LIST_APPEND]; simp [MAX_LIST, Aux.MAX_eq]

/- HOL4: Theorem MAX_LIST_intro:
  ∀ls.
  P 0 ∧ EVERY P ls ⇒ P (MAX_LIST ls) -/
theorem MAX_LIST_intro (P : Nat → Prop) : ∀ (ls : List Nat), P 0 ∧ EVERY P ls → P (MAX_LIST ls) := by
  intro ls
  induction ls with
  | nil => intro ⟨h0, _⟩; exact h0
  | cons a ls ih =>
    intro ⟨h0, ha, hl⟩
    simp only [MAX_LIST, MAX]
    split
    · exact ih ⟨h0, hl⟩
    · exact ha

/- HOL4: Theorem MAX_LIST_max:
  ∀ls. EVERY (λx. x ≤ MAX_LIST ls) ls -/
theorem MAX_LIST_max : ∀ (ls : List Nat), EVERY (fun x => x ≤ MAX_LIST ls) ls := by
  intro ls
  rw [Aux.EVERY_iff]
  intro x hx
  induction ls with
  | nil => simp at hx
  | cons a ls ih =>
    simp only [MAX_LIST, Aux.MAX_eq]
    rcases List.mem_cons.1 hx with rfl | h
    · omega
    · have := ih h; omega

/- HOL4: Theorem FOLDR_MAX_0_MAX_LIST:
  ∀ls. FOLDR MAX 0 ls = MAX_LIST ls -/
theorem FOLDR_MAX_0_MAX_LIST : ∀ (ls : List Nat), FOLDR MAX 0 ls = MAX_LIST ls := by
  intro ls
  induction ls with
  | nil => simp [MAX_LIST]
  | cons a ls ih => simp only [FOLDR, List.foldr_cons, MAX_LIST] at ih ⊢; rw [ih]

/- HOL4: Theorem list_inter_set:
  !xs ys. set(list_inter xs ys) = ((set xs) ∩ (set ys)) -/
theorem list_inter_set {α : Type} :
    ∀ (xs ys : List α), LIST_TO_SET (list_inter xs ys) = INTER (LIST_TO_SET xs) (LIST_TO_SET ys) := by
  intro xs ys; funext x; apply propext
  simp only [LIST_TO_SET, list_inter, Aux.FILTER_eq, List.mem_filter, INTER, decide_eq_true_eq, MEM]
  exact And.comm

/- HOL4: Theorem ALOOKUP_SNOC:
   ∀ls p k. ALOOKUP (SNOC p ls) k =
      case ALOOKUP ls k of SOME v => SOME v |
        NONE => if k = FST p then SOME (SND p) else NONE -/
theorem ALOOKUP_SNOC {α β : Type} :
    ∀ (ls : List (α × β)) (p : α × β) (k : α),
      ALOOKUP (SNOC p ls) k =
        match ALOOKUP ls k with
        | some v => some v
        | none => if k = p.1 then some p.2 else none := by
  intro ls p k
  rw [Aux.SNOC_eq, Aux.ALOOKUP_append]
  obtain ⟨a, b⟩ := p
  cases ALOOKUP ls k with
  | some v => rfl
  | none =>
    by_cases h : a = k
    · subst h; simp [ALOOKUP]
    · simp [ALOOKUP, h, Ne.symm h]

/- HOL4: Theorem ALOOKUP_GENLIST:
   ∀f n k. ALOOKUP (GENLIST (λi. (i,f i)) n) k = if k < n then SOME (f k) else NONE -/
theorem ALOOKUP_GENLIST {α : Type} :
    ∀ (f : Nat → α) (n k : Nat), ALOOKUP (GENLIST (fun i => (i, f i)) n) k = if k < n then some (f k) else none := by
  intro f n k
  rw [Aux.GENLIST_eq, Aux.ALOOKUP_map_pair]; simp

/- HOL4: Theorem ALOOKUP_ZIP_FAIL:
   ∀A B x.
  LENGTH A = LENGTH B ⇒
  (ALOOKUP (ZIP (A,B)) x = NONE ⇔ ¬MEM x A) -/
theorem ALOOKUP_ZIP_FAIL {α β : Type} :
    ∀ (A : List α) (B : List β) (x : α), LENGTH A = LENGTH B → (ALOOKUP (ZIP (A, B)) x = none ↔ ¬ MEM x A) := by
  intro A B x h
  rw [Aux.ALOOKUP_none_iff, Aux.ZIP_eq, List.map_fst_zip (by simp only [LENGTH] at h; omega)]

/- HOL4: Theorem MEM_ALOOKUP:
   !xs x v.
      ALL_DISTINCT (MAP FST xs) ==>
      (MEM (x,v) xs <=> ALOOKUP xs x = SOME v) -/
theorem MEM_ALOOKUP {α β : Type} :
    ∀ (xs : List (α × β)) (x : α) (v : β),
      ALL_DISTINCT (MAP Prod.fst xs) → (MEM (x, v) xs ↔ ALOOKUP xs x = some v) := by
  intro xs x v h
  induction xs with
  | nil => simp [ALOOKUP]
  | cons p xs ih =>
    obtain ⟨a, b⟩ := p
    simp only [MAP, List.map_cons, ALL_DISTINCT] at h
    obtain ⟨h1, h2⟩ := h
    simp only [MEM, List.mem_cons, Prod.mk.injEq, ALOOKUP]
    by_cases hx : a = x
    · subst hx
      simp only [true_and, if_true, Option.some.injEq]
      constructor
      · rintro (rfl | hm)
        · rfl
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) hm) h1
      · rintro rfl; exact Or.inl rfl
    · simp only [hx, if_false]
      rw [← ih h2]
      constructor
      · rintro (⟨rfl, _⟩ | hm)
        · exact absurd rfl hx
        · exact hm
      · intro hm; exact Or.inr hm

/- HOL4: Theorem EVERY_anub_suff:
   ∀ls acc.
    (∀x. ¬MEM x acc ⇒ case ALOOKUP ls x of SOME v => P (x,v) | NONE => T)
    ⇒ EVERY P (anub ls acc) -/
theorem EVERY_anub_suff {α β : Type} (P : α × β → Prop) :
    ∀ (ls : List (α × β)) (acc : List α),
      (∀ x, ¬ MEM x acc → match ALOOKUP ls x with | some v => P (x, v) | none => True) →
      EVERY P (anub ls acc) := by
  intro ls
  induction ls with
  | nil => intro acc _; simp [anub, EVERY]
  | cons p ls ih =>
    intro acc h
    obtain ⟨k, v⟩ := p
    simp only [anub]
    by_cases hk : MEM k acc
    · rw [if_pos hk]
      apply ih acc
      intro x hx
      have := h x hx
      have hne : k ≠ x := fun e => hx (e ▸ hk)
      rwa [Aux.ALOOKUP_cons, if_neg hne] at this
    · rw [if_neg hk]
      refine ⟨?_, ih (k :: acc) ?_⟩
      · have := h k hk; rw [Aux.ALOOKUP_cons, if_pos rfl] at this; exact this
      · intro x hx
        simp only [MEM, List.mem_cons, not_or] at hx
        have := h x hx.2
        rwa [Aux.ALOOKUP_cons, if_neg (Ne.symm hx.1)] at this

/- HOL4: Theorem anub_all_distinct_keys:
   ∀ls acc.
    ALL_DISTINCT acc ⇒
    ALL_DISTINCT ((MAP FST (anub ls acc)) ++ acc) -/
theorem anub_all_distinct_keys {α β : Type} :
    ∀ (ls : List (α × β)) (acc : List α), ALL_DISTINCT acc → ALL_DISTINCT (MAP Prod.fst (anub ls acc) ++ acc) := by
  intro ls
  induction ls with
  | nil => intro acc h; simpa [anub] using h
  | cons p ls ih =>
    intro acc h
    obtain ⟨k, v⟩ := p
    simp only [anub]
    by_cases hk : MEM k acc
    · rw [if_pos hk]; exact ih acc h
    · rw [if_neg hk]
      have h' : ALL_DISTINCT (k :: acc) := ⟨hk, h⟩
      have := ih (k :: acc) h'
      rw [Aux.ALL_DISTINCT_iff] at this ⊢
      have hp := (List.perm_middle (a := k) (l₁ := MAP Prod.fst (anub ls (k :: acc))) (l₂ := acc)).nodup_iff.1 this
      simpa using hp

end misc

namespace Aux
open HOL misc sptree

theorem lrnext_eq (n : Nat) : lrnext n = if n = 0 then 1 else 2 * lrnext ((n - 1) / 2) := by
  rw [lrnext]; simp only [dite_eq_ite]

theorem lrnext_zero : lrnext 0 = 1 := by rw [lrnext_eq]; simp

theorem lrnext_add (i : Nat) : lrnext (i + lrnext i) = 2 * lrnext i ∧ lrnext (i + 2 * lrnext i) = 2 * lrnext i := by
  by_cases h0 : i = 0
  · subst h0
    have e1 : lrnext 1 = 2 := by rw [lrnext_eq]; simp [lrnext_zero]
    have e2 : lrnext 2 = 2 := by rw [lrnext_eq]; simp [lrnext_zero]
    rw [lrnext_zero]; exact ⟨e1, e2⟩
  · have hi : lrnext i = 2 * lrnext ((i - 1) / 2) := by rw [lrnext_eq]; simp [h0]
    obtain ⟨ih1, ih2⟩ := lrnext_add ((i - 1) / 2)
    generalize lrnext ((i - 1) / 2) = L at hi ih1 ih2
    rw [hi]
    constructor
    · rw [lrnext_eq, if_neg (by omega), show (i + 2 * L - 1) / 2 = (i - 1) / 2 + L by omega, ih1]
    · rw [lrnext_eq, if_neg (by omega), show (i + 2 * (2 * L) - 1) / 2 = (i - 1) / 2 + 2 * L by omega, ih2]
termination_by i
decreasing_by omega

theorem mem_foldi {α : Type} : ∀ (t : spt α) (i : Nat) (acc : List (Nat × α)) (x : Nat),
    x ∈ (foldi (fun k v a => (k, v) :: a) i acc t).map Prod.fst ↔
      (∃ k, (∃ v, lookup k t = some v) ∧ x = i + lrnext i * k) ∨ x ∈ acc.map Prod.fst := by
  intro t
  induction t with
  | LN => intro i acc x; simp [foldi, lookup_LN]
  | LS a =>
    intro i acc x
    simp only [foldi, List.map_cons, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · left; exact ⟨0, ⟨a, lookup_LS_zero a⟩, by simp⟩
      · right; exact h
    · rintro (⟨k, ⟨v, hv⟩, rfl⟩ | h)
      · left
        rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · simp
        · rw [lookup_LS_odd] at hv; cases hv
        · rw [lookup_LS_even] at hv; cases hv
      · right; exact h
  | BN t1 t2 ih1 ih2 =>
    intro i acc x
    simp only [foldi]
    rw [ih2, ih1, (lrnext_add i).1, (lrnext_add i).2]
    generalize lrnext i = L
    have e1 : ∀ k, L * (2 * k + 1) = 2 * L * k + L := fun k => by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2]
    have e2 : ∀ k, L * (2 * k + 2) = 2 * L * k + 2 * L := fun k => by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
    constructor
    · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩ | h)
      · left; refine ⟨2 * k + 1, by rw [lookup_BN_odd]; exact hk, ?_⟩; rw [e1]; omega
      · left; refine ⟨2 * k + 2, by rw [lookup_BN_even]; exact hk, ?_⟩; rw [e2]; omega
      · right; exact h
    · rintro (⟨K, ⟨v, hv⟩, hx⟩ | h)
      · rcases key_cases K with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [lookup_BN_zero] at hv; cases hv
        · rw [lookup_BN_odd] at hv; left; refine ⟨j, ⟨v, hv⟩, ?_⟩; rw [e1] at hx; omega
        · rw [lookup_BN_even] at hv; right; left; refine ⟨j, ⟨v, hv⟩, ?_⟩; rw [e2] at hx; omega
      · right; right; exact h
  | BS t1 a t2 ih1 ih2 =>
    intro i acc x
    simp only [foldi]
    rw [ih2]
    simp only [List.map_cons, List.mem_cons]
    rw [ih1, (lrnext_add i).1, (lrnext_add i).2]
    generalize lrnext i = L
    have e1 : ∀ k, L * (2 * k + 1) = 2 * L * k + L := fun k => by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2]
    have e2 : ∀ k, L * (2 * k + 2) = 2 * L * k + 2 * L := fun k => by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
    constructor
    · rintro (⟨k, hk, hx⟩ | rfl | ⟨k, hk, hx⟩ | h)
      · left; refine ⟨2 * k + 1, by rw [lookup_BS_odd]; exact hk, ?_⟩; rw [e1]; omega
      · left; exact ⟨0, ⟨a, lookup_BS_zero t1 a t2⟩, by simp⟩
      · left; refine ⟨2 * k + 2, by rw [lookup_BS_even]; exact hk, ?_⟩; rw [e2]; omega
      · right; exact h
    · rintro (⟨K, ⟨v, hv⟩, hx⟩ | h)
      · rcases key_cases K with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · right; left; simpa using hx
        · rw [lookup_BS_odd] at hv; left; refine ⟨j, ⟨v, hv⟩, ?_⟩; rw [e1] at hx; omega
        · rw [lookup_BS_even] at hv; right; right; left; refine ⟨j, ⟨v, hv⟩, ?_⟩; rw [e2] at hx; omega
      · right; right; right; exact h

end Aux

namespace misc
open HOL

/- HOL4: Theorem toAList_domain:
    ∀x. MEM x (MAP FST (toAList t)) ⇔ x ∈ domain t -/
theorem toAList_domain {α : Type} (t : spt α) :
    ∀ x, MEM x (MAP Prod.fst (sptree.toAList t)) ↔ x ∈ sptree.domain t := by
  intro x
  show x ∈ (sptree.foldi (fun k v a => (k, v) :: a) 0 [] t).map Prod.fst ↔ _
  rw [Aux.mem_foldi, Aux.mem_domain, Aux.lrnext_zero]
  constructor
  · rintro (⟨k, hk, rfl⟩ | h)
    · simpa using hk
    · simp at h
  · intro h; left; exact ⟨x, h, by simp⟩

/- HOL4: Theorem domain_nat_set_from_list[simp]:
   ∀ls ns. domain (FOLDL (λs n. insert n () s) ns ls) = domain ns ∪ set ls -/
theorem domain_nat_set_from_list :
    ∀ (ls : List Nat) (ns : spt Unit),
      sptree.domain (FOLDL (fun s n => sptree.insert n () s) ns ls) = UNION (sptree.domain ns) (LIST_TO_SET ls) := by
  intro ls
  induction ls with
  | nil => intro ns; apply Aux.set_ext; intro x; simp [UNION, LIST_TO_SET]
  | cons a ls ih =>
    intro ns
    simp only [FOLDL, List.foldl_cons] at ih ⊢
    rw [ih]
    apply Aux.set_ext; intro x
    simp only [UNION, LIST_TO_SET]
    rw [Aux.domain_iff, Aux.domain_iff, Aux.lookup_insert]
    by_cases h : x = a <;> simp [h]

/- HOL4: Theorem LOG2_TIMES2:
   0 < n ⇒ (LOG2 (2 * n) = SUC (LOG2 n)) -/
theorem LOG2_TIMES2 (n : Nat) : 0 < n → LOG2 (2 * n) = LOG2 n + 1 := by
  intro hn
  have h1 : 2 ^ LOG2 n ≤ n := by rw [Aux.LOG2_eq_log2 n hn]; exact Nat.log2_self_le (by omega)
  have h2 : n < 2 ^ (LOG2 n + 1) := by rw [Aux.LOG2_eq_log2 n hn]; exact Nat.lt_log2_self
  rw [Nat.pow_succ] at h2
  apply Aux.LOG2_eq
  · rw [Nat.pow_succ]; omega
  · rw [Nat.pow_succ, Nat.pow_succ]; omega

/- HOL4: Theorem LOG2_TIMES2_1:
   ∀n. 0 < n ⇒ (LOG2 (2 * n + 1) = LOG2 (2 * n)) -/
theorem LOG2_TIMES2_1 : ∀ (n : Nat), 0 < n → LOG2 (2 * n + 1) = LOG2 (2 * n) := by
  intro n hn
  have hm : 0 < 2 * n := by omega
  have h1 : 2 ^ LOG2 (2 * n) ≤ 2 * n := by
    rw [Aux.LOG2_eq_log2 _ hm]; exact Nat.log2_self_le (by omega)
  have h2 : 2 * n < 2 ^ (LOG2 (2 * n) + 1) := by rw [Aux.LOG2_eq_log2 _ hm]; exact Nat.lt_log2_self
  apply Aux.LOG2_eq
  · omega
  · rw [Nat.pow_succ] at h2 ⊢; omega

/- HOL4: Theorem C_BIT_11:
   ∀n m. (∀z. (z ≤ LOG2 (MAX n m)) ⇒ (BIT z n ⇔ BIT z m)) ⇔ (n = m) -/
theorem C_BIT_11 : ∀ (n m : Nat), (∀ z, z ≤ LOG2 (MAX n m) → (BIT z n ↔ BIT z m)) ↔ n = m := by
  intro n m
  constructor
  · intro h
    by_cases h0 : MAX n m = 0
    · rw [Aux.MAX_eq] at h0; omega
    · have hpos : 0 < MAX n m := by omega
      have h2 : MAX n m < 2 ^ (LOG2 (MAX n m) + 1) := by
        rw [Aux.LOG2_eq_log2 _ hpos]; exact Nat.lt_log2_self
      generalize LOG2 (MAX n m) = L at h h2
      rw [Aux.MAX_eq] at h2
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i ≤ L
      · have := h i hi
        simp only [BIT] at this
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        simp only [this]
      · have hp : 2 ^ (L + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  · rintro rfl z _; exact Iff.rfl

/- HOL4: Theorem LEAST_thm:
   $LEAST P = least_from P 0 -/
theorem LEAST_thm (P : Nat → Prop) : LEAST P = least_from P 0 := by
  simp only [least_from, Nat.zero_le, and_true, ite_self]

/- HOL4: Theorem least_from_thm:
   least_from P n = if P n then n else least_from P (n+1) -/
theorem least_from_thm (P : Nat → Prop) (n : Nat) :
    least_from P n = if P n then n else least_from P (n + 1) := by
  unfold least_from
  by_cases hn : P n
  · rw [if_pos hn, if_pos ⟨n, hn, Nat.le_refl _⟩]
    exact Aux.LEAST_eq _ _ ⟨⟨hn, Nat.le_refl _⟩, fun m hm h => by have := h.2; omega⟩
  · rw [if_neg hn]
    have heq : (fun x => P x ∧ n ≤ x) = (fun x => P x ∧ n + 1 ≤ x) := by
      funext x; apply propext; constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        rcases Nat.lt_or_eq_of_le h2 with h | h
        · omega
        · subst h; exact absurd h1 hn
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [heq]

/- HOL4: Theorem FUNPOW_SUC_PLUS:
   ∀n a. FUNPOW SUC n = (+) n
  (the bound variable `a` is unused; its type is the HOL4 type variable 'a) -/
theorem FUNPOW_SUC_PLUS {α : Type} : ∀ (n : Nat) (_a : α), FUNPOW Nat.succ n = (fun m : Nat => n + m) := by
  intro n _
  funext m
  induction n generalizing m with
  | zero => simp [FUNPOW]
  | succ n ih => simp only [FUNPOW]; rw [ih]; omega

/- HOL4: Theorem UPDATE_LIST_THM:
   ∀f. (f =++ [] = f) ∧ ∀h t. (f =++ (h::t) = (FST h =+ SND h) f =++ t) -/
theorem UPDATE_LIST_THM {α β : Type} :
    ∀ (f : α → β), UPDATE_LIST f [] = f ∧
      ∀ (h : α × β) (t : List (α × β)), UPDATE_LIST f (h :: t) = UPDATE_LIST (UPDATE h.1 h.2 f) t := by
  intro f; exact ⟨rfl, fun _ _ => rfl⟩

/- HOL4: Theorem APPLY_UPDATE_LIST_ALOOKUP:
   ∀ls f x. (f =++ ls) x = case ALOOKUP (REVERSE ls) x of NONE => f x | SOME y => y -/
theorem APPLY_UPDATE_LIST_ALOOKUP {α β : Type} :
    ∀ (ls : List (α × β)) (f : α → β) (x : α),
      UPDATE_LIST f ls x = match ALOOKUP (REVERSE ls) x with | none => f x | some y => y := by
  intro ls
  induction ls with
  | nil => intro f x; rfl
  | cons p ls ih =>
    intro f x
    obtain ⟨a, b⟩ := p
    rw [(UPDATE_LIST_THM f).2, ih]
    simp only [REVERSE, List.reverse_cons, Aux.ALOOKUP_append]
    cases ALOOKUP (List.reverse ls) x with
    | some y => rfl
    | none => by_cases h : a = x <;> simp [ALOOKUP, UPDATE, h]

/- HOL4: Theorem INDEX_FIND_CONS_EQ_SOME:
   (INDEX_FIND n f (x::xs) = SOME y) <=>
    (f x /\ (y = (n,x))) \/
    (~f x /\ (INDEX_FIND (n+1) f xs = SOME y)) -/
theorem INDEX_FIND_CONS_EQ_SOME {α : Type} (n : Nat) (f : α → Prop) (x : α) (xs : List α) (y : Nat × α) :
    INDEX_FIND n f (x :: xs) = some y ↔
      (f x ∧ y = (n, x)) ∨ (¬ f x ∧ INDEX_FIND (n + 1) f xs = some y) := by
  simp only [INDEX_FIND]
  by_cases h : f x
  · rw [if_pos h]; simp only [h, true_and, not_true, false_and, or_false, Option.some.injEq]
    exact eq_comm
  · rw [if_neg h]; simp [h]

/- HOL4: Theorem find_index_INDEX_FIND:
   ∀y xs n. find_index y xs n = OPTION_MAP FST (INDEX_FIND n ($= y) xs) -/
theorem find_index_INDEX_FIND {α : Type} :
    ∀ (y : α) (xs : List α) (n : Nat),
      find_index y xs n = OPTION_MAP Prod.fst (INDEX_FIND n (fun x => y = x) xs) := by
  intro y xs
  induction xs with
  | nil => intro n; rfl
  | cons x xs ih =>
    intro n
    rw [Aux.find_index_cons, ih]
    simp only [INDEX_FIND]
    by_cases h : x = y
    · subst h; simp [OPTION_MAP]
    · have h' : ¬ (y = x) := fun e => h e.symm
      simp [h, h']

/- HOL4: Theorem find_index_INDEX_OF:
   find_index y xs 0 = INDEX_OF y xs -/
theorem find_index_INDEX_OF {α : Type} (y : α) (xs : List α) : find_index y xs 0 = INDEX_OF y xs := by
  rw [find_index_INDEX_FIND]; rfl

/- HOL4: Theorem find_index_NOT_MEM:
   ∀ls x n. ¬MEM x ls = (find_index x ls n = NONE) -/
theorem find_index_NOT_MEM {α : Type} :
    ∀ (ls : List α) (x : α) (n : Nat), ¬ MEM x ls ↔ find_index x ls n = none := by
  intro ls x n; exact (Aux.find_index_none_iff x ls n).symm

/- HOL4: Theorem find_index_MEM:
   !ls x n. MEM x ls ==> ?i. (find_index x ls n = SOME (n+i)) /\ i < LENGTH ls /\ (EL i ls = x) -/
theorem find_index_MEM {α : Type} [Nonempty α] :
    ∀ (ls : List α) (x : α) (n : Nat),
      MEM x ls → ∃ i, find_index x ls n = some (n + i) ∧ i < LENGTH ls ∧ EL i ls = x := by
  intro ls x n hm
  obtain ⟨i, hi⟩ := Aux.find_index_mem x ls n hm
  obtain ⟨hle, hlt, heq, _⟩ := Aux.find_index_some x ls n i hi
  refine ⟨i - n, ?_, hlt, ?_⟩
  · rw [hi]; congr 1; omega
  · rw [Aux.EL_eq _ _ hlt]; exact heq

/- HOL4: Theorem find_index_LEAST_EL:
   ∀ls x n. find_index x ls n = if MEM x ls then SOME (n + (LEAST n. x = EL n ls)) else NONE -/
theorem find_index_LEAST_EL {α : Type} [Nonempty α] :
    ∀ (ls : List α) (x : α) (n : Nat),
      find_index x ls n = if MEM x ls then some (n + LEAST (fun n => x = EL n ls)) else none := by
  intro ls x n
  by_cases hm : MEM x ls
  · rw [if_pos hm]
    obtain ⟨i, hi⟩ := Aux.find_index_mem x ls n hm
    obtain ⟨hle, hlt, heq, hmin⟩ := Aux.find_index_some x ls n i hi
    have hL : LEAST (fun n => x = EL n ls) = i - n := by
      apply Aux.LEAST_eq
      refine ⟨?_, ?_⟩
      · rw [Aux.EL_eq _ _ hlt]; exact heq.symm
      · intro m hm' he
        rw [Aux.EL_eq _ _ (by omega)] at he
        exact hmin m hm' he.symm
    rw [hi, hL]; congr 1; omega
  · rw [if_neg hm]; exact (Aux.find_index_none_iff x ls n).2 hm

/- HOL4: Theorem find_index_LESS_LENGTH:
 ∀ls n m i. (find_index n ls m = SOME i) ⇒ (m <= i) ∧ (i < m + LENGTH ls) -/
theorem find_index_LESS_LENGTH {α : Type} :
    ∀ (ls : List α) (n : α) (m i : Nat), find_index n ls m = some i → m ≤ i ∧ i < m + LENGTH ls := by
  intro ls n m i h
  obtain ⟨hle, hlt, _⟩ := Aux.find_index_some n ls m i h
  simp only [LENGTH]; omega

/- HOL4: Theorem ALOOKUP_find_index_SOME:
   (ALOOKUP env k = SOME v) ⇒
    ∃i. (find_index k (MAP FST env) 0 = SOME i) ∧
        i < LENGTH env ∧ (v = SND (EL i env)) -/
theorem ALOOKUP_find_index_SOME {α β : Type} [Nonempty α] [Nonempty β] (env : List (α × β)) (k : α) (v : β) :
    ALOOKUP env k = some v →
      ∃ i, find_index k (MAP Prod.fst env) 0 = some i ∧ i < LENGTH env ∧ v = (EL i env).2 := by
  intro h
  induction env generalizing v with
  | nil => simp [ALOOKUP] at h
  | cons p env ih =>
    obtain ⟨a, b⟩ := p
    rw [Aux.ALOOKUP_cons] at h
    by_cases hak : a = k
    · rw [if_pos hak] at h
      refine ⟨0, ?_, by simp [LENGTH], ?_⟩
      · show find_index k (a :: MAP Prod.fst env) 0 = some 0
        rw [Aux.find_index_cons, if_pos hak]
      · rw [Aux.EL_zero]; exact (Option.some.inj h).symm
    · rw [if_neg hak] at h
      obtain ⟨i, hi, hlt, hv⟩ := ih v h
      refine ⟨i + 1, ?_, by simp only [LENGTH, List.length_cons] at hlt ⊢; omega, ?_⟩
      · show find_index k (a :: MAP Prod.fst env) 0 = some (i + 1)
        rw [Aux.find_index_cons, if_neg hak]
        have := Aux.find_index_shift k (MAP Prod.fst env) 0 1
        rw [Nat.zero_add] at this
        rw [this, hi]; rfl
      · rw [Aux.EL_succ]; exact hv

/- HOL4: Theorem find_index_ALL_DISTINCT_EL[simp]:
 ∀ls n m. ALL_DISTINCT ls ∧ n < LENGTH ls ⇒ (find_index (EL n ls) ls m = SOME (m + n)) -/
theorem find_index_ALL_DISTINCT_EL {α : Type} [Nonempty α] :
    ∀ (ls : List α) (n m : Nat), ALL_DISTINCT ls ∧ n < LENGTH ls → find_index (EL n ls) ls m = some (m + n) := by
  intro ls
  induction ls with
  | nil => intro n m h; simp [LENGTH] at h
  | cons x xs ih =>
    intro n m ⟨hd, hn⟩
    cases n with
    | zero => rw [Aux.EL_zero, Aux.find_index_cons, if_pos rfl]; rfl
    | succ k =>
      rw [Aux.EL_succ, Aux.find_index_cons]
      have hk : k < LENGTH xs := by simp only [LENGTH, List.length_cons] at hn ⊢; omega
      have hmem : EL k xs ∈ xs := by rw [Aux.EL_eq _ _ hk]; exact List.getElem_mem hk
      have hne : x ≠ EL k xs := fun e => hd.1 (e ▸ hmem)
      rw [if_neg hne, ih k (m + 1) ⟨hd.2, hk⟩]; congr 1; omega

/- HOL4: Theorem find_index_ALL_DISTINCT_EL_eq:
   ∀ls. ALL_DISTINCT ls ⇒ ∀x m i. (find_index x ls m = SOME i) =
      ∃j. (i = m + j) ∧ j < LENGTH ls ∧ (x = EL j ls) -/
theorem find_index_ALL_DISTINCT_EL_eq {α : Type} [Nonempty α] :
    ∀ (ls : List α), ALL_DISTINCT ls → ∀ (x : α) (m i : Nat),
      (find_index x ls m = some i) ↔ ∃ j, i = m + j ∧ j < LENGTH ls ∧ x = EL j ls := by
  intro ls hd x m i
  constructor
  · intro h
    obtain ⟨hle, hlt, heq, _⟩ := Aux.find_index_some x ls m i h
    exact ⟨i - m, by omega, hlt, by rw [Aux.EL_eq _ _ hlt]; exact heq.symm⟩
  · rintro ⟨j, rfl, hj, rfl⟩
    exact find_index_ALL_DISTINCT_EL ls j m ⟨hd, hj⟩

/- HOL4: Theorem find_index_ALL_DISTINCT_REVERSE:
   ∀ls x m j. ALL_DISTINCT ls ∧ (find_index x ls m = SOME j) ⇒ (find_index x (REVERSE ls) m = SOME (m + LENGTH ls + m - j - 1)) -/
theorem find_index_ALL_DISTINCT_REVERSE {α : Type} :
    ∀ (ls : List α) (x : α) (m j : Nat), ALL_DISTINCT ls ∧ find_index x ls m = some j →
      find_index x (REVERSE ls) m = some (m + LENGTH ls + m - j - 1) := by
  intro ls x m j ⟨hd, h⟩
  haveI : Nonempty α := ⟨x⟩
  obtain ⟨hle, hlt, heq, _⟩ := Aux.find_index_some x ls m j h
  have hdr : ALL_DISTINCT (REVERSE ls) := by
    rw [Aux.ALL_DISTINCT_iff] at hd ⊢; exact (List.reverse_perm ls).nodup_iff.2 hd
  have hl : ls.length - 1 - (j - m) < (REVERSE ls).length := by simp; omega
  apply (find_index_ALL_DISTINCT_EL_eq _ hdr x m _).2
  refine ⟨ls.length - 1 - (j - m), ?_, hl, ?_⟩
  · simp only [LENGTH]; omega
  · have e : ls.length - 1 - (ls.length - 1 - (j - m)) = j - m := by omega
    rw [Aux.EL_eq _ _ hl]; simp only [REVERSE, List.getElem_reverse, e]; exact heq.symm

/- HOL4: Theorem find_index_APPEND1:
   ∀l1 n l2 m i. (find_index n (l1 ++ l2) m = SOME i) ∧ (i < m+LENGTH l1) ⇒ (find_index n l1 m = SOME i) -/
theorem find_index_APPEND1 {α : Type} :
    ∀ (l1 : List α) (n : α) (l2 : List α) (m i : Nat),
      find_index n (l1 ++ l2) m = some i ∧ i < m + LENGTH l1 → find_index n l1 m = some i := by
  intro l1 n l2 m i ⟨h, hi⟩
  rw [Aux.find_index_append] at h
  cases h1 : find_index n l1 m with
  | some x => simp only [h1] at h; rw [h]
  | none =>
    simp only [h1] at h
    have := (Aux.find_index_some n l2 _ i h).1
    simp only [LENGTH] at hi; omega

/- HOL4: Theorem find_index_is_MEM:
   ∀x ls n j. (find_index x ls n = SOME j) ⇒ MEM x ls -/
theorem find_index_is_MEM {α : Type} :
    ∀ (x : α) (ls : List α) (n j : Nat), find_index x ls n = some j → MEM x ls := by
  intro x ls n j h
  exact Classical.byContradiction fun hm => by
    rw [(Aux.find_index_none_iff x ls n).2 hm] at h; cases h

/- HOL4: Theorem find_index_shift_0:
   ∀ls x k. find_index x ls k = OPTION_MAP (λx. x + k) (find_index x ls 0) -/
theorem find_index_shift_0 {α : Type} :
    ∀ (ls : List α) (x : α) (k : Nat), find_index x ls k = OPTION_MAP (fun x => x + k) (find_index x ls 0) := by
  intro ls x k
  have := Aux.find_index_shift x ls 0 k
  rw [Nat.zero_add] at this
  rw [this, Aux.OPTION_MAP_eq]

/- HOL4: Theorem find_index_shift:
   ∀ls x k j. (find_index x ls k = SOME j) ⇒ j ≥ k ∧ ∀n. find_index x ls n = SOME (j-k+n) -/
theorem find_index_shift {α : Type} :
    ∀ (ls : List α) (x : α) (k j : Nat),
      find_index x ls k = some j → j ≥ k ∧ ∀ n, find_index x ls n = some (j - k + n) := by
  intro ls x k j h
  refine ⟨(Aux.find_index_some x ls k j h).1, fun n => ?_⟩
  rw [find_index_shift_0] at h ⊢
  cases h0 : find_index x ls 0 with
  | none => rw [h0] at h; cases h
  | some a =>
    rw [h0] at h
    simp only [OPTION_MAP, Option.some.injEq] at h ⊢
    omega

/- HOL4: Theorem find_index_APPEND:
   ∀l1 l2 x n. find_index x (l1 ++ l2) n =
    case find_index x l1 n of
    | NONE => find_index x l2 (n + LENGTH l1)
    | SOME x => SOME x -/
theorem find_index_APPEND {α : Type} :
    ∀ (l1 l2 : List α) (x : α) (n : Nat),
      find_index x (l1 ++ l2) n =
        match find_index x l1 n with
        | none => find_index x l2 (n + LENGTH l1)
        | some x => some x := by
  intro l1 l2 x n; exact Aux.find_index_append x l2 l1 n

/- HOL4: Theorem PERM_ZIP:
   ∀l1 l2. PERM l1 l2 ⇒ ∀a b c d. (l1 = ZIP(a,b)) ∧ (l2 = ZIP(c,d)) ∧ (LENGTH a = LENGTH b) ∧ (LENGTH c = LENGTH d) ⇒
    PERM a c ∧ PERM b d -/
theorem PERM_ZIP {α β : Type} :
    ∀ (l1 l2 : List (α × β)), PERM l1 l2 →
      ∀ (a : List α) (b : List β) (c : List α) (d : List β),
        l1 = ZIP (a, b) ∧ l2 = ZIP (c, d) ∧ LENGTH a = LENGTH b ∧ LENGTH c = LENGTH d →
        PERM a c ∧ PERM b d := by
  intro l1 l2 hp a b c d ⟨h1, h2, ha, hc⟩
  rw [Aux.PERM_iff] at hp
  subst h1; subst h2
  rw [Aux.ZIP_eq, Aux.ZIP_eq] at hp
  simp only [LENGTH] at ha hc
  constructor
  · rw [Aux.PERM_iff]
    have := hp.map Prod.fst
    rwa [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at this
  · rw [Aux.PERM_iff]
    have := hp.map Prod.snd
    rwa [List.map_snd_zip (by omega), List.map_snd_zip (by omega)] at this

/- HOL4: Theorem PERM_PART:
   ∀P L l1 l2 p q. ((p,q) = PART P L l1 l2) ⇒ PERM (L ++ (l1 ++ l2)) (p++q) -/
theorem PERM_PART {α : Type} :
    ∀ (P : α → Prop) (L l1 l2 p q : List α), (p, q) = PART P L l1 l2 → PERM (L ++ (l1 ++ l2)) (p ++ q) := by
  intro P L
  induction L with
  | nil =>
    intro l1 l2 p q h
    simp only [PART, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Aux.PERM_iff]; simp only [List.nil_append]; exact List.Perm.refl _
  | cons x rst ih =>
    intro l1 l2 p q h
    simp only [PART] at h
    rw [Aux.PERM_iff]
    by_cases hx : P x
    · rw [if_pos hx] at h
      have := (Aux.PERM_iff _ _).1 (ih _ _ _ _ h)
      refine List.Perm.trans ?_ this
      exact List.perm_iff_count.2 (fun a => by simp only [List.count_append, List.count_cons]; omega)
    · rw [if_neg hx] at h
      have := (Aux.PERM_iff _ _).1 (ih _ _ _ _ h)
      refine List.Perm.trans ?_ this
      exact List.perm_iff_count.2 (fun a => by simp only [List.count_append, List.count_cons]; omega)

/- HOL4: Theorem PERM_PARTITION:
   ∀P L A B. ((A,B) = PARTITION P L) ==> PERM L (A ++ B) -/
theorem PERM_PARTITION {α : Type} :
    ∀ (P : α → Prop) (L A B : List α), (A, B) = PARTITION P L → PERM L (A ++ B) := by
  intro P L A B h
  have := PERM_PART P L [] [] A B h
  simpa only [List.append_nil] using this

/- HOL4: Theorem option_case_NONE_F:
   (case X of NONE => F | SOME x => P x) = (∃x. (X = SOME x) ∧ P x) -/
theorem option_case_NONE_F {α : Type} (X : Option α) (P : α → Prop) :
    (match X with | none => False | some x => P x) ↔ ∃ x, X = some x ∧ P x := by
  cases X <;> simp

/- HOL4: Theorem IS_PREFIX_THM:
  !l2 l1. IS_PREFIX l1 l2 <=> (LENGTH l2 <= LENGTH l1) /\ !n. n < LENGTH l2 ==> (EL n l2 = EL n l1) -/
theorem IS_PREFIX_THM {α : Type} [Nonempty α] :
    ∀ (l2 l1 : List α), IS_PREFIX l1 l2 ↔ LENGTH l2 ≤ LENGTH l1 ∧ ∀ n, n < LENGTH l2 → EL n l2 = EL n l1 := by
  intro l2
  induction l2 with
  | nil => intro l1; simp [IS_PREFIX, isPREFIX, LENGTH]
  | cons x xs ih =>
    intro l1
    cases l1 with
    | nil => simp [IS_PREFIX, isPREFIX, LENGTH]
    | cons y ys =>
      simp only [IS_PREFIX, isPREFIX] at ih ⊢
      rw [ih]
      constructor
      · rintro ⟨rfl, hl, he⟩
        refine ⟨by simp only [LENGTH, List.length_cons] at hl ⊢; omega, fun n hn => ?_⟩
        cases n with
        | zero => rfl
        | succ k =>
          rw [Aux.EL_succ, Aux.EL_succ]
          exact he k (by simp only [LENGTH, List.length_cons] at hn ⊢; omega)
      · rintro ⟨hl, he⟩
        refine ⟨?_, by simp only [LENGTH, List.length_cons] at hl ⊢; omega, fun n hn => ?_⟩
        · have := he 0 (by simp [LENGTH])
          rwa [Aux.EL_zero, Aux.EL_zero] at this
        · have := he (n + 1) (by simp only [LENGTH, List.length_cons] at hn ⊢; omega)
          rwa [Aux.EL_succ, Aux.EL_succ] at this

/- HOL4: Theorem EVERY2_RC_same[simp]:
   EVERY2 (RC R) l l -/
theorem EVERY2_RC_same {α : Type} (R : α → α → Prop) (l : List α) : EVERY2 (RC R) l l := by
  induction l with
  | nil => simp [EVERY2, LIST_REL]
  | cons x l ih => simp only [EVERY2, LIST_REL] at ih ⊢; exact ⟨Or.inl rfl, ih⟩

/- HOL4: Theorem FOLDL_invariant:
   !P f ls a. (P a) /\ (!x y . MEM y ls /\ P x ==> P (f x y)) ==> P (FOLDL f a ls) -/
theorem FOLDL_invariant {α β : Type} :
    ∀ (P : β → Prop) (f : β → α → β) (ls : List α) (a : β),
      P a ∧ (∀ x y, MEM y ls ∧ P x → P (f x y)) → P (FOLDL f a ls) := by
  intro P f ls
  induction ls with
  | nil => intro a ⟨h, _⟩; exact h
  | cons y ys ih =>
    intro a ⟨ha, hf⟩
    exact ih (f a y) ⟨hf a y ⟨by simp, ha⟩, fun x z ⟨hm, hx⟩ => hf x z ⟨by simp [hm], hx⟩⟩

/- HOL4: Theorem FST_triple:
 (λ(n,ns,b). n) = FST -/
theorem FST_triple {α β γ : Type} : (fun ((n, _ns, _b) : α × β × γ) => n) = Prod.fst := by
  funext p; obtain ⟨a, b, c⟩ := p; rfl

/- HOL4: Theorem FST_pair:
 (λ(n,v). n) = FST -/
theorem FST_pair {α β : Type} : (fun ((n, _v) : α × β) => n) = Prod.fst := by
  funext p; obtain ⟨a, b⟩ := p; rfl

/- HOL4: Theorem SND_pair:
 (λ(n,v). v) = SND -/
theorem SND_pair {α β : Type} : (fun ((_n, v) : α × β) => v) = Prod.snd := by
  funext p; obtain ⟨a, b⟩ := p; rfl

/- HOL4: Theorem I_PERMUTES[simp]:
   I PERMUTES s -/
theorem I_PERMUTES {α : Type} (s : set α) : PERMUTES I s := by
  exact ⟨⟨fun _ h => h, fun _ _ _ _ h => h⟩, ⟨fun _ h => h, fun x h => ⟨x, h, rfl⟩⟩⟩

/- HOL4: Theorem MAP_EQ_ID:
 !f ls. (MAP f ls = ls) = (!x. MEM x ls ==> (f x = x)) -/
theorem MAP_EQ_ID {α : Type} : ∀ (f : α → α) (ls : List α), MAP f ls = ls ↔ ∀ x, MEM x ls → f x = x := by
  intro f ls
  induction ls with
  | nil => simp
  | cons x xs ih => simp only [MAP] at ih ⊢; simp [ih]

/- HOL4: Theorem FUN_FMAP_FAPPLY_FEMPTY_FAPPLY[simp]:
 FINITE s ==> (FUN_FMAP ($FAPPLY FEMPTY) s ' x = FEMPTY ' x) -/
theorem FUN_FMAP_FAPPLY_FEMPTY_FAPPLY {α β : Type} [Nonempty β] (s : set α) (x : α) :
    FINITE s → FAPPLY (FUN_FMAP (FAPPLY (FEMPTY : fmap α β)) s) x = FAPPLY (FEMPTY : fmap α β) x := by
  intro hf
  have hl : (FUN_FMAP (FAPPLY (FEMPTY : fmap α β)) s).look x =
      if s x then some (FAPPLY (FEMPTY : fmap α β) x) else none := by
    rw [FUN_FMAP, dif_pos hf]
  by_cases hx : s x
  · rw [if_pos hx] at hl; exact Aux.FAPPLY_of_look _ _ _ hl
  · rw [if_neg hx] at hl
    show (match (FUN_FMAP (FAPPLY (FEMPTY : fmap α β)) s).look x with
      | some y => y | none => FAPPLY_unspec) = (match (FEMPTY : fmap α β).look x with
      | some y => y | none => FAPPLY_unspec)
    rw [hl]; rfl

/- HOL4: Theorem NOT_MEM_FLOOKUP_ZIP:
  ∀ys xs zs. ¬MEM n ys ⇒ FLOOKUP (xs |++ ZIP (ys, zs)) n = FLOOKUP xs n -/
theorem NOT_MEM_FLOOKUP_ZIP {α β : Type} (n : α) :
    ∀ (ys : List α) (xs : fmap α β) (zs : List β),
      ¬ MEM n ys → FLOOKUP (FUPDATE_LIST xs (ZIP (ys, zs))) n = FLOOKUP xs n := by
  intro ys xs zs hn
  simp only [FLOOKUP]
  rw [Aux.look_FUPDATE_LIST]
  have : ALOOKUP (ZIP (ys, zs)).reverse n = none := by
    rw [Aux.ALOOKUP_none_iff]
    intro hm
    apply hn
    rw [Aux.ZIP_eq] at hm
    simp only [List.map_reverse, List.mem_reverse] at hm
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := List.mem_map.1 hm
    exact (List.of_mem_zip hp).1
  rw [this]; rfl

/- HOL4: Theorem LESS_1[simp]:
 x < 1 ⇔ (x = 0:num) -/
theorem LESS_1 (x : Nat) : x < 1 ↔ x = 0 := ⟨fun h => by omega, fun h => by omega⟩

/- HOL4: Theorem map_fst:
 !l f. MAP FST (MAP (\(x,y). (x, f y)) l) = MAP FST l -/
theorem map_fst {α β γ : Type} :
    ∀ (l : List (α × β)) (f : β → γ), MAP Prod.fst (MAP (fun (x, y) => (x, f y)) l) = MAP Prod.fst l := by
  intro l f
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨a, b⟩ := p; simp only [MAP, List.map_cons] at ih ⊢; rw [ih]

/- HOL4: Theorem LASTN_LEMMA:
   (LASTN (LENGTH xs + 1 + 1) (x::y::xs) = x::y::xs) /\
    (LASTN (LENGTH xs + 1) (x::xs) = x::xs) -/
theorem LASTN_LEMMA {α : Type} (xs : List α) (x y : α) :
    LASTN (LENGTH xs + 1 + 1) (x :: y :: xs) = x :: y :: xs ∧ LASTN (LENGTH xs + 1) (x :: xs) = x :: xs := by
  constructor <;> simp only [LASTN, LENGTH] <;> rw [List.take_of_length_le (by simp)] <;> simp

/- HOL4: Theorem LASTN_TL (stored statement):
  n < LENGTH xs ⇒ LASTN (n + 1) (x::xs) = LASTN (n + 1) xs -/
theorem LASTN_TL {α : Type} (n : Nat) (xs : List α) (x : α) :
    n < LENGTH xs → LASTN (n + 1) (x :: xs) = LASTN (n + 1) xs := by
  intro h; simp only [LASTN, LENGTH] at h ⊢
  rw [List.reverse_cons, List.take_append_of_le_length (by simp; omega)]

/- HOL4: Theorem LASTN_LENGTH_LESS_EQ:
   !xs n. LENGTH xs <= n ==> LASTN n xs = xs -/
theorem LASTN_LENGTH_LESS_EQ {α : Type} : ∀ (xs : List α) (n : Nat), LENGTH xs ≤ n → LASTN n xs = xs := by
  intro xs n h; simp only [LASTN, LENGTH] at h ⊢
  rw [List.take_of_length_le (by simp; omega)]; simp

/- HOL4: Theorem LASTN_ALT:
   (LASTN n [] = []) /\
    (LASTN n (x::xs) = if LENGTH (x::xs) <= n then x::xs else LASTN n xs)
  (the empty list of the first conjunct has its own type variable, as stored in HOL4) -/
theorem LASTN_ALT {α β : Type} (n : Nat) (x : α) (xs : List α) :
    LASTN n ([] : List β) = [] ∧
    LASTN n (x :: xs) = if LENGTH (x :: xs) ≤ n then x :: xs else LASTN n xs := by
  refine ⟨by simp [LASTN], ?_⟩
  by_cases h : LENGTH (x :: xs) ≤ n
  · rw [if_pos h]; exact LASTN_LENGTH_LESS_EQ _ _ h
  · rw [if_neg h]; simp only [LASTN, LENGTH, List.length_cons] at h ⊢
    rw [List.reverse_cons, List.take_append_of_le_length (by simp; omega)]

/- HOL4: Theorem LENGTH_LASTN_LESS:
   !xs n. LENGTH (LASTN n xs) <= LENGTH xs -/
theorem LENGTH_LASTN_LESS {α : Type} : ∀ (xs : List α) (n : Nat), LENGTH (LASTN n xs) ≤ LENGTH xs := by
  intro xs n; simp only [LASTN, LENGTH, List.length_reverse, List.length_take]; omega

/- HOL4: Theorem MAP_EQ_MAP_IMP:
   !xs ys f.
      (!x y. MEM x xs /\ MEM y ys /\ (f x = f y) ==> (x = y)) ==>
      (MAP f xs = MAP f ys) ==> (xs = ys) -/
theorem MAP_EQ_MAP_IMP {α β : Type} :
    ∀ (xs ys : List α) (f : α → β),
      (∀ x y, MEM x xs ∧ MEM y ys ∧ f x = f y → x = y) → MAP f xs = MAP f ys → xs = ys := by
  intro xs
  induction xs with
  | nil => intro ys f _ h; cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    intro ys f hinj h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [MAP, List.map_cons, List.cons.injEq] at h
      have hxy : x = y := hinj x y ⟨by simp, by simp, h.1⟩
      rw [hxy, ih ys f (fun a b ⟨ha, hb, he⟩ => hinj a b ⟨by simp [ha], by simp [hb], he⟩) h.2]

/- HOL4: Theorem INJ_MAP_EQ_2:
   ∀f l1 l2.
   (∀x y. x ∈ set l1 ∧ y ∈ set l2 ∧ f x = f y ⇒ x = y) ∧
   MAP f l1 = MAP f l2 ⇒
   l1 = l2 -/
theorem INJ_MAP_EQ_2 {α β : Type} :
    ∀ (f : α → β) (l1 l2 : List α),
      (∀ x y, x ∈ LIST_TO_SET l1 ∧ y ∈ LIST_TO_SET l2 ∧ f x = f y → x = y) ∧ MAP f l1 = MAP f l2 → l1 = l2 := by
  intro f l1 l2 ⟨h, he⟩
  exact MAP_EQ_MAP_IMP l1 l2 f (fun x y ⟨hx, hy, hxy⟩ => h x y ⟨hx, hy, hxy⟩) he

end misc

namespace Aux
open HOL misc

theorem mem_enumerate {α : Type} [Nonempty α] : ∀ (xs : List α) (k i : Nat) (e : α),
    (i, e) ∈ enumerate k xs ↔ k ≤ i ∧ i - k < xs.length ∧ EL (i - k) xs = e
  | [], k, i, e => by simp [enumerate]
  | x :: xs, k, i, e => by
    simp only [enumerate, List.mem_cons, Prod.mk.injEq, mem_enumerate xs (k + 1) i e, List.length_cons]
    rcases Nat.lt_trichotomy i k with h | rfl | h
    · constructor
      · rintro (⟨rfl, _⟩ | ⟨h1, _⟩) <;> omega
      · rintro ⟨h1, _⟩; omega
    · rw [Nat.sub_self, EL_zero]
      constructor
      · rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact ⟨Nat.le_refl _, by omega, rfl⟩
        · omega
      · rintro ⟨_, _, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · have e1 : i - k = (i - (k + 1)) + 1 := by omega
      rw [e1, EL_succ]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨h1, h2, h3⟩)
        · omega
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨_, h2, h3⟩; exact Or.inr ⟨by omega, by omega, h3⟩

theorem l2n_snoc_zero (b : Nat) : ∀ (l : List Nat), l2n b (l ++ [0]) = l2n b l
  | [] => by simp [l2n]
  | x :: l => by simp [l2n, l2n_snoc_zero b l]

theorem l2n_n2l (b : Nat) (hb : 2 ≤ b) (n : Nat) : l2n b (n2l b n) = n := by
  rw [n2l]
  split
  · rename_i h
    simp [l2n, Nat.mod_eq_of_lt (show n < b by omega)]
  · rename_i h
    simp only [l2n]
    rw [l2n_n2l b hb (n / b), Nat.mod_mod]
    exact Nat.mod_add_div n b
termination_by n
decreasing_by apply Nat.div_lt_self <;> omega

theorem n2l_lt (b : Nat) (hb : 0 < b) (n : Nat) : ∀ d ∈ n2l b n, d < b := by
  rw [n2l]
  split
  · intro d hd; simp only [List.mem_singleton] at hd; subst hd; exact Nat.mod_lt _ hb
  · rename_i h
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt _ hb
    · exact n2l_lt b hb (n / b) d hd
termination_by n
decreasing_by apply Nat.div_lt_self <;> omega

theorem ORD_CHR (n : Nat) (h : n < 256) : ORD (CHR n) = n := by simp [CHR, h, ORD]

theorem UNHEX_HEX (d : Nat) (h : d < 16) : UNHEX (HEX d) = d := by
  unfold HEX
  by_cases h1 : d < 10
  · rw [if_pos h1]; unfold UNHEX; simp only [ORD_CHR _ (by omega : 48 + d < 256)]
    rw [if_pos (by omega)]; omega
  · rw [if_neg h1, if_pos h]; unfold UNHEX; simp only [ORD_CHR _ (by omega : 65 + (d - 10) < 256)]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega

theorem UNHEX_chr0 : UNHEX (chr '0') = 0 := by
  show UNHEX (CHR 48) = 0
  unfold UNHEX; rw [ORD_CHR 48 (by omega)]; simp

theorem lookup_fromList2_aux {α : Type} (l : List α) : ∀ (i : Nat) (t : spt α) (k : Nat),
    sptree.lookup k (l.foldl (fun (p : Nat × spt α) a => (p.1 + 2, sptree.insert p.1 a p.2)) (i, t)).2 =
      (if i ≤ k ∧ (k - i) % 2 = 0 ∧ (k - i) / 2 < l.length then l[(k - i) / 2]? else sptree.lookup k t) := by
  induction l with
  | nil => intro i t k; simp
  | cons a l ih =>
    intro i t k
    rw [List.foldl_cons, ih, lookup_insert]
    by_cases hk : k = i
    · subst hk; simp [show ¬ (k + 2 ≤ k) by omega]
    · rw [if_neg hk]
      by_cases hc : i + 2 ≤ k ∧ (k - (i + 2)) % 2 = 0 ∧ (k - (i + 2)) / 2 < l.length
      · rw [if_pos hc, if_pos (by simp only [List.length_cons]; omega)]
        have e : (k - i) / 2 = (k - (i + 2)) / 2 + 1 := by omega
        rw [e, List.getElem?_cons_succ]
      · rw [if_neg hc, if_neg (by simp only [List.length_cons]; omega)]

end Aux

namespace misc
open HOL

/- HOL4: Theorem LENGTH_EQ_FILTER_FILTER:
   !xs. EVERY (\x. (P x \/ Q x) /\ ~(P x /\ Q x)) xs ==>
         (LENGTH xs = LENGTH (FILTER P xs) + LENGTH (FILTER Q xs)) -/
theorem LENGTH_EQ_FILTER_FILTER {α : Type} (P Q : α → Prop) :
    ∀ (xs : List α), EVERY (fun x => (P x ∨ Q x) ∧ ¬ (P x ∧ Q x)) xs →
      LENGTH xs = LENGTH (FILTER P xs) + LENGTH (FILTER Q xs) := by
  intro xs
  induction xs with
  | nil => intro _; simp [FILTER, LENGTH]
  | cons x xs ih =>
    intro h
    rw [Aux.EVERY_iff] at h
    have hx := h x (by simp)
    have ht := ih ((Aux.EVERY_iff _ _).2 fun y hy => h y (by simp [hy]))
    simp only [LENGTH] at ht ⊢
    simp only [Aux.FILTER_eq] at ht ⊢
    by_cases hp : P x
    · have hq : ¬ Q x := fun hq => hx.2 ⟨hp, hq⟩
      simp [hp, hq] <;> omega
    · have hq : Q x := hx.1.resolve_left hp
      simp [hp, hq] <;> omega

/- HOL4: Theorem EVERY_lookup_vars:
   ∀vs env env'. EVERY P env ∧ lookup_vars vs env = SOME env' ⇒ EVERY P env' -/
theorem EVERY_lookup_vars {α : Type} [Nonempty α] (P : α → Prop) :
    ∀ (vs : List Nat) (env env' : List α), EVERY P env ∧ lookup_vars vs env = some env' → EVERY P env' := by
  intro vs
  induction vs with
  | nil => intro env env' ⟨_, h⟩; simp [lookup_vars] at h; subst h; simp [EVERY]
  | cons v vs ih =>
    intro env env' ⟨he, h⟩
    simp only [lookup_vars] at h
    by_cases hv : v < LENGTH env
    · rw [if_pos hv] at h
      cases hl : lookup_vars vs env with
      | none => rw [hl] at h; cases h
      | some xs =>
        rw [hl] at h
        simp only [Option.some.injEq] at h
        subst h
        have := ih env xs ⟨he, hl⟩
        rw [Aux.EVERY_iff] at he this
        rw [Aux.EVERY_iff]
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [Aux.EL_eq _ _ hv]; exact he _ (List.getElem_mem hv)
        · exact this y hy
    · rw [if_neg hv] at h; cases h

/- HOL4: Theorem EVERY_LAST:
   !P l. l ≠ [] /\ EVERY P l ==> P (LAST l) -/
theorem EVERY_LAST {α : Type} [Nonempty α] : ∀ (P : α → Prop) (l : List α), l ≠ [] ∧ EVERY P l → P (LAST l) := by
  intro P l h
  rw [Aux.LAST_eq _ h.1]; exact (Aux.EVERY_iff _ _).1 h.2 _ (List.getLast_mem _)

/- HOL4: Theorem num_to_hex_string_length_1:
   ∀x. x < 16 ⇒ (LENGTH (num_to_hex_string x) = 1) -/
theorem num_to_hex_string_length_1 : ∀ (x : Nat), x < 16 → LENGTH (num_to_hex_string x) = 1 := by
  intro x hx
  simp only [num_to_hex_string, n2s, LENGTH, List.length_reverse, List.length_map]
  rw [n2l, dif_pos (Or.inl hx)]; rfl

/- HOL4: Theorem num_to_hex_string_length_2:
   ∀x. 16 ≤ x ∧ x < 256 ⇒ (LENGTH (num_to_hex_string x) = 2) -/
theorem num_to_hex_string_length_2 : ∀ (x : Nat), 16 ≤ x ∧ x < 256 → LENGTH (num_to_hex_string x) = 2 := by
  intro x ⟨h1, h2⟩
  simp only [num_to_hex_string, n2s, LENGTH, List.length_reverse, List.length_map]
  rw [n2l, dif_neg (by omega), n2l, dif_pos (Or.inl (by omega))]; rfl

/- HOL4: Theorem num_from_hex_string_length_2:
   num_from_hex_string [d1;d2] < 256 -/
theorem num_from_hex_string_length_2 (d1 d2 : char) : num_from_hex_string [d1, d2] < 256 := by
  have a := Nat.mod_lt (UNHEX d1) (show 0 < 16 by omega)
  have b := Nat.mod_lt (UNHEX d2) (show 0 < 16 by omega)
  simp [num_from_hex_string, s2n, l2n] <;> omega

/- HOL4: Theorem num_from_hex_string_leading_0:
   ∀ls. ls ≠ [] ⇒ (num_from_hex_string (#"0" :: ls) = num_from_hex_string ls) -/
theorem num_from_hex_string_leading_0 :
    ∀ (ls : string), ls ≠ [] → num_from_hex_string (chr '0' :: ls) = num_from_hex_string ls := by
  intro ls _
  simp only [num_from_hex_string, s2n, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
    Aux.UNHEX_chr0]
  exact Aux.l2n_snoc_zero 16 _

/- HOL4: Theorem num_from_hex_string_num_to_hex_string[simp]:
   num_from_hex_string (num_to_hex_string n) = n -/
theorem num_from_hex_string_num_to_hex_string (n : Nat) : num_from_hex_string (num_to_hex_string n) = n := by
  simp only [num_from_hex_string, num_to_hex_string, s2n, n2s, List.reverse_reverse, List.map_map]
  have h : List.map (UNHEX ∘ HEX) (n2l 16 n) = n2l 16 n :=
    (MAP_EQ_ID (UNHEX ∘ HEX) (n2l 16 n)).2 fun d hd => Aux.UNHEX_HEX d (Aux.n2l_lt 16 (by omega) n d hd)
  rw [h]; exact Aux.l2n_n2l 16 (by omega) n

/- HOL4: Theorem MAPi_ID[simp]:
   MAPi (\x y. y) = I -/
theorem MAPi_ID {α : Type} : MAPi (fun (_x : Nat) (y : α) => y) = I := by
  funext l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show x :: MAPi (fun (_x : Nat) (y : α) => y) l = x :: l
    rw [ih]; rfl

/- HOL4: Theorem MAPi_MAP:
  ∀l f g. MAPi f (MAP g l) = MAPi (λi a. f i (g a)) l -/
theorem MAPi_MAP {α β γ : Type} :
    ∀ (l : List α) (f : Nat → β → γ) (g : α → β), MAPi f (MAP g l) = MAPi (fun i a => f i (g a)) l := by
  intro l
  induction l with
  | nil => intro f g; rfl
  | cons x l ih =>
    intro f g
    show f 0 (g x) :: MAPi (fun n => f (n + 1)) (MAP g l) =
      f 0 (g x) :: MAPi (fun n a => f (n + 1) (g a)) l
    rw [ih]

/- HOL4: Theorem LENGTH_enumerate:
    ∀xs k. LENGTH (enumerate k xs) = LENGTH xs -/
theorem LENGTH_enumerate {α : Type} : ∀ (xs : List α) (k : Nat), LENGTH (enumerate k xs) = LENGTH xs := by
  intro xs
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih => intro k; simp only [enumerate, LENGTH, List.length_cons] at ih ⊢; rw [ih]

/- HOL4: Theorem EL_enumerate:
    ∀xs n k.
  n < LENGTH xs ⇒
  EL n (enumerate k xs) = (n+k,EL n xs) -/
theorem EL_enumerate {α : Type} [Nonempty α] :
    ∀ (xs : List α) (n k : Nat), n < LENGTH xs → EL n (enumerate k xs) = (n + k, EL n xs) := by
  intro xs
  induction xs with
  | nil => intro n k h; simp [LENGTH] at h
  | cons x xs ih =>
    intro n k h
    simp only [enumerate]
    cases n with
    | zero => rw [Aux.EL_zero, Aux.EL_zero]; simp
    | succ m =>
      rw [Aux.EL_succ, Aux.EL_succ, ih m (k + 1) (by simp only [LENGTH, List.length_cons] at h ⊢; omega)]
      congr 1; omega

/- HOL4: Theorem MAP_enumerate_MAPi:
    ∀f xs.
  MAP f (enumerate 0 xs) = MAPi (λn e. f (n,e)) xs -/
theorem MAP_enumerate_MAPi {α β : Type} :
    ∀ (f : Nat × α → β) (xs : List α), MAP f (enumerate 0 xs) = MAPi (fun n e => f (n, e)) xs := by
  have gen : ∀ (xs : List α) (k : Nat) (f : Nat × α → β),
      MAP f (enumerate k xs) = MAPi (fun n e => f (n + k, e)) xs := by
    intro xs
    induction xs with
    | nil => intro k f; rfl
    | cons x xs ih =>
      intro k f
      show f (k, x) :: MAP f (enumerate (k + 1) xs) = f (0 + k, x) :: MAPi (fun n e => f (n + 1 + k, e)) xs
      rw [ih, Nat.zero_add]
      have : (fun n e => f (n + (k + 1), e)) = (fun n e => f (n + 1 + k, e)) := by
        funext n e; rw [show n + (k + 1) = n + 1 + k by omega]
      rw [this]
  intro f xs
  exact gen xs 0 f

/- HOL4: Theorem MAPi_enumerate_MAP:
    ∀f xs.
  MAPi f xs = MAP (λi,e. f i e) (enumerate 0 xs) -/
theorem MAPi_enumerate_MAP {α β : Type} :
    ∀ (f : Nat → α → β) (xs : List α), MAPi f xs = MAP (fun (i, e) => f i e) (enumerate 0 xs) := by
  intro f xs
  exact (MAP_enumerate_MAPi (fun (p : Nat × α) => match p with | (i, e) => f i e) xs).symm

/- HOL4: Theorem MEM_enumerate:
    ∀xs i e.
  i < LENGTH xs ⇒
  (MEM (i,e) (enumerate 0 xs) ⇔ EL i xs = e) -/
theorem MEM_enumerate {α : Type} [Nonempty α] :
    ∀ (xs : List α) (i : Nat) (e : α), i < LENGTH xs → (MEM (i, e) (enumerate 0 xs) ↔ EL i xs = e) := by
  intro xs i e h
  have := Aux.mem_enumerate xs 0 i e
  simp only [Nat.sub_zero] at this
  exact this.trans ⟨fun h' => h'.2.2, fun h' => ⟨Nat.zero_le _, h, h'⟩⟩

/- HOL4: Theorem MEM_enumerate_IMP:
  ∀ls k.
  MEM (i,e) (enumerate k ls) ⇒ MEM e ls -/
theorem MEM_enumerate_IMP {α : Type} (i : Nat) (e : α) :
    ∀ (ls : List α) (k : Nat), MEM (i, e) (enumerate k ls) → MEM e ls := by
  intro ls k h
  haveI : Nonempty α := ⟨e⟩
  obtain ⟨_, hl, he⟩ := (Aux.mem_enumerate ls k i e).1 h
  rw [← he, Aux.EL_eq _ _ hl]; exact List.getElem_mem hl

/- HOL4: Theorem MAP_FST_enumerate:
  MAP FST (enumerate k ls) = GENLIST ($+ k) (LENGTH ls) -/
theorem MAP_FST_enumerate {α : Type} (k : Nat) (ls : List α) :
    MAP Prod.fst (enumerate k ls) = GENLIST (fun m : Nat => k + m) (LENGTH ls) := by
  rw [Aux.GENLIST_eq]
  induction ls generalizing k with
  | nil => rfl
  | cons x ls ih =>
    simp only [enumerate, MAP, List.map_cons, LENGTH, List.length_cons] at ih ⊢
    rw [ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left; intro m _; simp only [Function.comp_apply]; omega

/- HOL4: Theorem ALL_DISTINCT_MAP_FST_enumerate:
  ALL_DISTINCT (MAP FST (enumerate k ls)) -/
theorem ALL_DISTINCT_MAP_FST_enumerate {α : Type} (k : Nat) (ls : List α) :
    ALL_DISTINCT (MAP Prod.fst (enumerate k ls)) := by
  rw [MAP_FST_enumerate, Aux.ALL_DISTINCT_iff, Aux.GENLIST_eq]
  exact Aux.nodup_map_inj _ (fun a b h => by have : k + a = k + b := h; omega) List.nodup_range

/- HOL4: Theorem ALOOKUP_enumerate:
  ∀ls k x.
  ALOOKUP (enumerate k ls) x =
  if k ≤ x ∧ x < LENGTH ls + k then SOME (EL (x-k) ls) else NONE -/
theorem ALOOKUP_enumerate {α : Type} [Nonempty α] :
    ∀ (ls : List α) (k x : Nat),
      ALOOKUP (enumerate k ls) x = if k ≤ x ∧ x < LENGTH ls + k then some (EL (x - k) ls) else none := by
  intro ls
  induction ls with
  | nil => intro k x; rw [if_neg (by simp only [LENGTH, List.length_nil]; omega)]; rfl
  | cons y ls ih =>
    intro k x
    simp only [enumerate]
    rw [Aux.ALOOKUP_cons, ih]
    by_cases hkx : k = x
    · subst hkx
      rw [if_pos rfl, if_pos (by simp only [LENGTH, List.length_cons]; omega), Nat.sub_self, Aux.EL_zero]
    · rw [if_neg hkx]
      by_cases hr : k + 1 ≤ x ∧ x < LENGTH ls + (k + 1)
      · rw [if_pos hr, if_pos (by simp only [LENGTH, List.length_cons] at hr ⊢; omega)]
        have : x - k = (x - (k + 1)) + 1 := by omega
        rw [this, Aux.EL_succ]
      · rw [if_neg hr, if_neg (by simp only [LENGTH, List.length_cons] at hr ⊢; omega)]

/- HOL4: Theorem SUM_MAP_LENGTH_REPLICATE:
   ∀n ls. SUM (MAP LENGTH (REPLICATE n ls)) = n * LENGTH ls -/
theorem SUM_MAP_LENGTH_REPLICATE {α : Type} :
    ∀ (n : Nat) (ls : List α), SUM (MAP LENGTH (REPLICATE n ls)) = n * LENGTH ls := by
  intro n ls
  rw [Aux.SUM_eq, Aux.REPLICATE_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, MAP, List.map_cons, List.sum_cons, LENGTH] at ih ⊢
    rw [ih, Nat.add_one_mul]; omega

/- HOL4: Theorem SUM_MAP_COUNT_LIST:
   !n k. SUM (MAP ($+ k) (COUNT_LIST n)) = (n * (2 * k + n - 1)) DIV 2 -/
theorem SUM_MAP_COUNT_LIST :
    ∀ (n k : Nat), SUM (MAP (fun m : Nat => k + m) (COUNT_LIST n)) = (n * (2 * k + n - 1)) / 2 := by
  intro n k
  rw [Aux.SUM_eq, Aux.COUNT_LIST_eq]
  simp only [MAP]
  have key : ∀ n, 2 * (List.map (fun m => k + m) (List.range n)).sum + n = n * (2 * k + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hA : (n + 1) * (2 * k + (n + 1)) = n * (2 * k + (n + 1)) + (2 * k + (n + 1)) :=
        Nat.add_one_mul _ _
      have hB : n * (2 * k + (n + 1)) = n * (2 * k + n) + n := by
        rw [← Nat.add_assoc, Nat.mul_add_one]
      omega
  have h1 := key n
  have hC : n * (2 * k + n - 1) = n * (2 * k + n) - n := Nat.mul_sub_one _ _
  rw [hC]; omega

/- HOL4: Theorem SUM_MAP_BOUND:
    (∀x. f x ≤ c) ⇒ (SUM (MAP f ls) ≤ LENGTH ls * c) -/
theorem SUM_MAP_BOUND {α : Type} (f : α → Nat) (c : Nat) (ls : List α) :
    (∀ x, f x ≤ c) → SUM (MAP f ls) ≤ LENGTH ls * c := by
  intro hf
  rw [Aux.SUM_eq]
  induction ls with
  | nil => simp
  | cons x ls ih =>
    simp only [MAP, List.map_cons, List.sum_cons, LENGTH, List.length_cons] at ih ⊢
    rw [Nat.add_one_mul]; have := hf x; omega

/- HOL4: Theorem SUM_MOD:
    k > 0 ⇒
  (SUM ls MOD k = (SUM (MAP (λn. n MOD k) ls)) MOD k) -/
theorem SUM_MOD (k : Nat) (ls : List Nat) : k > 0 → SUM ls % k = SUM (MAP (fun n => n % k) ls) % k := by
  intro _
  rw [Aux.SUM_eq, Aux.SUM_eq]
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    simp only [MAP, List.map_cons, List.sum_cons] at ih ⊢
    have e1 : (x + ls.sum) % k = (x % k + ls.sum % k) % k := Nat.add_mod _ _ _
    have e2 : (x % k + (List.map (fun n => n % k) ls).sum) % k =
        (x % k % k + (List.map (fun n => n % k) ls).sum % k) % k := Nat.add_mod _ _ _
    rw [e1, e2, ih, Nat.mod_mod]

/- HOL4: Theorem MOD_SUB_LEMMA:
   n MOD k = 0 /\ m MOD k = 0 /\ 0 < k ==> (n - m) MOD k = 0 -/
theorem MOD_SUB_LEMMA (n k m : Nat) : n % k = 0 ∧ m % k = 0 ∧ 0 < k → (n - m) % k = 0 := by
  intro ⟨hn, hm, _⟩
  have h1 := Nat.div_add_mod n k
  have h2 := Nat.div_add_mod m k
  rw [hn] at h1; rw [hm] at h2
  have e : n - m = k * (n / k - m / k) := by rw [Nat.mul_sub]; omega
  rw [e, Nat.mul_mod_right]

/- HOL4: Theorem FLAT_REPLICATE_NIL:
   !n. FLAT (REPLICATE n []) = [] -/
theorem FLAT_REPLICATE_NIL {α : Type} : ∀ (n : Nat), FLAT (REPLICATE n ([] : List α)) = [] := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [REPLICATE, FLAT, List.nil_append]; exact ih

/- HOL4: Theorem MEM_REPLICATE_EQ:
   !n x y. MEM x (REPLICATE n y) <=> x = y /\ n <> 0 -/
theorem MEM_REPLICATE_EQ {α : Type} : ∀ (n : Nat) (x y : α), MEM x (REPLICATE n y) ↔ x = y ∧ n ≠ 0 := by
  intro n x y
  rw [Aux.REPLICATE_eq]
  show x ∈ List.replicate n y ↔ _
  rw [List.mem_replicate]; exact and_comm

/- HOL4: Theorem FDOM_FLOOKUP:
   x ∈ FDOM f ⇔ ∃v. FLOOKUP f x = SOME v -/
theorem FDOM_FLOOKUP {α β : Type} (x : α) (f : fmap α β) : x ∈ FDOM f ↔ ∃ v, FLOOKUP f x = some v :=
  Aux.FDOM_iff f x

/- HOL4: Theorem FLAT_MAP_SING:
   ∀ls. FLAT (MAP (λx. [f x]) ls) = MAP f ls -/
theorem FLAT_MAP_SING {α β : Type} (f : α → β) : ∀ (ls : List α), FLAT (MAP (fun x => [f x]) ls) = MAP f ls := by
  intro ls
  induction ls with
  | nil => rfl
  | cons x ls ih => simp only [MAP, List.map_cons, FLAT] at ih ⊢; rw [ih]; rfl

/- HOL4: Theorem FLAT_MAP_NIL:
   FLAT (MAP (λx. []) ls) = [] -/
theorem FLAT_MAP_NIL {α β : Type} (ls : List α) : FLAT (MAP (fun _x => ([] : List β)) ls) = [] := by
  induction ls with
  | nil => rfl
  | cons x ls ih => simp only [MAP, List.map_cons, FLAT, List.nil_append] at ih ⊢; exact ih

/- HOL4: Theorem flookup_update_list_none:
 !x m l.
  (FLOOKUP (m |++ l) x = NONE)
  =
  ((FLOOKUP m x = NONE) ∧ (ALOOKUP l x = NONE)) -/
theorem flookup_update_list_none {α β : Type} :
    ∀ (x : α) (m : fmap α β) (l : List (α × β)),
      FLOOKUP (FUPDATE_LIST m l) x = none ↔ (FLOOKUP m x = none ∧ ALOOKUP l x = none) := by
  intro x m l
  simp only [FLOOKUP]
  rw [Aux.look_FUPDATE_LIST]
  have e : ALOOKUP l.reverse x = none ↔ ALOOKUP l x = none := by
    rw [Aux.ALOOKUP_none_iff, Aux.ALOOKUP_none_iff, List.map_reverse, List.mem_reverse]
  rw [← e]
  cases ALOOKUP l.reverse x <;> simp

/- HOL4: Theorem flookup_update_list_some:
 !x m l y.
  (FLOOKUP (m |++ l) x = SOME y)
  =
  ((ALOOKUP (REVERSE l) x = SOME y) ∨
   ((ALOOKUP l x = NONE) ∧ (FLOOKUP m x = SOME y))) -/
theorem flookup_update_list_some {α β : Type} :
    ∀ (x : α) (m : fmap α β) (l : List (α × β)) (y : β),
      FLOOKUP (FUPDATE_LIST m l) x = some y ↔
        (ALOOKUP (REVERSE l) x = some y ∨ (ALOOKUP l x = none ∧ FLOOKUP m x = some y)) := by
  intro x m l y
  simp only [FLOOKUP, REVERSE]
  rw [Aux.look_FUPDATE_LIST]
  have e : ALOOKUP l.reverse x = none ↔ ALOOKUP l x = none := by
    rw [Aux.ALOOKUP_none_iff, Aux.ALOOKUP_none_iff, List.map_reverse, List.mem_reverse]
  rw [← e]
  cases ALOOKUP l.reverse x <;> simp

/- HOL4: Theorem PERM_MAP_BIJ:
   ∀f l1 l2.
    BIJ f UNIV UNIV ⇒
    (PERM l1 l2 ⇔ PERM (MAP f l1) (MAP f l2)) -/
theorem PERM_MAP_BIJ {α β : Type} :
    ∀ (f : α → β) (l1 l2 : List α), BIJ f UNIV UNIV → (PERM l1 l2 ↔ PERM (MAP f l1) (MAP f l2)) := by
  intro f l1 l2 hb
  rw [Aux.PERM_iff, Aux.PERM_iff]
  constructor
  · intro h; exact h.map f
  · intro h
    have hinj : ∀ a b, f a = f b → a = b := fun a b e => hb.1.2 a b trivial trivial e
    have hne : ∀ y, ∃ x, f x = y := fun y => by
      obtain ⟨x, _, hx⟩ := hb.2.2 y trivial; exact ⟨x, hx⟩
    let g : β → α := fun y => Classical.choose (hne y)
    have hg : ∀ x, g (f x) = x := fun x => hinj _ _ (Classical.choose_spec (hne (f x)))
    have := h.map g
    simp only [MAP, List.map_map] at this
    have e : ∀ l : List α, List.map (g ∘ f) l = l := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, Function.comp_apply, hg, ih]
    rwa [e, e] at this

/- HOL4: Theorem lookup_fromList2:
   !l n. lookup n (fromList2 l) =
          if EVEN n then lookup (n DIV 2) (fromList l) else NONE -/
theorem lookup_fromList2 {α : Type} :
    ∀ (l : List α) (n : Nat),
      sptree.lookup n (fromList2 l) = if EVEN n then sptree.lookup (n / 2) (sptree.fromList l) else none := by
  intro l n
  simp only [fromList2, FOLDL]
  rw [Aux.lookup_fromList2_aux, Aux.lookup_fromList, Aux.lookup_LN, Aux.EVEN_iff]
  simp only [Nat.sub_zero, Nat.zero_le, true_and]
  by_cases he : n % 2 = 0
  · rw [if_pos he]
    by_cases hl : n / 2 < l.length
    · rw [if_pos ⟨he, hl⟩]
    · rw [if_neg (fun h => hl h.2), List.getElem?_eq_none (by omega)]
  · rw [if_neg he, if_neg (fun h => he h.1)]

/- HOL4: Theorem domain_fromList2:
   ∀q. domain(fromList2 q) = set(GENLIST (λx. 2n*x) (LENGTH q)) -/
theorem domain_fromList2 {α : Type} :
    ∀ (q : List α), sptree.domain (fromList2 q) = LIST_TO_SET (GENLIST (fun x : Nat => 2 * x) (LENGTH q)) := by
  intro q
  apply Aux.set_ext; intro x
  rw [Aux.domain_iff, lookup_fromList2, Aux.lookup_fromList]
  simp only [LIST_TO_SET, Aux.GENLIST_eq, List.mem_map, List.mem_range, LENGTH, Aux.EVEN_iff]
  constructor
  · rintro ⟨v, hv⟩
    by_cases he : x % 2 = 0
    · rw [if_pos he] at hv
      have : x / 2 < q.length := Classical.byContradiction fun h => by
        rw [List.getElem?_eq_none (by omega)] at hv; cases hv
      exact ⟨x / 2, this, by omega⟩
    · rw [if_neg he] at hv; cases hv
  · rintro ⟨a, ha, rfl⟩
    rw [if_pos (by omega)]
    have : 2 * a / 2 = a := by omega
    rw [this, List.getElem?_eq_getElem ha]; exact ⟨_, rfl⟩

/- HOL4: Theorem UNCURRY_eq_pair:
   UNCURRY f v = z ⇔ ∃a b. v = (a,b) ∧ f a b = z -/
theorem UNCURRY_eq_pair {α β γ : Type} (f : α → β → γ) (v : α × β) (z : γ) :
    UNCURRY f v = z ↔ ∃ a b, v = (a, b) ∧ f a b = z := by
  obtain ⟨a, b⟩ := v
  constructor
  · intro h; exact ⟨a, b, rfl, h⟩
  · rintro ⟨a', b', h, h'⟩
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact h'

/- HOL4: Theorem OLEAST_SOME_IMP:
   $OLEAST P = SOME i ⇒ P i ∧ (∀n. n < i ⇒ ¬P n) -/
theorem OLEAST_SOME_IMP (P : Nat → Prop) (i : Nat) : OLEAST P = some i → P i ∧ ∀ n, n < i → ¬ P n := by
  intro h
  unfold OLEAST at h
  by_cases he : ∃ n, P n
  · rw [if_pos he] at h; cases h; exact Aux.LEAST_spec P he
  · rw [if_neg he] at h; cases h

/- HOL4: Theorem EXP2_EVEN:
   ∀n. EVEN (2 ** n) ⇔ n ≠ 0 -/
theorem EXP2_EVEN : ∀ (n : Nat), EVEN (2 ^ n) ↔ n ≠ 0 := by
  intro n; rw [Aux.EVEN_iff]
  cases n with
  | zero => simp
  | succ n => rw [Nat.pow_succ, Nat.mul_mod_left]; simp

/- HOL4: Theorem ALL_DISTINCT_FLAT:
   ∀l. ALL_DISTINCT (FLAT l) ⇔
        (∀l0. MEM l0 l ⇒ ALL_DISTINCT l0) ∧
        (∀i j. i < j ∧ j < LENGTH l ⇒
               ∀e. MEM e (EL i l) ⇒ ¬MEM e (EL j l)) -/
theorem ALL_DISTINCT_FLAT {α : Type} :
    ∀ (l : List (List α)), ALL_DISTINCT (FLAT l) ↔
      (∀ l0, MEM l0 l → ALL_DISTINCT l0) ∧
      (∀ i j, i < j ∧ j < LENGTH l → ∀ e, MEM e (EL i l) → ¬ MEM e (EL j l)) := by
  intro l
  induction l with
  | nil => simp [FLAT, ALL_DISTINCT, LENGTH]
  | cons x l ih =>
    rw [Aux.ALL_DISTINCT_iff] at ih ⊢
    rw [Aux.FLAT_eq] at ih ⊢
    simp only [List.flatten_cons, List.nodup_append]
    rw [ih]
    constructor
    · rintro ⟨hx, ⟨h1, h2⟩, hd⟩
      refine ⟨?_, ?_⟩
      · intro l0 hl0
        rcases List.mem_cons.1 hl0 with rfl | hl0
        · exact (Aux.ALL_DISTINCT_iff _).2 hx
        · exact h1 l0 hl0
      · intro i j ⟨hij, hj⟩ e he
        cases j with
        | zero => omega
        | succ j =>
          rw [Aux.EL_succ]
          have hj' : j < l.length := by simp only [LENGTH, List.length_cons] at hj; omega
          cases i with
          | zero =>
            rw [Aux.EL_zero] at he
            intro hm
            exact hd e he e (List.mem_flatten.2 ⟨_, by rw [Aux.EL_eq _ _ hj']; exact List.getElem_mem hj', hm⟩) rfl
          | succ i =>
            rw [Aux.EL_succ] at he
            exact h2 i j ⟨by omega, hj'⟩ e he
    · rintro ⟨h1, h2⟩
      refine ⟨(Aux.ALL_DISTINCT_iff _).1 (h1 x (by simp)),
        ⟨fun l0 hl0 => h1 l0 (by simp [hl0]), fun i j ⟨hij, hj⟩ e he => ?_⟩, ?_⟩
      · have := h2 (i + 1) (j + 1) ⟨by omega, by simp only [LENGTH, List.length_cons] at hj ⊢; omega⟩ e
        rw [Aux.EL_succ, Aux.EL_succ] at this; exact this he
      · intro a ha b hb hab
        subst hab
        obtain ⟨l0, hl0, hal0⟩ := List.mem_flatten.1 hb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl0
        have := h2 0 (j + 1) ⟨by omega, by simp only [LENGTH, List.length_cons]; omega⟩ a
        rw [Aux.EL_zero, Aux.EL_succ, Aux.EL_eq _ _ hj] at this
        exact this ha hal0

/- HOL4: Theorem ALL_DISTINCT_FLAT_EVERY:
   ∀ls. ALL_DISTINCT (FLAT ls) ⇒ EVERY ALL_DISTINCT ls -/
theorem ALL_DISTINCT_FLAT_EVERY {α : Type} :
    ∀ (ls : List (List α)), ALL_DISTINCT (FLAT ls) → EVERY ALL_DISTINCT ls := by
  intro ls h; rw [Aux.EVERY_iff]; exact ((ALL_DISTINCT_FLAT ls).1 h).1

/- HOL4: Theorem ALL_DISTINCT_APPEND_APPEND_IMP:
   ALL_DISTINCT (xs ++ ys ++ zs) ==>
    ALL_DISTINCT (xs ++ ys) /\ ALL_DISTINCT (xs ++ zs) /\ ALL_DISTINCT (ys ++ zs) -/
theorem ALL_DISTINCT_APPEND_APPEND_IMP {α : Type} (xs ys zs : List α) :
    ALL_DISTINCT (xs ++ ys ++ zs) →
      ALL_DISTINCT (xs ++ ys) ∧ ALL_DISTINCT (xs ++ zs) ∧ ALL_DISTINCT (ys ++ zs) := by
  intro h
  rw [Aux.ALL_DISTINCT_iff] at h
  refine ⟨(Aux.ALL_DISTINCT_iff _).2 (h.sublist (List.sublist_append_left _ _)),
    (Aux.ALL_DISTINCT_iff _).2 (h.sublist ((List.sublist_append_left xs ys).append (List.Sublist.refl zs))),
    (Aux.ALL_DISTINCT_iff _).2 (h.sublist (by rw [List.append_assoc]; exact List.sublist_append_right _ _))⟩

/- HOL4: Theorem o_PAIR_MAP:
   FST o (f ## g) = f o FST ∧
   SND o (f ## g) = g o SND -/
theorem o_PAIR_MAP {α β γ δ : Type} (f : α → γ) (g : β → δ) :
    Prod.fst ∘ PAIR_MAP f g = f ∘ Prod.fst ∧ Prod.snd ∘ PAIR_MAP f g = g ∘ Prod.snd :=
  ⟨funext fun _ => rfl, funext fun _ => rfl⟩

/- HOL4: Theorem any_el_ALT:
   ∀l n d. any_el n l d = if n < LENGTH l then EL n l else d -/
theorem any_el_ALT {α : Type} [Nonempty α] :
    ∀ (l : List α) (n : Nat) (d : α), any_el n l d = if n < LENGTH l then EL n l else d := by
  intro l
  induction l with
  | nil => intro n d; simp [any_el, LENGTH]
  | cons x xs ih =>
    intro n d
    simp only [any_el]
    cases n with
    | zero => simp [Aux.EL_zero]
    | succ k =>
      rw [if_neg (by omega), Nat.add_sub_cancel, ih, Aux.EL_succ]
      by_cases hk : k < LENGTH xs
      · rw [if_pos hk, if_pos (by simp only [LENGTH, List.length_cons] at hk ⊢; omega)]
      · rw [if_neg hk, if_neg (by simp only [LENGTH, List.length_cons] at hk ⊢; omega)]

/- HOL4: Theorem MOD_MINUS:
   0 < p /\ 0 < k ==> (p * k - n MOD (p * k)) MOD k = (k - n MOD k) MOD k -/
theorem MOD_MINUS (p k n : Nat) : 0 < p ∧ 0 < k → (p * k - n % (p * k)) % k = (k - n % k) % k := by
  intro ⟨hp, hk⟩
  rw [Nat.mul_comm p k]
  have hm : 0 < k * p := Nat.mul_pos hk hp
  have hr : n % (k * p) < k * p := Nat.mod_lt _ hm
  have hs : n % (k * p) % k = n % k := Nat.mod_mod_of_dvd n (Nat.dvd_mul_right k p)
  generalize n % (k * p) = r at hr hs ⊢
  have hdiv := Nat.div_add_mod r k
  rw [hs] at hdiv
  generalize r / k = q at hdiv
  have hsk : n % k < k := Nat.mod_lt _ hk
  have hq : q + 1 ≤ p := by
    apply Classical.byContradiction; intro h
    have : k * p ≤ k * q := Nat.mul_le_mul_left k (by omega)
    omega
  have h1 : k * (q + 1) ≤ k * p := Nat.mul_le_mul_left k hq
  have h2 : k * (p - (q + 1)) = k * p - k * (q + 1) := Nat.mul_sub k p (q + 1)
  rw [Nat.mul_add_one] at h1 h2
  have e : k * p - r = k * (p - (q + 1)) + (k - n % k) := by rw [h2]; omega
  rw [e, Nat.mul_add_mod]

/- HOL4: Theorem EL_CONS_IF:
  EL n (x :: xs) = (if n = 0 then x else EL (PRE n) xs) -/
theorem EL_CONS_IF {α : Type} [Nonempty α] (n : Nat) (x : α) (xs : List α) :
    EL n (x :: xs) = if n = 0 then x else EL (PRE n) xs := by
  rw [Aux.EL_cons_if]; rfl

/- HOL4: Theorem DROP_EMPTY:
   !ls n. (DROP n ls = []) ==> (n >= LENGTH ls) -/
theorem DROP_EMPTY {α : Type} : ∀ (ls : List α) (n : Nat), DROP n ls = [] → n ≥ LENGTH ls := by
  intro ls n h; simp only [DROP, LENGTH] at h ⊢; have := List.drop_eq_nil_iff.1 h; omega

/- HOL4: Theorem OPT_MMAP_MAP_o:
   !ls. OPT_MMAP f (MAP g ls) = OPT_MMAP (f o g) ls -/
theorem OPT_MMAP_MAP_o {α β γ : Type} (f : β → Option γ) (g : α → β) :
    ∀ (ls : List α), OPT_MMAP f (MAP g ls) = OPT_MMAP (f ∘ g) ls := by
  intro ls
  induction ls with
  | nil => rfl
  | cons x ls ih => simp only [MAP, List.map_cons, OPT_MMAP] at ih ⊢; rw [ih]; rfl

end misc

namespace Aux
open HOL misc

theorem shift_left_eq {α : Type} (a : word α) (n : Nat) : a <<< n = shift_left a n := by
  rw [shift_left]
  by_cases h0 : n = 0
  · rw [dif_pos h0]; subst h0; simp
  · rw [dif_neg h0]
    by_cases hz : a = 0 ∨ n > dimindex α
    · rw [if_pos hz]
      rcases hz with hz | hz
      · subst hz; exact BitVec.zero_shiftLeft n
      · exact BitVec.shiftLeft_eq_zero (by omega)
    · rw [if_neg hz]
      by_cases h1 : n > 32
      · rw [dif_pos h1, ← shift_left_eq (a <<< 32) (n - 32), ← BitVec.shiftLeft_add]; congr 1; omega
      · rw [dif_neg h1]
        by_cases h2 : n > 16
        · rw [dif_pos h2, ← shift_left_eq (a <<< 16) (n - 16), ← BitVec.shiftLeft_add]; congr 1; omega
        · rw [dif_neg h2]
          by_cases h3 : n > 8
          · rw [dif_pos h3, ← shift_left_eq (a <<< 8) (n - 8), ← BitVec.shiftLeft_add]; congr 1; omega
          · rw [dif_neg h3, ← shift_left_eq (a <<< 1) (n - 1), ← BitVec.shiftLeft_add]; congr 1; omega
termination_by n
decreasing_by all_goals omega

theorem ushiftRight_add' {w : Nat} (x : BitVec w) (n m : Nat) : x >>> (n + m) = x >>> n >>> m := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_add]

theorem shift_right_eq {α : Type} (a : word α) (n : Nat) : a >>> n = shift_right a n := by
  rw [shift_right]
  by_cases h0 : n = 0
  · rw [dif_pos h0]; subst h0; simp
  · rw [dif_neg h0]
    by_cases hz : a = 0 ∨ n > dimindex α
    · rw [if_pos hz]
      rcases hz with hz | hz
      · subst hz; exact BitVec.zero_ushiftRight
      · exact BitVec.ushiftRight_eq_zero (by omega)
    · rw [if_neg hz]
      by_cases h1 : n > 32
      · rw [dif_pos h1, ← shift_right_eq (a >>> 32) (n - 32), ← ushiftRight_add']; congr 1; omega
      · rw [dif_neg h1]
        by_cases h2 : n > 16
        · rw [dif_pos h2, ← shift_right_eq (a >>> 16) (n - 16), ← ushiftRight_add']; congr 1; omega
        · rw [dif_neg h2]
          by_cases h3 : n > 8
          · rw [dif_pos h3, ← shift_right_eq (a >>> 8) (n - 8), ← ushiftRight_add']; congr 1; omega
          · rw [dif_neg h3, ← shift_right_eq (a >>> 1) (n - 1), ← ushiftRight_add']; congr 1; omega
termination_by n
decreasing_by all_goals omega

end Aux

namespace misc
open HOL

/- HOL4: Theorem OPT_MMAP_SOME[simp]:
   OPT_MMAP SOME ls = SOME ls -/
theorem OPT_MMAP_SOME {α : Type} (ls : List α) : OPT_MMAP Option.some ls = some ls := by
  induction ls with
  | nil => rfl
  | cons x l ih => simp only [OPT_MMAP, ih]; rfl

/- HOL4: Theorem OPT_MMAP_CONG[defncong]:
   !l1 l2 f f'.
     (l1 = l2) /\
     (!x. MEM x l2 ==> (f x = f' x))
     ==> (OPT_MMAP f l1 = OPT_MMAP f' l2) -/
theorem OPT_MMAP_CONG {α β : Type} :
    ∀ (l1 l2 : List α) (f f' : α → Option β),
      l1 = l2 ∧ (∀ x, MEM x l2 → f x = f' x) → OPT_MMAP f l1 = OPT_MMAP f' l2 := by
  intro l1 l2 f f' ⟨he, h⟩
  subst he
  induction l1 with
  | nil => rfl
  | cons x l ih =>
    simp only [OPT_MMAP]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/- HOL4: Theorem IMP_OPT_MMAP_EQ:
   !l1 l2. (MAP f1 l1 = MAP f2 l2) ==> (OPT_MMAP f1 l1 = OPT_MMAP f2 l2) -/
theorem IMP_OPT_MMAP_EQ {α β γ : Type} (f1 : α → Option γ) (f2 : β → Option γ) :
    ∀ (l1 : List α) (l2 : List β), MAP f1 l1 = MAP f2 l2 → OPT_MMAP f1 l1 = OPT_MMAP f2 l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 h; cases l2 with | nil => rfl | cons _ _ => simp at h
  | cons x l1 ih =>
    intro l2 h
    cases l2 with
    | nil => simp at h
    | cons y l2 =>
      simp only [MAP, List.map_cons, List.cons.injEq] at h
      simp only [OPT_MMAP]; rw [h.1, ih l2 h.2]

/- HOL4: Theorem DISJOINT_set_simp:
   DISJOINT (set []) s /\
    (DISJOINT (set (x::xs)) s <=> ~(x IN s) /\ DISJOINT (set xs) s) -/
theorem DISJOINT_set_simp {α : Type} (s : set α) (x : α) (xs : List α) :
    DISJOINT (LIST_TO_SET []) s ∧
    (DISJOINT (LIST_TO_SET (x :: xs)) s ↔ x ∉ s ∧ DISJOINT (LIST_TO_SET xs) s) := by
  refine ⟨?_, ?_⟩
  · rw [Aux.DISJOINT_iff]; intro z ⟨h, _⟩; simp [LIST_TO_SET] at h
  · rw [Aux.DISJOINT_iff, Aux.DISJOINT_iff]
    simp only [LIST_TO_SET, List.mem_cons]
    constructor
    · intro h; exact ⟨fun hx => h x ⟨Or.inl rfl, hx⟩, fun z ⟨hz, hs⟩ => h z ⟨Or.inr hz, hs⟩⟩
    · rintro ⟨h1, h2⟩ z ⟨hz | hz, hs⟩
      · subst hz; exact h1 hs
      · exact h2 z ⟨hz, hs⟩

/- HOL4: Theorem DISJOINT_INTER:
   DISJOINT b c ⇒ DISJOINT (a ∩ b) (a ∩ c) -/
theorem DISJOINT_INTER {α : Type} (a b c : set α) : DISJOINT b c → DISJOINT (INTER a b) (INTER a c) := by
  rw [Aux.DISJOINT_iff, Aux.DISJOINT_iff]
  intro h z ⟨⟨_, hb⟩, ⟨_, hc⟩⟩; exact h z ⟨hb, hc⟩

/- HOL4: Theorem ALOOKUP_EXISTS_IFF:
   (∃v. ALOOKUP alist k = SOME v) ⇔ (∃v. MEM (k,v) alist) -/
theorem ALOOKUP_EXISTS_IFF {α β : Type} (alist : List (α × β)) (k : α) :
    (∃ v, ALOOKUP alist k = some v) ↔ ∃ v, MEM (k, v) alist := by
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, Aux.ALOOKUP_some_mem _ _ _ hv⟩
  · rintro ⟨v, hv⟩
    cases h : ALOOKUP alist k with
    | some w => exact ⟨w, rfl⟩
    | none => exact absurd (List.mem_map_of_mem (f := Prod.fst) hv) ((Aux.ALOOKUP_none_iff _ _).1 h)

/- HOL4: Theorem LUPDATE_commutes:
   ∀m n e1 e2 l.
    m ≠ n ⇒
    LUPDATE e1 m (LUPDATE e2 n l) = LUPDATE e2 n (LUPDATE e1 m l) -/
theorem LUPDATE_commutes {α : Type} :
    ∀ (m n : Nat) (e1 e2 : α) (l : List α),
      m ≠ n → LUPDATE e1 m (LUPDATE e2 n l) = LUPDATE e2 n (LUPDATE e1 m l) := by
  intro m n e1 e2 l h
  rw [Aux.LUPDATE_eq, Aux.LUPDATE_eq, Aux.LUPDATE_eq, Aux.LUPDATE_eq]
  exact List.set_comm _ _ (Ne.symm h)

/- HOL4: Theorem LUPDATE_APPEND:
   !xs n ys x.
      LUPDATE x n (xs ++ ys) =
      if n < LENGTH xs then LUPDATE x n xs ++ ys
                       else xs ++ LUPDATE x (n - LENGTH xs) ys -/
theorem LUPDATE_APPEND {α : Type} :
    ∀ (xs : List α) (n : Nat) (ys : List α) (x : α),
      LUPDATE x n (xs ++ ys) =
        if n < LENGTH xs then LUPDATE x n xs ++ ys else xs ++ LUPDATE x (n - LENGTH xs) ys := by
  intro xs n ys x
  simp only [Aux.LUPDATE_eq, LENGTH]
  exact List.set_append

/- HOL4: Theorem FILTER_EL_EQ:
   ∀l1 l2. LENGTH l1 = LENGTH l2 ∧
   (∀n. n < LENGTH l1 ∧ (P (EL n l1) ∨ P (EL n l2)) ⇒ (EL n l1 = EL n l2))
   ⇒
   FILTER P l1 = FILTER P l2 -/
theorem FILTER_EL_EQ {α : Type} [Nonempty α] (P : α → Prop) :
    ∀ (l1 l2 : List α),
      LENGTH l1 = LENGTH l2 ∧ (∀ n, n < LENGTH l1 ∧ (P (EL n l1) ∨ P (EL n l2)) → EL n l1 = EL n l2) →
      FILTER P l1 = FILTER P l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 ⟨hl, _⟩; cases l2 with | nil => rfl | cons _ _ => simp [LENGTH] at hl
  | cons x xs ih =>
    intro l2 ⟨hl, h⟩
    cases l2 with
    | nil => simp [LENGTH] at hl
    | cons y ys =>
      have hl' : LENGTH xs = LENGTH ys := by simp only [LENGTH, List.length_cons] at hl ⊢; omega
      have ht := ih ys ⟨hl', fun n ⟨hn, hp⟩ => by
        have := h (n + 1) ⟨by simp only [LENGTH, List.length_cons] at hn ⊢; omega,
          by rw [Aux.EL_succ, Aux.EL_succ]; exact hp⟩
        rwa [Aux.EL_succ, Aux.EL_succ] at this⟩
      have h0 := h 0
      rw [Aux.EL_zero, Aux.EL_zero] at h0
      simp only [FILTER]
      by_cases hx : P x
      · have e := h0 ⟨by simp [LENGTH], Or.inl hx⟩; subst e; rw [if_pos hx, if_pos hx, ht]
      · by_cases hy : P y
        · have e := h0 ⟨by simp [LENGTH], Or.inr hy⟩; subst e; exact absurd hy hx
        · rw [if_neg hx, if_neg hy, ht]

/- HOL4: Theorem FST_EL_AFUPDKEY:
   ∀n. n < LENGTH ls ⇒ FST (EL n (AFUPDKEY k f ls)) = FST (EL n ls) -/
theorem FST_EL_AFUPDKEY {α β : Type} [Nonempty α] [Nonempty β] (ls : List (α × β)) (k : α) (f : β → β) :
    ∀ (n : Nat), n < LENGTH ls → (EL n (AFUPDKEY k f ls)).1 = (EL n ls).1 := by
  induction ls with
  | nil => intro n hn; simp [LENGTH] at hn
  | cons p rest ih =>
    intro n hn
    obtain ⟨k', v⟩ := p
    simp only [AFUPDKEY]
    by_cases hk : k = k'
    · rw [if_pos hk]
      cases n with
      | zero => rw [Aux.EL_zero, Aux.EL_zero]; exact hk
      | succ m => rw [Aux.EL_succ, Aux.EL_succ]
    · rw [if_neg hk]
      cases n with
      | zero => rw [Aux.EL_zero, Aux.EL_zero]
      | succ m =>
        rw [Aux.EL_succ, Aux.EL_succ]
        exact ih m (by simp only [LENGTH, List.length_cons] at hn ⊢; omega)

/- HOL4: Theorem EL_AFUPDKEY_unchanged:
   ∀n. n < LENGTH ls ∧ FST (EL n ls) ≠ k ⇒ EL n (AFUPDKEY k f ls) = EL n ls -/
theorem EL_AFUPDKEY_unchanged {α β : Type} [Nonempty α] [Nonempty β] (ls : List (α × β)) (k : α)
    (f : β → β) :
    ∀ (n : Nat), n < LENGTH ls ∧ (EL n ls).1 ≠ k → EL n (AFUPDKEY k f ls) = EL n ls := by
  induction ls with
  | nil => intro n ⟨hn, _⟩; simp [LENGTH] at hn
  | cons p rest ih =>
    intro n ⟨hn, hne⟩
    obtain ⟨k', v⟩ := p
    simp only [AFUPDKEY]
    by_cases hk : k = k'
    · rw [if_pos hk]
      cases n with
      | zero => rw [Aux.EL_zero] at hne; exact absurd hk.symm hne
      | succ m => rw [Aux.EL_succ, Aux.EL_succ]
    · rw [if_neg hk]
      cases n with
      | zero => rw [Aux.EL_zero, Aux.EL_zero]
      | succ m =>
        rw [Aux.EL_succ, Aux.EL_succ]; rw [Aux.EL_succ] at hne
        exact ih m ⟨by simp only [LENGTH, List.length_cons] at hn ⊢; omega, hne⟩

/- HOL4: Theorem findi_APPEND:
   ∀l1 l2 x.
      findi x (l1 ++ l2) =
        let n0 = findi x l1
        in
          if n0 = LENGTH l1 then n0 + findi x l2
          else n0 -/
theorem findi_APPEND {α : Type} :
    ∀ (l1 l2 : List α) (x : α),
      findi x (l1 ++ l2) =
        (let n0 := findi x l1
         if n0 = LENGTH l1 then n0 + findi x l2 else n0) := by
  intro l1 l2 x
  induction l1 with
  | nil => simp [findi, LENGTH]
  | cons h t ih =>
    simp only [List.cons_append, findi, LENGTH, List.length_cons] at ih ⊢
    by_cases hx : x = h
    · rw [if_pos hx, if_pos hx, if_neg (by omega)]
    · rw [if_neg hx, if_neg hx, ih]
      by_cases hm : findi x t = t.length
      · rw [if_pos hm, if_pos (by omega)]; omega
      · rw [if_neg hm, if_neg (by omega)]

/- HOL4: Theorem NOT_MEM_findi_IFF:
   ¬MEM e l ⇔ findi e l = LENGTH l -/
theorem NOT_MEM_findi_IFF {α : Type} (e : α) (l : List α) : ¬ MEM e l ↔ findi e l = LENGTH l := by
  induction l with
  | nil => simp [findi, LENGTH]
  | cons h t ih =>
    simp only [findi, LENGTH, List.length_cons, MEM, List.mem_cons, not_or] at ih ⊢
    by_cases he : e = h
    · rw [if_pos he]; constructor
      · rintro ⟨h1, _⟩; exact absurd he h1
      · intro h0; omega
    · rw [if_neg he]; constructor
      · rintro ⟨_, hn⟩; have := ih.1 hn; omega
      · intro hf; exact ⟨he, ih.2 (by omega)⟩

/- HOL4: Theorem NOT_MEM_findi (stored statement):
  ¬MEM e l ⇒ findi e l = LENGTH l -/
theorem NOT_MEM_findi {α : Type} (e : α) (l : List α) : ¬ MEM e l → findi e l = LENGTH l :=
  (NOT_MEM_findi_IFF e l).1

/- HOL4: Theorem ORD_eq_0:
   (ORD c = 0 ⇔ c = CHR 0) ∧ (0 = ORD c ⇔ c = CHR 0) -/
theorem ORD_eq_0 (c : char) : (ORD c = 0 ↔ c = CHR 0) ∧ (0 = ORD c ↔ c = CHR 0) := by
  have key : ORD c = 0 ↔ c = CHR 0 := by
    constructor
    · intro h; obtain ⟨⟨v, hv⟩⟩ := c; simp only [ORD] at h; subst h; simp [CHR]
    · rintro rfl; exact Aux.ORD_CHR 0 (by omega)
  exact ⟨key, ⟨fun h => key.1 h.symm, fun h => (key.2 h).symm⟩⟩

/- HOL4: Theorem HD_LUPDATE:
   0 < LENGTH l ⇒ HD (LUPDATE x p l) = if p = 0 then x else HD l -/
theorem HD_LUPDATE {α : Type} [Nonempty α] (l : List α) (x : α) (p : Nat) :
    0 < LENGTH l → HD (LUPDATE x p l) = if p = 0 then x else HD l := by
  intro h
  cases l with
  | nil => simp [LENGTH] at h
  | cons y l =>
    cases p with
    | zero => simp [LUPDATE, HD]
    | succ q => simp [LUPDATE, HD]

/- HOL4: Theorem DROP_LUPDATE:
   !n x m l. n ≤ m ⇒ DROP n (LUPDATE x m l) = LUPDATE x (m - n) (DROP n l) -/
theorem DROP_LUPDATE {α : Type} :
    ∀ (n : Nat) (x : α) (m : Nat) (l : List α), n ≤ m → DROP n (LUPDATE x m l) = LUPDATE x (m - n) (DROP n l) := by
  intro n x
  induction n with
  | zero => intro m l _; simp
  | succ n ih =>
    intro m l h
    cases l with
    | nil => simp [LUPDATE]
    | cons y l =>
      cases m with
      | zero => omega
      | succ m =>
        have e : m + 1 - (n + 1) = m - n := by omega
        simp only [LUPDATE, DROP, List.drop_succ_cons, e] at ih ⊢
        exact ih m l (by omega)

/- HOL4: Theorem w2n_lt_256 (stored statement):
  ∀w. w2n w < 256      (w : word8) -/
theorem w2n_lt_256 : ∀ (w : word8), w2n w < 256 := by
  intro w
  have h := w.isLt
  have h2 : 2 ^ dimindex (Fin 8) = 256 := by simp [Aux.dimindex_8]
  simp only [w2n]; omega

/- HOL4: Theorem CHR_w2n_n2w_ORD:
   (CHR o w2n o (n2w:num->word8) o ORD) = I -/
theorem CHR_w2n_n2w_ORD : CHR ∘ (w2n : word8 → Nat) ∘ (n2w : Nat → word8) ∘ ORD = I := by
  funext c
  obtain ⟨⟨v, hv⟩⟩ := c
  show CHR (BitVec.ofNat (dimindex (Fin 8)) v).toNat = ⟨⟨v, hv⟩⟩
  rw [BitVec.toNat_ofNat, Aux.dimindex_8, Nat.mod_eq_of_lt (show v < 2 ^ 8 from hv)]
  simp [CHR, hv]

/- HOL4: Theorem n2w_ORD_CHR_w2n:
   ((n2w:num->word8) o ORD o CHR o w2n) = I -/
theorem n2w_ORD_CHR_w2n : (n2w : Nat → word8) ∘ ORD ∘ CHR ∘ (w2n : word8 → Nat) = I := by
  funext w
  have h := w2n_lt_256 w
  show BitVec.ofNat (dimindex (Fin 8)) (ORD (CHR w.toNat)) = w
  rw [Aux.ORD_CHR _ h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]

/- HOL4: Theorem CHR_w2n_n2w_ORD_simp[simp]:
   !c. CHR(w2n((n2w:num->word8)(ORD c))) = c -/
theorem CHR_w2n_n2w_ORD_simp : ∀ (c : char), CHR (w2n ((n2w : Nat → word8) (ORD c))) = c := by
  intro c; exact congrFun CHR_w2n_n2w_ORD c

/- HOL4: Theorem n2w_ORD_CHR_w2n_simp[simp]:
   !w. n2w(ORD(CHR(w2n w))) = (w:word8) -/
theorem n2w_ORD_CHR_w2n_simp : ∀ (w : word8), (n2w (ORD (CHR (w2n w))) : word8) = w := by
  intro w; exact congrFun n2w_ORD_CHR_w2n w

/- HOL4: Theorem MAP_CHR_w2n_11:
   !ws1 ws2:word8 list.
      MAP (CHR ∘ w2n) ws1 = MAP (CHR ∘ w2n) ws2 <=> ws1 = ws2 -/
theorem MAP_CHR_w2n_11 :
    ∀ (ws1 ws2 : List word8),
      MAP (CHR ∘ (w2n : word8 → Nat)) ws1 = MAP (CHR ∘ (w2n : word8 → Nat)) ws2 ↔ ws1 = ws2 := by
  intro ws1 ws2
  constructor
  · intro h
    apply MAP_EQ_MAP_IMP ws1 ws2 _ _ h
    intro x y ⟨_, _, hxy⟩
    have := congrArg (fun c => (n2w (ORD c) : word8)) hxy
    simp only [Function.comp_apply] at this
    rwa [n2w_ORD_CHR_w2n_simp, n2w_ORD_CHR_w2n_simp] at this
  · rintro rfl; rfl

/- HOL4: Theorem MAP_K_REPLICATE:
   MAP (K x) ls = REPLICATE (LENGTH ls) x -/
theorem MAP_K_REPLICATE {α β : Type} (x : α) (ls : List β) : MAP (K x) ls = REPLICATE (LENGTH ls) x := by
  rw [Aux.REPLICATE_eq]
  induction ls with
  | nil => rfl
  | cons y ls ih =>
    simp only [MAP, List.map_cons, LENGTH, List.length_cons, List.replicate_succ] at ih ⊢; rw [ih]; rfl

/- HOL4: Theorem shift_left_rwt:
   !a n. a << n = shift_left a n -/
theorem shift_left_rwt {α : Type} : ∀ (a : word α) (n : Nat), word_lsl a n = shift_left a n := by
  intro a n; exact Aux.shift_left_eq a n

/- HOL4: Theorem shift_right_rwt:
   !a n. a >>> n = shift_right a n -/
theorem shift_right_rwt {α : Type} : ∀ (a : word α) (n : Nat), word_lsr a n = shift_right a n := by
  intro a n; exact Aux.shift_right_eq a n

end misc

namespace Aux
open HOL misc

theorem fcp_msb {α : Type} (a : word α) : word_msb a ↔ a.msb = true := by
  have hd := dimindex_pos α
  unfold word_msb fcp_index
  rw [if_pos (by omega), BitVec.msb_eq_getLsbD_last]

theorem sshiftRight_big_false {w : Nat} (a : BitVec w) (n : Nat) (hn : w ≤ n) (hm : a.msb = false) :
    a.sshiftRight n = 0 := by
  rw [BitVec.sshiftRight_eq_of_msb_false hm, BitVec.ushiftRight_eq_zero hn]; rfl

theorem sshiftRight_big_true {w : Nat} (a : BitVec w) (n : Nat) (hn : w ≤ n) (hm : a.msb = true) :
    a.sshiftRight n = -1 := by
  have e : (-1 : BitVec w) = BitVec.allOnes w := BitVec.neg_one_eq_allOnes
  rw [BitVec.sshiftRight_eq_of_msb_true hm, BitVec.ushiftRight_eq_zero hn, BitVec.not_zero, e]

theorem neg_one_sshiftRight {w : Nat} (hw : 0 < w) (n : Nat) : (-1 : BitVec w).sshiftRight n = -1 := by
  have e : (-1 : BitVec w) = BitVec.allOnes w := BitVec.neg_one_eq_allOnes
  have hm : (-1 : BitVec w).msb = true := by rw [e]; exact BitVec.msb_allOnes hw
  rw [BitVec.sshiftRight_eq_of_msb_true hm, e, BitVec.not_allOnes, BitVec.zero_ushiftRight, BitVec.not_zero]

theorem arith_shift_right_eq {α : Type} (a : word α) (n : Nat) : arith_shift_right a n = a.sshiftRight n := by
  have hd := dimindex_pos α
  rw [arith_shift_right]
  by_cases h0 : n = 0
  · rw [dif_pos h0, h0, BitVec.sshiftRight_zero]
  rw [dif_neg h0]
  by_cases hz : a = 0 ∨ n > dimindex α ∧ ¬ word_msb a
  · rw [if_pos hz]
    rcases hz with rfl | ⟨hn, hm⟩
    · exact BitVec.zero_sshiftRight.symm
    · rw [fcp_msb] at hm
      exact (sshiftRight_big_false a n (by omega) (by simpa using hm)).symm
  rw [if_neg hz]
  by_cases hm1 : a = -1 ∨ n > dimindex α ∧ word_msb a
  · rw [if_pos hm1]
    rcases hm1 with rfl | ⟨hn, hm⟩
    · exact (neg_one_sshiftRight (by omega) n).symm
    · rw [fcp_msb] at hm
      exact (sshiftRight_big_true a n (by omega) hm).symm
  rw [if_neg hm1]
  by_cases h1 : n > 32
  · rw [dif_pos h1, arith_shift_right_eq (word_asr a 32) (n - 32)]
    show (a.sshiftRight 32).sshiftRight (n - 32) = a.sshiftRight n
    rw [← BitVec.sshiftRight_add, show 32 + (n - 32) = n by omega]
  rw [dif_neg h1]
  by_cases h2 : n > 16
  · rw [dif_pos h2, arith_shift_right_eq (word_asr a 16) (n - 16)]
    show (a.sshiftRight 16).sshiftRight (n - 16) = a.sshiftRight n
    rw [← BitVec.sshiftRight_add, show 16 + (n - 16) = n by omega]
  rw [dif_neg h2]
  by_cases h3 : n > 8
  · rw [dif_pos h3, arith_shift_right_eq (word_asr a 8) (n - 8)]
    show (a.sshiftRight 8).sshiftRight (n - 8) = a.sshiftRight n
    rw [← BitVec.sshiftRight_add, show 8 + (n - 8) = n by omega]
  rw [dif_neg h3, arith_shift_right_eq (word_asr a 1) (n - 1)]
  show (a.sshiftRight 1).sshiftRight (n - 1) = a.sshiftRight n
  rw [← BitVec.sshiftRight_add, show 1 + (n - 1) = n by omega]
termination_by n
decreasing_by all_goals omega

theorem rotR_bit {w : Nat} (x : BitVec w) (r i : Nat) (hi : i < w) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((r + i) % w) := by
  rw [BitVec.getLsbD_rotateRight]
  have hw : 0 < w := by omega
  have hr := Nat.mod_lt r hw
  by_cases h : i < w - r % w
  · rw [decide_eq_true h, cond_true, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (show r % w + i < w by omega)]
  · rw [decide_eq_false h, cond_false, decide_eq_true hi, Bool.true_and, ← Nat.mod_add_mod,
      Nat.mod_eq_sub_mod (show r % w + i ≥ w by omega), Nat.mod_eq_of_lt (show r % w + i - w < w by omega)]
    congr 1
    omega

theorem rotR_rotR {w : Nat} (x : BitVec w) (a b : Nat) :
    (x.rotateRight a).rotateRight b = x.rotateRight (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw : 0 < w := by omega
  rw [rotR_bit (x.rotateRight a) b i hi, rotR_bit x a _ (Nat.mod_lt _ hw), rotR_bit x (a + b) i hi,
    Nat.add_mod_mod, Nat.add_assoc]

theorem rotR_zero {w : Nat} (x : BitVec w) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotR_bit x 0 i hi, Nat.zero_add, Nat.mod_eq_of_lt hi]

theorem rotR_mod64 (x : word64) (n : Nat) (h : 64 ≤ n) : x.rotateRight (n - 64) = x.rotateRight n := by
  have e : (n - 64) % dimindex (Fin 64) = n % dimindex (Fin 64) := by rw [dimindex_64]; omega
  calc x.rotateRight (n - 64) = x.rotateRight ((n - 64) % dimindex (Fin 64)) :=
        (BitVec.rotateRight_mod_eq_rotateRight (x := x) (r := n - 64)).symm
    _ = x.rotateRight (n % dimindex (Fin 64)) := by rw [e]
    _ = x.rotateRight n := BitVec.rotateRight_mod_eq_rotateRight (x := x) (r := n)

theorem any_word64_ror_eq (n : Nat) (w : word64) : any_word64_ror w n = BitVec.rotateRight w n := by
  rw [any_word64_ror]
  by_cases h1 : 64 ≤ n
  · rw [dif_pos h1, any_word64_ror_eq (n - 64) w, rotR_mod64 w n h1]
  rw [dif_neg h1]
  by_cases h2 : 32 ≤ n
  · rw [dif_pos h2, any_word64_ror_eq (n - 32)]
    show (w.rotateRight 32).rotateRight (n - 32) = w.rotateRight n
    rw [rotR_rotR, show 32 + (n - 32) = n by omega]
  rw [dif_neg h2]
  by_cases h3 : 16 ≤ n
  · rw [dif_pos h3, any_word64_ror_eq (n - 16)]
    show (w.rotateRight 16).rotateRight (n - 16) = w.rotateRight n
    rw [rotR_rotR, show 16 + (n - 16) = n by omega]
  rw [dif_neg h3]
  by_cases h4 : 8 ≤ n
  · rw [dif_pos h4, any_word64_ror_eq (n - 8)]
    show (w.rotateRight 8).rotateRight (n - 8) = w.rotateRight n
    rw [rotR_rotR, show 8 + (n - 8) = n by omega]
  rw [dif_neg h4]
  by_cases h5 : 4 ≤ n
  · rw [dif_pos h5, any_word64_ror_eq (n - 4)]
    show (w.rotateRight 4).rotateRight (n - 4) = w.rotateRight n
    rw [rotR_rotR, show 4 + (n - 4) = n by omega]
  rw [dif_neg h5]
  by_cases h6 : 2 ≤ n
  · rw [dif_pos h6, any_word64_ror_eq (n - 2)]
    show (w.rotateRight 2).rotateRight (n - 2) = w.rotateRight n
    rw [rotR_rotR, show 2 + (n - 2) = n by omega]
  rw [dif_neg h6]
  by_cases h7 : 1 ≤ n
  · rw [if_pos h7]
    show w.rotateRight 1 = w.rotateRight n
    rw [show n = 1 by omega]
  · rw [if_neg h7, show n = 0 by omega, rotR_zero]
termination_by n
decreasing_by all_goals omega

end Aux

namespace misc
open HOL

/- HOL4: Theorem arith_shift_right_rwt:
   !a n. a >> n = arith_shift_right a n -/
theorem arith_shift_right_rwt {α : Type} : ∀ (a : word α) (n : Nat), word_asr a n = arith_shift_right a n := by
  intro a n; exact (Aux.arith_shift_right_eq a n).symm

/- HOL4: Theorem word_ror_eq_any_word64_ror:
   !a n. word_ror a n = any_word64_ror a n -/
theorem word_ror_eq_any_word64_ror : ∀ (a : word64) (n : Nat), word_ror a n = any_word64_ror a n := by
  intro a n; exact (Aux.any_word64_ror_eq n a).symm

/- HOL4: Theorem TL_DROP_SUC:
   ∀x ls. x < LENGTH ls ⇒ TL (DROP x ls) = DROP (SUC x) ls -/
theorem TL_DROP_SUC {α : Type} : ∀ (x : Nat) (ls : List α), x < LENGTH ls → TL (DROP x ls) = DROP (x + 1) ls := by
  intro x
  induction x with
  | zero => intro ls _; cases ls <;> rfl
  | succ x ih =>
    intro ls h
    cases ls with
    | nil => simp [LENGTH] at h
    | cons y ls =>
      simp only [DROP, List.drop_succ_cons] at ih ⊢
      exact ih ls (by simp only [LENGTH, List.length_cons] at h ⊢; omega)

/- HOL4: Theorem DROP_IMP_LESS_LENGTH:
   !xs n y ys. DROP n xs = y::ys ==> n < LENGTH xs -/
theorem DROP_IMP_LESS_LENGTH {α : Type} :
    ∀ (xs : List α) (n : Nat) (y : α) (ys : List α), DROP n xs = y :: ys → n < LENGTH xs := by
  intro xs n y ys h
  simp only [DROP, LENGTH] at h ⊢
  apply Classical.byContradiction; intro hn
  rw [List.drop_eq_nil_iff.2 (by omega)] at h; cases h

/- HOL4: Theorem DROP_EQ_CONS_IMP_DROP_SUC:
   !xs n y ys. DROP n xs = y::ys ==> DROP (SUC n) xs = ys -/
theorem DROP_EQ_CONS_IMP_DROP_SUC {α : Type} :
    ∀ (xs : List α) (n : Nat) (y : α) (ys : List α), DROP n xs = y :: ys → DROP (n + 1) xs = ys := by
  intro xs n y ys h
  simp only [DROP] at h ⊢
  rw [← List.drop_drop (i := 1) (j := n), h]; rfl

/- HOL4: Theorem DROP_IMP_EL:
   !xs n h t. DROP n xs = h::t ==> (EL n xs = h) -/
theorem DROP_IMP_EL {α : Type} [Nonempty α] :
    ∀ (xs : List α) (n : Nat) (h : α) (t : List α), DROP n xs = h :: t → EL n xs = h := by
  intro xs n h t hd
  have hn := DROP_IMP_LESS_LENGTH xs n h t hd
  simp only [DROP] at hd
  have h1 : xs[n]? = some h := by
    have : (xs.drop n)[0]? = some h := by rw [hd]; rfl
    simpa using this
  rw [Aux.EL_eq _ _ hn]
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 h1; exact e

end misc

namespace Aux
open HOL misc

theorem SPLITP_noP {α : Type} (P : α → Prop) : ∀ (x : List α), (∀ z ∈ x, ¬ P z) → SPLITP P x = (x, [])
  | [], _ => rfl
  | h :: t, hx => by
    have hh : ¬ P h := hx h (by simp)
    have ht := SPLITP_noP P t (fun z hz => hx z (by simp [hz]))
    simp only [SPLITP, if_neg hh, ht]

theorem SPLITP_split {α : Type} (P : α → Prop) (d : α) (y : List α) (hd : P d) :
    ∀ (x : List α), (∀ z ∈ x, ¬ P z) → SPLITP P (x ++ d :: y) = (x, d :: y)
  | [], _ => by simp only [List.nil_append, SPLITP, if_pos hd]
  | h :: t, hx => by
    have hh : ¬ P h := hx h (by simp)
    have ht := SPLITP_split P d y hd t (fun z hz => hx z (by simp [hz]))
    simp only [List.cons_append, SPLITP, if_neg hh, ht]

theorem decomp {α : Type} (P : α → Prop) : ∀ (l : List α),
    (∀ z ∈ l, ¬ P z) ∨ ∃ x d y, l = x ++ d :: y ∧ (∀ z ∈ x, ¬ P z) ∧ P d
  | [] => Or.inl (by simp)
  | h :: t => by
    by_cases hh : P h
    · exact Or.inr ⟨[], h, t, rfl, by simp, hh⟩
    · rcases decomp P t with h1 | ⟨x, d, y, rfl, hx, hd⟩
      · left
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hh
        · exact h1 z hz
      · right
        refine ⟨h :: x, d, y, rfl, ?_, hd⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hh
        · exact hx z hz

theorem FIELDS_noP {α : Type} (P : α → Prop) : ∀ (x : List α), (∀ z ∈ x, ¬ P z) → FIELDS P x = [x]
  | [], _ => by simp [FIELDS]
  | h :: t, hx => by
    rw [FIELDS, SPLITP_noP P (h :: t) hx]
    simp

theorem FIELDS_split {α : Type} (P : α → Prop) (d : α) (y : List α) (hd : P d) (x : List α)
    (hx : ∀ z ∈ x, ¬ P z) : FIELDS P (x ++ d :: y) = x :: FIELDS P y := by
  cases x with
  | nil =>
    rw [List.nil_append, FIELDS]
    simp [SPLITP, hd, TL]
  | cons h t =>
    rw [List.cons_append, FIELDS, ← List.cons_append, SPLITP_split P d y hd (h :: t) hx]
    simp [TL]

theorem FIELDS_ne_nil {α : Type} (P : α → Prop) (ls : List α) : FIELDS P ls ≠ [] := by
  rcases decomp P ls with h1 | ⟨x, d, y, rfl, hx, hd⟩
  · rw [FIELDS_noP P ls h1]; simp
  · rw [FIELDS_split P d y hd x hx]; simp

theorem TOKENS_noP {α : Type} (P : α → Prop) : ∀ (x : List α), (∀ z ∈ x, ¬ P z) →
    TOKENS P x = if x = [] then [] else [x]
  | [], _ => by simp [TOKENS]
  | h :: t, hx => by
    rw [TOKENS, SPLITP_noP P (h :: t) hx]
    simp [TOKENS]

theorem TOKENS_sep_cons {α : Type} (P : α → Prop) (d : α) (y : List α) (hd : P d) :
    TOKENS P (d :: y) = TOKENS P y := by
  rw [TOKENS]; simp [SPLITP, hd, TL]

theorem TOKENS_split {α : Type} (P : α → Prop) (d : α) (y : List α) (hd : P d) (x : List α)
    (hx : ∀ z ∈ x, ¬ P z) : TOKENS P (x ++ d :: y) = (if x = [] then [] else [x]) ++ TOKENS P y := by
  cases x with
  | nil => rw [List.nil_append, TOKENS_sep_cons P d y hd]; simp
  | cons h t =>
    rw [List.cons_append, TOKENS, ← List.cons_append, SPLITP_split P d y hd (h :: t) hx]
    simp [TOKENS_sep_cons P d y hd]

theorem TOKENS_append_sep {α : Type} (P : α → Prop) (c : α) (r : List α) (hc : P c) :
    ∀ (n : Nat) (a : List α), a.length ≤ n → TOKENS P (a ++ c :: r) = TOKENS P a ++ TOKENS P r := by
  intro n
  induction n with
  | zero =>
    intro a ha
    cases a with
    | nil =>
      rw [List.nil_append, TOKENS_sep_cons P c r hc, show TOKENS P ([] : List α) = [] by simp [TOKENS],
        List.nil_append]
    | cons _ _ => simp at ha
  | succ n ih =>
    intro a ha
    rcases decomp P a with h1 | ⟨x, d, y, rfl, hx, hd⟩
    · rw [TOKENS_split P c r hc a h1, TOKENS_noP P a h1]
    · rw [List.append_assoc, List.cons_append, TOKENS_split P d (y ++ c :: r) hd x hx,
        ih y (by simp at ha; omega), TOKENS_split P d y hd x hx, List.append_assoc]

theorem drop_len_succ {α : Type} (d : α) (y : List α) : ∀ (x : List α), List.drop (x.length + 1) (x ++ d :: y) = y
  | [] => rfl
  | _ :: x => by simp

theorem splitlines_noP (x : string) (hx : ∀ z ∈ x, ¬ (fun c => chr '\n' = c) z) :
    splitlines x = if x = [] then [] else [x] := by
  simp only [splitlines]
  rw [FIELDS_noP _ x hx]
  cases x <;> simp [LAST, NULL, FRONT]

theorem splitlines_split (d : char) (y : string) (hd : chr '\n' = d) (x : string)
    (hx : ∀ z ∈ x, ¬ (fun c => chr '\n' = c) z) : splitlines (x ++ d :: y) = x :: splitlines y := by
  simp only [splitlines]
  rw [FIELDS_split (fun c => chr '\n' = c) d y hd x hx]
  have hne := FIELDS_ne_nil (fun c => chr '\n' = c) y
  obtain ⟨a, l, e⟩ : ∃ a l, FIELDS (fun c => chr '\n' = c) y = a :: l := by
    cases h : FIELDS (fun c => chr '\n' = c) y with
    | nil => exact absurd h hne
    | cons a l => exact ⟨a, l, rfl⟩
  rw [e, LAST_cons_cons]
  by_cases hn : NULL (LAST (a :: l))
  · rw [if_pos hn, if_pos hn]; rfl
  · rw [if_neg hn, if_neg hn]

end Aux

namespace misc
open HOL

/- HOL4: Theorem LENGTH_FIELDS:
   ∀ls. LENGTH (FIELDS P ls) = LENGTH (FILTER P ls) + 1
  (HOL4 string$FIELDS is on strings: P : char -> bool) -/
theorem LENGTH_FIELDS (P : char → Prop) : ∀ (ls : string), LENGTH (FIELDS P ls) = LENGTH (FILTER P ls) + 1 := by
  have key : ∀ (n : Nat) (ls : string), ls.length ≤ n → LENGTH (FIELDS P ls) = LENGTH (FILTER P ls) + 1 := by
    intro n
    induction n with
    | zero =>
      intro ls h
      cases ls with
      | nil => simp [FIELDS, FILTER, LENGTH]
      | cons _ _ => simp at h
    | succ n ih =>
      intro ls h
      rcases Aux.decomp P ls with h1 | ⟨x, d, y, rfl, hx, hd⟩
      · have h1' : List.filter (fun z => decide (P z)) ls = [] := List.filter_eq_nil_iff.2 (by simpa using h1)
        rw [Aux.FIELDS_noP P ls h1]
        simp [Aux.FILTER_eq, h1', LENGTH]
      · rw [Aux.FIELDS_split P d y hd x hx]
        have := ih y (by simp at h; omega)
        have hx' : List.filter (fun z => decide (P z)) x = [] := List.filter_eq_nil_iff.2 (by simpa using hx)
        simp only [LENGTH, Aux.FILTER_eq] at this ⊢
        simp [List.filter_append, hx', hd, this]
  intro ls; exact key ls.length ls (Nat.le_refl _)

/- HOL4: Theorem FIELDS_NEQ_NIL[simp]:
   FIELDS P ls ≠ [] -/
theorem FIELDS_NEQ_NIL (P : char → Prop) (ls : string) : FIELDS P ls ≠ [] := Aux.FIELDS_ne_nil P ls

/- HOL4: Theorem FIELDS_next:
   ∀ls l1 l2.
   FIELDS P ls = l1::l2 ⇒
   LENGTH l1 < LENGTH ls ⇒
   FIELDS P (DROP (SUC (LENGTH l1)) ls) = l2 ∧
   (∃c. l1 ++ [c] ≼ ls ∧ P c) -/
theorem FIELDS_next (P : char → Prop) :
    ∀ (ls l1 : string) (l2 : List string),
      FIELDS P ls = l1 :: l2 →
      LENGTH l1 < LENGTH ls →
      FIELDS P (DROP (LENGTH l1 + 1) ls) = l2 ∧ (∃ c, isPREFIX (l1 ++ [c]) ls ∧ P c) := by
  intro ls l1 l2 h hlen
  rcases Aux.decomp P ls with h1 | ⟨x, d, y, rfl, hx, hd⟩
  · rw [Aux.FIELDS_noP P ls h1] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    simp [LENGTH] at hlen
  · rw [Aux.FIELDS_split P d y hd x hx] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    refine ⟨?_, d, ?_, hd⟩
    · show FIELDS P (List.drop (x.length + 1) (x ++ d :: y)) = FIELDS P y
      rw [Aux.drop_len_succ]
    · rw [Aux.isPREFIX_iff]; exact ⟨y, by simp⟩

/- HOL4: Theorem FIELDS_full:
   ∀P ls l1 l2.
   FIELDS P ls = l1::l2 ∧ LENGTH ls ≤ LENGTH l1 ⇒
   l1 = ls ∧ l2 = [] -/
theorem FIELDS_full :
    ∀ (P : char → Prop) (ls l1 : string) (l2 : List string),
      FIELDS P ls = l1 :: l2 ∧ LENGTH ls ≤ LENGTH l1 → l1 = ls ∧ l2 = [] := by
  rintro P ls l1 l2 ⟨h, hlen⟩
  rcases Aux.decomp P ls with h1 | ⟨x, d, y, rfl, hx, hd⟩
  · rw [Aux.FIELDS_noP P ls h1] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨rfl, rfl⟩
  · rw [Aux.FIELDS_split P d y hd x hx] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    simp only [LENGTH, List.length_append, List.length_cons] at hlen
    omega

/- HOL4: Theorem FLAT_MAP_TOKENS_FIELDS:
   ∀P' ls P.
    (∀x. P' x ⇒ P x) ⇒
     FLAT (MAP (TOKENS P) (FIELDS P' ls)) =
     TOKENS P ls -/
theorem FLAT_MAP_TOKENS_FIELDS :
    ∀ (P' : char → Prop) (ls : string) (P : char → Prop),
      (∀ x, P' x → P x) → FLAT (MAP (TOKENS P) (FIELDS P' ls)) = TOKENS P ls := by
  intro P' ls P hP
  have key : ∀ (n : Nat) (ls : string), ls.length ≤ n → FLAT (MAP (TOKENS P) (FIELDS P' ls)) = TOKENS P ls := by
    intro n
    induction n with
    | zero =>
      intro ls h
      cases ls with
      | nil => simp [FIELDS, TOKENS, FLAT, MAP]
      | cons _ _ => simp at h
    | succ n ih =>
      intro ls h
      rcases Aux.decomp P' ls with h1 | ⟨x, d, y, rfl, hx, hd⟩
      · rw [Aux.FIELDS_noP P' ls h1]; simp [FLAT, MAP]
      · rw [Aux.FIELDS_split P' d y hd x hx, Aux.TOKENS_append_sep P d y (hP d hd) x.length x (Nat.le_refl _)]
        show TOKENS P x ++ FLAT (MAP (TOKENS P) (FIELDS P' y)) = TOKENS P x ++ TOKENS P y
        rw [ih y (by simp at h; omega)]
  exact key ls.length ls (Nat.le_refl _)

/- HOL4: Theorem splitlines_next:
   splitlines ls = ln::lns ⇒
   splitlines (DROP (SUC (LENGTH ln)) ls) = lns ∧
   ln ≼ ls ∧ (LENGTH ln < LENGTH ls ⇒ ln ++ "\n" ≼ ls) -/
theorem splitlines_next (ls ln : string) (lns : List string) :
    splitlines ls = ln :: lns →
      splitlines (DROP (LENGTH ln + 1) ls) = lns ∧
      isPREFIX ln ls ∧ (LENGTH ln < LENGTH ls → isPREFIX (ln ++ lit "\n") ls) := by
  intro h
  rcases Aux.decomp (fun c => chr '\n' = c) ls with h1 | ⟨x, d, y, rfl, hx, hd⟩
  · rw [Aux.splitlines_noP ls h1] at h
    by_cases e : ls = []
    · rw [if_pos e] at h; cases h
    · rw [if_neg e] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      refine ⟨?_, ?_, ?_⟩
      · show splitlines (List.drop (ls.length + 1) ls) = []
        rw [List.drop_eq_nil_of_le (by omega), Aux.splitlines_noP [] (by simp)]
        simp
      · rw [Aux.isPREFIX_iff]; exact List.prefix_refl _
      · intro hl; exact absurd hl (Nat.lt_irrefl _)
  · rw [Aux.splitlines_split d y hd x hx] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    have hd' : chr '\n' = d := hd
    refine ⟨?_, ?_, ?_⟩
    · show splitlines (List.drop (x.length + 1) (x ++ d :: y)) = splitlines y
      rw [Aux.drop_len_succ]
    · rw [Aux.isPREFIX_iff]; exact List.prefix_append _ _
    · intro _
      rw [show lit "\n" = [chr '\n'] from rfl, Aux.isPREFIX_iff, hd']
      exact ⟨y, by simp⟩

/- HOL4: Theorem splitlines_nil[simp] (stored statement):
  splitlines "" = [] -/
theorem splitlines_nil : splitlines (lit "") = [] := by
  rw [show lit "" = ([] : string) from rfl, Aux.splitlines_noP [] (by simp)]
  simp

/- HOL4: Theorem splitlines_eq_nil[simp]:
   splitlines ls = [] ⇔ (ls = []) -/
theorem splitlines_eq_nil (ls : string) : splitlines ls = [] ↔ ls = [] := by
  constructor
  · intro h
    rcases Aux.decomp (fun c => chr '\n' = c) ls with h1 | ⟨x, d, y, rfl, hx, hd⟩
    · rw [Aux.splitlines_noP ls h1] at h
      by_cases e : ls = []
      · exact e
      · rw [if_neg e] at h; cases h
    · rw [Aux.splitlines_split d y hd x hx] at h; cases h
  · rintro rfl
    rw [Aux.splitlines_noP [] (by simp)]
    simp

/- HOL4: Theorem splitlines_CONS_FST_SPLITP:
   splitlines ls = ln::lns ⇒ FST (SPLITP ($= #"\n") ls) = ln -/
theorem splitlines_CONS_FST_SPLITP (ls ln : string) (lns : List string) :
    splitlines ls = ln :: lns → (SPLITP (fun c => chr '\n' = c) ls).1 = ln := by
  intro h
  rcases Aux.decomp (fun c => chr '\n' = c) ls with h1 | ⟨x, d, y, rfl, hx, hd⟩
  · rw [Aux.splitlines_noP ls h1] at h
    rw [Aux.SPLITP_noP _ ls h1]
    by_cases e : ls = []
    · rw [if_pos e] at h; cases h
    · rw [if_neg e] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rfl
  · rw [Aux.splitlines_split d y hd x hx] at h
    rw [Aux.SPLITP_split _ d y hd x hx]
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl

/- HOL4: Theorem irreflexive_inv_image:
   !R f. irreflexive R ==> irreflexive (inv_image R f) -/
theorem irreflexive_inv_image {α β : Type} :
    ∀ (R : α → α → Prop) (f : β → α), irreflexive R → irreflexive (inv_image R f) := by
  intro R f h x; exact h (f x)

/- HOL4: Theorem trichotomous_inv_image:
   !R f. trichotomous R /\ (INJ f UNIV UNIV) ==> trichotomous (inv_image R f) -/
theorem trichotomous_inv_image {α β : Type} :
    ∀ (R : α → α → Prop) (f : β → α), trichotomous R ∧ INJ f UNIV UNIV → trichotomous (inv_image R f) := by
  intro R f ⟨ht, hi⟩ a b
  rcases ht (f a) (f b) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (hi.2 a b trivial trivial h))

/- HOL4: Theorem MEM_REPLICATE_IMP:
   MEM x (REPLICATE n y) ==> x = y -/
theorem MEM_REPLICATE_IMP {α : Type} (x : α) (n : Nat) (y : α) : MEM x (REPLICATE n y) → x = y := by
  intro h; exact ((MEM_REPLICATE_EQ n x y).1 h).1

/- HOL4: Theorem plus_0_I[simp]:
   $+ 0n = I -/
theorem plus_0_I : (fun m : Nat => 0 + m) = I := by
  funext m; show 0 + m = m; omega

/- HOL4: Theorem SUM_COUNT_LIST (stored statement):
  SUM (COUNT_LIST n) = n * (n − 1) DIV 2 -/
theorem SUM_COUNT_LIST (n : Nat) : SUM (COUNT_LIST n) = n * (n - 1) / 2 := by
  have := SUM_MAP_COUNT_LIST n 0
  have e : MAP (fun m : Nat => 0 + m) (COUNT_LIST n) = COUNT_LIST n := by
    simp only [MAP, Nat.zero_add, List.map_id']
  rw [e] at this; rw [this, Nat.mul_zero, Nat.zero_add]

/- HOL4: Theorem OPTION_MAP_I[simp]:
   OPTION_MAP I x = x -/
theorem OPTION_MAP_I {α : Type} (x : Option α) : OPTION_MAP I x = x := by
  cases x <;> rfl

/- HOL4: Theorem OPTION_MAP_INJ:
   (∀x y. f x = f y ⇒ x = y)
   ⇒ ∀o1 o2.
     OPTION_MAP f o1 = OPTION_MAP f o2 ⇒ o1 = o2 -/
theorem OPTION_MAP_INJ {α β : Type} (f : α → β) :
    (∀ x y, f x = f y → x = y) → ∀ (o1 o2 : Option α), OPTION_MAP f o1 = OPTION_MAP f o2 → o1 = o2 := by
  intro hf o1 o2 h
  cases o1 with
  | none => cases o2 with
    | none => rfl
    | some _ => simp [OPTION_MAP] at h
  | some a => cases o2 with
    | none => simp [OPTION_MAP] at h
    | some b => simp only [OPTION_MAP, Option.some.injEq] at h; rw [hf a b h]

end misc

namespace Aux
open HOL misc sptree

theorem INJ_UPDATE_aux {α β : Type} (f : α → β) (s : set α) (t : set β) (x : α) (y : β) :
    INJ f s t ∧ x ∉ s ∧ y ∉ t → INJ (UPDATE x y f) (INSERT x s) (INSERT y t) := by
  intro ⟨⟨hmap, hinj⟩, hx, hy⟩
  refine ⟨fun z hz => ?_, fun a b ha hb he => ?_⟩
  · simp only [INSERT, UPDATE] at hz ⊢
    by_cases hxz : x = z
    · rw [if_pos hxz]; exact Or.inl rfl
    · rw [if_neg hxz]; rcases hz with rfl | hz
      · exact absurd rfl hxz
      · exact Or.inr (hmap z hz)
  · simp only [INSERT, UPDATE] at ha hb he
    by_cases hxa : x = a <;> by_cases hxb : x = b
    · rw [← hxa, ← hxb]
    · rw [if_pos hxa, if_neg hxb] at he
      rcases hb with rfl | hb
      · exact absurd rfl hxb
      · exact absurd (show t y by rw [he]; exact hmap b hb) hy
    · rw [if_neg hxa, if_pos hxb] at he
      rcases ha with rfl | ha
      · exact absurd rfl hxa
      · exact absurd (show t y by rw [← he]; exact hmap a ha) hy
    · rw [if_neg hxa, if_neg hxb] at he
      rcases ha with rfl | ha
      · exact absurd rfl hxa
      · rcases hb with rfl | hb
        · exact absurd rfl hxb
        · exact hinj a b ha hb he

theorem lookup_zero_center {α : Type} (t : spt α) : sptree.lookup 0 t = spt_center t := by
  cases t <;> simp [lookup_LN, lookup_LS_zero, lookup_BN_zero, lookup_BS_zero, spt_center]

theorem lookup_even_left {α : Type} (t : spt α) (j : Nat) :
    sptree.lookup (2 * j + 2) t = sptree.lookup j (spt_left t) := by
  cases t <;> simp only [lookup_LN, lookup_LS_even, lookup_BN_even, lookup_BS_even, spt_left]

theorem lookup_odd_right {α : Type} (t : spt α) (j : Nat) :
    sptree.lookup (2 * j + 1) t = sptree.lookup j (spt_right t) := by
  cases t <;> simp only [lookup_LN, lookup_LS_odd, lookup_BN_odd, lookup_BS_odd, spt_right]

theorem subspt_lookup {α : Type} : ∀ (t1 t2 : spt α) (k : Nat) (v : α),
    subspt t1 t2 → sptree.lookup k t1 = some v → sptree.lookup k t2 = some v
  | LN, _, k, v, _, h => by rw [lookup_LN] at h; cases h
  | LS x, t2, k, v, hs, h => by
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [lookup_LS_zero] at h; rw [lookup_zero_center]; simp only [subspt] at hs; rw [hs, h]
    · rw [lookup_LS_odd] at h; cases h
    · rw [lookup_LS_even] at h; cases h
  | BN a b, t2, k, v, hs, h => by
    simp only [subspt] at hs
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [lookup_BN_zero] at h; cases h
    · rw [lookup_BN_odd] at h; rw [lookup_odd_right]; exact subspt_lookup b _ j v hs.2 h
    · rw [lookup_BN_even] at h; rw [lookup_even_left]; exact subspt_lookup a _ j v hs.1 h
  | BS a x b, t2, k, v, hs, h => by
    simp only [subspt] at hs
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [lookup_BS_zero] at h; rw [lookup_zero_center, hs.1, h]
    · rw [lookup_BS_odd] at h; rw [lookup_odd_right]; exact subspt_lookup b _ j v hs.2.2 h
    · rw [lookup_BS_even] at h; rw [lookup_even_left]; exact subspt_lookup a _ j v hs.2.1 h

theorem ALOOKUP_reverse_distinct {α β : Type} (ls : List (α × β)) (x : α)
    (hd : ALL_DISTINCT (MAP Prod.fst ls)) : ALOOKUP ls.reverse x = ALOOKUP ls x := by
  have hd' : ALL_DISTINCT (MAP Prod.fst ls.reverse) := by
    rw [ALL_DISTINCT_iff] at hd ⊢; simp only [MAP, List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.2 hd
  apply Option.ext; intro v
  rw [← MEM_ALOOKUP _ _ _ hd, ← MEM_ALOOKUP _ _ _ hd']
  simp [MEM]

theorem n2w_succ_add {α : Type} (b : word α) (i : Nat) : b + n2w (i + 1) = b + 1 + n2w i := by
  simp only [n2w]
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat _ i), ← BitVec.add_assoc]
  rfl

theorem FUNPOW_succ' {α : Type} (f : α → α) : ∀ (n : Nat) (y : α), FUNPOW f (n + 1) y = f (FUNPOW f n y)
  | 0, _ => rfl
  | n + 1, y => by
    show FUNPOW f (n + 1) (f y) = f (FUNPOW f (n + 1) y)
    rw [FUNPOW_succ' f n (f y)]; rfl

theorem n2w_add' {α : Type} (a : word α) (i j : Nat) : a + n2w i + n2w j = a + n2w (i + j) := by
  simp only [n2w]; rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem n2w_zero' {α : Type} (a : word α) : a + n2w 0 = a := by simp [n2w]

theorem w2n_add_n2w {α : Type} (a : word α) (k : Nat) (h : w2n a + k < dimword α) :
    w2n (a + n2w k) = w2n a + k := by
  simp only [w2n, n2w, dimword] at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ dimindex α by omega),
    Nat.mod_eq_of_lt h]

theorem w2n_add_one {α : Type} (a : word α) (h : w2n a + 1 < dimword α) : w2n (a + 1) = w2n a + 1 :=
  w2n_add_n2w a 1 h

theorem add_n2w_inj {α : Type} (a : word α) (i j : Nat) (hi : i < dimword α) (hj : j < dimword α)
    (h : a + n2w i = a + n2w j) : i = j := by
  have h2 : (n2w i : word α) = n2w j := (BitVec.add_right_inj a).1 h
  have h3 := congrArg BitVec.toNat h2
  simp only [n2w, BitVec.toNat_ofNat, dimword] at h3 hi hj
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3

end Aux

namespace misc
open HOL

/- HOL4: Theorem the_OPTION_MAP:
     !f d opt.
    f d = d ==>
    the d (OPTION_MAP f opt) = f (the d opt) -/
theorem the_OPTION_MAP {α : Type} :
    ∀ (f : α → α) (d : α) (opt : Option α), f d = d → the d (OPTION_MAP f opt) = f (the d opt) := by
  intro f d opt h
  cases opt with
  | none => exact h.symm
  | some x => rfl

/- HOL4: Theorem TAKE_FLAT_REPLICATE_LEQ:
   ∀j k ls len.
    len = LENGTH ls ∧ k ≤ j ⇒
    TAKE (k * len) (FLAT (REPLICATE j ls)) = FLAT (REPLICATE k ls) -/
theorem TAKE_FLAT_REPLICATE_LEQ {α : Type} :
    ∀ (j k : Nat) (ls : List α) (len : Nat),
      len = LENGTH ls ∧ k ≤ j → TAKE (k * len) (FLAT (REPLICATE j ls)) = FLAT (REPLICATE k ls) := by
  intro j k ls len ⟨hl, hk⟩
  subst hl
  induction k generalizing j with
  | zero => simp [REPLICATE, FLAT]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [REPLICATE, FLAT, TAKE, LENGTH] at ih ⊢
      rw [List.take_append, List.take_of_length_le (by rw [Nat.add_one_mul]; omega),
        show (k + 1) * ls.length - ls.length = k * ls.length by rw [Nat.add_one_mul]; omega]
      rw [ih j (by omega)]

/- HOL4: Theorem MOD_2EXP_0_EVEN:
   ∀x y. 0 < x ∧ MOD_2EXP x y = 0 ⇒ EVEN y -/
theorem MOD_2EXP_0_EVEN : ∀ (x y : Nat), 0 < x ∧ MOD_2EXP x y = 0 → EVEN y := by
  intro x y ⟨hx, h⟩
  rw [Aux.EVEN_iff]
  simp only [MOD_2EXP] at h
  have hd : 2 ∣ 2 ^ x := by
    cases x with
    | zero => omega
    | succ x => exact ⟨2 ^ x, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  rw [← Nat.mod_mod_of_dvd y hd, h]

/- HOL4: Theorem ADD_MOD_EQ_LEMMA:
   k MOD d = 0 /\ n < d ==> (k + n) MOD d = n -/
theorem ADD_MOD_EQ_LEMMA (k d n : Nat) : k % d = 0 ∧ n < d → (k + n) % d = n := by
  intro ⟨hk, hn⟩
  have h1 := Nat.div_add_mod k d
  rw [hk, Nat.add_zero] at h1
  rw [← h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hn]

/- HOL4: Theorem BIJ_UPDATE:
   !f s t x y. BIJ f s t /\ ~(x IN s) /\ ~(y IN t) ==>
    BIJ ((x =+ y) f) (x INSERT s) (y INSERT t) -/
theorem BIJ_UPDATE {α β : Type} :
    ∀ (f : α → β) (s : set α) (t : set β) (x : α) (y : β),
      BIJ f s t ∧ x ∉ s ∧ y ∉ t → BIJ (UPDATE x y f) (INSERT x s) (INSERT y t) := by
  intro f s t x y ⟨⟨hi, hs⟩, hx, hy⟩
  have hI := Aux.INJ_UPDATE_aux f s t x y ⟨hi, hx, hy⟩
  refine ⟨hI, ⟨hI.1, fun w hw => ?_⟩⟩
  simp only [INSERT] at hw
  rcases hw with rfl | hw
  · exact ⟨x, Or.inl rfl, by simp [UPDATE]⟩
  · obtain ⟨z, hz, rfl⟩ := hs.2 w hw
    have hxz : x ≠ z := fun e => hx (e ▸ hz)
    exact ⟨z, Or.inr hz, by simp [UPDATE, hxz]⟩

/- HOL4: Theorem INJ_UPDATE:
   INJ f s t /\ ~(x IN s) /\ ~(y IN t) ==>
    INJ ((x =+ y) f) (x INSERT s) (y INSERT t) -/
theorem INJ_UPDATE {α β : Type} (f : α → β) (s : set α) (t : set β) (x : α) (y : β) :
    INJ f s t ∧ x ∉ s ∧ y ∉ t → INJ (UPDATE x y f) (INSERT x s) (INSERT y t) :=
  Aux.INJ_UPDATE_aux f s t x y

/- HOL4: Theorem subspt_domain_SUBSET:
   subspt t1 t2 ==> domain t1 SUBSET domain t2 -/
theorem subspt_domain_SUBSET {α : Type} (t1 t2 : spt α) :
    sptree.subspt t1 t2 → SUBSET (sptree.domain t1) (sptree.domain t2) := by
  intro hs k hk
  rw [Aux.domain_iff] at hk ⊢
  obtain ⟨v, hv⟩ := hk
  exact ⟨v, Aux.subspt_lookup t1 t2 k v hs hv⟩

/- HOL4: Theorem SPLITP_TAKE_DROP:
  !P i l. EVERY ($~ ∘ P) (TAKE i l) ==>
  P (EL i l) ==>
  SPLITP P l = (TAKE i l, DROP i l) -/
theorem SPLITP_TAKE_DROP {α : Type} [Nonempty α] :
    ∀ (P : α → Prop) (i : Nat) (l : List α),
      EVERY (Not ∘ P) (TAKE i l) → P (EL i l) → SPLITP P l = (TAKE i l, DROP i l) := by
  intro P i l
  induction l generalizing i with
  | nil => intro _ _; simp [SPLITP]
  | cons x l ih =>
    intro he hp
    cases i with
    | zero => rw [Aux.EL_zero] at hp; simp [SPLITP, hp]
    | succ k =>
      simp only [TAKE, List.take_succ_cons, EVERY, Function.comp_apply] at he
      rw [Aux.EL_succ] at hp
      have := ih k he.2 hp
      simp only [TAKE, DROP] at this
      simp only [SPLITP, if_neg he.1, this, TAKE, DROP, List.take_succ_cons, List.drop_succ_cons]

/- HOL4: Theorem TAKE_DROP_SUBLIST:
   ll ≼ (DROP n ls) ∧ n < LENGTH ls ∧ (nlll = n + LENGTH ll) ⇒
   (TAKE n ls ++ ll ++ DROP nlll ls = ls) -/
theorem TAKE_DROP_SUBLIST {α : Type} (ll ls : List α) (n nlll : Nat) :
    isPREFIX ll (DROP n ls) ∧ n < LENGTH ls ∧ nlll = n + LENGTH ll → TAKE n ls ++ ll ++ DROP nlll ls = ls := by
  intro ⟨hp, _, hn⟩
  subst hn
  rw [Aux.isPREFIX_iff] at hp
  obtain ⟨t, ht⟩ := hp
  simp only [TAKE, DROP, LENGTH] at ht ⊢
  have : ls.drop (n + ll.length) = t := by
    rw [← List.drop_drop, ← ht, List.drop_left]
  rw [this, List.append_assoc, ht, List.take_append_drop]

/- HOL4: Theorem OPTION_CHOICE_EQUALS_OPTION:
   !(x:'a option) y z. (OPTION_CHOICE x y = SOME z) <=>
                       ((x = SOME z) \/ ((x = NONE) /\ (y = SOME z))) -/
theorem OPTION_CHOICE_EQUALS_OPTION {α : Type} :
    ∀ (x : Option α) (y : Option α) (z : α),
      OPTION_CHOICE x y = some z ↔ (x = some z ∨ (x = none ∧ y = some z)) := by
  intro x y z
  cases x <;> simp [OPTION_CHOICE]

/- HOL4: Theorem option_eq_some (stored statement):
  ((OPTION_IGNORE_BIND m1 m2 = NONE ⇔ m1 = NONE ∨ m2 = NONE) ∧
   (OPTION_IGNORE_BIND m1 m2 = SOME y ⇔ ∃x. m1 = SOME x ∧ m2 = SOME y)) ∧
  ((OPTION_BIND p f = NONE ⇔ p = NONE ∨ ∃x. p = SOME x ∧ f x = NONE) ∧
   (OPTION_BIND p f = SOME y ⇔ ∃x. p = SOME x ∧ f x = SOME y)) ∧
  ∀x y z. OPTION_CHOICE x y = SOME z ⇔ x = SOME z ∨ x = NONE ∧ y = SOME z
  (types: m1, p : 'a option; m2 : 'b option; y : 'b; f : 'a -> 'b option; x y : 'a option in the last conjunct) -/
theorem option_eq_some {α β : Type} (m1 : Option α) (m2 : Option β) (y : β) (p : Option α)
    (f : α → Option β) :
    ((OPTION_IGNORE_BIND m1 m2 = none ↔ m1 = none ∨ m2 = none) ∧
     (OPTION_IGNORE_BIND m1 m2 = some y ↔ ∃ x, m1 = some x ∧ m2 = some y)) ∧
    ((OPTION_BIND p f = none ↔ p = none ∨ ∃ x, p = some x ∧ f x = none) ∧
     (OPTION_BIND p f = some y ↔ ∃ x, p = some x ∧ f x = some y)) ∧
    ∀ (x y : Option α) (z : α), OPTION_CHOICE x y = some z ↔ x = some z ∨ (x = none ∧ y = some z) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · cases m1 <;> simp [OPTION_IGNORE_BIND, OPTION_BIND]
  · cases m1 <;> simp [OPTION_IGNORE_BIND, OPTION_BIND]
  · cases p <;> simp [OPTION_BIND]
  · cases p <;> simp [OPTION_BIND]
  · intro x y z; exact OPTION_CHOICE_EQUALS_OPTION x y z

/- HOL4: Theorem ALL_DISTINCT_alist_to_fmap_REVERSE:
   ALL_DISTINCT (MAP FST ls) ⇒ alist_to_fmap (REVERSE ls) = alist_to_fmap ls -/
theorem ALL_DISTINCT_alist_to_fmap_REVERSE {α β : Type} (ls : List (α × β)) :
    ALL_DISTINCT (MAP Prod.fst ls) → alist_to_fmap (REVERSE ls) = alist_to_fmap ls := by
  intro hd
  apply Aux.fmap_ext; intro x
  rw [Aux.look_alist_to_fmap, Aux.look_alist_to_fmap]
  exact Aux.ALOOKUP_reverse_distinct ls x hd

/- HOL4: Theorem FUPDATE_LIST_alist_to_fmap:
 ∀ls fm. fm |++ ls = alist_to_fmap (REVERSE ls) ⊌ fm -/
theorem FUPDATE_LIST_alist_to_fmap {α β : Type} :
    ∀ (ls : List (α × β)) (fm : fmap α β), FUPDATE_LIST fm ls = FUNION (alist_to_fmap (REVERSE ls)) fm := by
  intro ls fm
  apply Aux.fmap_ext; intro x
  rw [Aux.look_FUPDATE_LIST, Aux.look_FUNION, Aux.look_alist_to_fmap]

/- HOL4: Theorem DISTINCT_FUPDATE_LIST_UNION:
   ALL_DISTINCT (MAP FST ls) /\
   DISJOINT (FDOM f) (set(MAP FST ls)) ==>
   f |++ ls = FUNION f (alist_to_fmap ls) -/
theorem DISTINCT_FUPDATE_LIST_UNION {α β : Type} (ls : List (α × β)) (f : fmap α β) :
    ALL_DISTINCT (MAP Prod.fst ls) ∧ DISJOINT (FDOM f) (LIST_TO_SET (MAP Prod.fst ls)) →
      FUPDATE_LIST f ls = FUNION f (alist_to_fmap ls) := by
  intro ⟨hd, hdis⟩
  apply Aux.fmap_ext; intro x
  rw [Aux.look_FUPDATE_LIST, Aux.look_FUNION, Aux.look_alist_to_fmap, Aux.ALOOKUP_reverse_distinct _ _ hd]
  rw [Aux.DISJOINT_iff] at hdis
  cases hf : f.look x with
  | none => simp
  | some w =>
    have : ALOOKUP ls x = none := by
      rw [Aux.ALOOKUP_none_iff]; intro hm
      exact hdis x ⟨(Aux.FDOM_iff _ _).2 ⟨w, hf⟩, hm⟩
    rw [this]; rfl

/- HOL4: Theorem fevery_to_drestrict:
 !P m s.
  FEVERY P m ⇒ FEVERY P (DRESTRICT m s) -/
theorem fevery_to_drestrict {α β : Type} [Nonempty β] :
    ∀ (P : α × β → Prop) (m : fmap α β) (s : set α), FEVERY P m → FEVERY P (DRESTRICT m s) := by
  intro P m s h x hx
  rw [Aux.FDOM_iff, Aux.look_DRESTRICT] at hx
  obtain ⟨v, hv⟩ := hx
  by_cases hs : s x
  · rw [if_pos hs] at hv
    have := h x ((Aux.FDOM_iff _ _).2 ⟨v, hv⟩)
    rw [Aux.FAPPLY_of_look _ _ _ hv] at this
    have e : FAPPLY (DRESTRICT m s) x = v :=
      Aux.FAPPLY_of_look _ _ _ (by rw [Aux.look_DRESTRICT, if_pos hs, hv])
    rw [e]; exact this
  · rw [if_neg hs] at hv; cases hv

/- HOL4: Theorem SUM_MAP_K:
   ∀f ls c. (∀x. f x = c) ⇒ SUM (MAP f ls) = LENGTH ls * c -/
theorem SUM_MAP_K {α : Type} :
    ∀ (f : α → Nat) (ls : List α) (c : Nat), (∀ x, f x = c) → SUM (MAP f ls) = LENGTH ls * c := by
  intro f ls c h
  rw [Aux.SUM_eq]
  induction ls with
  | nil => simp
  | cons x ls ih =>
    simp only [MAP, List.map_cons, List.sum_cons, LENGTH, List.length_cons] at ih ⊢
    rw [ih, h x, Nat.add_one_mul]; omega

/- HOL4: Theorem TOKENS_unchanged:
  EVERY ($~ o P) ls ==> TOKENS P ls = if NULL ls then [] else [ls]
  (HOL4 string$TOKENS is on strings: P : char -> bool) -/
theorem TOKENS_unchanged (P : char → Prop) (ls : string) :
    EVERY (Not ∘ P) ls → TOKENS P ls = if NULL ls then [] else [ls] := by
  intro he
  have hs : ∀ l : List char, EVERY (Not ∘ P) l → SPLITP P l = (l, []) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h; simp only [EVERY, Function.comp_apply] at h
      simp only [SPLITP, if_neg h.1, ih h.2]
  cases ls with
  | nil => simp [TOKENS, NULL]
  | cons x l =>
    simp only [TOKENS, hs _ he]
    simp [NULL]

/- HOL4: Theorem insert_atI_NIL:
   ∀n l.insert_atI [] n l = l -/
theorem insert_atI_NIL {α : Type} : ∀ (n : Nat) (l : List α), insert_atI [] n l = l := by
  intro n l; simp [insert_atI, TAKE, DROP, LENGTH]

/- HOL4: Theorem insert_atI_CONS:
   ∀n l h t.
     n + LENGTH t < LENGTH l ==>
     insert_atI (h::t) n l = LUPDATE h n (insert_atI t (n + 1) l) -/
theorem insert_atI_CONS {α : Type} :
    ∀ (n : Nat) (l : List α) (h : α) (t : List α),
      n + LENGTH t < LENGTH l → insert_atI (h :: t) n l = LUPDATE h n (insert_atI t (n + 1) l) := by
  intro n l h t hlen
  simp only [insert_atI, TAKE, DROP, LENGTH, List.length_cons] at hlen ⊢
  rw [Aux.LUPDATE_eq]
  have hn : n < l.length := by omega
  have hlt : (l.take n).length = n := by simp; omega
  have e : n + (t.length + 1) = n + 1 + t.length := by omega
  rw [List.take_succ_eq_append_getElem hn, e]
  simp only [List.append_assoc, List.cons_append]
  rw [List.set_append, if_neg (by omega), hlt, Nat.sub_self, List.set_cons_zero, List.nil_append]

/- HOL4: Theorem LENGTH_insert_atI:
   p + LENGTH l1 <= LENGTH l2 ⇒ LENGTH (insert_atI l1 p l2) = LENGTH l2 -/
theorem LENGTH_insert_atI {α : Type} (p : Nat) (l1 l2 : List α) :
    p + LENGTH l1 ≤ LENGTH l2 → LENGTH (insert_atI l1 p l2) = LENGTH l2 := by
  intro h
  simp only [insert_atI, LENGTH, TAKE, DROP, List.length_append, List.length_take, List.length_drop] at h ⊢
  omega

/- HOL4: Theorem insert_atI_end:
   insert_atI l1 (LENGTH l2) l2 = l2 ++ l1 -/
theorem insert_atI_end {α : Type} (l1 l2 : List α) : insert_atI l1 (LENGTH l2) l2 = l2 ++ l1 := by
  simp only [insert_atI, TAKE, DROP, LENGTH]
  rw [List.take_of_length_le (Nat.le_refl _), List.drop_eq_nil_of_le (by omega), List.append_nil]

/- HOL4: Theorem insert_atI_insert_atI:
   pos2 = pos1 + LENGTH c1 ==>
    insert_atI c2 pos2 (insert_atI c1 pos1 l) = insert_atI (c1 ++ c2) pos1 l -/
theorem insert_atI_insert_atI {α : Type} (pos1 pos2 : Nat) (c1 c2 l : List α) :
    pos2 = pos1 + LENGTH c1 → insert_atI c2 pos2 (insert_atI c1 pos1 l) = insert_atI (c1 ++ c2) pos1 l := by
  intro h
  subst h
  simp only [insert_atI, TAKE, DROP, LENGTH, List.length_append]
  by_cases hp : pos1 ≤ l.length
  · have h1 : (List.take pos1 l ++ c1).length = pos1 + c1.length := by simp; omega
    have h2 : List.drop (pos1 + c1.length + c2.length) (List.take pos1 l ++ c1) = [] :=
      List.drop_eq_nil_of_le (by rw [h1]; omega)
    rw [List.take_left' h1, List.drop_append, h2, h1, Nat.add_sub_cancel_left, List.drop_drop]
    simp only [List.nil_append, List.append_assoc, Nat.add_assoc]
  · have e1 : List.take pos1 l = l := List.take_of_length_le (by omega)
    have e2 : ∀ k, List.drop (pos1 + k) l = [] := fun k => List.drop_eq_nil_of_le (by omega)
    rw [e1, e2, e2]
    have e3 : List.take (pos1 + c1.length) (l ++ c1 ++ []) = l ++ c1 ++ [] :=
      List.take_of_length_le (by simp; omega)
    have e4 : List.drop (pos1 + c1.length + c2.length) (l ++ c1 ++ []) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [e3, e4]
    simp

/- HOL4: Theorem LESS_EQ_LENGTH:
   !xs k. k <= LENGTH xs ==> ?ys1 ys2. (xs = ys1 ++ ys2) /\ (LENGTH ys1 = k) -/
theorem LESS_EQ_LENGTH {α : Type} :
    ∀ (xs : List α) (k : Nat), k ≤ LENGTH xs → ∃ ys1 ys2, xs = ys1 ++ ys2 ∧ LENGTH ys1 = k := by
  intro xs k h
  exact ⟨xs.take k, xs.drop k, (List.take_append_drop k xs).symm,
    by simp only [LENGTH, List.length_take] at h ⊢; omega⟩

/- HOL4: Theorem LESS_LENGTH:
   !xs k. k < LENGTH xs ==>
           ?ys1 y ys2. (xs = ys1 ++ y::ys2) /\ (LENGTH ys1 = k) -/
theorem LESS_LENGTH {α : Type} :
    ∀ (xs : List α) (k : Nat), k < LENGTH xs → ∃ ys1 y ys2, xs = ys1 ++ y :: ys2 ∧ LENGTH ys1 = k := by
  intro xs k h
  simp only [LENGTH] at h
  refine ⟨xs.take k, xs[k], xs.drop (k + 1), ?_, by simp only [LENGTH, List.length_take]; omega⟩
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

/- HOL4: Theorem IN_EVEN (stored statement):
  x ∈ EVEN ⇔ EVEN x -/
theorem IN_EVEN (x : Nat) : IN x EVEN ↔ EVEN x := Iff.rfl

/- HOL4: Theorem FOLDL_OPTION_CHOICE_EQ_SOME_IMP_MEM:
   FOLDL OPTION_CHOICE x ls = SOME y ⇒ MEM (SOME y) (x::ls) -/
theorem FOLDL_OPTION_CHOICE_EQ_SOME_IMP_MEM {α : Type} (x : Option α) (ls : List (Option α)) (y : α) :
    FOLDL OPTION_CHOICE x ls = some y → MEM (some y) (x :: ls) := by
  induction ls generalizing x with
  | nil => intro h; simp only [FOLDL, List.foldl_nil] at h; subst h; simp
  | cons z ls ih =>
    intro h
    simp only [FOLDL, List.foldl_cons] at h
    have := ih (OPTION_CHOICE x z) h
    simp only [MEM, List.mem_cons] at this ⊢
    rcases this with h1 | h1
    · cases x with
      | none => simp only [OPTION_CHOICE] at h1; exact Or.inr (Or.inl h1)
      | some a => simp only [OPTION_CHOICE] at h1; exact Or.inl h1
    · exact Or.inr (Or.inr h1)

/- HOL4: Theorem BAG_ALL_DISTINCT_FOLDR_BAG_UNION:
   ∀ls b0.
   BAG_ALL_DISTINCT (FOLDR BAG_UNION b0 ls) ⇔
   BAG_ALL_DISTINCT b0 ∧
   (∀n. n < LENGTH ls ⇒
        BAG_DISJOINT (EL n ls) b0 ∧ BAG_ALL_DISTINCT (EL n ls) ∧
        (∀m. m < n ⇒ BAG_DISJOINT (EL n ls) (EL m ls)))
  (`[Nonempty (bag α)]` is needed by `EL`; it always holds) -/
theorem BAG_ALL_DISTINCT_FOLDR_BAG_UNION {α : Type} [Nonempty (bag α)] :
    ∀ (ls : List (bag α)) (b0 : bag α),
      BAG_ALL_DISTINCT (FOLDR BAG_UNION b0 ls) ↔
        BAG_ALL_DISTINCT b0 ∧
        (∀ n, n < LENGTH ls →
          BAG_DISJOINT (EL n ls) b0 ∧ BAG_ALL_DISTINCT (EL n ls) ∧
          (∀ m, m < n → BAG_DISJOINT (EL n ls) (EL m ls))) := by
  intro ls b0
  have disj_iff : ∀ a b : bag α, BAG_DISJOINT a b ↔ ∀ e, a e = 0 ∨ b e = 0 := by
    intro a b
    unfold BAG_DISJOINT DISJOINT
    constructor
    · intro h e
      have h2 : ¬ INTER (fun x => BAG_IN x a) (fun x => BAG_IN x b) e := by rw [h]; exact id
      simp only [INTER, BAG_IN] at h2
      omega
    · intro h
      apply Aux.set_ext
      intro e
      simp only [INTER, EMPTY, BAG_IN, iff_false]
      have := h e
      omega
  have AD_union : ∀ a b : bag α, BAG_ALL_DISTINCT (BAG_UNION a b) ↔
      BAG_ALL_DISTINCT a ∧ BAG_ALL_DISTINCT b ∧ BAG_DISJOINT a b := by
    intro a b
    simp only [BAG_ALL_DISTINCT, BAG_UNION, disj_iff]
    constructor
    · intro h
      exact ⟨fun e => by have := h e; omega, fun e => by have := h e; omega, fun e => by have := h e; omega⟩
    · rintro ⟨h1, h2, h3⟩ e; have := h1 e; have := h2 e; have := h3 e; omega
  have disj_union : ∀ a b c : bag α, BAG_DISJOINT a (BAG_UNION b c) ↔ BAG_DISJOINT a b ∧ BAG_DISJOINT a c := by
    intro a b c
    simp only [BAG_UNION, disj_iff]
    constructor
    · intro h; exact ⟨fun e => by have := h e; omega, fun e => by have := h e; omega⟩
    · rintro ⟨h1, h2⟩ e; have := h1 e; have := h2 e; omega
  have disj_comm : ∀ a b : bag α, BAG_DISJOINT a b ↔ BAG_DISJOINT b a := by
    intro a b; simp only [disj_iff]
    exact ⟨fun h e => (h e).symm, fun h e => (h e).symm⟩
  have disj_foldr : ∀ (a : bag α) (t : List (bag α)), BAG_DISJOINT a (FOLDR BAG_UNION b0 t) ↔
      BAG_DISJOINT a b0 ∧ ∀ m, m < LENGTH t → BAG_DISJOINT a (EL m t) := by
    intro a t
    induction t with
    | nil => simp [FOLDR, LENGTH]
    | cons hd t ih =>
      show BAG_DISJOINT a (BAG_UNION hd (FOLDR BAG_UNION b0 t)) ↔ _
      rw [disj_union, ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h2, fun m hm => ?_⟩
        cases m with
        | zero => rw [Aux.EL_zero]; exact h1
        | succ m => rw [Aux.EL_succ]; exact h3 m (by simp only [LENGTH, List.length_cons] at hm ⊢; omega)
      · rintro ⟨h2, hall⟩
        refine ⟨?_, h2, fun m hm => ?_⟩
        · have := hall 0 (by simp [LENGTH]); rwa [Aux.EL_zero] at this
        · have := hall (m + 1) (by simp only [LENGTH, List.length_cons] at hm ⊢; omega)
          rwa [Aux.EL_succ] at this
  induction ls with
  | nil => simp [FOLDR, LENGTH]
  | cons hd t ih =>
    show BAG_ALL_DISTINCT (BAG_UNION hd (FOLDR BAG_UNION b0 t)) ↔ _
    have ih' : BAG_ALL_DISTINCT (FOLDR BAG_UNION b0 t) ↔ _ := ih
    rw [AD_union, ih', disj_foldr]
    constructor
    · rintro ⟨hh, ⟨hb0, ht⟩, hdb0, hdt⟩
      refine ⟨hb0, fun n hn => ?_⟩
      cases n with
      | zero => rw [Aux.EL_zero]; exact ⟨hdb0, hh, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
      | succ k =>
        rw [Aux.EL_succ]
        have hk : k < LENGTH t := by simp only [LENGTH, List.length_cons] at hn ⊢; omega
        obtain ⟨a1, a2, a3⟩ := ht k hk
        refine ⟨a1, a2, fun m hm => ?_⟩
        cases m with
        | zero => rw [Aux.EL_zero]; exact (disj_comm _ _).1 (hdt k hk)
        | succ j => rw [Aux.EL_succ]; exact a3 j (by omega)
    · rintro ⟨hb0, hall⟩
      have h0 := hall 0 (by simp [LENGTH])
      rw [Aux.EL_zero] at h0
      refine ⟨h0.2.1, ⟨hb0, fun k hk => ?_⟩, h0.1, fun m hm => ?_⟩
      · have hk1 := hall (k + 1) (by simp only [LENGTH, List.length_cons] at hk ⊢; omega)
        rw [Aux.EL_succ] at hk1
        refine ⟨hk1.1, hk1.2.1, fun m hm => ?_⟩
        have := hk1.2.2 (m + 1) (by omega)
        rwa [Aux.EL_succ] at this
      · have hm1 := hall (m + 1) (by simp only [LENGTH, List.length_cons] at hm ⊢; omega)
        rw [Aux.EL_succ] at hm1
        have := hm1.2.2 0 (by omega)
        rw [Aux.EL_zero] at this
        exact (disj_comm _ _).1 this

/- HOL4: Theorem is_subseq_refl[simp]:
   ∀ls. is_subseq ls ls -/
theorem is_subseq_refl {α : Type} : ∀ (ls : List α), is_subseq ls ls := by
  intro ls
  induction ls with
  | nil => simp [is_subseq]
  | cons x xs ih => simp only [is_subseq]; simp [ih]

/- HOL4: Theorem is_subseq_nil[simp]:
   is_subseq [] ls ⇔ ls = [] -/
theorem is_subseq_nil {α : Type} (ls : List α) : is_subseq [] ls ↔ ls = [] := by
  cases ls <;> simp [is_subseq]

/- HOL4: Theorem is_subseq_cons:
   ∀l1 l2 x. is_subseq l1 l2 ⇒ is_subseq (x::l1) l2 -/
theorem is_subseq_cons {α : Type} : ∀ (l1 l2 : List α) (x : α), is_subseq l1 l2 → is_subseq (x :: l1) l2 := by
  intro l1 l2 x h
  cases l2 with
  | nil => simp [is_subseq]
  | cons y ys => simp only [is_subseq]; exact Or.inr h

/- HOL4: Theorem LIST_REL_IMP_LAST:
   !P xs ys.
      LIST_REL P xs ys /\ (xs <> [] \/ ys <> []) ==> P (LAST xs) (LAST ys) -/
theorem LIST_REL_IMP_LAST {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (P : α → β → Prop) (xs : List α) (ys : List β),
      LIST_REL P xs ys ∧ (xs ≠ [] ∨ ys ≠ []) → P (LAST xs) (LAST ys) := by
  intro P xs
  induction xs with
  | nil =>
    intro ys ⟨h, hne⟩
    cases ys with
    | nil => simp at hne
    | cons _ _ => simp [LIST_REL] at h
  | cons x xs ih =>
    intro ys ⟨h, _⟩
    cases ys with
    | nil => simp [LIST_REL] at h
    | cons y ys =>
      simp only [LIST_REL] at h
      cases xs with
      | nil =>
        cases ys with
        | nil => exact h.1
        | cons _ _ => simp [LIST_REL] at h
      | cons x' xs' =>
        cases ys with
        | nil => simp [LIST_REL] at h
        | cons y' ys' =>
          rw [Aux.LAST_cons_cons, Aux.LAST_cons_cons]
          exact ih (y' :: ys') ⟨h.2, Or.inl (by simp)⟩

/- HOL4: Theorem EVEN_make_even[simp]:
   EVEN (make_even x) -/
theorem EVEN_make_even (x : Nat) : EVEN (make_even x) := by
  unfold make_even
  by_cases h : EVEN x
  · rw [if_pos h]; exact h
  · rw [if_neg h]; rw [Aux.EVEN_iff] at h ⊢; omega

/- HOL4: Theorem v2w_32_F[simp]:
   (v2w [F] : word32) = 0w -/
theorem v2w_32_F : (v2w [False] : word32) = 0 := by
  simp [v2w]

/- HOL4: Theorem v2w_32_T[simp]:
   (v2w [T] : word32) = 1w -/
theorem v2w_32_T : (v2w [True] : word32) = 1 := by
  simp [v2w]

/- HOL4: Theorem v2w_sing:
   v2w [b] = if b then 1w else 0w -/
theorem v2w_sing {α : Type} (b : Prop) : (v2w [b] : word α) = if b then 1 else 0 := by
  by_cases hb : b
  · simp [v2w, hb]
  · simp [v2w, hb]

/- HOL4: Theorem FOLDR_FUNPOW:
   FOLDR (λx. f) x ls = FUNPOW f (LENGTH ls) x -/
theorem FOLDR_FUNPOW {α β : Type} (f : β → β) (x : β) (ls : List α) :
    FOLDR (fun (_x : α) => f) x ls = FUNPOW f (LENGTH ls) x := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [FOLDR, List.foldr_cons, LENGTH, List.length_cons] at ih ⊢
    rw [ih, Aux.FUNPOW_succ']

/- HOL4: Theorem FUNPOW_refl_trans_chain:
   transitive P ∧ reflexive P ⇒
   ∀n x.  (∀j. j < n ⇒ P (FUNPOW f j x) (f (FUNPOW f j x))) ⇒
     P x (FUNPOW f n x) -/
theorem FUNPOW_refl_trans_chain {α : Type} (P : α → α → Prop) (f : α → α) :
    transitive P ∧ reflexive P →
      ∀ (n : Nat) (x : α), (∀ j, j < n → P (FUNPOW f j x) (f (FUNPOW f j x))) → P x (FUNPOW f n x) := by
  intro ⟨ht, hr⟩ n
  induction n with
  | zero => intro x _; exact hr x
  | succ n ih =>
    intro x h
    rw [Aux.FUNPOW_succ']
    exact ht _ _ _ (ih x (fun j hj => h j (by omega))) (h n (by omega))

/- HOL4: Theorem byte_align_IN_IMP_IN_range:
   byte_align a ∈ dm ∧
   (dm = { w | low <=+ w ∧ w <+ hi }) ∧
   byte_aligned low ∧ byte_aligned hi ⇒
   a ∈ dm -/
theorem byte_align_IN_IMP_IN_range {α : Type} (a low hi : word α) (dm : set (word α)) :
    byte_align a ∈ dm ∧ dm = (fun w : word α => word_ls low w ∧ word_lo w hi) ∧
      byte_aligned low ∧ byte_aligned hi → a ∈ dm := by
  rintro ⟨ha, rfl, _, hh⟩
  have ha' : word_ls low (byte_align a) ∧ word_lo (byte_align a) hi := ha
  show word_ls low a ∧ word_lo a hi
  obtain ⟨h1, h2⟩ := ha'
  have w2n_align : ∀ (p : Nat) (x : word α), w2n (align p x) = w2n x - w2n x % 2 ^ p := by
    intro p x
    have hx : x.toNat < 2 ^ dimindex α := x.isLt
    have hd := Aux.dimindex_pos α
    simp only [align, word_slice, SLICE, MOD_2EXP, w2n, n2w, BitVec.toNat_ofNat]
    rw [show dimindex α - 1 + 1 = dimindex α by omega, Nat.mod_eq_of_lt hx]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [word_ls, word_lo, byte_align] at h1 h2 ⊢
  simp only [byte_aligned, aligned] at hh
  generalize LOG2 (dimindex α / 8) = p at h1 h2 hh
  have eh := congrArg w2n hh
  rw [w2n_align] at h1 h2 eh
  have q0 : 0 < 2 ^ p := Nat.two_pow_pos p
  have hm := Nat.mod_lt (w2n a) q0
  have da := Nat.div_add_mod (w2n a) (2 ^ p)
  have dh := Nat.div_add_mod (w2n hi) (2 ^ p)
  have hmh : w2n hi % 2 ^ p = 0 := by have := Nat.mod_le (w2n hi) (2 ^ p); omega
  refine ⟨by omega, ?_⟩
  have hlt : 2 ^ p * (w2n a / 2 ^ p) < 2 ^ p * (w2n hi / 2 ^ p) := by omega
  have hA := Nat.lt_of_mul_lt_mul_left hlt
  have hB := Nat.mul_le_mul_left (2 ^ p) (show w2n a / 2 ^ p + 1 ≤ w2n hi / 2 ^ p by omega)
  rw [Nat.mul_add_one] at hB
  omega

/- HOL4: Theorem MULT_DIV_MULT:
  ∀m l k. 0 < m ∧ 0 < l ⇒ (m * k) DIV (m * l) = k DIV l -/
theorem MULT_DIV_MULT : ∀ (m l k : Nat), 0 < m ∧ 0 < l → (m * k) / (m * l) = k / l := by
  intro m l k ⟨hm, _⟩; exact Nat.mul_div_mul_left k l hm

/- HOL4: Theorem IMP_MULT_DIV_LESS:
   m <> 0 /\ d < k ==> m * (d DIV m) < k -/
theorem IMP_MULT_DIV_LESS (m d k : Nat) : m ≠ 0 ∧ d < k → m * (d / m) < k := by
  intro ⟨_, h⟩; have := Nat.mul_div_le d m; omega

/- HOL4: Theorem DIV_LESS_DIV:
   n MOD k = 0 /\ m MOD k = 0 /\ n < m /\ 0 < k ==> n DIV k < m DIV k -/
theorem DIV_LESS_DIV (n k m : Nat) : n % k = 0 ∧ m % k = 0 ∧ n < m ∧ 0 < k → n / k < m / k := by
  intro ⟨hn, hm, hlt, hk⟩
  have h1 := Nat.div_add_mod n k
  have h2 := Nat.div_add_mod m k
  rw [hn, Nat.add_zero] at h1; rw [hm, Nat.add_zero] at h2
  apply Classical.byContradiction; intro hc
  have : k * (m / k) ≤ k * (n / k) := Nat.mul_le_mul_left k (by omega)
  omega

/- HOL4: Theorem steps_rel_LRC:
    ∀R x tr.
     steps_rel R x tr ⇒
     LRC (λx y. ∃i. R x i y)
       (FRONT(x::(MAP SND tr))) x (LAST (x::(MAP SND tr))) -/
theorem steps_rel_LRC {α β : Type} [Nonempty α] :
    ∀ (R : α → β → α → Prop) (x : α) (tr : List (β × α)),
      steps_rel R x tr →
      LRC (fun x y => ∃ i, R x i y) (FRONT (x :: MAP Prod.snd tr)) x (LAST (x :: MAP Prod.snd tr)) := by
  intro R x tr
  induction tr generalizing x with
  | nil => intro _; simp [MAP, FRONT, LRC, LAST]
  | cons p tr ih =>
    obtain ⟨j, y⟩ := p
    intro h
    simp only [steps_rel] at h
    have := ih y h.2
    simp only [MAP, List.map_cons] at this ⊢
    simp only [FRONT, LAST, LRC, true_and]
    exact ⟨y, ⟨j, h.1⟩, this⟩

/- HOL4: Theorem LAST_MAP_SND_steps_FOLDL:
   ∀f x ls. LAST (x::(MAP SND (steps f x ls))) = FOLDL f x ls -/
theorem LAST_MAP_SND_steps_FOLDL {α β : Type} [Nonempty α] :
    ∀ (f : α → β → α) (x : α) (ls : List β), LAST (x :: MAP Prod.snd (steps f x ls)) = FOLDL f x ls := by
  intro f x ls
  induction ls generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [steps, MAP, List.map_cons, FOLDL, List.foldl_cons] at ih ⊢
    rw [Aux.LAST_cons_cons]; exact ih (f x j)

/- HOL4: Theorem IN_all_words:
   x ∈ all_words base n ⇔ (∃i. i < n ∧ x = base + n2w i) -/
theorem IN_all_words {α : Type} (x base : word α) (n : Nat) :
    x ∈ all_words base n ↔ ∃ i, i < n ∧ x = base + n2w i := by
  induction n generalizing base with
  | zero => show all_words base 0 x ↔ _; simp [all_words, EMPTY]
  | succ n ih =>
    show INSERT base (all_words (base + 1) n) x ↔ _
    simp only [INSERT]
    rw [show all_words (base + 1) n x ↔ _ from ih (base + 1)]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨i + 1, by omega, (Aux.n2w_succ_add base i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; simp
      | succ i => right; exact ⟨i, by omega, Aux.n2w_succ_add base i⟩

/- HOL4: Theorem read_bytearray_IMP_mem_SOME:
   ∀p n m ba.
   (read_bytearray p n m = SOME ba) ⇒
   ∀k. k ∈ all_words p n ⇒ IS_SOME (m k) -/
theorem read_bytearray_IMP_mem_SOME {α β : Type} :
    ∀ (p : word α) (n : Nat) (m : word α → Option β) (ba : List β),
      read_bytearray p n m = some ba → ∀ k, k ∈ all_words p n → IS_SOME (m k) := by
  intro p n
  induction n generalizing p with
  | zero => intro m ba _ k hk; exact False.elim hk
  | succ n ih =>
    intro m ba h k hk
    simp only [read_bytearray] at h
    cases hp : m p with
    | none => rw [hp] at h; simp at h
    | some b =>
      rw [hp] at h
      cases hr : read_bytearray (p + 1) n m with
      | none => rw [hr] at h; simp at h
      | some bs =>
        have hk' : k = p ∨ k ∈ all_words (p + 1) n := hk
        rcases hk' with rfl | hk'
        · rw [hp]; trivial
        · exact ih (p + 1) m bs hr k hk'

/- HOL4: Theorem read_bytearray_no_wrap:
   ∀ptr len.
   IS_SOME (read_bytearray ptr len (m:'a word -> 'b option)) ∧
   (∀x. IS_SOME (m x) ⇒ w2n x < dimword(:'a) - 1) ∧
   w2n ptr < dimword (:'a)
   ⇒
   w2n ptr + len < dimword(:'a) -/
theorem read_bytearray_no_wrap {α β : Type} (m : word α → Option β) :
    ∀ (ptr : word α) (len : Nat),
      IS_SOME (read_bytearray ptr len m) ∧ (∀ x, IS_SOME (m x) → w2n x < dimword α - 1) ∧
        w2n ptr < dimword α →
      w2n ptr + len < dimword α := by
  intro ptr len
  induction len generalizing ptr with
  | zero => rintro ⟨_, _, h⟩; omega
  | succ n ih =>
    rintro ⟨hs, hm, hp⟩
    simp only [read_bytearray] at hs
    cases hb : m ptr with
    | none => rw [hb] at hs; simp [IS_SOME] at hs
    | some b =>
      rw [hb] at hs
      cases hr : read_bytearray (ptr + 1) n m with
      | none => rw [hr] at hs; simp [IS_SOME] at hs
      | some bs =>
        have h1 := hm ptr (by rw [hb]; trivial)
        have h2 : w2n (ptr + 1) = w2n ptr + 1 := Aux.w2n_add_one ptr (by omega)
        have := ih (ptr + 1) ⟨by rw [hr]; trivial, hm, by omega⟩
        omega

/- HOL4: Theorem mem_eq_imp_asm_write_bytearray_eq:
   ∀a bs.
    (m1 k = m2 k) ⇒
    (asm_write_bytearray a bs m1 k = asm_write_bytearray a bs m2 k) -/
theorem mem_eq_imp_asm_write_bytearray_eq {α : Type} (m1 m2 : word α → word8) (k : word α) :
    ∀ (a : word α) (bs : List word8),
      m1 k = m2 k → asm_write_bytearray a bs m1 k = asm_write_bytearray a bs m2 k := by
  intro a bs h
  induction bs generalizing a with
  | nil => exact h
  | cons x xs ih => simp only [asm_write_bytearray, UPDATE]; rw [ih (a + 1)]

end misc

namespace Aux
open HOL misc sptree

theorem awb_unchanged {α : Type} (m : word α → word8) (x : word α) :
    ∀ (a : word α) (bs : List word8), x ∉ all_words a (LENGTH bs) → asm_write_bytearray a bs m x = m x
  | _, [], _ => rfl
  | a, b :: bs, h => by
    have h' : ¬ (x = a ∨ x ∈ all_words (a + 1) (LENGTH bs)) := h
    simp only [asm_write_bytearray, UPDATE]
    rw [if_neg (fun e => h' (Or.inl e.symm))]
    exact awb_unchanged m x (a + 1) bs (fun e => h' (Or.inr e))

theorem awb_UPDATE_comm {α : Type} (a c : word α) (b : word8) (l : List word8) (M : word α → word8)
    (h : a ∉ all_words c (LENGTH l)) :
    UPDATE a b (asm_write_bytearray c l M) = asm_write_bytearray c l (UPDATE a b M) := by
  funext y
  by_cases hay : a = y
  · subst hay
    rw [awb_unchanged _ a c l h]
    simp [UPDATE]
  · have e1 : UPDATE a b (asm_write_bytearray c l M) y = asm_write_bytearray c l M y := by simp [UPDATE, hay]
    rw [e1]
    exact mem_eq_imp_asm_write_bytearray_eq M (UPDATE a b M) y c l (by simp [UPDATE, hay])

theorem eq_shape_refl {α : Type} (t : spt α) : eq_shape t t := by
  induction t with
  | LN => simp [eq_shape]
  | LS _ => simp [eq_shape]
  | BN _ _ ih1 ih2 => simp only [eq_shape]; exact ⟨ih1, ih2⟩
  | BS _ _ _ ih1 ih2 => simp only [eq_shape]; exact ⟨ih1, ih2⟩

theorem domain_empty_iff {α : Type} (t : spt α) : domain t = EMPTY ↔ ∀ k, lookup k t = none := by
  constructor
  · intro h k
    cases hk : lookup k t with
    | none => rfl
    | some v => exfalso; have := (domain_iff t k).2 ⟨v, hk⟩; rw [h] at this; exact this
  · intro h
    apply set_ext
    intro k
    rw [domain_iff]
    simp [h, EMPTY]

theorem dom_eq_iff {α β : Type} (t1 : spt α) (t2 : spt β) :
    domain t1 = domain t2 ↔ ∀ k, (∃ v, lookup k t1 = some v) ↔ (∃ v, lookup k t2 = some v) := by
  constructor
  · intro h k; rw [← domain_iff, ← domain_iff, h]
  · intro h; apply set_ext; intro k; rw [domain_iff, domain_iff]; exact h k

theorem none_of_dom_iff {α β : Type} (o : Option β)
    (h : (∃ v : α, (none : Option α) = some v) ↔ ∃ v, o = some v) : o = none := by
  cases o with
  | none => rfl
  | some v => exfalso; obtain ⟨w, hw⟩ := h.2 ⟨v, rfl⟩; cases hw

theorem pair_cmp_eq {α β : Type} (c1 : α → α → ordering) (c2 : β → β → ordering) (p q : α × β) :
    pair_cmp c1 c2 p q = if c1 p.1 q.1 = EQUAL then c2 p.2 q.2 else c1 p.1 q.1 := by
  show pair_compare c1 c2 p q = _
  unfold pair_compare
  split <;> simp_all

theorem num_compare_LESS (x y : Nat) : num_compare x y = LESS ↔ x < y := by
  unfold num_compare
  by_cases h : x = y
  · subst h; simp
  · by_cases h2 : x < y <;> simp [h, h2]

end Aux

namespace misc
open HOL

/- HOL4: Theorem asm_write_bytearray_unchanged:
   ∀a bs m z. (x <+ a ∨ a + n2w (LENGTH bs) <=+ x) ∧
    (w2n a + LENGTH bs < dimword(:'a)) ∧ (z = m x)
  ⇒ (asm_write_bytearray (a:'a word) bs m x = z) -/
theorem asm_write_bytearray_unchanged {α : Type} (x : word α) :
    ∀ (a : word α) (bs : List word8) (m : word α → word8) (z : word8),
      (word_lo x a ∨ word_ls (a + n2w (LENGTH bs)) x) ∧ w2n a + LENGTH bs < dimword α ∧ z = m x →
      asm_write_bytearray a bs m x = z := by
  rintro a bs m z ⟨hx, hw, rfl⟩
  apply Aux.awb_unchanged
  intro hm
  rw [IN_all_words] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  simp only [word_lo, word_ls] at hx
  rw [Aux.w2n_add_n2w a i (by omega), Aux.w2n_add_n2w a _ hw] at hx
  omega

/- HOL4: Theorem asm_write_bytearray_id:
   ∀a bs m.
    (∀j. j < LENGTH bs ⇒ (m (a + n2w j) = EL j bs))
  ⇒ (asm_write_bytearray (a:'a word) bs m x = m x) -/
theorem asm_write_bytearray_id {α : Type} (x : word α) :
    ∀ (a : word α) (bs : List word8) (m : word α → word8),
      (∀ j, j < LENGTH bs → m (a + n2w j) = EL j bs) → asm_write_bytearray a bs m x = m x := by
  intro a bs
  induction bs generalizing a with
  | nil => intro m _; rfl
  | cons b bs ih =>
    intro m h
    simp only [asm_write_bytearray, UPDATE]
    have h0 := h 0 (by simp [LENGTH])
    rw [Aux.n2w_zero', Aux.EL_zero] at h0
    rw [ih (a + 1) m (fun j hj => by
      have := h (j + 1) (by simp only [LENGTH, List.length_cons] at hj ⊢; omega)
      rw [Aux.n2w_succ_add, Aux.EL_succ] at this; exact this)]
    by_cases hax : a = x
    · subst hax; rw [if_pos rfl, h0]
    · rw [if_neg hax]

/- HOL4: Theorem asm_write_bytearray_unchanged_alt:
   ∀a bs m z.
      (z = m x) /\ ~(x IN { a + n2w k | k < LENGTH bs }) ==>
      (asm_write_bytearray a bs m x = z) -/
theorem asm_write_bytearray_unchanged_alt {α : Type} (x : word α) :
    ∀ (a : word α) (bs : List word8) (m : word α → word8) (z : word8),
      z = m x ∧ ¬ IN x (fun y : word α => ∃ k, a + n2w k = y ∧ k < LENGTH bs) →
      asm_write_bytearray a bs m x = z := by
  rintro a bs m z ⟨rfl, hx⟩
  apply Aux.awb_unchanged
  intro hm
  rw [IN_all_words] at hm
  obtain ⟨i, hi, e⟩ := hm
  exact hx (show ∃ k, a + n2w k = x ∧ k < LENGTH bs from ⟨i, e.symm, hi⟩)

/- HOL4: Theorem asm_write_bytearray_unchanged_all_words:
   ∀a bs m z x.
    ~(x ∈ all_words a (LENGTH bs)) ∧ (z = m x) ⇒
    (asm_write_bytearray (a:'a word) bs m x = z) -/
theorem asm_write_bytearray_unchanged_all_words {α : Type} :
    ∀ (a : word α) (bs : List word8) (m : word α → word8) (z : word8) (x : word α),
      x ∉ all_words a (LENGTH bs) ∧ z = m x → asm_write_bytearray a bs m x = z := by
  rintro a bs m z x ⟨hx, rfl⟩
  exact Aux.awb_unchanged m x a bs hx

/- HOL4: Theorem asm_write_bytearray_append:
   ∀a l1 l2 m.
   w2n a + LENGTH l1 + LENGTH l2 < dimword (:'a) ⇒
   (asm_write_bytearray (a:'a word) (l1 ++ l2) m =
    asm_write_bytearray (a + n2w (LENGTH l1)) l2 (asm_write_bytearray a l1 m)) -/
theorem asm_write_bytearray_append {α : Type} :
    ∀ (a : word α) (l1 l2 : List word8) (m : word α → word8),
      w2n a + LENGTH l1 + LENGTH l2 < dimword α →
      asm_write_bytearray a (l1 ++ l2) m =
        asm_write_bytearray (a + n2w (LENGTH l1)) l2 (asm_write_bytearray a l1 m) := by
  intro a l1
  induction l1 generalizing a with
  | nil => intro l2 m _; simp only [LENGTH, List.length_nil, Aux.n2w_zero', List.nil_append, asm_write_bytearray]
  | cons b l1 ih =>
    intro l2 m h
    simp only [LENGTH, List.length_cons] at h ⊢
    have h1 : w2n (a + 1) = w2n a + 1 := Aux.w2n_add_one a (by omega)
    show UPDATE a b (asm_write_bytearray (a + 1) (l1 ++ l2) m) =
      asm_write_bytearray (a + n2w (l1.length + 1)) l2 (UPDATE a b (asm_write_bytearray (a + 1) l1 m))
    rw [ih (a + 1) l2 m (by show w2n (a + 1) + l1.length + l2.length < dimword α; rw [h1]; omega),
      Aux.n2w_succ_add]
    apply Aux.awb_UPDATE_comm
    intro hm
    rw [IN_all_words] at hm
    obtain ⟨i, hi, e⟩ := hm
    rw [← Aux.n2w_succ_add, Aux.n2w_add'] at e
    have := Aux.add_n2w_inj a 0 (LENGTH l1 + 1 + i) (by omega)
      (by simp only [LENGTH] at hi ⊢; omega) (by rw [Aux.n2w_zero']; exact e)
    omega

/- HOL4: Theorem asm_write_bytearray_EL:
   ∀a bs m x. x < LENGTH bs ∧ LENGTH bs < dimword(:'a) ⇒
   (asm_write_bytearray (a:'a word) bs m (a + n2w x) = EL x bs) -/
theorem asm_write_bytearray_EL {α : Type} :
    ∀ (a : word α) (bs : List word8) (m : word α → word8) (x : Nat),
      x < LENGTH bs ∧ LENGTH bs < dimword α → asm_write_bytearray a bs m (a + n2w x) = EL x bs := by
  intro a bs
  induction bs generalizing a with
  | nil => intro m x ⟨hx, _⟩; simp [LENGTH] at hx
  | cons b bs ih =>
    intro m x ⟨hx, hl⟩
    simp only [LENGTH, List.length_cons] at hx hl
    simp only [asm_write_bytearray, UPDATE]
    cases x with
    | zero => rw [Aux.n2w_zero', if_pos rfl, Aux.EL_zero]
    | succ x =>
      have hne : ¬ a = a + n2w (x + 1) := by
        intro e
        have := Aux.add_n2w_inj a 0 (x + 1) (by omega) (by omega) (by rw [Aux.n2w_zero']; exact e)
        omega
      rw [if_neg hne, Aux.EL_succ, Aux.n2w_succ_add]
      exact ih (a + 1) m x ⟨by simp only [LENGTH]; omega, by simp only [LENGTH]; omega⟩

/- HOL4: Theorem spt_eq:
   !t1 t2.
      t1 = t2 <=>
      (eq_shape t1 t2 /\ (!k v. lookup k t1 = SOME v ==> lookup k t2 = SOME v)) -/
theorem spt_eq {α : Type} :
    ∀ (t1 t2 : spt α),
      t1 = t2 ↔ (eq_shape t1 t2 ∧ ∀ k v, sptree.lookup k t1 = some v → sptree.lookup k t2 = some v) := by
  intro t1 t2
  constructor
  · rintro rfl; exact ⟨Aux.eq_shape_refl _, fun _ _ h => h⟩
  · revert t2
    induction t1 with
    | LN => intro t2 ⟨hs, _⟩; cases t2 <;> first | rfl | exact (hs : False).elim
    | LS a =>
      intro t2 ⟨hs, hl⟩
      cases t2 with
      | LS b =>
        have := hl 0 a (Aux.lookup_LS_zero a); rw [Aux.lookup_LS_zero] at this; cases this; rfl
      | _ => exact (hs : False).elim
    | BN a b iha ihb =>
      intro t2 ⟨hs, hl⟩
      cases t2 with
      | BN c d =>
        simp only [eq_shape] at hs
        rw [iha c ⟨hs.1, fun k v h => by
              have := hl (2 * k + 2) v (by rw [Aux.lookup_BN_even]; exact h)
              rwa [Aux.lookup_BN_even] at this⟩,
            ihb d ⟨hs.2, fun k v h => by
              have := hl (2 * k + 1) v (by rw [Aux.lookup_BN_odd]; exact h)
              rwa [Aux.lookup_BN_odd] at this⟩]
      | _ => exact (hs : False).elim
    | BS a x b iha ihb =>
      intro t2 ⟨hs, hl⟩
      cases t2 with
      | BS c y d =>
        simp only [eq_shape] at hs
        have hxy := hl 0 x (Aux.lookup_BS_zero a x b)
        rw [Aux.lookup_BS_zero] at hxy
        cases hxy
        rw [iha c ⟨hs.1, fun k v h => by
              have := hl (2 * k + 2) v (by rw [Aux.lookup_BS_even]; exact h)
              rwa [Aux.lookup_BS_even] at this⟩,
            ihb d ⟨hs.2, fun k v h => by
              have := hl (2 * k + 1) v (by rw [Aux.lookup_BS_odd]; exact h)
              rwa [Aux.lookup_BS_odd] at this⟩]
      | _ => exact (hs : False).elim

/- HOL4: Theorem eq_shape_map:
   !t1 t2 f. eq_shape (map f t1) t2 <=> eq_shape t1 t2 -/
theorem eq_shape_map {α β γ : Type} :
    ∀ (t1 : spt α) (t2 : spt γ) (f : α → β), eq_shape (sptree.map f t1) t2 ↔ eq_shape t1 t2 := by
  intro t1
  induction t1 with
  | LN => intro t2 f; cases t2 <;> simp [sptree.map, eq_shape]
  | LS a => intro t2 f; cases t2 <;> simp [sptree.map, eq_shape]
  | BN a b iha ihb => intro t2 f; cases t2 <;> simp [sptree.map, eq_shape, iha, ihb]
  | BS a x b iha ihb => intro t2 f; cases t2 <;> simp [sptree.map, eq_shape, iha, ihb]

/- HOL4: Theorem eq_shape_IMP_domain:
   !t1 t2. eq_shape t1 t2 ==> domain t1 = domain t2 -/
theorem eq_shape_IMP_domain {α β : Type} :
    ∀ (t1 : spt α) (t2 : spt β), eq_shape t1 t2 → sptree.domain t1 = sptree.domain t2 := by
  intro t1
  induction t1 with
  | LN => intro t2 h; cases t2 <;> first | rfl | exact (h : False).elim
  | LS a => intro t2 h; cases t2 <;> first | rfl | exact (h : False).elim
  | BN a b iha ihb =>
    intro t2 h
    cases t2 with
    | BN c d =>
      simp only [eq_shape] at h
      simp only [sptree.domain]; rw [iha _ h.1, ihb _ h.2]
    | _ => exact (h : False).elim
  | BS a x b iha ihb =>
    intro t2 h
    cases t2 with
    | BS c y d =>
      simp only [eq_shape] at h
      simp only [sptree.domain]; rw [iha _ h.1, ihb _ h.2]
    | _ => exact (h : False).elim

/- HOL4: Theorem eq_shape_copy_shape[local]:
    !s. domain s = {} ==> eq_shape (copy_shape LN s) s -/
theorem eq_shape_copy_shape {α β : Type} :
    ∀ (s : spt β), sptree.domain s = EMPTY → eq_shape (copy_shape (LN : spt α) s) s := by
  intro s
  induction s with
  | LN => intro _; simp [copy_shape, eq_shape]
  | LS y =>
    intro h; exfalso
    have := (Aux.domain_empty_iff _).1 h 0; rw [Aux.lookup_LS_zero] at this; cases this
  | BN t1 t2 ih1 ih2 =>
    intro h
    have h' := (Aux.domain_empty_iff _).1 h
    have e1 : sptree.domain t1 = EMPTY :=
      (Aux.domain_empty_iff _).2 (fun k => by rw [← Aux.lookup_BN_even k t1 t2]; exact h' _)
    have e2 : sptree.domain t2 = EMPTY :=
      (Aux.domain_empty_iff _).2 (fun k => by rw [← Aux.lookup_BN_odd k t1 t2]; exact h' _)
    simp only [copy_shape, eq_shape]
    exact ⟨ih1 e1, ih2 e2⟩
  | BS t1 y t2 _ _ =>
    intro h; exfalso
    have := (Aux.domain_empty_iff _).1 h 0; rw [Aux.lookup_BS_zero] at this; cases this

/- HOL4: Theorem num_lemma[local]:
    (!n. 0 <> 2 * n + 2 /\ 0 <> 2 * n + 1:num) /\
    (!n m. 2 * n + 2 = 2 * m + 2 <=> (m = n)) /\
    (!n m. 2 * n + 1 = 2 * m + 1 <=> (m = n)) /\
    (!n m. 2 * n + 2 <> 2 * m + 1n) -/
theorem num_lemma :
    (∀ n : Nat, 0 ≠ 2 * n + 2 ∧ 0 ≠ 2 * n + 1) ∧
    (∀ n m : Nat, 2 * n + 2 = 2 * m + 2 ↔ m = n) ∧
    (∀ n m : Nat, 2 * n + 1 = 2 * m + 1 ↔ m = n) ∧
    (∀ n m : Nat, 2 * n + 2 ≠ 2 * m + 1) :=
  ⟨fun _ => ⟨by omega, by omega⟩, fun _ _ => ⟨fun _ => by omega, fun _ => by omega⟩,
    fun _ _ => ⟨fun _ => by omega, fun _ => by omega⟩, fun _ _ => by omega⟩

/- HOL4: Theorem shape_eq_copy_shape:
   !t1 t2. domain t1 = domain t2 ==> eq_shape (copy_shape t1 t2) t2 -/
theorem shape_eq_copy_shape {α β : Type} :
    ∀ (t1 : spt α) (t2 : spt β), sptree.domain t1 = sptree.domain t2 → eq_shape (copy_shape t1 t2) t2 := by
  intro t1
  induction t1 with
  | LN => intro t2 h; exact eq_shape_copy_shape t2 (by rw [← h]; rfl)
  | LS x =>
    intro t2 h
    have H := (Aux.dom_eq_iff _ _).1 h
    cases t2 with
    | LN => exfalso; have := H 0; simp [Aux.lookup_LS_zero, Aux.lookup_LN] at this
    | LS y => simp [copy_shape, eq_shape]
    | BN a b => exfalso; have := H 0; simp [Aux.lookup_LS_zero, Aux.lookup_BN_zero] at this
    | BS a y b =>
      have e1 : sptree.domain a = EMPTY := (Aux.domain_empty_iff _).2 (fun k => by
        have := H (2 * k + 2); rw [Aux.lookup_LS_even, Aux.lookup_BS_even] at this
        exact Aux.none_of_dom_iff _ this)
      have e2 : sptree.domain b = EMPTY := (Aux.domain_empty_iff _).2 (fun k => by
        have := H (2 * k + 1); rw [Aux.lookup_LS_odd, Aux.lookup_BS_odd] at this
        exact Aux.none_of_dom_iff _ this)
      simp only [copy_shape, eq_shape]
      exact ⟨eq_shape_copy_shape a e1, eq_shape_copy_shape b e2⟩
  | BN u1 u2 ih1 ih2 =>
    intro t2 h
    have H := (Aux.dom_eq_iff _ _).1 h
    cases t2 with
    | LN =>
      have hE : sptree.domain (BN u1 u2) = EMPTY := h
      simp only [copy_shape]; rw [if_pos hE]; simp [eq_shape]
    | LS y => exfalso; have := H 0; simp [Aux.lookup_LS_zero, Aux.lookup_BN_zero] at this
    | BN a b =>
      have e1 : sptree.domain u1 = sptree.domain a := (Aux.dom_eq_iff _ _).2 (fun k => by
        have := H (2 * k + 2); rwa [Aux.lookup_BN_even, Aux.lookup_BN_even] at this)
      have e2 : sptree.domain u2 = sptree.domain b := (Aux.dom_eq_iff _ _).2 (fun k => by
        have := H (2 * k + 1); rwa [Aux.lookup_BN_odd, Aux.lookup_BN_odd] at this)
      simp only [copy_shape, eq_shape]
      exact ⟨ih1 a e1, ih2 b e2⟩
    | BS a y b => exfalso; have := H 0; simp [Aux.lookup_BS_zero, Aux.lookup_BN_zero] at this
  | BS u1 x u2 ih1 ih2 =>
    intro t2 h
    have H := (Aux.dom_eq_iff _ _).1 h
    cases t2 with
    | LN => exfalso; have := H 0; simp [Aux.lookup_BS_zero, Aux.lookup_LN] at this
    | LS y =>
      have hE : sptree.domain (BN u1 u2) = EMPTY := (Aux.domain_empty_iff _).2 (fun k => by
        rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact Aux.lookup_BN_zero _ _
        · have := H (2 * j + 1); rw [Aux.lookup_BS_odd, Aux.lookup_LS_odd] at this
          rw [Aux.lookup_BN_odd]; exact Aux.none_of_dom_iff _ this.symm
        · have := H (2 * j + 2); rw [Aux.lookup_BS_even, Aux.lookup_LS_even] at this
          rw [Aux.lookup_BN_even]; exact Aux.none_of_dom_iff _ this.symm)
      simp only [copy_shape]; rw [if_pos hE]; simp [eq_shape]
    | BN a b => exfalso; have := H 0; simp [Aux.lookup_BS_zero, Aux.lookup_BN_zero] at this
    | BS a y b =>
      have e1 : sptree.domain u1 = sptree.domain a := (Aux.dom_eq_iff _ _).2 (fun k => by
        have := H (2 * k + 2); rwa [Aux.lookup_BS_even, Aux.lookup_BS_even] at this)
      have e2 : sptree.domain u2 = sptree.domain b := (Aux.dom_eq_iff _ _).2 (fun k => by
        have := H (2 * k + 1); rwa [Aux.lookup_BS_odd, Aux.lookup_BS_odd] at this)
      simp only [copy_shape, eq_shape]
      exact ⟨ih1 a e1, ih2 b e2⟩

/- HOL4: Theorem lookup_copy_shape_LN[local]:
    !s n. lookup n (copy_shape LN s) = NONE -/
theorem lookup_copy_shape_LN {α β : Type} :
    ∀ (s : spt β) (n : Nat), sptree.lookup n (copy_shape (LN : spt α) s) = none := by
  intro s
  induction s with
  | LN => intro n; simp only [copy_shape, Aux.lookup_LN]
  | LS y => intro n; simp only [copy_shape, Aux.lookup_LN]
  | BN t1 t2 ih1 ih2 =>
    intro n; simp only [copy_shape]
    rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Aux.lookup_BN_zero _ _
    · rw [Aux.lookup_BN_odd]; exact ih2 j
    · rw [Aux.lookup_BN_even]; exact ih1 j
  | BS t1 y t2 _ _ => intro n; simp only [copy_shape, Aux.lookup_LN]

/- HOL4: Theorem domain_EMPTY_lookup[local]:
    domain t = EMPTY ==> !x. lookup x t = NONE -/
theorem domain_EMPTY_lookup {α : Type} (t : spt α) :
    sptree.domain t = EMPTY → ∀ x, sptree.lookup x t = none := (Aux.domain_empty_iff t).1

/- HOL4: Theorem lookup_copy_shape:
   !t1 t2 n. lookup n (copy_shape t1 t2) = lookup n t1 -/
theorem lookup_copy_shape {α β : Type} :
    ∀ (t1 : spt α) (t2 : spt β) (n : Nat), sptree.lookup n (copy_shape t1 t2) = sptree.lookup n t1 := by
  intro t1
  induction t1 with
  | LN => intro t2 n; rw [lookup_copy_shape_LN, Aux.lookup_LN]
  | LS x =>
    intro t2 n
    cases t2 with
    | BS a y b =>
      simp only [copy_shape]
      rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [Aux.lookup_BS_zero, Aux.lookup_LS_zero]
      · rw [Aux.lookup_BS_odd, Aux.lookup_LS_odd, lookup_copy_shape_LN]
      · rw [Aux.lookup_BS_even, Aux.lookup_LS_even, lookup_copy_shape_LN]
    | _ => simp only [copy_shape]
  | BN u1 u2 ih1 ih2 =>
    intro t2 n
    cases t2 with
    | LN =>
      simp only [copy_shape]
      by_cases h : sptree.domain (BN u1 u2) = EMPTY
      · rw [if_pos h, Aux.lookup_LN, domain_EMPTY_lookup _ h]
      · rw [if_neg h]
    | BN a b =>
      simp only [copy_shape]
      rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [Aux.lookup_BN_zero, Aux.lookup_BN_zero]
      · rw [Aux.lookup_BN_odd, Aux.lookup_BN_odd, ih2]
      · rw [Aux.lookup_BN_even, Aux.lookup_BN_even, ih1]
    | _ => simp only [copy_shape]
  | BS u1 x u2 ih1 ih2 =>
    intro t2 n
    cases t2 with
    | LS y =>
      simp only [copy_shape]
      by_cases h : sptree.domain (BN u1 u2) = EMPTY
      · rw [if_pos h]
        have h' := domain_EMPTY_lookup _ h
        rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [Aux.lookup_LS_zero, Aux.lookup_BS_zero]
        · rw [Aux.lookup_LS_odd, Aux.lookup_BS_odd, ← Aux.lookup_BN_odd j u1 u2, h']
        · rw [Aux.lookup_LS_even, Aux.lookup_BS_even, ← Aux.lookup_BN_even j u1 u2, h']
      · rw [if_neg h]
    | BS a y b =>
      simp only [copy_shape]
      rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [Aux.lookup_BS_zero, Aux.lookup_BS_zero]
      · rw [Aux.lookup_BS_odd, Aux.lookup_BS_odd, ih2]
      · rw [Aux.lookup_BS_even, Aux.lookup_BS_even, ih1]
    | _ => simp only [copy_shape]

/- HOL4: Theorem lookup_zero:
   ∀ n t x. (lookup n t = SOME x) ==> (size t <> 0) -/
theorem lookup_zero {α : Type} : ∀ (n : Nat) (t : spt α) (x : α), sptree.lookup n t = some x → sptree.size t ≠ 0 := by
  intro n t
  induction t generalizing n with
  | LN => intro x h; rw [Aux.lookup_LN] at h; cases h
  | LS a => intro x _; simp [sptree.size]
  | BN t1 t2 ih1 ih2 =>
    intro x h
    simp only [sptree.size]
    rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [Aux.lookup_BN_zero] at h; cases h
    · rw [Aux.lookup_BN_odd] at h; have := ih2 j x h; omega
    · rw [Aux.lookup_BN_even] at h; have := ih1 j x h; omega
  | BS t1 a t2 _ _ => intro x _; simp [sptree.size]

/- HOL4: Theorem inter_union_empty:
     ∀ a b c . isEmpty (inter (union a b) c)
  ⇔ isEmpty (inter a c) ∧ isEmpty (inter b c) -/
theorem inter_union_empty {α β : Type} :
    ∀ (a b : spt α) (c : spt β),
      sptree.isEmpty (sptree.inter (sptree.union a b) c) ↔
        sptree.isEmpty (sptree.inter a c) ∧ sptree.isEmpty (sptree.inter b c) := by
  intro a b c
  show sptree.inter (sptree.union a b) c = LN ↔ sptree.inter a c = LN ∧ sptree.inter b c = LN
  rw [Aux.inter_eq_LN, Aux.inter_eq_LN, Aux.inter_eq_LN]
  simp only [Aux.lookup_union]
  constructor
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> have := h k <;>
      cases ha : sptree.lookup k a <;> cases hb : sptree.lookup k b <;>
      cases hc : sptree.lookup k c <;> simp_all
  · rintro ⟨h1, h2⟩ k
    have := h1 k
    have := h2 k
    cases ha : sptree.lookup k a <;> cases hb : sptree.lookup k b <;>
      cases hc : sptree.lookup k c <;> simp_all

/- HOL4: Theorem inter_insert_empty:
     ∀ n t1 t2 . isEmpty (inter (insert n () t1) t2)
  ⇒ n ∉ domain t2 ∧ isEmpty(inter t1 t2) -/
theorem inter_insert_empty {α : Type} :
    ∀ (n : Nat) (t1 : spt Unit) (t2 : spt α),
      sptree.isEmpty (sptree.inter (sptree.insert n () t1) t2) →
        n ∉ sptree.domain t2 ∧ sptree.isEmpty (sptree.inter t1 t2) := by
  intro n t1 t2 h
  have h' := (Aux.inter_eq_LN _ _).1 h
  constructor
  · intro hn
    obtain ⟨v, hv⟩ := (Aux.mem_domain t2 n).1 hn
    rcases h' n with h1 | h1
    · rw [Aux.lookup_insert_same] at h1; cases h1
    · rw [hv] at h1; cases h1
  · apply (Aux.inter_eq_LN _ _).2
    intro k
    rcases h' k with h1 | h1
    · rw [Aux.lookup_insert] at h1
      by_cases e : k = n
      · rw [if_pos e] at h1; cases h1
      · rw [if_neg e] at h1; exact Or.inl h1
    · exact Or.inr h1

/- HOL4: Theorem fromList2_value:
     ∀ e l t n . MEM e l ⇔  ∃ n . lookup n (fromList2 l) = SOME e
  (the bound variables `t` and the outer `n` are unused; their types are HOL4 type variables 'b and 'c) -/
theorem fromList2_value {α β γ : Type} :
    ∀ (e : α) (l : List α) (_t : β) (_n : γ), MEM e l ↔ ∃ n, sptree.lookup n (fromList2 l) = some e := by
  intro e l _ _
  simp only [lookup_fromList2, Aux.lookup_fromList]
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    refine ⟨2 * i, ?_⟩
    rw [if_pos (by rw [Aux.EVEN_iff]; omega), show 2 * i / 2 = i by omega, List.getElem?_eq_getElem hi, he]
  · rintro ⟨n, hn⟩
    by_cases h : EVEN n
    · rw [if_pos h] at hn
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 hn
      exact he ▸ List.getElem_mem hi
    · rw [if_neg h] at hn; cases hn

/- HOL4: Theorem range_delete:
  range (delete h v) ⊆ range v -/
theorem range_delete {α : Type} (h : Nat) (v : spt α) : SUBSET (range (sptree.delete h v)) (range v) := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [Aux.lookup_delete] at hn
  by_cases e : n = h
  · rw [if_pos e] at hn; cases hn
  · rw [if_neg e] at hn; exact ⟨n, hn⟩

/- HOL4: Theorem range_insert:
  n ∉ domain fml ⇒
  range (insert n l fml) = l INSERT range fml -/
theorem range_insert {α : Type} (n : Nat) (fml : spt α) (l : α) :
    n ∉ sptree.domain fml → range (sptree.insert n l fml) = INSERT l (range fml) := by
  intro hn
  apply Aux.set_ext
  intro x
  show (∃ k, sptree.lookup k (sptree.insert n l fml) = some x) ↔ x = l ∨ ∃ k, sptree.lookup k fml = some x
  simp only [Aux.lookup_insert]
  constructor
  · rintro ⟨k, hk⟩
    by_cases e : k = n
    · rw [if_pos e] at hk; exact Or.inl (Option.some.inj hk).symm
    · rw [if_neg e] at hk; exact Or.inr ⟨k, hk⟩
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨n, by rw [if_pos rfl]⟩
    · refine ⟨k, ?_⟩
      have : k ≠ n := by rintro rfl; exact hn ((Aux.mem_domain fml _).2 ⟨x, hk⟩)
      rw [if_neg this]; exact hk

/- HOL4: Theorem range_insert_2:
  C ∈ range (insert n l fml) ⇒ C ∈ range fml ∨ C = l
  (`C` is a free variable of type 'a here) -/
theorem range_insert_2 {α : Type} (C : α) (n : Nat) (l : α) (fml : spt α) :
    C ∈ range (sptree.insert n l fml) → C ∈ range fml ∨ C = l := by
  rintro ⟨k, hk⟩
  rw [Aux.lookup_insert] at hk
  by_cases e : k = n
  · rw [if_pos e] at hk; exact Or.inr (Option.some.inj hk).symm
  · rw [if_neg e] at hk; exact Or.inl ⟨k, hk⟩

/- HOL4: Theorem TWOxDIV2:
   2 * x DIV 2 = x -/
theorem TWOxDIV2 (x : Nat) : 2 * x / 2 = x := by omega

end misc

namespace Aux
open HOL misc sptree

theorem insert_comm {α : Type} (a b : α) (k1 k2 : Nat) (t : spt α) (h : k1 ≠ k2) :
    insert k1 a (insert k2 b t) = insert k2 b (insert k1 a t) := by
  rcases key_cases k1 with rfl | ⟨m1, rfl⟩ | ⟨m1, rfl⟩ <;>
  rcases key_cases k2 with rfl | ⟨m2, rfl⟩ | ⟨m2, rfl⟩ <;>
  cases t <;>
  simp only [insert_zero, insert_odd, insert_even] <;>
  first
    | exact absurd rfl h
    | (congr 1; exact insert_comm a b _ _ _ (by omega))
termination_by k1
decreasing_by all_goals omega

theorem alist_insert_insert_comm {α : Type} (k : Nat) (v : α) : ∀ (xs : List Nat) (ys : List α) (t : spt α),
    k ∉ xs → alist_insert xs ys (insert k v t) = insert k v (alist_insert xs ys t)
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, t, h => by
    have hx : x ≠ k := by intro e; apply h; simp [e]
    have h' : k ∉ xs := by intro e; apply h; simp [e]
    simp only [alist_insert]
    rw [alist_insert_insert_comm k v xs ys t h', insert_comm y v x k _ hx]

theorem alist_insert_snoc {α : Type} (x : Nat) (y : α) : ∀ (xs : List Nat) (ys : List α) (t : spt α),
    xs.length = ys.length → alist_insert (xs ++ [x]) (ys ++ [y]) t = alist_insert xs ys (insert x y t)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: xs, b :: ys, t, h => by
    simp only [List.cons_append, alist_insert]
    rw [alist_insert_snoc x y xs ys t (by simpa using h)]

end Aux

namespace misc
open HOL

/- HOL4: Theorem alist_insert_REVERSE:
   ∀xs ys s.
   ALL_DISTINCT xs ∧ LENGTH xs = LENGTH ys ⇒
   alist_insert (REVERSE xs) (REVERSE ys) s = alist_insert xs ys s -/
theorem alist_insert_REVERSE {α : Type} :
    ∀ (xs : List Nat) (ys : List α) (s : spt α),
      ALL_DISTINCT xs ∧ LENGTH xs = LENGTH ys →
      sptree.alist_insert (REVERSE xs) (REVERSE ys) s = sptree.alist_insert xs ys s := by
  intro xs
  induction xs with
  | nil =>
    intro ys s ⟨_, h⟩
    cases ys with
    | nil => rfl
    | cons _ _ => simp [LENGTH] at h
  | cons x xs ih =>
    intro ys s ⟨hd, hl⟩
    cases ys with
    | nil => simp [LENGTH] at hl
    | cons y ys =>
      simp only [ALL_DISTINCT] at hd
      simp only [LENGTH, List.length_cons] at hl
      show sptree.alist_insert (REVERSE (x :: xs)) (REVERSE (y :: ys)) s =
        sptree.insert x y (sptree.alist_insert xs ys s)
      simp only [REVERSE, List.reverse_cons] at ih ⊢
      rw [Aux.alist_insert_snoc x y _ _ s (by simp only [List.length_reverse]; omega),
        ih ys (sptree.insert x y s) ⟨hd.2, by simp only [LENGTH]; omega⟩,
        Aux.alist_insert_insert_comm x y xs ys s hd.1]

/- HOL4: Theorem bytes_in_memory_APPEND:
   !l1 l2 pc mem mem_domain.
      bytes_in_memory pc (l1 ++ l2) mem mem_domain <=>
      bytes_in_memory pc l1 mem mem_domain /\
      bytes_in_memory (pc + n2w (LENGTH l1)) l2 mem mem_domain -/
theorem bytes_in_memory_APPEND {α : Type} :
    ∀ (l1 l2 : List word8) (pc : word α) (mem : word α → word8) (mem_domain : set (word α)),
      bytes_in_memory pc (l1 ++ l2) mem mem_domain ↔
        bytes_in_memory pc l1 mem mem_domain ∧ bytes_in_memory (pc + n2w (LENGTH l1)) l2 mem mem_domain := by
  intro l1
  induction l1 with
  | nil => intro l2 pc mem md; simp only [List.nil_append, bytes_in_memory, LENGTH, List.length_nil, Aux.n2w_zero', true_and]
  | cons b l1 ih =>
    intro l2 pc mem md
    simp only [List.cons_append, bytes_in_memory, ih, LENGTH, List.length_cons, Aux.n2w_succ_add, and_assoc]

/- HOL4: Theorem bytes_in_memory_change_mem:
   ∀a bs m1 m2 md.
    bytes_in_memory a bs m1 md ∧
   (∀n. n < LENGTH bs ⇒ (m1 (a + n2w n) = m2 (a + n2w n)))
  ⇒ bytes_in_memory a bs m2 md -/
theorem bytes_in_memory_change_mem {α : Type} :
    ∀ (a : word α) (bs : List word8) (m1 m2 : word α → word8) (md : set (word α)),
      bytes_in_memory a bs m1 md ∧ (∀ n, n < LENGTH bs → m1 (a + n2w n) = m2 (a + n2w n)) →
      bytes_in_memory a bs m2 md := by
  intro a bs
  induction bs generalizing a with
  | nil => intro _ _ _ _; trivial
  | cons b bs ih =>
    rintro m1 m2 md ⟨hb, h⟩
    simp only [bytes_in_memory] at hb ⊢
    obtain ⟨h1, h2, h3⟩ := hb
    have h0 := h 0 (by simp [LENGTH])
    rw [Aux.n2w_zero'] at h0
    refine ⟨by rw [← h0]; exact h1, h2, ih (a + 1) m1 m2 md ⟨h3, fun n hn => ?_⟩⟩
    have := h (n + 1) (by simp only [LENGTH, List.length_cons] at hn ⊢; omega)
    rwa [Aux.n2w_succ_add] at this

/- HOL4: Theorem bytes_in_memory_EL:
   ∀a bs m md k. bytes_in_memory a bs m md ∧ k < LENGTH bs ⇒ (m (a + n2w k) = EL k bs) -/
theorem bytes_in_memory_EL {α : Type} :
    ∀ (a : word α) (bs : List word8) (m : word α → word8) (md : set (word α)) (k : Nat),
      bytes_in_memory a bs m md ∧ k < LENGTH bs → m (a + n2w k) = EL k bs := by
  intro a bs
  induction bs generalizing a with
  | nil => intro m md k ⟨_, hk⟩; simp [LENGTH] at hk
  | cons b bs ih =>
    intro m md k ⟨hb, hk⟩
    simp only [bytes_in_memory] at hb
    obtain ⟨h1, _, h3⟩ := hb
    cases k with
    | zero => rw [Aux.n2w_zero', Aux.EL_zero]; exact h1
    | succ k =>
      rw [Aux.n2w_succ_add, Aux.EL_succ]
      exact ih (a + 1) m md k ⟨h3, by simp only [LENGTH, List.length_cons] at hk ⊢; omega⟩

/- HOL4: Theorem bytes_in_memory_in_domain:
   ∀a bs m md k. bytes_in_memory a bs m md ∧ k < LENGTH bs ⇒ ((a + n2w k) ∈ md) -/
theorem bytes_in_memory_in_domain {α : Type} :
    ∀ (a : word α) (bs : List word8) (m : word α → word8) (md : set (word α)) (k : Nat),
      bytes_in_memory a bs m md ∧ k < LENGTH bs → (a + n2w k) ∈ md := by
  intro a bs
  induction bs generalizing a with
  | nil => intro m md k ⟨_, hk⟩; simp [LENGTH] at hk
  | cons b bs ih =>
    intro m md k ⟨hb, hk⟩
    simp only [bytes_in_memory] at hb
    obtain ⟨_, h2, h3⟩ := hb
    cases k with
    | zero => rw [Aux.n2w_zero']; exact h2
    | succ k =>
      rw [Aux.n2w_succ_add]
      exact ih (a + 1) m md k ⟨h3, by simp only [LENGTH, List.length_cons] at hk ⊢; omega⟩

/- HOL4: Theorem bytes_in_mem_IMP:
   !xs p. bytes_in_mem p xs m dm dm1 ==> bytes_in_memory p xs m dm -/
theorem bytes_in_mem_IMP {α : Type} (m : word α → word8) (dm dm1 : set (word α)) :
    ∀ (xs : List word8) (p : word α), bytes_in_mem p xs m dm dm1 → bytes_in_memory p xs m dm := by
  intro xs
  induction xs with
  | nil => intro _ _; trivial
  | cons b bs ih =>
    intro p h
    simp only [bytes_in_mem] at h
    simp only [bytes_in_memory]
    exact ⟨h.2.2.1, h.1, ih (p + 1) h.2.2.2⟩

/- HOL4: Theorem fun2set_disjoint_union:
      DISJOINT d1 d2 ∧
  p (fun2set (m,d1)) ∧
   q (fun2set (m,d2))
   ⇒ (p * q) (fun2set (m,d1 ∪ d2)) -/
theorem fun2set_disjoint_union {α β : Type} (d1 d2 : set α) (m : α → β) (p q : set (set (α × β))) :
    DISJOINT d1 d2 ∧ p (set_sep.fun2set (m, d1)) ∧ q (set_sep.fun2set (m, d2)) →
      (set_sep.STAR p q) (set_sep.fun2set (m, UNION d1 d2)) := by
  rintro ⟨hd, hp, hq⟩
  have hd' : INTER d1 d2 = EMPTY := hd
  show ∃ u v, set_sep.SPLIT _ (u, v) ∧ p u ∧ q v
  refine ⟨set_sep.fun2set (m, d1), set_sep.fun2set (m, d2), ?_, hp, hq⟩
  show UNION _ _ = _ ∧ INTER _ _ = EMPTY
  constructor
  · apply Aux.set_ext; intro x
    simp only [UNION, set_sep.fun2set]
    constructor
    · rintro (⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩)
      · exact ⟨a, rfl, Or.inl ha⟩
      · exact ⟨a, rfl, Or.inr ha⟩
    · rintro ⟨a, rfl, ha | ha⟩
      · exact Or.inl ⟨a, rfl, ha⟩
      · exact Or.inr ⟨a, rfl, ha⟩
  · apply Aux.set_ext; intro x
    simp only [INTER, EMPTY, set_sep.fun2set, iff_false]
    intro h
    obtain ⟨⟨a, rfl, ha⟩, ⟨b, hb, hb'⟩⟩ := h
    have hab : a = b := (Prod.mk.inj hb).1
    subst hab
    have h2 : INTER d1 d2 a := show d1 a ∧ d2 a from ⟨ha, hb'⟩
    rw [hd'] at h2
    exact h2

/- HOL4: Theorem WORD_LS_IMP:
   a <=+ b ==>
    ?k. Abbrev (b = a + n2w k) /\
        w2n (b - a) = k /\
        (!w. a <=+ w /\ w <+ b <=> ?i. w = a + n2w i /\ i < k) -/
theorem WORD_LS_IMP {α : Type} (a b : word α) :
    word_ls a b →
      ∃ k, Abbrev (b = a + n2w k) ∧ w2n (b - a) = k ∧
        ∀ w, (word_ls a w ∧ word_lo w b ↔ ∃ i, w = a + n2w i ∧ i < k) := by
  intro hab
  simp only [word_ls, w2n] at hab
  have hb := b.isLt
  have ha := a.isLt
  have key : ∀ i, a.toNat + i < 2 ^ dimindex α → (a + n2w i).toNat = a.toNat + i := fun i hi =>
    Aux.w2n_add_n2w a i hi
  refine ⟨b.toNat - a.toNat, ?_, ?_, ?_⟩
  · show b = a + n2w (b.toNat - a.toNat)
    apply BitVec.eq_of_toNat_eq
    rw [key _ (by omega)]; omega
  · simp only [w2n]
    rw [BitVec.toNat_sub, show 2 ^ dimindex α - a.toNat + b.toNat = (b.toNat - a.toNat) + 2 ^ dimindex α by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · intro w
    simp only [word_ls, word_lo, w2n]
    have hw := w.isLt
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨w.toNat - a.toNat, ?_, by omega⟩
      apply BitVec.eq_of_toNat_eq
      rw [key _ (by omega)]; omega
    · rintro ⟨i, rfl, hi⟩
      rw [key _ (by omega)]
      constructor <;> omega

/- HOL4: Theorem size_fromAList:
  !xs. ALL_DISTINCT (MAP FST xs) ==> size (fromAList xs) = LENGTH xs -/
theorem size_fromAList {α : Type} :
    ∀ (xs : List (Nat × α)), ALL_DISTINCT (MAP Prod.fst xs) → sptree.size (sptree.fromAList xs) = LENGTH xs := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons p t ih =>
    obtain ⟨k, v⟩ := p
    intro h
    rw [Aux.ALL_DISTINCT_iff] at h
    simp only [MAP, List.map_cons, List.nodup_cons] at h
    show sptree.size (sptree.insert k v (sptree.fromAList t)) = t.length + 1
    rw [Aux.size_insert, Aux.lookup_fromAList, if_pos ((Aux.ALOOKUP_none_iff t k).2 h.1),
      ih ((Aux.ALL_DISTINCT_iff _).2 h.2)]

end misc

namespace Aux
open HOL misc sptree

/-- Number of nodes of a tree (auxiliary measure for `spts_to_alist`). -/
def sptA_nodes {α : Type} : spt α → Nat
  | LN => 0
  | LS _ => 1
  | BN a b => 1 + sptA_nodes a + sptA_nodes b
  | BS a _ b => 1 + sptA_nodes a + sptA_nodes b

/-- Total number of nodes of the trees in a work list. -/
def sptA_xs_nodes {α : Type} : List (Nat × spt α) → Nat
  | [] => 0
  | p :: ps => sptA_nodes p.2 + sptA_xs_nodes ps

theorem sptA_xs_nodes_append {α : Type} (l1 l2 : List (Nat × spt α)) :
    sptA_xs_nodes (l1 ++ l2) = sptA_xs_nodes l1 + sptA_xs_nodes l2 := by
  induction l1 with
  | nil => simp [sptA_xs_nodes]
  | cons p l ih => simp only [List.cons_append, sptA_xs_nodes, ih]; omega

theorem sptA_xs_nodes_reverse {α : Type} (l : List (Nat × spt α)) :
    sptA_xs_nodes l.reverse = sptA_xs_nodes l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.reverse_cons, sptA_xs_nodes_append, ih, sptA_xs_nodes]; omega

theorem sptA_nodes_children {α : Type} (s : spt α) (hs : s ≠ LN) :
    sptA_nodes (spt_left s) + sptA_nodes (spt_right s) + 1 = sptA_nodes s := by
  cases s with
  | LN => exact absurd rfl hs
  | LS _ => simp [sptA_nodes, spt_left, spt_right]
  | BN a b => simp only [sptA_nodes, spt_left, spt_right]; omega
  | BS a _ b => simp only [sptA_nodes, spt_left, spt_right]; omega

theorem sptA_add_pause_nodes {α : Type} (j : Nat) (q : List (Nat × spt α)) :
    sptA_xs_nodes (spts_to_alist_add_pause j q) = sptA_xs_nodes q := by
  cases q with
  | nil => simp [spts_to_alist_add_pause, sptA_xs_nodes, sptA_nodes]
  | cons p q => obtain ⟨i, s⟩ := p; simp [spts_to_alist_add_pause, sptA_xs_nodes]

theorem sptA_add_pause_pos {α : Type} (j : Nat) (hj : 1 ≤ j) (q : List (Nat × spt α))
    (hq : ∀ p ∈ q, 1 ≤ p.1) : ∀ p ∈ spts_to_alist_add_pause j q, 1 ≤ p.1 := by
  cases q with
  | nil =>
    intro p hp
    simp [spts_to_alist_add_pause] at hp
    subst hp; exact hj
  | cons p q =>
    obtain ⟨i, s⟩ := p
    simp only [spts_to_alist_add_pause, List.mem_cons]
    rintro p (rfl | hp)
    · show 1 ≤ i + j; omega
    · exact hq p (List.mem_cons_of_mem _ hp)

theorem sptA_aux {α : Type} : ∀ (xs : List (Nat × spt α)) (i : Nat) (acc : List (Nat × α))
    (ar al : List (Nat × spt α)) (rep : Prop) (i' : Nat) (xs' : List (Nat × spt α))
    (acc' : List (Nat × α)) (rep' : Prop),
    spts_to_alist_aux i xs acc ar al rep = (i', xs', acc', rep') →
    (rep' ↔ rep ∨ ∃ p ∈ xs, p.2 ≠ LN) ∧
    sptA_xs_nodes xs' ≤ sptA_xs_nodes ar + sptA_xs_nodes al + sptA_xs_nodes xs ∧
    ((∃ p ∈ xs, p.2 ≠ LN) → sptA_xs_nodes xs' < sptA_xs_nodes ar + sptA_xs_nodes al + sptA_xs_nodes xs) ∧
    ((∀ p ∈ xs, 1 ≤ p.1) → (∀ p ∈ ar, 1 ≤ p.1) → (∀ p ∈ al, 1 ≤ p.1) →
      (acc.map Prod.fst).Nodup → (∀ k ∈ acc.map Prod.fst, k < i) →
      (∀ p ∈ xs', 1 ≤ p.1) ∧ (acc'.map Prod.fst).Nodup ∧ ∀ k ∈ acc'.map Prod.fst, k < i') := by
  intro xs
  induction xs with
  | nil =>
    intro i acc ar al rep i' xs' acc' rep' h
    simp only [spts_to_alist_aux, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨by simp, ?_, ?_, ?_⟩
    · rw [sptA_xs_nodes_append, sptA_xs_nodes_reverse, sptA_xs_nodes_reverse]
      show _ ≤ _ + 0; omega
    · rintro ⟨p, hp, _⟩; simp at hp
    · intro _ har hal hnd hlt
      refine ⟨?_, hnd, hlt⟩
      intro p hp
      rw [List.mem_append, List.mem_reverse, List.mem_reverse] at hp
      rcases hp with hp | hp
      · exact har p hp
      · exact hal p hp
  | cons p ys ih =>
    obtain ⟨j, s⟩ := p
    intro i acc ar al rep i' xs' acc' rep' h
    simp only [spts_to_alist_aux, isEmpty] at h
    by_cases hs : s = LN
    · rw [if_pos hs] at h
      obtain ⟨ha, hb1, hb2, hc⟩ := ih _ _ _ _ _ _ _ _ _ h
      rw [sptA_add_pause_nodes, sptA_add_pause_nodes] at hb1 hb2
      have hn : sptA_xs_nodes ((j, s) :: ys) = sptA_xs_nodes ys := by
        subst hs; simp [sptA_xs_nodes, sptA_nodes]
      have hex : (∃ q ∈ (j, s) :: ys, q.2 ≠ LN) ↔ ∃ q ∈ ys, q.2 ≠ LN := by
        constructor
        · rintro ⟨q, hq, hq2⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · exact absurd hs hq2
          · exact ⟨q, hq, hq2⟩
        · rintro ⟨q, hq, hq2⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hq2⟩
      refine ⟨by rw [hex]; exact ha, by rw [hn]; exact hb1, fun he => by rw [hn]; exact hb2 (hex.1 he), ?_⟩
      intro hxs har hal hnd hlt
      have hj : 1 ≤ j := hxs (j, s) (by simp)
      exact hc (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) (sptA_add_pause_pos j hj ar har)
        (sptA_add_pause_pos j hj al hal) hnd (fun k hk => by have := hlt k hk; omega)
    · rw [if_neg hs] at h
      have hch := sptA_nodes_children s hs
      have hn : sptA_xs_nodes ((j, s) :: ys) = sptA_nodes s + sptA_xs_nodes ys := rfl
      have hexs : ∃ q ∈ (j, s) :: ys, q.2 ≠ LN := ⟨(j, s), by simp, hs⟩
      have common : ∀ acc2 : List (Nat × α),
          spts_to_alist_aux (i + j) ys acc2 ((j, spt_right s) :: ar) ((j, spt_left s) :: al) True =
            (i', xs', acc', rep') →
          (rep' ↔ rep ∨ ∃ p ∈ (j, s) :: ys, p.2 ≠ LN) ∧
          sptA_xs_nodes xs' ≤ sptA_xs_nodes ar + sptA_xs_nodes al + sptA_xs_nodes ((j, s) :: ys) ∧
          ((∃ p ∈ (j, s) :: ys, p.2 ≠ LN) →
            sptA_xs_nodes xs' < sptA_xs_nodes ar + sptA_xs_nodes al + sptA_xs_nodes ((j, s) :: ys)) ∧
          ((∀ p ∈ (j, s) :: ys, 1 ≤ p.1) → (∀ p ∈ ar, 1 ≤ p.1) → (∀ p ∈ al, 1 ≤ p.1) →
            (acc2.map Prod.fst).Nodup → (∀ k ∈ acc2.map Prod.fst, k < i + j) →
            (∀ p ∈ xs', 1 ≤ p.1) ∧ (acc'.map Prod.fst).Nodup ∧ ∀ k ∈ acc'.map Prod.fst, k < i') := by
        intro acc2 h2
        obtain ⟨ha, hb1, _, hc⟩ := ih _ _ _ _ _ _ _ _ _ h2
        simp only [sptA_xs_nodes] at hb1
        refine ⟨⟨fun _ => Or.inr hexs, fun _ => ha.2 (Or.inl trivial)⟩, by rw [hn]; omega,
          fun _ => by rw [hn]; omega, ?_⟩
        intro hxs har hal hnd hlt
        have hj : 1 ≤ j := hxs (j, s) (by simp)
        refine hc (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) ?_ ?_ hnd hlt
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hj
          · exact har q hq
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hj
          · exact hal q hq
      revert h
      split
      · intro h
        obtain ⟨a1, a2, a3, a4⟩ := common _ h
        refine ⟨a1, a2, a3, fun hxs har hal hnd hlt => a4 hxs har hal (by simpa using hnd) ?_⟩
        have hj : 1 ≤ j := hxs (j, s) (by simp)
        intro k hk
        simp only [List.nil_append] at hk
        have := hlt k hk; omega
      · intro h
        obtain ⟨a1, a2, a3, a4⟩ := common _ h
        refine ⟨a1, a2, a3, fun hxs har hal hnd hlt => a4 hxs har hal ?_ ?_⟩
        · simp only [List.singleton_append, List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by have := hlt i hm; omega, hnd⟩
        · have hj : 1 ≤ j := hxs (j, s) (by simp)
          intro k hk
          simp only [List.singleton_append, List.map_cons, List.mem_cons] at hk
          rcases hk with rfl | hk
          · omega
          · have := hlt k hk; omega

theorem sptA_fuel_some {α : Type} : ∀ (n i : Nat) (xs : List (Nat × spt α)) (acc : List (Nat × α)),
    sptA_xs_nodes xs < n → ∃ r, spts_to_alist_fuel n i xs acc = some r := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro i xs acc h
    simp only [spts_to_alist_fuel]
    rcases hq : spts_to_alist_aux i xs acc [] [] False with ⟨i', xs', acc', rep'⟩
    dsimp only
    obtain ⟨ha, _, hb2, _⟩ := sptA_aux _ _ _ _ _ _ _ _ _ _ hq
    by_cases hr : rep'
    · rw [if_pos hr]
      have hex : ∃ p ∈ xs, p.2 ≠ LN := (ha.1 hr).resolve_left id
      have := hb2 hex
      simp only [sptA_xs_nodes] at this
      exact ih i' xs' acc' (by omega)
    · rw [if_neg hr]; exact ⟨_, rfl⟩

theorem sptA_fuel_nodup {α : Type} : ∀ (n i : Nat) (xs : List (Nat × spt α)) (acc r : List (Nat × α)),
    (∀ p ∈ xs, 1 ≤ p.1) → (acc.map Prod.fst).Nodup → (∀ k ∈ acc.map Prod.fst, k < i) →
    spts_to_alist_fuel n i xs acc = some r → (r.map Prod.fst).Nodup := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; simp [spts_to_alist_fuel] at h
  | succ n ih =>
    intro i xs acc r hxs hnd hlt h
    simp only [spts_to_alist_fuel] at h
    rcases hq : spts_to_alist_aux i xs acc [] [] False with ⟨i', xs', acc', rep'⟩
    rw [hq] at h
    dsimp only at h
    obtain ⟨_, _, _, hc⟩ := sptA_aux _ _ _ _ _ _ _ _ _ _ hq
    obtain ⟨h1, h2, h3⟩ := hc hxs (by simp) (by simp) hnd hlt
    by_cases hr : rep'
    · rw [if_pos hr] at h; exact ih _ _ _ _ h1 h2 h3 h
    · rw [if_neg hr] at h
      cases h
      simp only [List.map_reverse]
      exact (List.reverse_perm _).nodup_iff.2 h2

end Aux

namespace misc
open HOL

/- HOL4: Theorem ALL_DISTINCT_MAP_FST_toSortedAList:
  ALL_DISTINCT (MAP FST (toSortedAList t)) -/
theorem ALL_DISTINCT_MAP_FST_toSortedAList {α : Type} (t : spt α) :
    ALL_DISTINCT (MAP Prod.fst (sptree.toSortedAList t)) := by
  rw [Aux.ALL_DISTINCT_iff]
  show ((sptree.spts_to_alist 0 [(1, t)] []).map Prod.fst).Nodup
  unfold sptree.spts_to_alist
  have hex : ∃ r, ∃ fuel, Aux.spts_to_alist_fuel fuel 0 [(1, t)] [] = some r := by
    obtain ⟨r, hr⟩ := Aux.sptA_fuel_some (Aux.sptA_xs_nodes [(1, t)] + 1) 0 [(1, t)] [] (by omega)
    exact ⟨r, _, hr⟩
  obtain ⟨fuel, hf⟩ := Classical.epsilon_spec hex
  exact Aux.sptA_fuel_nodup fuel 0 [(1, t)] [] _ (by simp) (by simp) (by simp) hf

end misc

namespace Aux
open HOL misc

theorem testBit_slice (w h l m : Nat) (hlh : l ≤ h) :
    (w % 2 ^ h - w % 2 ^ l).testBit m = (decide (l ≤ m) && decide (m < h) && w.testBit m) := by
  have e1 : w % 2 ^ l = w % 2 ^ h % 2 ^ l := (Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 hlh)).symm
  have e2 := Nat.div_add_mod (w % 2 ^ h) (2 ^ l)
  have e3 : w % 2 ^ h - w % 2 ^ l = 2 ^ l * (w % 2 ^ h / 2 ^ l) := by omega
  rw [e3, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hm : l ≤ m
  · simp [hm]
  · simp [hm]

theorem slice_bit {α : Type} (h l : Nat) (w : word α) (m : Nat) (hlh : l ≤ h) :
    (word_slice_alt h l w).getLsbD m =
      (decide (m < dimindex α) && (decide (l ≤ m) && decide (m < h) && w.toNat.testBit m)) := by
  simp only [word_slice_alt, MOD_2EXP, n2w, w2n, BitVec.getLsbD_ofNat]
  rw [testBit_slice _ _ _ _ hlh]

theorem get_byte_bit {α : Type} (a S : word α) (be : Prop) (j : Nat) (hj : j < 8) :
    (get_byte a S be).getLsbD j = S.getLsbD (byte_index a be + j) := by
  simp only [get_byte, w2w, n2w, w2n, BitVec.getLsbD_ofNat, BitVec.testBit_toNat,
    BitVec.getLsbD_ushiftRight, dimindex_8]
  simp [hj]

theorem w2w_bit {α : Type} (b : word8) (k : Nat) :
    (w2w b : word α).getLsbD k = (decide (k < dimindex α) && b.toNat.testBit k) := by
  simp only [w2w, n2w, w2n, BitVec.getLsbD_ofNat]

theorem byte_toNat_testBit (b : word8) (k : Nat) (hk : 8 ≤ k) : b.toNat.testBit k = false := by
  apply Nat.testBit_lt_two_pow
  calc b.toNat < 2 ^ dimindex (Fin 8) := b.isLt
    _ = 2 ^ 8 := by rw [dimindex_8]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk

theorem set_byte_bit {α : Type} (a : word α) (b : word8) (w : word α) (be : Prop) (m : Nat)
    (h8 : byte_index a be + 8 ≤ dimindex α) (hm : m < dimindex α) :
    (set_byte a b w be).getLsbD m =
      ((decide (byte_index a be + 8 ≤ m) && w.toNat.testBit m) ||
       (!decide (m < byte_index a be) && b.toNat.testBit (m - byte_index a be)) ||
       (decide (m < byte_index a be) && w.toNat.testBit m)) := by
  simp only [set_byte, BitVec.getLsbD_or, slice_bit _ _ w m h8, slice_bit _ 0 w m (Nat.zero_le _),
    BitVec.getLsbD_shiftLeft, w2w_bit]
  have : m - byte_index a be < dimindex α := by omega
  simp [hm, this]

theorem byte_index_mul8 {α : Type} (x : word α) (be : Prop) (hd : dimindex α = 32 ∨ dimindex α = 64) :
    ∃ r, byte_index x be = 8 * r ∧ r < dimindex α / 8 := by
  have hpos : 0 < dimindex α / 8 := by omega
  have := Nat.mod_lt (w2n x) hpos
  simp only [byte_index]
  by_cases hbe : be
  · rw [if_pos hbe]; exact ⟨_, rfl, by omega⟩
  · rw [if_neg hbe]; exact ⟨_, rfl, this⟩

theorem w2n_align {α : Type} (p : Nat) (x : word α) : w2n (align p x) = w2n x - w2n x % 2 ^ p := by
  have hx : x.toNat < 2 ^ dimindex α := x.isLt
  have hd := dimindex_pos α
  simp only [align, word_slice, SLICE, MOD_2EXP, w2n, n2w, BitVec.toNat_ofNat]
  rw [show dimindex α - 1 + 1 = dimindex α by omega, Nat.mod_eq_of_lt hx]
  exact Nat.mod_eq_of_lt (by omega)

end Aux

namespace misc
open HOL

/- HOL4: Theorem good_dimindex_get_byte_set_byte:
  good_dimindex (:'a) ==>
    (get_byte a (set_byte (a:'a word) b w be) be = b) -/
theorem good_dimindex_get_byte_set_byte {α : Type} (a : word α) (b : word8) (w : word α) (be : Prop) :
    good_dimindex α → get_byte a (set_byte a b w be) be = b := by
  intro hg
  have hd : dimindex α = 32 ∨ dimindex α = 64 := hg
  obtain ⟨r, hr, hr'⟩ := Aux.byte_index_mul8 a be hd
  have h8 : byte_index a be + 8 ≤ dimindex α := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj8 : j < 8 := by rw [Aux.dimindex_8] at hj; exact hj
  rw [Aux.get_byte_bit a _ be j hj8, Aux.set_byte_bit a b w be (byte_index a be + j) h8 (by omega)]
  rw [decide_eq_false (show ¬ (byte_index a be + 8 ≤ byte_index a be + j) by omega),
    decide_eq_false (show ¬ (byte_index a be + j < byte_index a be) by omega),
    show byte_index a be + j - byte_index a be = j by omega]
  simp [BitVec.testBit_toNat]

/- HOL4: Theorem byte_index_LESS_IMP[local]:
  (dimindex (:'a) = 32 \/ dimindex (:'a) = 64) /\
    byte_index (a:'a word) be < byte_index (a':'a word) be /\ i < 8 ==>
    byte_index a be + i < byte_index a' be /\
    byte_index a be <= i + byte_index a' be /\
    byte_index a be + 8 <= i + byte_index a' be /\
    i + byte_index a' be < byte_index a be + dimindex (:α) -/
theorem byte_index_LESS_IMP {α : Type} (a a' : word α) (be : Prop) (i : Nat) :
    (dimindex α = 32 ∨ dimindex α = 64) ∧ byte_index a be < byte_index a' be ∧ i < 8 →
      byte_index a be + i < byte_index a' be ∧
      byte_index a be ≤ i + byte_index a' be ∧
      byte_index a be + 8 ≤ i + byte_index a' be ∧
      i + byte_index a' be < byte_index a be + dimindex α := by
  rintro ⟨hd, hlt, hi⟩
  have hb : ∀ (x : word α), ∃ r, byte_index x be = 8 * r ∧ r < dimindex α / 8 := by
    intro x
    have hpos : 0 < dimindex α / 8 := by omega
    have := Nat.mod_lt (w2n x) hpos
    simp only [byte_index]
    by_cases hbe : be
    · rw [if_pos hbe]; exact ⟨_, rfl, by omega⟩
    · rw [if_neg hbe]; exact ⟨_, rfl, this⟩
  obtain ⟨r, hr, hr'⟩ := hb a
  obtain ⟨r', hr2, hr2'⟩ := hb a'
  refine ⟨by omega, by omega, by omega, by omega⟩

/- HOL4: Theorem NOT_w2w_bit[local]:
  8 <= i /\ i < dimindex (:'b) ==> ~((w2w:word8->'b word) w ' i) -/
theorem NOT_w2w_bit {β : Type} (i : Nat) (w : word8) :
    8 ≤ i ∧ i < dimindex β → ¬ fcp_index (w2w w : word β) i := by
  rintro ⟨h8, hi⟩
  rw [fcp_index, if_pos hi]
  simp only [w2w, n2w, w2n, BitVec.getLsbD_ofNat]
  have hw : w.toNat < 2 ^ i :=
    calc w.toNat < 2 ^ dimindex (Fin 8) := w.isLt
      _ = 2 ^ 8 := by rw [Aux.dimindex_8]
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h8
  simp [Nat.testBit_lt_two_pow hw]

/- HOL4: Theorem DIV_EQ_DIV_IMP[local]:
  0 < d /\ n <> n' /\ (n DIV d * d = n' DIV d * d) ==> n MOD d <> n' MOD d -/
theorem DIV_EQ_DIV_IMP (d n n' : Nat) : 0 < d ∧ n ≠ n' ∧ n / d * d = n' / d * d → n % d ≠ n' % d := by
  rintro ⟨_, hne, he⟩ hm
  apply hne
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.div_add_mod n' d
  rw [Nat.mul_comm] at h1 h2
  omega

/- HOL4: Theorem get_byte_set_byte_diff:
   good_dimindex (:'a) /\ a <> a' /\ (byte_align a = byte_align a') ==>
    (get_byte a (set_byte (a':'a word) b w be) be = get_byte a w be) -/
theorem get_byte_set_byte_diff {α : Type} (a a' : word α) (b : word8) (w : word α) (be : Prop) :
    good_dimindex α ∧ a ≠ a' ∧ byte_align a = byte_align a' →
      get_byte a (set_byte a' b w be) be = get_byte a w be := by
  rintro ⟨hg, hne, hal⟩
  have hd : dimindex α = 32 ∨ dimindex α = 64 := hg
  obtain ⟨r, hr, hr'⟩ := Aux.byte_index_mul8 a be hd
  obtain ⟨r', hr2, hr2'⟩ := Aux.byte_index_mul8 a' be hd
  have h8' : byte_index a' be + 8 ≤ dimindex α := by omega
  have hdiff : byte_index a be ≠ byte_index a' be := by
    intro heq
    apply hne
    have hl2 : LOG2 (dimindex α / 8) = (if dimindex α = 32 then 2 else 3) := by
      rcases hd with h | h
      · rw [h]; exact Aux.LOG2_eq _ 2 (by decide) (by decide)
      · rw [h]; exact Aux.LOG2_eq _ 3 (by decide) (by decide)
    have hp : 2 ^ LOG2 (dimindex α / 8) = dimindex α / 8 := by
      rw [hl2]
      rcases hd with h | h
      · rw [if_pos h, h]
      · rw [if_neg (by omega), h]
    have e := congrArg w2n hal
    simp only [byte_align] at e
    rw [Aux.w2n_align, Aux.w2n_align, hp] at e
    have hpos : 0 < dimindex α / 8 := by omega
    have m1 := Nat.mod_lt (w2n a) hpos
    have m2 := Nat.mod_lt (w2n a') hpos
    have hmod : w2n a % (dimindex α / 8) = w2n a' % (dimindex α / 8) := by
      simp only [byte_index] at heq
      by_cases hbe : be
      · rw [if_pos hbe, if_pos hbe] at heq; omega
      · rw [if_neg hbe, if_neg hbe] at heq; omega
    have k1 := Nat.mod_le (w2n a) (dimindex α / 8)
    have k2 := Nat.mod_le (w2n a') (dimindex α / 8)
    apply BitVec.eq_of_toNat_eq
    show w2n a = w2n a'
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj8 : j < 8 := by rw [Aux.dimindex_8] at hj; exact hj
  rw [Aux.get_byte_bit a _ be j hj8, Aux.get_byte_bit a _ be j hj8,
    Aux.set_byte_bit a' b w be (byte_index a be + j) h8' (by omega), ← BitVec.testBit_toNat w]
  rcases Nat.lt_or_gt_of_ne hdiff with hlt | hgt
  · rw [decide_eq_false (show ¬ (byte_index a' be + 8 ≤ byte_index a be + j) by omega),
      decide_eq_true (show byte_index a be + j < byte_index a' be by omega)]
    simp
  · rw [decide_eq_true (show byte_index a' be + 8 ≤ byte_index a be + j by omega),
      decide_eq_false (show ¬ (byte_index a be + j < byte_index a' be) by omega),
      Aux.byte_toNat_testBit b (byte_index a be + j - byte_index a' be) (by omega)]
    simp

/- HOL4: Theorem list_size_pair_size_MAP_FST_SND:
  list_size (pair_size f g) ls =
  list_size f (MAP FST ls) +
  list_size g (MAP SND ls) -/
theorem list_size_pair_size_MAP_FST_SND {α β : Type} (f : α → Nat) (g : β → Nat) (ls : List (α × β)) :
    list_size (pair_size f g) ls = list_size f (MAP Prod.fst ls) + list_size g (MAP Prod.snd ls) := by
  simp only [MAP]
  induction ls with
  | nil => rfl
  | cons p t ih =>
    simp only [List.map_cons, list_size, pair_size, ih]
    omega

/- HOL4: Theorem MEM_list_size:
  MEM x ls ⇒
  f x ≤ list_size f ls -/
theorem MEM_list_size {α : Type} (x : α) (ls : List α) (f : α → Nat) : MEM x ls → f x ≤ list_size f ls := by
  induction ls with
  | nil => intro h; simp at h
  | cons y t ih =>
    intro h
    simp only [list_size]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/- HOL4: Theorem MEM_list_size_lt:
  MEM x ls ⇒
  f x < list_size f ls -/
theorem MEM_list_size_lt {α : Type} (x : α) (ls : List α) (f : α → Nat) : MEM x ls → f x < list_size f ls := by
  induction ls with
  | nil => intro h; simp at h
  | cons y t ih =>
    intro h
    simp only [list_size]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/- HOL4: Theorem list_size_SUM_MAP:
  list_size f l = LENGTH l + SUM (MAP f l) -/
theorem list_size_SUM_MAP {α : Type} (f : α → Nat) (l : List α) : list_size f l = LENGTH l + SUM (MAP f l) := by
  rw [Aux.SUM_eq]
  simp only [MAP, LENGTH]
  induction l with
  | nil => rfl
  | cons y t ih =>
    simp only [list_size, List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/- HOL4: Theorem TotOrd_sum:
  TotOrd c1 ∧ TotOrd c2 ⇒
  TotOrd (sum_cmp c1 c2) -/
theorem TotOrd_sum {α β : Type} (c1 : α → α → ordering) (c2 : β → β → ordering) :
    TotOrd c1 ∧ TotOrd c2 → TotOrd (sum_cmp c1 c2) := by
  unfold TotOrd
  rintro ⟨⟨e1, g1, t1⟩, ⟨e2, g2, t2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y; cases x <;> cases y <;> simp [sum_cmp, e1, e2]
  · intro x y; cases x <;> cases y <;> simp [sum_cmp, g1, g2]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [sum_cmp] <;> first | exact t1 _ _ _ | exact t2 _ _ _

/- HOL4: Theorem TotOrd_num_cmp:
  TotOrd num_cmp -/
theorem TotOrd_num_cmp : TotOrd num_cmp := by
  unfold TotOrd
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · show num_compare x y = EQUAL ↔ x = y
    unfold num_compare
    by_cases h : x = y
    · subst h; simp
    · by_cases h2 : x < y <;> simp [h, h2]
  · show num_compare x y = GREATER ↔ num_compare y x = LESS
    unfold num_compare
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬ y = x := fun e => h e.symm
      by_cases h2 : x < y
      · have h3 : ¬ y < x := by omega
        simp [h, h', h2, h3]
      · have h3 : y < x := by omega
        simp [h, h', h2, h3]
  · show num_compare x y = LESS → num_compare y z = LESS → num_compare x z = LESS
    rw [Aux.num_compare_LESS, Aux.num_compare_LESS, Aux.num_compare_LESS]
    omega

/- HOL4: Theorem num_cmp_thm:
  num_cmp n1 n2 =
    if n1 < n2 then LESS else
    if n2 < n1 then GREATER else EQUAL -/
theorem num_cmp_thm (n1 n2 : Nat) :
    num_cmp n1 n2 = if n1 < n2 then LESS else if n2 < n1 then GREATER else EQUAL := by
  show num_compare n1 n2 = _
  unfold num_compare
  by_cases h : n1 = n2
  · subst h; simp
  · by_cases h2 : n1 < n2
    · simp [h, h2]
    · have h3 : n2 < n1 := by omega
      simp [h, h2, h3]

/- HOL4: Theorem TotOrd_pair_cmp:
  TotOrd c1 ∧ TotOrd c2 ⇒
  TotOrd (pair_cmp c1 c2) -/
theorem TotOrd_pair_cmp {α β : Type} (c1 : α → α → ordering) (c2 : β → β → ordering) :
    TotOrd c1 ∧ TotOrd c2 → TotOrd (pair_cmp c1 c2) := by
  unfold TotOrd
  rintro ⟨⟨e1, g1, t1⟩, ⟨e2, g2, t2⟩⟩
  have refl1 : ∀ a, c1 a a = EQUAL := fun a => (e1 a a).2 rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [Aux.pair_cmp_eq]
    dsimp only
    by_cases h : c1 x1 y1 = EQUAL
    · have := (e1 _ _).1 h
      subst this
      rw [if_pos h, e2]
      constructor
      · rintro rfl; rfl
      · intro h2; cases h2; rfl
    · rw [if_neg h]
      constructor
      · intro h2; exact absurd h2 h
      · intro h2; cases h2; exact absurd (refl1 _) h
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [Aux.pair_cmp_eq, Aux.pair_cmp_eq]
    dsimp only
    by_cases h : c1 x1 y1 = EQUAL
    · have := (e1 _ _).1 h
      subst this
      rw [if_pos h, if_pos h, g2]
    · have h' : ¬ c1 y1 x1 = EQUAL := fun h' => h (by rw [(e1 _ _).1 h']; exact refl1 _)
      rw [if_neg h, if_neg h', g1]
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ hx hy
    rw [Aux.pair_cmp_eq] at hx hy ⊢
    dsimp only at hx hy ⊢
    by_cases a : c1 x1 y1 = EQUAL <;> by_cases b : c1 y1 z1 = EQUAL
    · have e := (e1 _ _).1 a
      have e' := (e1 _ _).1 b
      subst e; subst e'
      rw [if_pos a] at hx hy ⊢
      exact t2 _ _ _ hx hy
    · have e := (e1 _ _).1 a
      subst e
      rw [if_neg b] at hy
      rw [if_neg b]
      exact hy
    · have e' := (e1 _ _).1 b
      subst e'
      rw [if_neg a] at hx
      rw [if_neg a]
      exact hx
    · rw [if_neg a] at hx
      rw [if_neg b] at hy
      have hxz := t1 _ _ _ hx hy
      have : ¬ c1 x1 z1 = EQUAL := by rw [hxz]; decide
      rw [if_neg this]
      exact hxz

/- HOL4: Theorem ALOOKUP_MAP_3:
  ALOOKUP (MAP (λ(x,y,z). (x, f x y, z)) al) x =
  OPTION_MAP (f x ## I) (ALOOKUP al x) -/
theorem ALOOKUP_MAP_3 {α β γ δ : Type} (f : α → β → δ) (al : List (α × β × γ)) (x : α) :
    ALOOKUP (MAP (fun ((x, y, z) : α × β × γ) => (x, f x y, z)) al) x =
      OPTION_MAP (PAIR_MAP (f x) I) (ALOOKUP al x) := by
  induction al with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b, c⟩ := p
    show (if a = x then some (f a b, c) else ALOOKUP (MAP (fun ((x, y, z) : α × β × γ) => (x, f x y, z)) t) x) =
      OPTION_MAP (PAIR_MAP (f x) I) (if a = x then some (b, c) else ALOOKUP t x)
    by_cases h : a = x
    · subst h; rw [if_pos rfl, if_pos rfl]; rfl
    · rw [if_neg h, if_neg h]; exact ih

/- HOL4: Theorem SWAP_IMP:
  (P ⇒ Q ⇒ R) ⇒ Q ⇒ P ⇒ R -/
theorem SWAP_IMP (P Q R : Prop) : (P → Q → R) → Q → P → R := fun h q p => h p q

/- HOL4: Theorem LIST_REL_oEL:
  LIST_REL R xs ys ⇒ OPTREL R (oEL n xs) (oEL n ys) -/
theorem LIST_REL_oEL {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) (n : Nat) :
    LIST_REL R xs ys → OPTREL R (oEL n xs) (oEL n ys) := by
  induction xs generalizing ys n with
  | nil =>
    cases ys with
    | nil => intro _; simp [oEL, OPTREL]
    | cons _ _ => intro h; exact (h : False).elim
  | cons x xs ih =>
    cases ys with
    | nil => intro h; exact (h : False).elim
    | cons y ys =>
      intro h
      obtain ⟨h1, h2⟩ := h
      cases n with
      | zero => exact h1
      | succ n => exact ih ys n h2

/- HOL4: Theorem EVERY_ALOOKUP:
  EVERY P bindings ∧ ALOOKUP bindings name = SOME value ⇒ P (name,value) -/
theorem EVERY_ALOOKUP {α β : Type} (P : α × β → Prop) (bindings : List (α × β)) (name : α) (value : β) :
    EVERY P bindings ∧ ALOOKUP bindings name = some value → P (name, value) := by
  rintro ⟨h1, h2⟩
  exact (Aux.EVERY_iff P bindings).1 h1 _ (Aux.ALOOKUP_some_mem _ _ _ h2)

/- HOL4: Theorem ALOOKUP_MAP_names:
  ALOOKUP (MAP (λname. (name,values name)) names) lookup_name =
    if MEM lookup_name names then SOME (values lookup_name) else NONE -/
theorem ALOOKUP_MAP_names {α β : Type} (values : α → β) (names : List α) (lookup_name : α) :
    ALOOKUP (MAP (fun name => (name, values name)) names) lookup_name =
      if MEM lookup_name names then some (values lookup_name) else none :=
  Aux.ALOOKUP_map_pair values names lookup_name

/- HOL4: Theorem ALOOKUP_MAP_const:
  ALOOKUP (MAP (λname. (name,value)) names) lookup_name =
    if MEM lookup_name names then SOME value else NONE -/
theorem ALOOKUP_MAP_const {α β : Type} (value : β) (names : List α) (lookup_name : α) :
    ALOOKUP (MAP (fun name => (name, value)) names) lookup_name =
      if MEM lookup_name names then some value else none :=
  Aux.ALOOKUP_map_pair (fun _ => value) names lookup_name

/- HOL4: Theorem LIST_REL_MAP_FST:
  LIST_REL (λ(x,v) (y,w). x = y ∧ R v w) bindings bindings' ⇒
  MAP FST bindings = MAP FST bindings' -/
theorem LIST_REL_MAP_FST {α β γ : Type} (R : β → γ → Prop) (bindings : List (α × β))
    (bindings' : List (α × γ)) :
    LIST_REL (fun ((x, v) : α × β) ((y, w) : α × γ) => x = y ∧ R v w) bindings bindings' →
      MAP Prod.fst bindings = MAP Prod.fst bindings' := by
  induction bindings generalizing bindings' with
  | nil =>
    cases bindings' with
    | nil => intro _; rfl
    | cons _ _ => intro h; exact (h : False).elim
  | cons p t ih =>
    obtain ⟨x, v⟩ := p
    cases bindings' with
    | nil => intro h; exact (h : False).elim
    | cons q t' =>
      obtain ⟨y, w⟩ := q
      intro h
      obtain ⟨⟨h1, _⟩, h3⟩ := h
      show x :: MAP Prod.fst t = y :: MAP Prod.fst t'
      rw [h1, ih t' h3]

end misc

end
