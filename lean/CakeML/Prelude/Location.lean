/-
  HOL4 example theory location (examples/formal-languages/context-free/locationScript.sml).
  Everything is in namespace `location`. Note that `location.locs` (constructor `location.Locs`)
  is a different type from `ast.locs`.
  HOL4 record-field syntax on locn: `l.row` = `locnrow l`, `l.col` = `locncol l`,
  `l with col updated_by f` = `locn_colupdate f l`.
-/
import CakeML.Prelude.Core
open Classical

noncomputable section

namespace location
open HOL

/- HOL4: Datatype: locn = UNKNOWNpt | EOFpt | POSN num num -/
inductive locn where
  | UNKNOWNpt : locn
  | EOFpt : locn
  | POSN : Nat → Nat → locn
  deriving Inhabited, DecidableEq

export locn (UNKNOWNpt EOFpt POSN)

/- HOL4: Definition locnrow_def:
  locnrow (POSN r c) = r
  (record field `row`; unspecified (ARB) on UNKNOWNpt and EOFpt) -/
def locnrow : locn → Nat
  | POSN r _ => r
  | _ => ARB
/- HOL4: Definition locn_rowupdate_def:
  locn_rowupdate f (POSN r c) = POSN (f r) c -/
def locn_rowupdate (f : Nat → Nat) : locn → locn
  | POSN r c => POSN (f r) c
  | _ => ARB
/- HOL4: Definition locncol_def:
  locncol (POSN r c) = c -/
def locncol : locn → Nat
  | POSN _ c => c
  | _ => ARB
/- HOL4: Definition locn_colupdate_def:
  locn_colupdate f (POSN r c) = POSN r (f c) -/
def locn_colupdate (f : Nat → Nat) : locn → locn
  | POSN r c => POSN r (f c)
  | _ => ARB

/- HOL4: Datatype: locs = Locs locn locn -/
inductive locs where
  | Locs : locn → locn → locs
  deriving Inhabited, DecidableEq

export locs (Locs)

/- HOL4: Definition default_loc_def:
  default_loc = POSN 0 0 -/
def default_loc : locn := POSN 0 0
/- HOL4: Definition start_locs_def: start_locs = Locs default_loc default_loc -/
def start_locs : locs := Locs default_loc default_loc
/- HOL4: Definition unknown_loc_def:
  unknown_loc = Locs unknown_locn unknown_locn   (unknown_locn = UNKNOWNpt) -/
def unknown_loc : locs := Locs UNKNOWNpt UNKNOWNpt
/- HOL4: Definition locnle_def:
  locnle l1 l2 <=>
    l1 = l2 ∨ l1 = unknown_locn ∨ l2 = end_locn ∨
    l2 ≠ unknown_locn ∧ l1 ≠ end_locn ∧
    (l1.row < l2.row ∨ l1.row = l2.row ∧ l1.col < l2.col)
  (end_locn = EOFpt, unknown_locn = UNKNOWNpt) -/
def locnle (l1 l2 : locn) : Prop :=
  l1 = l2 ∨ l1 = UNKNOWNpt ∨ l2 = EOFpt ∨
  (l2 ≠ UNKNOWNpt ∧ l1 ≠ EOFpt ∧
    (locnrow l1 < locnrow l2 ∨ locnrow l1 = locnrow l2 ∧ locncol l1 < locncol l2))
/- HOL4: Definition locsle_def[simp]:
  locsle (Locs l1 _) (Locs l2 _) ⇔ locnle l1 l2 -/
def locsle : locs → locs → Prop
  | Locs l1 _, Locs l2 _ => locnle l1 l2
/- HOL4: Definition merge_locs_def:
  merge_locs (Locs l1 l2) (Locs l3 l4) = Locs l1 l4 -/
def merge_locs : locs → locs → locs
  | Locs l1 _, Locs _ l4 => Locs l1 l4
/- HOL4: Definition merge_list_locs_def:
  (merge_list_locs [] = unknown_loc) /\
  (merge_list_locs (h :: []) = h) /\
  (merge_list_locs (h1 :: h2 :: []) = merge_locs h1 h2) /\
  (merge_list_locs (h1 :: h2 :: t) = merge_list_locs (h1 :: t)) -/
def merge_list_locs : List locs → locs
  | [] => unknown_loc
  | [h] => h
  | [h1, h2] => merge_locs h1 h2
  | h1 :: _ :: t => merge_list_locs (h1 :: t)
termination_by l => l.length
/- HOL4: Definition map_loc_def[simp]:
  (map_loc [] _ = []) /\
  (map_loc (h :: t) n =
    (h, Locs (POSN 0 n) (POSN 0 n)) :: map_loc t (n+1)) -/
def map_loc {α : Type} : List α → Nat → List (α × locs)
  | [], _ => []
  | h :: t, n => (h, Locs (POSN 0 n) (POSN 0 n)) :: map_loc t (n + 1)

end location

end
