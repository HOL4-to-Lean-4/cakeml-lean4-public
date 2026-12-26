/-
  HOL4 example theory `spt_closure` used by word level dead code elimination.
  The closure is written with an explicit finite fuel.  The fuel is the size of
  the union of all successor sets, plus one, which bounds the number of strict
  domain extensions made by the HOL4 recursive definition.
-/
import CakeML.Prelude.Sptree

open Classical
noncomputable section

namespace spt_closure
open HOL sptree

/- HOL4: is_adjacent tree x y = ∃aSetx. lookup x tree = SOME aSetx ∧ lookup y aSetx = SOME () -/
def is_adjacent (tree : HOL.num_map HOL.num_set) (x y : Nat) : Prop :=
  ∃ aSetx, sptree.lookup x tree = some aSetx ∧ sptree.lookup y aSetx = some ()

/- HOL4: is_reachable tree = RTC (is_adjacent tree) -/
def is_reachable (tree : HOL.num_map HOL.num_set) : Nat → Nat → Prop :=
  HOL.RTC (is_adjacent tree)

def closure_spt_fuel : Nat → HOL.num_set → HOL.num_map HOL.num_set → HOL.num_set
  | 0, reachable, _ => reachable
  | fuel + 1, reachable, tree =>
      let sets := sptree.inter tree reachable
      let nodes := sptree.spt_fold sptree.union HOL.LN sets
      if sptree.subspt nodes reachable then reachable
      else closure_spt_fuel fuel (sptree.union reachable nodes) tree

/- HOL4: closure_spt reachable tree =
     let sets = inter tree reachable; nodes = spt_fold union LN sets;
     if subspt nodes reachable then reachable
     else closure_spt (union reachable nodes) tree -/
def closure_spt (reachable : HOL.num_set) (tree : HOL.num_map HOL.num_set) : HOL.num_set :=
  closure_spt_fuel (sptree.size (sptree.spt_fold sptree.union HOL.LN tree) + 1) reachable tree

end spt_closure

open spt_closure (closure_spt is_reachable)
