import CakeML.Prelude.Llist

namespace HOL

/- HOL4: lprefix_lub$lprefix_chain_nth: lprefix_chain_nth n ls = some x. ∃l. l ∈ ls ∧ LNTH n l = SOME x -/
noncomputable def lprefix_chain_nth {α : Type} (n : Nat) (ls : set (llist α)) : Option α :=
  option_some (fun x => ∃ l, ls l ∧ LNTH n l = some x)

/- HOL4: lprefix_lub$build_lprefix_lub_f: build_lprefix_lub_f ls n = OPTION_MAP (λx. (SUC n,x)) (lprefix_chain_nth n ls) -/
noncomputable def build_lprefix_lub_f {α : Type} (ls : set (llist α)) (n : Nat) : Option (Nat × α) :=
  OPTION_MAP (fun x => (n + 1, x)) (lprefix_chain_nth n ls)

/- HOL4: lprefix_lub$build_lprefix_lub: build_lprefix_lub ls = LUNFOLD (build_lprefix_lub_f ls) 0 -/
noncomputable def build_lprefix_lub {α : Type} (ls : set (llist α)) : llist α :=
  LUNFOLD (build_lprefix_lub_f ls) 0

/- HOL4: lprefix_lub$LUB (overload for build_lprefix_lub) -/
noncomputable abbrev LUB {α : Type} := @build_lprefix_lub α

end HOL
