import CakeML.Prelude.Llist

namespace HOL

/- HOL4: lprefix_lub$build_lprefix_lub (LUB) -/
noncomputable def build_lprefix_lub {α : Type} (ls : set (llist α)) : llist α :=
  SELECT (lprefix_lub ls)

/- HOL4: lprefix_lub$LUB (overload for build_lprefix_lub) -/
noncomputable abbrev LUB {α : Type} := @build_lprefix_lub α

end HOL
