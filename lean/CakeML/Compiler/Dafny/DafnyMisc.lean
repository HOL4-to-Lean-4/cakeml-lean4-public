import CakeML.Prelude.M23Library
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors 
hol4_simps 
set_option hol4.v2 true

namespace dafny_misc
set_option autoImplicit false
open HOL

/- HOL4: ∀xs ys. OPT_MMAP f xs = SOME ys ⇒ LENGTH ys = LENGTH xs -/
theorem OPT_MMAP_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (f : α → Option β) (xs : List α) (ys : List β) :
    OPT_MMAP f xs = some ys → LENGTH ys = LENGTH xs := by
  hol4 ⟨xs ys⟩ (Induct
  \\ simp_ [OPT_MMAP_def]
  \\ gen_tac
  \\ Cases
  \\ simp_ [OPT_MMAP_def])

/- HOL4: ∀xs. MEM (x,y) xs ⇒ MEM x (MAP FST xs) -/
theorem MEM_MAP_FST {α β : Type} [Nonempty α] [Nonempty β] (x : α) (y : β) (xs : List (α × β)) :
    MEM (x, y) xs → MEM x (MAP Prod.fst xs) := by
  hol4 ⟨xs⟩ (Induct
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs [])

end dafny_misc
