import CakeML.Prelude.M23Library
import CakeML.Compiler.Scheme.SchemeParsingDefs
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Scheme.SchemeValues
import CakeML.Compiler.Scheme.SchemeAstDefs
import CakeML.Hol4.Facts
import CakeML.Hol4.Lists

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors scheme_parsing scheme_values
set_option hol4.v2 true
set_option hol4.v3 true

namespace scheme_parsing
set_option autoImplicit false
open HOL
open scheme_values (v v_size)

/- HOL4: ∀b c cs ys. read_bool (STRING c cs) = SOME (b,ys) ⇒ STRLEN ys ≤ STRLEN cs -/
theorem read_bool_length (b : Prop) (c : char) (cs : List char) (ys : List char) :
    read_bool (c :: cs) = some (b, ys) → LENGTH ys ≤ LENGTH cs := by
  hol4 ⟨⟩ (Cases_on cs
  \\ rw_ [read_bool_def, delimits_next_def])

/- HOL4: ∀l h c cs n ys f acc x. read_num l h f x acc (STRING c cs) = SOME (n,ys) ⇒ STRLEN ys ≤ STRLEN cs -/
theorem read_num_length (l : char) (h : char) (c : char) (cs : List char) (n : Nat) (ys : List char) (f : Nat) (acc : Nat) (x : Nat) :
    read_num l h f x acc (c :: cs) = some (n, ys) → LENGTH ys ≤ LENGTH cs := by
  induction cs generalizing l h c n ys f acc x with
  | nil => rw [read_num]; simp only [delimits_next]; split <;> simp +contextual [LENGTH]
  | cons d cs ih =>
    rw [read_num]; dsimp only
    split
    · split
      · simp +contextual [LENGTH]
      · exact fun e => Nat.le_succ_of_le (ih _ _ _ _ _ _ _ _ e)
    · simp

/- HOL4: ∀w c cs ys. read_word (STRING c cs) = SOME (w,ys) ⇒ STRLEN ys ≤ STRLEN cs -/
theorem read_word_length (w : List char) (c : char) (cs : List char) (ys : List char) :
    read_word (c :: cs) = some (w, ys) → LENGTH ys ≤ LENGTH cs := by
  hol4 ⟨w c cs ys⟩ (Induct_on cs
  \\ rw_ [Once read_word_def, delimits_next_def]
  \\ gvs [AllCaseEqs]
  \\ last_x_assum drule
  \\ rw_ [])

/- HOL4: ∀cs. STRLEN (end_line cs) < SUC (STRLEN cs) -/
theorem end_line_length (cs : List char) : LENGTH (end_line cs) < Nat.succ (LENGTH cs) := by
  hol4 ⟨cs⟩ (Induct
  \\ rw_ [end_line_def])

/- HOL4: ∀p ls. pair_to_list p = SOME ls ⇒ v_size p = list_size v_size ls -/
theorem pair_to_list_size (p : v) (ls : List v) : pair_to_list p = some ls → v_size p = list_size v_size ls := by
  hol4 ⟨p ls⟩ (Induct_on p
  \\ simp_ [pair_to_list_def, list_size_def, v_size_def]
  \\ rpt strip_tac
  \\ gvs [AllCaseEqs, list_size_def])

end scheme_parsing
