import Lean.Elab.Term
import CakeML.Prelude.String
/-! `chars% "ab"` is the list `[HOL.CHR 97, HOL.CHR 98]`, HOL4's form of a string. `HOL.lit "ab"` is equal to it, but to see this Lean has to compute the
characters of the string, and the time for that grows with the square of the length: for the compiler's help text of 4,369 characters it would be about half
an hour and 50 GB. The definitions of the compiler's long texts therefore use this form. -/
open Lean Elab Term in
elab "chars% " s:str : term => do
  let ch := Lean.mkConst `HOL.char
  return s.getString.toList.foldr (fun c l => mkApp3 (Lean.mkConst ``List.cons [levelZero]) ch (mkApp (Lean.mkConst `HOL.CHR) (mkNatLit c.toNat)) l)
    (mkApp (Lean.mkConst ``List.nil [levelZero]) ch)
example : (chars% "ab") = HOL.lit "ab" := rfl
