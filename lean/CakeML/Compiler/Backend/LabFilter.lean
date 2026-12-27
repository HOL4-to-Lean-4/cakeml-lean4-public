import CakeML.Compiler.Backend.LabLang

noncomputable section
namespace lab_filter
open HOL labLang

/- HOL4: not_skip l = case l of Asm (Asmi (Inst Skip)) _ _ => F | _ => T -/
def not_skip : line → Prop
  | .Asm (.Asmi (.Inst .Skip)) _ _ => False
  | _ => True

/- HOL4:
  (filter_skip [] = []) /\
  (filter_skip (Section n xs md :: rest) =
     Section n (FILTER not_skip xs) md :: filter_skip rest)
-/
def filter_skip : prog → prog
  | [] => []
  | .Section n xs md :: rest =>
      Section n (FILTER not_skip xs) md :: filter_skip rest

/- HOL4:
   ∀ls. filter_skip ls = MAP (λx. case x of Section n xs md => Section n (FILTER not_skip xs) md) ls
-/
theorem filter_skip_MAP :
    ∀ ls : prog, filter_skip ls =
      MAP (fun x : sec => match x with
        | .Section n xs md => Section n (FILTER not_skip xs) md) ls := by
  intro ls
  induction ls with
  | nil => rfl
  | cons sec rest ih =>
    cases sec
    rw [filter_skip, ih]
    rfl

end lab_filter
