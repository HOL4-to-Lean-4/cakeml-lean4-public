import CakeML.Prelude.FirstOrder
import CakeML.Prelude.Fmsp

noncomputable section
namespace rmfmap
open HOL term subst fmsp

/- HOL4: rmfmap$TERMREL
  (TERMREL AB (Var n) t ⇔ t = Var n) ∧
  (TERMREL AB (Pair t11 t12) t ⇔ ∃t21 t22. t = Pair t21 t22 ∧
                                       TERMREL AB t11 t21 ∧ TERMREL AB t12 t22) ∧
  (TERMREL AB (Const c1) t ⇔ ∃c2. AB c1 c2 ∧ t = Const c2) -/
def TERMREL (AB : α → β → Prop) : term.term α → term.term β → Prop
  | .Var n, .Var m => n = m
  | .Pair a b, .Pair c d => TERMREL AB a c ∧ TERMREL AB b d
  | .Const a, .Const b => AB a b
  | _, _ => False

/- HOL4: rmfmap$svR sp u v = vR (sp2fm sp) u v -/
def svR (sp : spt (term.term α)) := vR (sp2fm sp)

/- HOL4: rmfmap$swfs sp = wfs (sp2fm sp) -/
def swfs (sp : spt (term.term α)) := wfs (sp2fm sp)

end rmfmap
end
