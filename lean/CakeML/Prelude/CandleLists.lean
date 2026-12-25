import CakeML.Prelude.LlistExtra
import CakeML.Prelude.BasisOperations

noncomputable section
namespace HOL

/- HOL4: list$UNIQUE e L = ?L1 L2. (L1 ++ [e] ++ L2 = L) /\ ~MEM e L1 /\ ~MEM e L2 -/
def UNIQUE {α : Type} (e : α) (l : List α) :=
  ∃ a b, a ++ [e] ++ b = l ∧ e ∉ a ∧ e ∉ b

/- HOL4: relation$INVOL f = (f o f = I) -/
def INVOL {α : Type} (f : α → α) := f ∘ f = id

/- HOL4: llist$LFILTER
   LFILTER P ll = if ~ exists P ll then LNIL
                  else if P (THE (LHD ll)) then
                    LCONS (THE (LHD ll)) (LFILTER P (THE (LTL ll)))
                  else LFILTER P (THE (LTL ll)) -/
def LFILTER {α : Type} (p : α → Prop) (ll : llist α) : llist α :=
  LUNFOLD (fun start =>
    (OLEAST (fun i => start ≤ i ∧ ∃ x, LNTH i ll = some x ∧ p x)).bind
      (fun i => (LNTH i ll).map fun x => (i+1,x))) 0

/- HOL4: lprefix_lub$less_opt
   (less_opt n NONE ⇔ T) ∧ (less_opt n (SOME m) ⇔ n < m) -/
def less_opt (n : Nat) : Option Nat → Prop
  | none => True
  | some m => n < m

end HOL
