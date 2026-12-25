import CakeML.Compiler.Backend.WordLang

open Classical
noncomputable section
namespace word_remove
open HOL wordLang

/- HOL4: remove_must_terminate (Seq p0 p1) = Seq (remove_must_terminate p0) (remove_must_terminate p1) /\
  remove_must_terminate (If cmp r1 ri e2 e3) = If cmp r1 ri (remove_must_terminate e2) (remove_must_terminate e3) /\
  remove_must_terminate (MustTerminate p) = remove_must_terminate p /\
  remove_must_terminate (Call ret dest args h) =
    let ret = case ret of NONE => NONE | SOME (v,cutset,ret_handler,l1,l2) =>
      SOME (v,cutset,remove_must_terminate ret_handler,l1,l2) in
    let h = case h of NONE => NONE | SOME (v,prog,l1,l2) => SOME (v,remove_must_terminate prog,l1,l2) in
      Call ret dest args h /\
  remove_must_terminate (Loop names body exit_names) = Loop names (remove_must_terminate body) exit_names /\
  remove_must_terminate prog = prog -/
def remove_must_terminate_fuel : Nat → wordLang.prog → wordLang.prog
  | 0, p => p
  | fuel + 1, .Seq p q => .Seq (remove_must_terminate_fuel fuel p) (remove_must_terminate_fuel fuel q)
  | fuel + 1, .If cmp r ri p q => .If cmp r ri (remove_must_terminate_fuel fuel p) (remove_must_terminate_fuel fuel q)
  | fuel + 1, .MustTerminate p => remove_must_terminate_fuel fuel p
  | fuel + 1, .Call ret dest args h =>
      let ret' := ret.map fun (v, cuts, handler, l1, l2) =>
        (v, cuts, remove_must_terminate_fuel fuel handler, l1, l2)
      let h' := h.map fun (v, p, l1, l2) => (v, remove_must_terminate_fuel fuel p, l1, l2)
      .Call ret' dest args h'
  | fuel + 1, .Loop names body exits => .Loop names (remove_must_terminate_fuel fuel body) exits
  | _, p => p

def remove_must_terminate (p : wordLang.prog) : wordLang.prog :=
  remove_must_terminate_fuel (sizeOf p) p

end word_remove

namespace Aux.M12PartH
open wordLang word_remove

theorem remove_fuel_eq (f g : Nat) (p : prog)
    (hf : sizeOf p ≤ f) (hg : sizeOf p ≤ g) :
    remove_must_terminate_fuel f p = remove_must_terminate_fuel g p := by
  induction f generalizing g p with
  | zero => cases p <;> simp_all
  | succ f ih =>
    cases g with
    | zero => cases p <;> simp_all
    | succ g =>
      cases p <;> simp_all [remove_must_terminate_fuel]
      case Call ret dest args handler =>
        rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
          rcases handler with _ | ⟨v', q, l1', l2'⟩ <;>
          simp_all
        all_goals first
          | (apply ih <;> omega)
          | (constructor <;> apply ih <;> omega)
      all_goals first
        | (apply ih <;> omega)
        | (constructor <;> apply ih <;> omega)

theorem remove_fuel (f : Nat) (p : prog) (h : sizeOf p ≤ f) :
    remove_must_terminate_fuel f p = remove_must_terminate p :=
  remove_fuel_eq f (sizeOf p) p h (Nat.le_refl _)

end Aux.M12PartH

namespace word_remove
open HOL wordLang

/- HOL4: ∀prog. remove_must_terminate prog = PMATCH prog [PMATCH_ROW Seq, PMATCH_ROW If, PMATCH_ROW MustTerminate, PMATCH_ROW Call, PMATCH_ROW Loop, PMATCH_ROW identity] -/
theorem remove_must_terminate_pmatch : ∀ prog, remove_must_terminate prog = match prog with
  | .Seq p q => .Seq (remove_must_terminate p) (remove_must_terminate q)
  | .If cmp r ri p q => .If cmp r ri (remove_must_terminate p) (remove_must_terminate q)
  | .MustTerminate p => remove_must_terminate p
  | .Call ret dest args h => .Call (ret.map (fun (v, cuts, handler, l1, l2) => (v, cuts, remove_must_terminate handler, l1, l2))) dest args (h.map (fun (v, p, l1, l2) => (v, remove_must_terminate p, l1, l2)))
  | .Loop names body exits => .Loop names (remove_must_terminate body) exits
  | p => p := by
  intro p
  unfold remove_must_terminate
  generalize hf : sizeOf p = f
  cases f with
  | zero => cases p <;> simp_all
  | succ f =>
    cases p <;> simp_all [remove_must_terminate_fuel]
    case Call ret dest args handler =>
      rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
        rcases handler with _ | ⟨v', q, l1', l2'⟩ <;> simp_all
      all_goals first
        | (apply Aux.M12PartH.remove_fuel_eq <;> omega)
        | (constructor <;> apply Aux.M12PartH.remove_fuel_eq <;> omega)
    all_goals first
      | (apply Aux.M12PartH.remove_fuel_eq <;> omega)
      | (constructor <;> apply Aux.M12PartH.remove_fuel_eq <;> omega)

end word_remove
