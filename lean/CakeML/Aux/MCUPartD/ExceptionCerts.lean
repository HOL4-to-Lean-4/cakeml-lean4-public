/-
  Auxiliary (part D): the theorems about `ExceptionProg`.
-/
import CakeML.Aux.MCUPartD.MonadRules
import CakeML.Aux.MCUPartD.Tactic
import CakeML.Translator.Monadic.Examples.ExceptionProg

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL cfHeapsBase semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_monad_translator ml_prog
open ml_translator hiding Eq And write_list
open Aux.M7PartE
open exceptionProg
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
variable {α φ : Type} {ro : Prop} {env : sem_env v} {st : Unit} {cn : «namespace».id modN conN}
  {H : (Unit → hprop) × ffi_proj φ} {a : α → v → Prop} {e e1 e2 : exp}

theorem exc_raise_Fail1 {s : HOL.string} (hc : lookup_cons cn env = some (1, ExnStamp 4))
    (h : ml_translator.Eval env e (LIST_TYPE CHAR s)) :
    EvalM ro env st (Raise (Con (some cn) [e])) (MONAD a STATE_EXN_TYPE (raise_Fail1 s)) H :=
  raise1 hc h (E := Fail1 s) (fun w hw => ⟨w, rfl, hw⟩) rfl

theorem exc_raise_Fail2 {i : Int} (hc : lookup_cons cn env = some (1, ExnStamp 5))
    (h : ml_translator.Eval env e (INT i)) :
    EvalM ro env st (Raise (Con (some cn) [e])) (MONAD a STATE_EXN_TYPE (raise_Fail2 i)) H :=
  raise1 hc h (E := Fail2 i) (fun w hw => ⟨w, rfl, hw⟩) rfl

theorem exc_handle_Fail1 {a1 : Prop} {a2 : Unit → HOL.string → Prop} {x1 : M Unit α state_exn}
    {x2 : HOL.string → M Unit α state_exn} {names : List mlstring}
    (hd : ALL_DISTINCT names) (hl : LENGTH names = 1) (hc : lookup_cons cn env = some (1, ExnStamp 4))
    (h1 : a1 → EvalM ro env st e1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st' s w, LIST_TYPE CHAR s w → a2 st' s →
      EvalM ro (write_list names [w] env) st' e2 (MONAD a STATE_EXN_TYPE (x2 s)) H)
    (h3 : ∀ st' s, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail1 s), st')) → a2 st' s)) :
    EvalM ro env st (Handle e1 [(Pcon (some cn) (MAP (fun x => Pvar x) names), e2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail1 x1 x2)) H := by
  refine handleK Fail1 (fun s vs => ∃ w, vs = [w] ∧ LIST_TYPE CHAR s w) handle_Fail1 ?_ ?_ ?_ ?_ ?_ hd hl hc h1 ?_ h3
  · intro x f s i s1 h
    simp only [handle_Fail1, h]
  · intro x f s h
    unfold handle_Fail1
    split
    · exact absurd (by assumption) (h _ _)
    · rfl
  · rintro s _ ⟨w, rfl, hw⟩
    exact ⟨_, rfl, ⟨w, rfl, hw⟩, rfl⟩
  · intro E ev hE hn
    cases E with
    | Fail1 s => exact absurd rfl (hn s)
    | Fail2 i => obtain ⟨w, rfl, _⟩ := hE; exact ⟨_, _, rfl, by decide⟩
  · rintro _ _ ⟨⟩; rfl
  · rintro st' s _ ⟨w, rfl, hw⟩ ha
    exact h2 st' s w hw ha

theorem exc_handle_Fail2 {a1 : Prop} {a2 : Unit → Int → Prop} {x1 : M Unit α state_exn}
    {x2 : Int → M Unit α state_exn} {names : List mlstring}
    (hd : ALL_DISTINCT names) (hl : LENGTH names = 1) (hc : lookup_cons cn env = some (1, ExnStamp 5))
    (h1 : a1 → EvalM ro env st e1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st' s w, INT s w → a2 st' s →
      EvalM ro (write_list names [w] env) st' e2 (MONAD a STATE_EXN_TYPE (x2 s)) H)
    (h3 : ∀ st' s, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail2 s), st')) → a2 st' s)) :
    EvalM ro env st (Handle e1 [(Pcon (some cn) (MAP (fun x => Pvar x) names), e2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail2 x1 x2)) H := by
  refine handleK Fail2 (fun s vs => ∃ w, vs = [w] ∧ INT s w) handle_Fail2 ?_ ?_ ?_ ?_ ?_ hd hl hc h1 ?_ h3
  · intro x f s i s1 h
    simp only [handle_Fail2, h]
  · intro x f s h
    unfold handle_Fail2
    split
    · exact absurd (by assumption) (h _ _)
    · rfl
  · rintro s _ ⟨w, rfl, hw⟩
    exact ⟨_, rfl, ⟨w, rfl, hw⟩, rfl⟩
  · intro E ev hE hn
    cases E with
    | Fail1 s => obtain ⟨w, rfl, _⟩ := hE; exact ⟨_, _, rfl, by decide⟩
    | Fail2 i => exact absurd rfl (hn i)
  · rintro _ _ ⟨⟩; rfl
  · rintro st' s _ ⟨w, rfl, hw⟩ ha
    exact h2 st' s w hw ha

theorem exc_assert (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE BOOL) (MONAD UNIT_TYPE STATE_EXN_TYPE) «assert» assert_v := by
  refine clM fun st w b hb => ifM (varE rfl hb) (fun h => ?_) (fun h => ?_)
  · refine congrM (f := raise_Fail1 (HOL.lit "assert")) ?_ (if_pos h).symm
    refine exc_raise_Fail1 (cons_ok rfl) (congrE (T := LIST_TYPE CHAR) (by mcx []) rfl)
  · exact congrM (retM unitE) (if_neg h).symm

theorem exc_decrease (p : ffi_proj φ) (st : Unit) {n : Nat} (hs : decrease_side st n) :
    ArrowP False (STATE_STORE, p) (EqSt (PURE (ml_translator.Eq NUM n)) st) (MONAD NUM STATE_EXN_TYPE)
      decrease decrease_v := by
  refine clStM fun w hw => ?_
  refine bindS (y := «assert» (n > 0)) (f := fun _ => st_ex_return (n - 1))
    (apM rfl (exc_assert p) (numGt (varE rfl hw) (litNum 0 (by decide)))) fun z w' _ hz => ?_
  exact retM (numSub (hs hz) (varE rfl hw) (litNum 1 (by decide)))

theorem exc_handle_decrease (p : ffi_proj φ) (st : Unit) {n : Nat} (hs : handle_decrease_side st n) :
    ArrowP False (STATE_STORE, p) (EqSt (PURE (ml_translator.Eq NUM n)) st) (MONAD NUM STATE_EXN_TYPE)
      handle_decrease handle_decrease_v := by
  refine clStM fun w hw => ?_
  refine exc_handle_Fail1 (names := [mlit "v1"]) (a1 := True) (a2 := fun _ _ => True) (nodup_ok _ rfl) rfl
    (cons_ok rfl) (fun _ => appStM (varM rfl (exc_decrease p st hs)) (varE rfl hw)) (fun st' s w' _ _ => ?_)
    (fun _ _ => ⟨trivial, fun _ => trivial⟩)
  exact retM (litNum 0 (by decide))

end Aux.MCUPartD
