/-
  Auxiliary (part D): the theorems about `ExceptionArityTestProg`.
-/
import CakeML.Aux.MCUPartD.MonadRules
import CakeML.Translator.Monadic.Examples.ExceptionArityTestProg

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL cfHeapsBase semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_monad_translator ml_prog
open ml_translator hiding Eq And write_list
open Aux.M7PartE
open exception_arity_testProg
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {α φ : Type} {ro : Prop} {env : sem_env v} {st : Unit} {cn : «namespace».id modN conN}
  {H : (Unit → hprop) × ffi_proj φ} {a : α → v → Prop} {e e1 e2 e3 : exp}

theorem ari_raise_Fail1 (hc : lookup_cons cn env = some (0, ExnStamp 4)) :
    EvalM ro env st (Raise (Con (some cn) [])) (MONAD a STATE_EXN_TYPE raise_Fail1) H :=
  raise0 hc (E := Fail1) (rfl : _ = _) rfl

theorem ari_raise_Fail2 {i : Int} (hc : lookup_cons cn env = some (1, ExnStamp 5))
    (h : ml_translator.Eval env e (INT i)) :
    EvalM ro env st (Raise (Con (some cn) [e])) (MONAD a STATE_EXN_TYPE (raise_Fail2 i)) H :=
  raise1 hc h (E := Fail2 i) (fun w hw => ⟨w, rfl, hw⟩) rfl

theorem ari_raise_Fail3 {s : HOL.string} {p : Prop} (hc : lookup_cons cn env = some (2, ExnStamp 6))
    (h1 : ml_translator.Eval env e1 (LIST_TYPE CHAR s)) (h2 : ml_translator.Eval env e2 (BOOL p)) :
    EvalM ro env st (Raise (Con (some cn) [e1, e2])) (MONAD a STATE_EXN_TYPE (raise_Fail3 s p)) H :=
  raise2 hc h1 h2 (E := Fail3 s p) (fun w z hw hz => ⟨w, z, rfl, hw, hz⟩) rfl

theorem ari_raise_Fail4 {i : Int} {k : Nat} {s : HOL.string} (hc : lookup_cons cn env = some (3, ExnStamp 7))
    (h1 : ml_translator.Eval env e1 (INT i)) (h2 : ml_translator.Eval env e2 (NUM k))
    (h3 : ml_translator.Eval env e3 (LIST_TYPE CHAR s)) :
    EvalM ro env st (Raise (Con (some cn) [e1, e2, e3])) (MONAD a STATE_EXN_TYPE (raise_Fail4 i k s)) H :=
  raise3 hc h1 h2 h3 (E := Fail4 i k s) (fun w z y hw hz hy => ⟨w, z, y, rfl, hw, hz, hy⟩) rfl

/-- an exception with another constructor has another stamp -/
macro "ari_no" : tactic => `(tactic| (
  intro E ev hE hn
  cases E
  all_goals first
    | exact absurd rfl (hn ())
    | exact absurd rfl (hn _)
    | exact absurd rfl (hn (_, _))
    | exact absurd rfl (hn (_, _, _))
    | (have hE : ev = _ := hE; subst hE; exact ⟨_, _, rfl, by decide⟩)
    | (obtain ⟨_, rfl, _⟩ := hE; exact ⟨_, _, rfl, by decide⟩)
    | (obtain ⟨_, _, rfl, _⟩ := hE; exact ⟨_, _, rfl, by decide⟩)
    | (obtain ⟨_, _, _, rfl, _⟩ := hE; exact ⟨_, _, rfl, by decide⟩)))

theorem ari_handle_Fail1 {a1 : Prop} {a2 : Unit → Prop} {x1 x2 : M Unit α state_exn}
    (hc : lookup_cons cn env = some (0, ExnStamp 4))
    (h1 : a1 → EvalM ro env st e1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st', a2 st' → EvalM ro (write_list [] [] env) st' e2 (MONAD a STATE_EXN_TYPE x2) H)
    (h3 : ∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Fail1, st')) → a2 st')) :
    EvalM ro env st (Handle e1 [(Pcon (some cn) [], e2)]) (MONAD a STATE_EXN_TYPE (handle_Fail1 x1 x2)) H := by
  refine handleK (ι := Unit) (fun _ => Fail1) (fun _ vs => vs = []) (fun x f => handle_Fail1 x (f ()))
    (x2 := fun _ => x2) (a2 := fun st' _ => a2 st') (names := []) ?_ ?_ ?_ ?_ ?_ (nodup_ok _ rfl) rfl hc h1 ?_
    (fun st' _ => h3 st')
  · intro x f s i s1 h
    simp only [handle_Fail1, h]
  · intro x f s h
    dsimp only [handle_Fail1]
    split
    · exact absurd (by assumption) (h () _)
    · rfl
  · rintro s ev hw
    exact ⟨[], hw, rfl, rfl⟩
  · ari_no
  · rintro _ _ _; rfl
  · rintro st' s _ rfl ha
    exact h2 st' ha

theorem ari_handle_Fail2 {a1 : Prop} {a2 : Unit → Int → Prop} {x1 : M Unit α state_exn}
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
  · ari_no
  · rintro _ _ ⟨⟩; rfl
  · rintro st' s _ ⟨w, rfl, hw⟩ ha
    exact h2 st' s w hw ha

theorem ari_handle_Fail3 {a1 : Prop} {a2 : Unit → HOL.string → Prop → Prop} {x1 : M Unit α state_exn}
    {x2 : HOL.string → Prop → M Unit α state_exn} {names : List mlstring}
    (hd : ALL_DISTINCT names) (hl : LENGTH names = 2) (hc : lookup_cons cn env = some (2, ExnStamp 6))
    (h1 : a1 → EvalM ro env st e1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st' s p w z, LIST_TYPE CHAR s w → BOOL p z → a2 st' s p →
      EvalM ro (write_list names [w, z] env) st' e2 (MONAD a STATE_EXN_TYPE (x2 s p)) H)
    (h3 : ∀ st' s p, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail3 s p), st')) → a2 st' s p)) :
    EvalM ro env st (Handle e1 [(Pcon (some cn) (MAP (fun x => Pvar x) names), e2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail3 x1 x2)) H := by
  refine handleK (ι := HOL.string × Prop) (fun i => Fail3 i.1 i.2)
    (fun i vs => ∃ w z, vs = [w, z] ∧ LIST_TYPE CHAR i.1 w ∧ BOOL i.2 z)
    (fun x f => handle_Fail3 x (fun s p => f (s, p))) (x2 := fun i => x2 i.1 i.2) (a2 := fun st' i => a2 st' i.1 i.2)
    ?_ ?_ ?_ ?_ ?_ hd hl hc h1 ?_ (fun st' i => h3 st' i.1 i.2)
  · intro x f s i s1 h
    simp only [handle_Fail3, h]
  · intro x f s h
    dsimp only [handle_Fail3]
    split
    · exact absurd (by assumption) (h (_, _) _)
    · rfl
  · rintro s _ ⟨w, z, rfl, hw⟩
    exact ⟨_, rfl, ⟨w, z, rfl, hw⟩, rfl⟩
  · ari_no
  · rintro ⟨_, _⟩ ⟨_, _⟩ h
    injection h with h k
    exact Prod.ext h k
  · rintro st' s _ ⟨w, z, rfl, hw, hz⟩ ha
    exact h2 st' _ _ w z hw hz ha

theorem ari_handle_Fail4 {a1 : Prop} {a2 : Unit → Int → Nat → HOL.string → Prop} {x1 : M Unit α state_exn}
    {x2 : Int → Nat → HOL.string → M Unit α state_exn} {names : List mlstring}
    (hd : ALL_DISTINCT names) (hl : LENGTH names = 3) (hc : lookup_cons cn env = some (3, ExnStamp 7))
    (h1 : a1 → EvalM ro env st e1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st' i k s w z y, INT i w → NUM k z → LIST_TYPE CHAR s y → a2 st' i k s →
      EvalM ro (write_list names [w, z, y] env) st' e2 (MONAD a STATE_EXN_TYPE (x2 i k s)) H)
    (h3 : ∀ st' i k s, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail4 i k s), st')) → a2 st' i k s)) :
    EvalM ro env st (Handle e1 [(Pcon (some cn) (MAP (fun x => Pvar x) names), e2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail4 x1 x2)) H := by
  refine handleK (ι := Int × Nat × HOL.string) (fun i => Fail4 i.1 i.2.1 i.2.2)
    (fun i vs => ∃ w z y, vs = [w, z, y] ∧ INT i.1 w ∧ NUM i.2.1 z ∧ LIST_TYPE CHAR i.2.2 y)
    (fun x f => handle_Fail4 x (fun i k s => f (i, k, s))) (x2 := fun i => x2 i.1 i.2.1 i.2.2)
    (a2 := fun st' i => a2 st' i.1 i.2.1 i.2.2)
    ?_ ?_ ?_ ?_ ?_ hd hl hc h1 ?_ (fun st' i => h3 st' i.1 i.2.1 i.2.2)
  · intro x f s i s1 h
    simp only [handle_Fail4, h]
  · intro x f s h
    dsimp only [handle_Fail4]
    split
    · exact absurd (by assumption) (h (_, _, _) _)
    · rfl
  · rintro s _ ⟨w, z, y, rfl, hw⟩
    exact ⟨_, rfl, ⟨w, z, y, rfl, hw⟩, rfl⟩
  · ari_no
  · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    injection h with h k l
    exact Prod.ext h (Prod.ext k l)
  · rintro st' s _ ⟨w, z, y, rfl, hw, hz, hy⟩ ha
    exact h2 st' _ _ _ w z y hw hz hy ha

/-! certificates -/

theorem ari_raise1 (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE BOOL) (MONAD NUM STATE_EXN_TYPE)
      exception_arity_testProg.raise1 raise1_v := by
  refine clM fun st w b hb => ifM (varE rfl hb) (fun h => ?_) (fun h => ?_)
  · exact congrM (retM (litNum 1 (by decide))) (if_pos h).symm
  · exact congrM (ari_raise_Fail1 (cons_ok rfl)) (if_neg h).symm

theorem ari_raise2 (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE INT) (MONAD a STATE_EXN_TYPE)
      exception_arity_testProg.raise2 raise2_v :=
  clM fun _ _ _ hb => ari_raise_Fail2 (cons_ok rfl) (varE rfl hb)

theorem ari_raise3 (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE (LIST_TYPE CHAR))
      (ArrowM False (STATE_STORE, p) (PURE BOOL) (MONAD a STATE_EXN_TYPE))
      exception_arity_testProg.raise3 raise3_v :=
  clM fun _ _ _ hb => funM fun _ _ _ hc => ari_raise_Fail3 (cons_ok rfl) (varE rfl hb) (varE rfl hc)

theorem ari_raise4 (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE INT) (ArrowM False (STATE_STORE, p) (PURE NUM)
      (ArrowM False (STATE_STORE, p) (PURE (LIST_TYPE CHAR)) (MONAD a STATE_EXN_TYPE))) raise4 raise4_v :=
  clM fun _ _ _ hb => funM fun _ _ _ hc => funM fun _ _ _ hd =>
    ari_raise_Fail4 (cons_ok rfl) (varE rfl hb) (varE rfl hc) (varE rfl hd)

theorem ari_handle1 (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE a) (MONAD a STATE_EXN_TYPE) handle1 handle1_v :=
  clM fun _ _ _ hb => ari_handle_Fail1 (a1 := True) (a2 := fun _ => True) (cons_ok rfl)
    (fun _ => retM (varE rfl hb)) (fun _ _ => retM (varE rfl hb)) (fun _ => ⟨trivial, fun _ => trivial⟩)

theorem ari_handle2 (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE a) (MONAD a STATE_EXN_TYPE) handle2 handle2_v :=
  clM fun _ _ _ hb => ari_handle_Fail2 (names := [mlit "v1"]) (a1 := True) (a2 := fun _ _ => True)
    (nodup_ok _ rfl) rfl (cons_ok rfl)
    (fun _ => retM (varE rfl hb)) (fun _ _ _ _ _ => retM (varE rfl hb)) (fun _ _ => ⟨trivial, fun _ => trivial⟩)

theorem ari_handle3 (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE a) (MONAD a STATE_EXN_TYPE) handle3 handle3_v :=
  clM fun _ _ _ hb => ari_handle_Fail3 (names := [mlit "v2", mlit "v1"]) (a1 := True) (a2 := fun _ _ _ => True)
    (nodup_ok _ rfl) rfl (cons_ok rfl)
    (fun _ => retM (varE rfl hb)) (fun _ _ _ _ _ _ _ _ => retM (varE rfl hb))
    (fun _ _ _ => ⟨trivial, fun _ => trivial⟩)

theorem ari_handle4 (p : ffi_proj φ) :
    ArrowP False (STATE_STORE, p) (PURE a) (MONAD a STATE_EXN_TYPE) handle4 handle4_v :=
  clM fun _ _ _ hb => ari_handle_Fail4 (names := [mlit "v3", mlit "v2", mlit "v1"]) (a1 := True)
    (a2 := fun _ _ _ _ => True) (nodup_ok _ rfl) rfl (cons_ok rfl)
    (fun _ => retM (varE rfl hb)) (fun _ _ _ _ _ _ _ _ _ _ _ => retM (varE rfl hb))
    (fun _ _ _ _ => ⟨trivial, fun _ => trivial⟩)

end Aux.MCUPartD
