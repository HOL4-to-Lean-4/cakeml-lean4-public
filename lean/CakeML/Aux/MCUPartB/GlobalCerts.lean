/-
  Auxiliary (part B of the saved certificates): the test functions and the exceptions of the example with a global state.
-/
import CakeML.Aux.MCUPartB.MonadRules
import CakeML.Translator.Monadic.Examples.ArrayGlobalStateProg

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL cfHeapsBase semanticPrimitives mlstring ast «namespace» ml_monadBase ml_prog
open ml_monad_translatorBase array_global_stateProg
open ml_monad_translator (EvalM MONAD ArrowP ArrowM PURE write_list LIST_CONJ EvalM_raise EvalM_handle)
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section
variable {φ : Type} (p : ffi_proj φ)

theorem gTest1 : ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test1 test1_v :=
  clM fun _ _ _ h => bindM (refGet at0 (look rfl)) fun _ _ hw => retM (numAdd (varE rfl h) (varE rfl hw))

theorem gTest2 : ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test2 test2_v :=
  clM fun _ _ _ h => letRetM (fun _ => rfl) (rSub at2 rfl (lookC rfl) (look rfl) (varE rfl h))

theorem gTest3 : ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test3 test3_v :=
  clM fun _ _ _ h => letRetM (fun _ => rfl) (fSub at6 rfl (lookC rfl) (look rfl) (varE rfl h))

theorem gTest4 : ArrowP False (STATE_REFERENCES, p) (PURE NUM)
    (ArrowM False (STATE_REFERENCES, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE)) test4 test4_v :=
  clM2 fun _ _ _ _ _ h1 h2 => rUpd at2 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl)
    (varE rfl h1) (varE rfl h2)

theorem gTest5 : ArrowP False (STATE_REFERENCES, p) (PURE NUM)
    (ArrowM False (STATE_REFERENCES, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE)) test5 test5_v :=
  clM2 fun _ _ _ _ _ h1 h2 => fUpd at6 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl)
    (varE rfl h1) (varE rfl h2)

theorem gTest6 : ArrowP False (STATE_REFERENCES, p) (PURE NUM)
    (ArrowM False (STATE_REFERENCES, p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE)) test6 test6_v :=
  clM2 fun _ _ _ _ _ h1 h2 => rAlloc (get := state_references.rarray1)
    (set := fun x s => {s with rarray1 := x}) at2 (fun _ _ => rfl) (fun _ _ => rfl) (look rfl)
    (varE rfl h1) (varE rfl h2)

theorem gTest7 : ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test7 test7_v :=
  clM fun _ _ _ h => bindM (bSub at8 rfl (lookC rfl) (look rfl) (varE rfl h)) fun _ _ hw =>
    seqM (bUpd at8 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (varE rfl h)
      (add8E (varE rfl hw) (lit8 _))) fun _ => bLen at8 (look rfl)

theorem gTest8 : ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test8 test8_v :=
  clM fun _ _ _ h => seqM (rbAlloc at4 (fun _ _ => rfl) (fun _ _ => rfl) (look rfl) (varE rfl h) (lit8 _)) fun _ =>
    bindM (rbSub at4 rfl (lookC rfl) (look rfl) (litNum 0 (by decide))) fun _ _ hw =>
    seqM (rbUpd at4 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (litNum 0 (by decide))
      (add8E (varE rfl hw) (lit8 _))) fun _ => rbLen at4 (look rfl)

theorem gTest9 : ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test9 test9_v :=
  clM fun _ _ _ h => bindM (bitSub at9 rfl (lookC rfl) (look rfl) (varE rfl h)) fun _ _ hw =>
    seqM (bitUpd at9 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (varE rfl h)
      (notE (varE rfl hw))) fun _ => bitLen at9 (look rfl)

theorem gTest10 : ArrowP False (STATE_REFERENCES, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) test10 test10_v :=
  clM fun _ _ _ h => seqM (rbitAlloc at5 (fun _ _ => rfl) (fun _ _ => rfl) (look rfl) (varE rfl h)) fun _ =>
    bindM (rbitSub at5 rfl (lookC rfl) (look rfl) (litNum 0 (by decide))) fun _ _ hw =>
    seqM (rbitUpd at5 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (litNum 0 (by decide))
      (notE (varE rfl hw))) fun _ => rbitLen at5 (look rfl)
end

/-! exceptions -/

section
variable {α δ : Type} {ro : Prop} {env : sem_env v} {st : state_references} {a : α → v → Prop}
  {H : (state_references → hprop) × ffi_proj δ} {name : «namespace».id modN conN}

theorem gRaiseSubscript (h : lookup_cons name env = some (0, ExnStamp 3)) :
    EvalM ro env st (ast.Raise (ast.Con (some name) [])) (MONAD a STATE_EXN_TYPE raise_Subscript) H := by
  refine EvalM_raise ro env st name 3 STATE_EXN_TYPE [] 0 Subscript [] raise_Subscript a H ?_ rfl rfl rfl h ?_
  · intro values hl _
    cases values with
    | nil => rfl
    | cons x l => cases hl
  · simp [LIST_CONJ, MAP, ZIP]

theorem gRaiseFail {e1 : string} {x : ast.exp} (h : lookup_cons name env = some (1, ExnStamp 4))
    (hx : ml_translator.Eval env x (LIST_TYPE CHAR e1)) :
    EvalM ro env st (ast.Raise (ast.Con (some name) [x])) (MONAD a STATE_EXN_TYPE (raise_Fail e1)) H := by
  refine EvalM_raise ro env st name 4 STATE_EXN_TYPE [LIST_TYPE CHAR e1] 1 (Fail e1) [x] (raise_Fail e1) a H
    ?_ rfl rfl rfl h ?_
  · intro values hl hv
    match values, hl, hv with
    | [w], _, hv =>
      simp only [LIST_CONJ, MAP, ZIP, List.map_cons, List.map_nil, List.mem_singleton, forall_eq] at hv
      exact ⟨w, rfl, hv⟩
  · simp only [LIST_CONJ, MAP, ZIP, List.map_cons, List.map_nil, List.mem_singleton, forall_eq]
    exact hx

theorem gHandleSubscript [Nonempty δ] {exp1 exp2 : ast.exp} {x1 x2 : M state_references α state_exn} {a1 : Prop}
    {a2 : state_references → Prop} (h : lookup_cons name env = some (0, ExnStamp 3))
    (h1 : a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st', a2 st' → EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun s => x2 s)) H)
    (h3 : ∀ st', a1 ∧ (CONTAINER (x1 st = (.M_failure Subscript, st')) → a2 st')) :
    EvalM ro env st (ast.Handle exp1 [(ast.Pcon (some name) [], exp2)])
      (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H := by
  refine EvalM_handle ro env st a1 exp1 exp2 name 3 (fun E => E = Subscript) (fun _ ps => ps = []) STATE_EXN_TYPE
    (fun x f => handle_Subscript x (f Subscript)) x1 (fun _ => x2) 0 (fun s _ => a2 s) [] a H
    ?_ ?_ ?_ ?_ (by simp [ALL_DISTINCT]) rfl h ⟨h1, ?_⟩ ?_
  · rintro s _ s1 rfl he
    simp only [handle_Subscript, he]
  · intro s hn
    simp only [handle_Subscript]
    split
    · rename_i t he
      exact (hn _ _ rfl he).elim
    · rfl
  · rintro _ ev hv rfl
    exact ⟨[], hv, rfl, rfl⟩
  · intro E ev hv hn
    cases E with
    | Fail s =>
      obtain ⟨u, rfl, _⟩ := hv
      exact ⟨[u], 4, rfl, by decide⟩
    | Subscript => exact (hn rfl).elim
  · rintro s E _ rfl ha
    exact h2 s ha
  · intro s E
    refine ⟨(h3 s).1, fun hc => (h3 s).2 ?_⟩
    obtain ⟨he, rfl⟩ := (show _ ∧ _ from hc)
    exact he

theorem gHandleFail [Nonempty δ] {exp1 exp2 : ast.exp} {x1 : M state_references α state_exn}
    {x2 : string → M state_references α state_exn} {a1 : Prop} {a2 : state_references → string → Prop}
    {names : List mlstring} (hd : ALL_DISTINCT names) (hl : LENGTH names = 1)
    (h : lookup_cons name env = some (1, ExnStamp 4))
    (h1 : a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st' e1 v1, LIST_TYPE CHAR e1 v1 → a2 st' e1 →
      EvalM ro (write_list names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun s => x2 e1 s)) H)
    (h3 : ∀ st' e1, a1 ∧ (CONTAINER (x1 st = (.M_failure (Fail e1), st')) → a2 st' e1)) :
    EvalM ro env st (ast.Handle exp1 [(ast.Pcon (some name) (MAP (fun x => ast.Pvar x) names), exp2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H := by
  let arg : state_exn → string := fun E => match E with | .Fail s => s | .Subscript => []
  refine EvalM_handle ro env st a1 exp1 exp2 name 4 (fun E => ∃ s, E = Fail s)
    (fun E ps => ∃ w, ps = [w] ∧ LIST_TYPE CHAR (arg E) w) STATE_EXN_TYPE
    (fun x f => handle_Fail x (fun s => f (Fail s))) x1 (fun E => x2 (arg E)) 1 (fun s E => a2 s (arg E)) names a H
    ?_ ?_ ?_ ?_ hd hl h ⟨h1, ?_⟩ ?_
  · rintro s _ s1 ⟨t, rfl⟩ he
    simp only [handle_Fail, he]
  · intro s hn
    simp only [handle_Fail]
    split
    · rename_i t u he
      exact (hn _ _ ⟨_, rfl⟩ he).elim
    · rfl
  · rintro _ ev hv ⟨t, rfl⟩
    obtain ⟨u, rfl, hu⟩ := hv
    exact ⟨[u], rfl, ⟨u, rfl, hu⟩, rfl⟩
  · intro E ev hv hn
    cases E with
    | Fail s => exact (hn ⟨s, rfl⟩).elim
    | Subscript => exact ⟨[], 3, hv, by decide⟩
  · rintro s E _ ⟨w, rfl, hw⟩ ha
    exact h2 s _ w hw ha
  · intro s E
    refine ⟨(h3 s []).1, fun hc => (h3 s _).2 ?_⟩
    obtain ⟨he, t, rfl⟩ := (show _ ∧ _ from hc)
    exact he
end

end Aux.MCUPartB
end
