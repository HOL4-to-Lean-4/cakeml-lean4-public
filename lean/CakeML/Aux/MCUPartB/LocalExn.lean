/-
  Auxiliary (part B of the saved certificates): the exceptions of the example with a local state.
-/
import CakeML.Aux.MCUPartB.MonadRules
import CakeML.Translator.Monadic.Examples.ArrayLocalStateProg

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL cfHeapsBase semanticPrimitives mlstring ast «namespace» ml_monadBase ml_prog
open ml_monad_translatorBase array_local_stateProg
open ml_monad_translator (EvalM MONAD ArrowP ArrowM PURE write_list LIST_CONJ EvalM_raise EvalM_handle)
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {α δ : Type} {ro : Prop} {env : sem_env v} {st : state_refs} {a : α → v → Prop}
  {H : (state_refs → hprop) × ffi_proj δ} {name : «namespace».id modN conN}

theorem lRaiseSubscript (h : lookup_cons name env = some (0, ExnStamp 3)) :
    EvalM ro env st (ast.Raise (ast.Con (some name) [])) (MONAD a STATE_EXN_TYPE raise_Subscript) H := by
  refine EvalM_raise ro env st name 3 STATE_EXN_TYPE [] 0 Subscript [] raise_Subscript a H ?_ rfl rfl rfl h ?_
  · intro values hl _
    cases values with
    | nil => rfl
    | cons x l => cases hl
  · simp [LIST_CONJ, MAP, ZIP]

theorem lRaiseFail {e1 : string} {x : ast.exp} (h : lookup_cons name env = some (1, ExnStamp 4))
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

theorem lHandleSubscript [Nonempty δ] {exp1 exp2 : ast.exp} {x1 x2 : M state_refs α state_exn} {a1 : Prop}
    {a2 : state_refs → Prop} (h : lookup_cons name env = some (0, ExnStamp 3))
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

theorem lHandleFail [Nonempty δ] {exp1 exp2 : ast.exp} {x1 : M state_refs α state_exn}
    {x2 : string → M state_refs α state_exn} {a1 : Prop} {a2 : state_refs → string → Prop}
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

end Aux.MCUPartB
end
