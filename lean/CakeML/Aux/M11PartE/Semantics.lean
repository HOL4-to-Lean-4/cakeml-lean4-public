import CakeML.Compiler.Backend.Semantics.BviProps

open Classical HOL semanticPrimitives
noncomputable section
namespace Aux.M11PartE

def run_view : bviSem.bvi_result → Option (Option ffi.outcome)
  | .Rval _ => some (some .Success)
  | .Rerr (.Rabort .Rtimeout_error) => some none
  | .Rerr (.Rabort (.Rffi_error e)) => some (some (.FFI_outcome e))
  | _ => none

theorem run_view_fail (r : bviSem.bvi_result) :
    run_view r = none ↔ ∃ e, r = .Rerr e ∧ e ≠ .Rabort .Rtimeout_error ∧
      ∀ f, e ≠ .Rabort (.Rffi_error f) := by
  cases r with
  | Rval vs => simp [run_view]
  | Rerr e =>
    cases e with
    | Rraise v => simp [run_view]
    | Rabort a => cases a <;> simp [run_view]

theorem run_view_outcome (r : bviSem.bvi_result) (oc : ffi.outcome) :
    run_view r = some (some oc) ↔
      match r with
      | .Rerr (.Rabort (.Rffi_error e)) => oc = .FFI_outcome e
      | .Rval _ => oc = .Success
      | _ => False := by
  cases r with
  | Rval vs => simp [run_view, eq_comm]
  | Rerr e =>
    cases e with
    | Rraise v => simp [run_view]
    | Rabort a => cases a <;> simp [run_view, eq_comm]

theorem related_run_view (R : List bvlSem.v → List bvlSem.v → Prop)
    (S : bviSem.exn_or_ret → bviSem.exn_or_ret → Prop)
    (r r' : bviSem.bvi_result) (h : semanticPrimitivesProps.result_rel R S r r') :
    run_view r = run_view r' := by
  cases r with
  | Rval vs => cases r' <;> simp_all [semanticPrimitivesProps.result_rel, run_view]
  | Rerr e =>
    cases r' with
    | Rval vs => contradiction
    | Rerr e' =>
      cases e <;> cases e' <;>
        simp_all [semanticPrimitivesProps.result_rel, semanticPrimitivesProps.exc_rel, run_view]

def runs_semantics (obs : Nat → Option (Option ffi.outcome))
    (events : Nat → List ffi.io_event) : ffi.behaviour :=
  if ∃ k, obs k = none then .Fail else
  match option_some (fun res => ∃ k oc, obs k = some (some oc) ∧ res = .Terminate oc (events k)) with
  | some res => res
  | none => .Diverge (build_lprefix_lub (IMAGE (fun k => llist.fromList (events k)) UNIV))

theorem semantics_runs {κ φ : Type} (io : ffi.ffi_state φ)
    (code : num_map (Nat × bvi.exp × backend_common.metadata))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × backend_common.metadata))
    (cc : κ → List (Nat × Nat × bvi.exp × backend_common.metadata) →
      Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) :
    bviSem.semantics io code co cc pe aw start =
      runs_semantics
        (fun k => run_view (bviSem.evaluate ([.Call 0 (some start) [] none], [],
          bviSem.initial_state io code co cc pe aw k)).1)
        (fun k => (bviSem.evaluate ([.Call 0 (some start) [] none], [],
          bviSem.initial_state io code co cc pe aw k)).2.ffi.io_events) := by
  let ev := fun k => bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none], [],
    bviSem.initial_state io code co cc pe aw k)
  have hf : (∃ k e, (ev k).1 = .Rerr e ∧ e ≠ .Rabort .Rtimeout_error ∧
      (∀ f, e ≠ .Rabort (.Rffi_error f))) = (∃ k, run_view (ev k).1 = none) := by
    simp only [run_view_fail]
  have ht : (fun res => ∃ (k : Nat) (s : bviSem.state κ φ) (r : bviSem.bvi_result) (oc : ffi.outcome),
      ev k = (r, s) ∧ (match r with
        | .Rerr (.Rabort (.Rffi_error e)) => oc = .FFI_outcome e
        | .Rval _ => oc = .Success
        | _ => False) ∧ res = ffi.Terminate oc s.ffi.io_events) =
      (fun res => ∃ k oc, run_view (ev k).1 = some (some oc) ∧
        res = ffi.Terminate oc (ev k).2.ffi.io_events) := by
    funext res
    apply propext
    constructor
    · rintro ⟨k, s, r, oc, he, ho, hr⟩
      refine ⟨k, oc, ?_, ?_⟩
      · rw [he]
        exact (run_view_outcome r oc).mpr ho
      · simpa only [he] using hr
    · rintro ⟨k, oc, ho, hr⟩
      exact ⟨k, (ev k).2, (ev k).1, oc, rfl,
        (run_view_outcome _ _).mp ho, hr⟩
  unfold bviSem.semantics runs_semantics
  dsimp only [ev] at hf ht
  change (if _ then _ else _) = (if _ then _ else _)
  rw [hf]
  congr 2
  exact congrArg (@option_some ffi.behaviour) ht

theorem semantics_no_type_error {κ φ : Type} (io : ffi.ffi_state φ)
    (code : num_map (Nat × bvi.exp × backend_common.metadata))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × backend_common.metadata))
    (cc : κ → List (Nat × Nat × bvi.exp × backend_common.metadata) →
      Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat)
    (h : bviSem.semantics io code co cc pe aw start ≠ ffi.Fail) (k : Nat) :
    (bviSem.evaluate ([.Call 0 (some start) [] none], [],
      bviSem.initial_state io code co cc pe aw k)).1 ≠ .Rerr (.Rabort .Rtype_error) := by
  intro he
  apply h
  rw [semantics_runs]
  unfold runs_semantics
  apply if_pos
  exact ⟨k, by simp [he, run_view]⟩

end Aux.M11PartE
