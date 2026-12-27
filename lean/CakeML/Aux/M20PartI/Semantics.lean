import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Aux.M4PartA.Limits

noncomputable section
namespace Aux.M20PartI
open HOL stackSem Classical
variable {α C F : Type}

def runAt (start : Nat) (s : state α C F) (k : Nat) :=
  evaluate (.Call none (.inl start) none,{s with clock := k})

def bad (r : Option (result α)) :=
  r ≠ some .TimeOut ∧ r ≠ some (.Result (.Loc 1 0)) ∧
  (∀ w, r ≠ some (.Halt (.Word w))) ∧ (∀ f, r ≠ some (.FinalFFI f))

def ending (r : result α) (outcome : ffi.outcome) : Prop :=
  match r with
  | .FinalFFI e => outcome = .FFI_outcome e
  | .Halt w => outcome = if w = .Word 0 then .Success else .Resource_limit_hit
  | .Result _ => outcome = .Success
  | _ => False

def finished (start : Nat) (s : state α C F) (res : ffi.behaviour) :=
  ∃ k t r outcome, runAt start s k = (some r,t) ∧ ending r outcome ∧
    res = .Terminate outcome t.ffi.io_events

def limit (start : Nat) (s : state α C F) :=
  build_lprefix_lub (IMAGE (fun k => llist.fromList (runAt start s k).2.ffi.io_events) UNIV)

theorem semForm (start : Nat) (s : state α C F) :
    semantics start s =
      if ∃ k, bad (runAt start s k).1 then ffi.Fail else
        match option_some (finished start s) with
        | some res => res
        | none => .Diverge (limit start s) := by
  rfl

theorem stableRun (start : Nat) (s : state α C F) (k c : Nat)
    (h : (runAt start s k).1 ≠ some .TimeOut) :
    (runAt start s (k+c)).1 = (runAt start s k).1 ∧
    (runAt start s (k+c)).2.ffi = (runAt start s k).2.ffi := by
  have e := stackProps.evaluate_add_clock (.Call none (.inl start) none)
    {s with clock := k} (runAt start s k).2 (runAt start s k).1 c rfl h
  change runAt start s (k+c) = _ at e
  rw [e]
  exact ⟨rfl,rfl⟩

theorem transferEnd (start : Nat) (s t : state α C F)
    (sim : ∀ k, (runAt start s k).1 ≠ some .TimeOut →
      ∃ j, (runAt start t j).1 = (runAt start s k).1 ∧
        (runAt start t j).2.ffi = (runAt start s k).2.ffi)
    (res : ffi.behaviour) (h : finished start s res) : finished start t res := by
  obtain ⟨k,u,r,o,ev,ho,rfl⟩ := h
  have ne : (runAt start s k).1 ≠ some .TimeOut := by
    rw [ev]
    intro e
    cases Option.some.inj e
    exact ho
  obtain ⟨j,hj,hf⟩ := sim k ne
  rw [ev] at hj hf
  refine ⟨j,(runAt start t j).2,r,o,Prod.ext hj rfl,ho,?_⟩
  rw [hf]

theorem simSem (start : Nat) (s t : state α C F)
    (sim : ∀ k, (runAt start s k).1 ≠ some .Error →
      ∃ c, (runAt start t (k+c)).1 = (runAt start s k).1 ∧
        (runAt start t (k+c)).2.ffi = (runAt start s k).2.ffi)
    (h : semantics start s ≠ ffi.Fail) : semantics start t = semantics start s := by
  have hs : ¬ ∃ k, bad (runAt start s k).1 := by
    intro he
    exact h (by rw [semForm, if_pos he])
  have fwd (k : Nat) := sim k (by
    intro e
    exact hs ⟨k, by rw [e]; simp [bad]⟩)
  have back (k : Nat) (ne : (runAt start t k).1 ≠ some .TimeOut) :
      ∃ j, (runAt start s j).1 = (runAt start t k).1 ∧
        (runAt start s j).2.ffi = (runAt start t k).2.ffi := by
    obtain ⟨c,er,ef⟩ := fwd k
    obtain ⟨hr,hf⟩ := stableRun start t k c ne
    exact ⟨k,er.symm.trans hr,ef.symm.trans hf⟩
  have ht : ¬ ∃ k, bad (runAt start t k).1 := by
    rintro ⟨k,hk⟩
    obtain ⟨j,e,_⟩ := back k hk.1
    exact hs ⟨j,by rwa [e]⟩
  have term : finished start t = finished start s := by
    funext res
    apply propext
    refine ⟨transferEnd _ _ _ back _,transferEnd _ _ _ ?_ _⟩
    intro k _
    obtain ⟨c,hc⟩ := fwd k
    exact ⟨k+c,hc⟩
  have lim : limit start t = limit start s := by
    apply M4PartA.lub_eq (fun k => (runAt start t k).2.ffi.io_events)
      (fun k => (runAt start s k).2.ffi.io_events)
    · intro k
      obtain ⟨c,_,ef⟩ := fwd k
      refine ⟨k,?_⟩
      rw [← ef]
      exact stackProps.evaluate_add_clock_io_events_mono _ {t with clock := k} c
    · intro k
      obtain ⟨c,_,ef⟩ := fwd k
      refine ⟨k+c,?_⟩
      rw [ef]
      exact (Aux.isPREFIX_iff ..).mpr ⟨[], by simp⟩
  rw [semForm, semForm, if_neg hs, if_neg ht, term, lim]

end Aux.M20PartI
