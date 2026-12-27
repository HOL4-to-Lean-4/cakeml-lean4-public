import CakeML.Aux.M4PartA.Limits
import CakeML.Compiler.Backend.Semantics.LabProps
import CakeML.Compiler.Backend.Semantics.StackProps

namespace Aux.M20PartL
open Classical HOL ffi targetSem stackSem
variable {α β γ : Type}

noncomputable def src (n : Nat) (s : stackSem.state α β γ) (k : Nat) :=
  stackSem.evaluate (.Call none (.inl n) none,{s with clock := k})

noncomputable def tgt (t : labSem.state α β γ) (k : Nat) := labSem.evaluate {t with clock := k}

def bad (r : Option (result α)) : Prop :=
  r ≠ some .TimeOut ∧ r ≠ some (.Result (.Loc 1 0)) ∧
  (∀ w, r ≠ some (.Halt (.Word w))) ∧ (∀ f, r ≠ some (.FinalFFI f))

def out (r : result α) (o : outcome) : Prop :=
  match r with
  | .FinalFFI e => o = .FFI_outcome e
  | .Halt w => o = if w = .Word 0 then .Success else .Resource_limit_hit
  | .Result _ => o = .Success
  | _ => False

def agrees (s : Option (result α) × stackSem.state α β γ)
    (t : machine_result × labSem.state α β γ) :=
  t.1 ≠ .Error ∧ t.2.ffi = s.2.ffi ∧
  ∀ o, t.1 = .Halt o ↔ ∃ r, s.1 = some r ∧ out r o

theorem stable (t : labSem.state α β γ) (i j : Nat) (h : i ≤ j)
    (hn : (tgt t i).1 ≠ .TimeOut) :
    (tgt t j).1 = (tgt t i).1 ∧ (tgt t j).2.ffi = (tgt t i).2.ffi := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have he : tgt t (i+k) = ((tgt t i).1,{(tgt t i).2 with clock := (tgt t i).2.clock + k}) :=
    labProps.evaluate_ADD_clock {t with clock := i} _ _ k ⟨rfl,hn⟩
  rw [he]
  exact ⟨rfl,rfl⟩

theorem semantics (n : Nat) (s : stackSem.state α β γ) (t : labSem.state α β γ)
    (hs : stackSem.semantics n s ≠ .Fail)
    (sim : ∀ k, ¬bad (src n s k).1 → ∃ j, k-1 ≤ j ∧ agrees (src n s k) (tgt t j)) :
    labSem.semantics t = stackSem.semantics n s := by
  classical
  have hn : ¬∃ k, bad (src n s k).1 := fun h => hs (by unfold stackSem.semantics; exact if_pos h)
  have sim' (k : Nat) := sim k (fun h => hn ⟨k,h⟩)
  have co (i : Nat) : ∃ k j, i ≤ j ∧ agrees (src n s k) (tgt t j) := by
    obtain ⟨j,hj,ha⟩ := sim' (i+1)
    exact ⟨i+1,j,hj,ha⟩
  have nt : ¬∃ k, (tgt t k).1 = .Error := by
    rintro ⟨k,hk⟩
    obtain ⟨_,j,hj,ha⟩ := co k
    exact ha.1 ((stable t k j hj (by simp [hk])).1.trans hk)
  have eq : (fun b => ∃ i u o, tgt t i = (.Halt o,u) ∧ b = behaviour.Terminate o u.ffi.io_events) =
      (fun b => ∃ k u r o, src n s k = (some r,u) ∧ out r o ∧ b = behaviour.Terminate o u.ffi.io_events) := by
    funext b
    apply propext
    constructor
    · rintro ⟨i,u,o,hi,rfl⟩
      obtain ⟨k,j,hj,_,hf,ha⟩ := co i
      have h := stable t i j hj (by simp [hi])
      rw [hi] at h
      obtain ⟨r,hr,ho⟩ := (ha o).mp h.1
      exact ⟨k,_,r,o,Prod.ext hr rfl,ho,by rw [←hf,h.2]⟩
    · rintro ⟨k,u,r,o,hk,ho,rfl⟩
      obtain ⟨j,_,ha⟩ := sim' k
      rw [hk] at ha
      exact ⟨j,_,o,Prod.ext ((ha.2.2 o).mpr ⟨r,rfl,ho⟩) rfl,by rw [ha.2.1]⟩
  have lub := Aux.M4PartA.lub_eq (fun k => (tgt t k).2.ffi.io_events)
      (fun k => (src n s k).2.ffi.io_events) (by
        intro i
        obtain ⟨k,j,hj,_,hf,_⟩ := co i
        obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hj
        refine ⟨k,?_⟩
        dsimp only
        rw [←hf]
        exact labProps.evaluate_add_clock_io_events_mono c {t with clock := i}) (by
        intro k
        obtain ⟨j,_,_,hf,_⟩ := sim' k
        refine ⟨j,?_⟩
        dsimp only
        rw [hf]
        exact (Aux.isPREFIX_iff _ _).mpr (List.prefix_refl _))
  unfold labSem.semantics stackSem.semantics
  dsimp only
  unfold bad src at hn
  unfold tgt at nt
  unfold src tgt out at eq
  unfold src tgt at lub
  rw [if_neg nt,if_neg hn,eq,lub]
  split <;> split <;> first | rfl | grind

end Aux.M20PartL
