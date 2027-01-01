import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Aux.M20PartF.Basic
import CakeML.Aux.PartA.PrefixLub

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
open wordSem (Word Loc word_loc)
variable {α β γ : Type}

def obs (n : Nat) (s : state α β γ) (k : Nat) :=
  let u := evaluate (.Call none (.inl n) none, {s with clock := k})
  (u.1,u.2.ffi.io_events)

def invalid (r : Option (result α)) :=
  r ≠ some .TimeOut ∧ r ≠ some (.Result (.Loc 1 0)) ∧
    (∀ w, r ≠ some (.Halt (.Word w))) ∧ (∀ f, r ≠ some (.FinalFFI f))

def terminates (n : Nat) (s : state α β γ) (res : ffi.behaviour) :=
  ∃ k t r outcome, evaluate (.Call none (.inl n) none,{s with clock := k}) = (some r,t) ∧
    (match r with
     | .FinalFFI e => outcome = .FFI_outcome e
     | .Halt w => outcome = if w = .Word 0 then .Success else .Resource_limit_hit
     | .Result _ => outcome = .Success
     | _ => False) ∧ res = .Terminate outcome t.ffi.io_events

def traces (n : Nat) (s : state α β γ) :=
  IMAGE (fun k => llist.fromList (obs n s k).2) UNIV

theorem traces_chain (n : Nat) (s : state α β γ) : lprefix_chain (traces n s) := by
  have mono {i j : Nat} (h : i ≤ j) :
      LPREFIX (llist.fromList (obs n s i).2) (llist.fromList (obs n s j).2) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Aux.M5PartC.belowIff, Aux.M5PartC.belowList]
    exact evaluate_add_clock_io_events_mono (.Call none (.inl n) none) {s with clock := i} d
  rintro _ _ ⟨i,rfl,_⟩ ⟨j,rfl,_⟩
  exact (Nat.le_total i j).imp mono mono

theorem sem_eq (n : Nat) (s : state α β γ) :
    semantics n s =
      if ∃ k, invalid (obs n s k).1 then ffi.Fail else
      match option_some (terminates n s) with
      | some b => b
      | none => ffi.Diverge (build_lprefix_lub (traces n s)) := by
  rfl

theorem stable {n k j : Nat} {s : state α β γ} (hk : k ≤ j)
    (hr : (obs n s k).1 ≠ some .TimeOut) : obs n s j = obs n s k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold obs at *
  cases he : evaluate (.Call none (.inl n) none,{s with clock := k}) with
  | mk r t =>
    simp only [he] at hr
    have := evaluate_add_clock _ _ _ _ d he hr
    simpa only [he,this] using congrArg (fun u : Option (result α) × state α β γ => (u.1,u.2.ffi.io_events)) this

theorem term_mono {n : Nat} {s t : state α β γ}
    (h : ∀ k, (obs n s k).1 ≠ some .TimeOut → ∃ j, obs n t j = obs n s k)
    (b : ffi.behaviour) (hb : terminates n s b) : terminates n t b := by
  obtain ⟨k,u,r,o,he,ho,rfl⟩ := hb
  have ho' : obs n s k = (some r,u.ffi.io_events) := by simp [obs,he]
  obtain ⟨j,hj⟩ := h k (by rw [ho']; cases r <;> simp_all)
  rw [ho'] at hj
  unfold obs at hj
  cases ht : evaluate (.Call none (.inl n) none,{t with clock := j}) with
  | mk r' v =>
    simp only [ht,Prod.mk.injEq] at hj
    obtain ⟨rfl',hi⟩ := hj
    rw [rfl'] at ht
    exact ⟨j,v,r,o,ht,ho,by rw [hi]⟩

theorem trace_bound {n : Nat} {s t : state α β γ}
    (h : ∀ k, ∃ j, isPREFIX (obs n s k).2 (obs n t j).2)
    (l : llist ffi.io_event) (hl : ∀ x, traces n t x → LPREFIX x l) :
    ∀ x, traces n s x → LPREFIX x l := by
  rintro _ ⟨k,rfl,_⟩
  obtain ⟨j,hj⟩ := h k
  have ht := (Aux.M5PartC.belowIff _ _).mp (hl _ ⟨j,rfl,trivial⟩)
  have hs := (Aux.M5PartC.belowList _ _).mpr hj
  exact (Aux.M5PartC.belowIff _ _).mpr fun i a hi => ht i a (hs i a hi)

theorem sim_semantics (n : Nat) (s t : state α β γ) (hf : semantics n s ≠ ffi.Fail)
    (sim : ∀ k, (obs n s k).1 ≠ some .Error → ∃ d, obs n t (k+d) = obs n s k) :
    semantics n t = semantics n s := by
  rw [sem_eq] at hf
  have good (k : Nat) : ¬invalid (obs n s k).1 := fun h => hf (if_pos ⟨k,h⟩)
  have fwd (k : Nat) : ∃ d, obs n t (k+d) = obs n s k := by
    apply sim
    intro he
    apply good k
    rw [he]
    simp [invalid]
  have back (k : Nat) (h : (obs n t k).1 ≠ some .TimeOut) : obs n t k = obs n s k := by
    obtain ⟨d,hd⟩ := fwd k
    exact (stable (Nat.le_add_right _ d) h).symm.trans hd
  have good' (k : Nat) : ¬ invalid (obs n t k).1 := by
    intro h
    exact good k (by rw [← back k h.1]; exact h)
  have ht : terminates n t = terminates n s := by
    funext b
    apply propext
    constructor
    · exact term_mono (fun k h => ⟨k,(back k h).symm⟩) b
    · apply term_mono
      intro k _
      obtain ⟨d,hd⟩ := fwd k
      exact ⟨_,hd⟩
  have hl : build_lprefix_lub (traces n t) = build_lprefix_lub (traces n s) := by
    have ht' := _root_.Aux.PrefixLub.build_lprefix_lub_thm (traces_chain n t)
    have hs := _root_.Aux.PrefixLub.build_lprefix_lub_thm (traces_chain n s)
    apply _root_.Aux.PrefixLub.lprefix_lub_unique ht'
    have eq : lprefix_lub (traces n t) = lprefix_lub (traces n s) := by
      have hu (l : llist ffi.io_event) :
          (∀ x, traces n t x → LPREFIX x l) = (∀ x, traces n s x → LPREFIX x l) := by
        apply propext
        constructor
        · apply trace_bound
          intro k
          obtain ⟨d,hd⟩ := fwd k
          exact ⟨k+d,by rw [hd,Aux.isPREFIX_iff]; exact List.prefix_rfl⟩
        · apply trace_bound
          intro k
          obtain ⟨d,hd⟩ := fwd k
          refine ⟨k,?_⟩
          rw [← hd]
          exact evaluate_add_clock_io_events_mono (.Call none (.inl n) none) {t with clock := k} d
      funext l
      simp only [lprefix_lub,hu]
    rw [eq]
    exact hs
  simp only [sem_eq, if_neg (show ¬∃ k, invalid (obs n t k).1 from fun ⟨k,h⟩ => good' k h),
    if_neg (show ¬∃ k, invalid (obs n s k).1 from fun ⟨k,h⟩ => good k h),ht,hl]

end Aux.M20PartF
