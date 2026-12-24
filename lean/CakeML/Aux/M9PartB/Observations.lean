import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Aux.M4PartA.Limits

open Classical
noncomputable section
namespace Aux.M9PartB
open HOL misc ffi fpSem backend_common closLang closSem
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
variable {κ κ' φ : Type}
open ffi.behaviour ffi.outcome

def finishes (r : result (List v) v) (oc : outcome) : Prop :=
  match r with
  | .Rerr (.Rabort .Rtimeout_error) => False
  | .Rerr (.Rabort (.Rffi_error e)) => oc = FFI_outcome e
  | _ => oc = Success

def terminal (f : Nat → result (List v) v × state κ φ) (b : behaviour) : Prop :=
  ∃ (k : Nat) (r : result (List v) v) (s : state κ φ) (oc : outcome),
    f k = (r,s) ∧ finishes r oc ∧ b = Terminate oc s.ffi.io_events

def observe (f : Nat → result (List v) v × state κ φ) : behaviour :=
  if ∃ k, (f k).1 = Rerr (Rabort Rtype_error) then Fail
  else match option_some (terminal f) with
    | some b => b
    | none => Diverge (build_lprefix_lub
        (IMAGE (fun k => llist.fromList (f k).2.ffi.io_events) UNIV))

theorem obsEq (f : Nat → result (List v) v × state κ φ)
    (g : Nat → result (List v) v × state κ' φ)
    (nf : observe f ≠ Fail)
    (sim : ∀ k, (f k).1 ≠ Rerr (Rabort Rtype_error) →
      ∃ d, result_rel (fun _ _ => True) (fun _ _ => True) (f k).1 (g (k+d)).1 ∧
        (f k).2.ffi = (g (k+d)).2.ffi)
    (stable : ∀ k d, (g k).1 ≠ Rerr (Rabort Rtimeout_error) →
      (g (k+d)).1 = (g k).1 ∧ (g (k+d)).2.ffi = (g k).2.ffi)
    (mono : ∀ k d, isPREFIX (g k).2.ffi.io_events (g (k+d)).2.ffi.io_events) :
    observe g = observe f := by
  have no : ¬∃ k, (f k).1 = Rerr (Rabort Rtype_error) := by
    intro h
    exact nf (by rw [observe,if_pos h])
  have step (k : Nat) := sim k (fun e => no ⟨k,e⟩)
  have ng : ¬∃ k, (g k).1 = Rerr (Rabort Rtype_error) := by
    rintro ⟨k,h⟩
    obtain ⟨d,hr,_⟩ := step k
    rw [(stable k d (by rw [h]; simp)).1,h] at hr
    apply no
    refine ⟨k,?_⟩
    generalize (f k).1 = r at hr ⊢
    rcases r with _|(_|_) <;> simp [result_rel,semanticPrimitivesProps.exc_rel] at hr ⊢
    exact hr
  have compat (r t : result (List v) v) (oc : outcome)
      (h : result_rel (fun _ _ => True) (fun _ _ => True) r t) :
      finishes r oc ↔ finishes t oc := by
    rcases r with _|(_|_) <;> rcases t with _|(_|_) <;>
      simp [result_rel,semanticPrimitivesProps.exc_rel] at h <;> first | rfl | rw [h]
  have term : terminal g = terminal f := by
    funext b
    apply propext
    constructor
    · rintro ⟨k,r,s,oc,e,h,hb⟩
      obtain ⟨d,hr,hf⟩ := step k
      have hn : (g k).1 ≠ Rerr (Rabort Rtimeout_error) := by
        rw [e]
        intro he
        change r = _ at he
        subst r
        exact h
      rw [(stable k d hn).1,e] at hr
      rw [(stable k d hn).2,e] at hf
      exact ⟨k,_,_,oc,rfl,(compat _ _ _ hr).mpr h,by rw [hf]; exact hb⟩
    · rintro ⟨k,r,s,oc,e,h,hb⟩
      obtain ⟨d,hr,hf⟩ := step k
      rw [e] at hr hf
      exact ⟨k+d,_,_,oc,rfl,(compat _ _ _ hr).mp h,by rw [← hf]; exact hb⟩
  unfold observe
  rw [if_neg ng,if_neg no,term]
  have lub := Aux.M4PartA.lub_eq (fun k => (g k).2.ffi.io_events) (fun k => (f k).2.ffi.io_events)
  have eq := lub (by
    intro k
    obtain ⟨d,_,hf⟩ := step k
    exact ⟨k,by rw [hf]; exact mono k d⟩) (by
    intro k
    obtain ⟨d,_,hf⟩ := step k
    exact ⟨k+d,by rw [hf]; exact mono (k+d) 0⟩)
  rw [eq]

end Aux.M9PartB
