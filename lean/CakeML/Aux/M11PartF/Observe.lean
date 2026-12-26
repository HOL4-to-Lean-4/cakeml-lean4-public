import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Aux.M4PartA.Limits

/-! Equal observations of a BVL run and a BVI run that simulates it. -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL
open semanticPrimitives (result Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
variable {κ κ' φ : Type}

/-- How the results of the start call correspond: the start stub turns an exception into a value. -/
def ends (r : result (List bvlSem.v) bvlSem.v) (t : bviSem.bvi_result) : Prop :=
  match r with
  | .Rerr (.Rabort a) => t = Rerr (Rabort a)
  | _ => ∃ v, t = Rval v

theorem sem_eq (f : Nat → result (List bvlSem.v) bvlSem.v × bvlSem.state κ' φ)
    (g : Nat → bviSem.bvi_result × bviSem.state κ φ)
    (nt : ∀ k, (f k).1 ≠ Rerr (Rabort Rtype_error))
    (sim : ∀ k, 0 < k → ∃ d, ends (f k).1 (g (k+d)).1 ∧ (f k).2.ffi = (g (k+d)).2.ffi)
    (stf : ∀ k d, (f k).1 ≠ Rerr (Rabort Rtimeout_error) →
      (f (k+d)).1 = (f k).1 ∧ (f (k+d)).2.ffi = (f k).2.ffi)
    (stg : ∀ k d, (g k).1 ≠ Rerr (Rabort Rtimeout_error) →
      (g (k+d)).1 = (g k).1 ∧ (g (k+d)).2.ffi = (g k).2.ffi)
    (mof : ∀ k d, isPREFIX (f k).2.ffi.io_events (f (k+d)).2.ffi.io_events)
    (mog : ∀ k d, isPREFIX (g k).2.ffi.io_events (g (k+d)).2.ffi.io_events) :
    (if ∃ k e, (g k).1 = Rerr e ∧ e ≠ Rabort Rtimeout_error ∧
      (∀ f, e ≠ Rabort (Rffi_error f)) then ffi.Fail else
    match option_some (fun res => ∃ (k : Nat) (s : bviSem.state κ φ) (r : bviSem.bvi_result) (outcome : ffi.outcome),
      g k = (r,s) ∧
      (match r with
       | .Rerr (.Rabort (.Rffi_error e)) => outcome = ffi.FFI_outcome e
       | .Rval _ => outcome = ffi.Success
       | _ => False) ∧ res = ffi.Terminate outcome s.ffi.io_events) with
    | some res => res
    | none => ffi.Diverge (build_lprefix_lub (IMAGE (fun k => llist.fromList (g k).2.ffi.io_events) UNIV))) =
    (if ∃ k, (f k).1 = Rerr (Rabort Rtype_error) then ffi.Fail
    else
      match option_some (fun res => ∃ (k : Nat) (r : result (List bvlSem.v) bvlSem.v)
          (s : bvlSem.state κ' φ) (oc : ffi.outcome),
        f k = (r, s) ∧
        (match r with
         | .Rerr (.Rabort .Rtimeout_error) => False
         | .Rerr (.Rabort (.Rffi_error e)) => oc = ffi.FFI_outcome e
         | _ => oc = ffi.Success) ∧ res = ffi.Terminate oc s.ffi.io_events) with
      | some res => res
      | none => ffi.Diverge (build_lprefix_lub
          (IMAGE (fun k => llist.fromList (f k).2.ffi.io_events) UNIV))) := by
  have ng : ¬ ∃ k e, (g k).1 = Rerr e ∧ e ≠ Rabort Rtimeout_error ∧ (∀ f, e ≠ Rabort (Rffi_error f)) := by
    rintro ⟨k,e,he,h1,h2⟩
    obtain ⟨d,hr,_⟩ := sim (k+1) (by omega)
    have hs := (stg k (1+d) (by rw [he]; intro h; injection h with h; exact h1 h)).1
    rw [show k+(1+d) = k+1+d by omega] at hs
    rw [hs,he] at hr
    have hn := nt (k+1)
    generalize (f (k+1)).1 = r at hr hn
    rcases r with v | (v | a)
    · obtain ⟨_,h⟩ := hr; cases h
    · obtain ⟨_,h⟩ := hr; cases h
    · have h : e = Rabort a := by injection hr
      subst h
      rcases a with _ | _ | x
      · exact hn rfl
      · exact h1 rfl
      · exact h2 x rfl
  rw [if_neg ng,if_neg (fun ⟨k,h⟩ => nt k h)]
  have term : (fun res => ∃ (k : Nat) (s : bviSem.state κ φ) (r : bviSem.bvi_result) (outcome : ffi.outcome),
      g k = (r,s) ∧
      (match r with
       | .Rerr (.Rabort (.Rffi_error e)) => outcome = ffi.FFI_outcome e
       | .Rval _ => outcome = ffi.Success
       | _ => False) ∧ res = ffi.Terminate outcome s.ffi.io_events) =
      (fun res => ∃ (k : Nat) (r : result (List bvlSem.v) bvlSem.v)
          (s : bvlSem.state κ' φ) (oc : ffi.outcome),
        f k = (r, s) ∧
        (match r with
         | .Rerr (.Rabort .Rtimeout_error) => False
         | .Rerr (.Rabort (.Rffi_error e)) => oc = ffi.FFI_outcome e
         | _ => oc = ffi.Success) ∧ res = ffi.Terminate oc s.ffi.io_events) := by
    funext b
    apply propext
    constructor
    · rintro ⟨k,s,r,oc,he,ho,rfl⟩
      have hs := stg k
      rw [he] at hs
      have hn : r ≠ Rerr (Rabort Rtimeout_error) := by rintro rfl; exact ho
      obtain ⟨d,hr,hf⟩ := sim (k+1) (by omega)
      have hs := hs (1+d) hn
      rw [show k+(1+d) = k+1+d by omega] at hs
      rw [hs.1] at hr
      rw [hs.2] at hf
      have hnt := nt (k+1)
      rcases hk : f (k+1) with ⟨q,u⟩
      rw [hk] at hr hf hnt
      refine ⟨k+1,q,u,oc,hk,?_,by rw [show u.ffi = s.ffi from hf]⟩
      dsimp only at hr hnt
      rcases q with v | (v | a)
      · obtain ⟨w,rfl⟩ := hr; exact ho
      · obtain ⟨w,rfl⟩ := hr; exact ho
      · have hr : r = Rerr (Rabort a) := hr
        subst hr
        rcases a with _ | _ | x
        · exact absurd rfl hnt
        · exact ho
        · exact ho
    · rintro ⟨k,r,s,oc,he,ho,rfl⟩
      have hs := stf k 1
      have hnt := nt k
      rw [he] at hs hnt
      have hn : r ≠ Rerr (Rabort Rtimeout_error) := by rintro rfl; exact ho
      have hs := hs hn
      obtain ⟨d,hr,hf⟩ := sim (k+1) (by omega)
      rw [hs.1] at hr
      rw [hs.2] at hf
      rcases hk : g (k+1+d) with ⟨q,u⟩
      rw [hk] at hr hf
      refine ⟨k+1+d,u,q,oc,hk,?_,by rw [show u.ffi = s.ffi from hf.symm]⟩
      dsimp only at hr hnt
      rcases r with v | (v | a)
      · obtain ⟨w,rfl⟩ := hr; exact ho
      · obtain ⟨w,rfl⟩ := hr; exact ho
      · have hr : q = Rerr (Rabort a) := hr
        subst hr
        rcases a with _ | _ | x
        · exact absurd rfl hnt
        · exact ho
        · exact ho
  rw [term]
  have lim := Aux.M4PartA.lub_eq (fun k => (g k).2.ffi.io_events) (fun k => (f k).2.ffi.io_events)
    (by
      intro k
      obtain ⟨d,_,hf⟩ := sim (k+1) (by omega)
      refine ⟨k+1,?_⟩
      dsimp only
      rw [hf]
      have := mog k (1+d)
      rwa [show k+(1+d) = k+1+d by omega] at this)
    (by
      intro k
      obtain ⟨d,_,hf⟩ := sim (k+1) (by omega)
      refine ⟨k+1+d,?_⟩
      dsimp only
      rw [← hf]
      exact mof k 1)
  rw [lim]

end Aux.M11PartF
