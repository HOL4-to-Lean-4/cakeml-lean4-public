import CakeML.Aux.M3PartA.Peg

namespace Aux.M3PartA
open HOL peg

def canFail : pegsym α β γ δ → Bool
  | .empty _ => false
  | _ => true

def canEmpty (eps : grammar.inf β → Bool) : pegsym α β γ δ → Bool
  | .empty _ | .rpt _ _ => true
  | .nt n _ => eps n
  | .seq a b _ => canEmpty eps a && canEmpty eps b
  | .choice a b _ => canEmpty eps a || canEmpty eps b
  | .not a _ => canFail a
  | _ => false

theorem canEmpty_sound (G : peg.peg α β γ δ) (eps : grammar.inf β → Bool)
    (closed : ∀ n e, FLOOKUP G.rules n = some e → canEmpty eps e = true → eps n = true)
    {e} (h : peg0 G e) : canEmpty eps e = true := by
  apply peg0.rec (motive_1 := fun e _ => canEmpty eps e = true)
    (motive_2 := fun _ _ => True) (motive_3 := fun e _ => canFail e = true) (t := h)
    <;> intros <;> first | trivial | rfl | apply closed _ _ <;> assumption | simp_all [canEmpty,canFail]

def checkPEG (eps allow : grammar.inf β → Bool) (guarded : Bool) : pegsym α β γ δ → Bool
  | .nt n _ => allow n
  | .seq a b _ => checkPEG eps allow guarded a &&
      ((guarded && !canEmpty eps a) || checkPEG eps allow guarded b)
  | .choice a b _ => checkPEG eps allow guarded a && checkPEG eps allow guarded b
  | .not a _ => checkPEG eps allow guarded a
  | .rpt a _ => checkPEG eps allow guarded a && !canEmpty eps a
  | _ => true

theorem checkPEG_sound {G : peg.peg α β γ δ} {eps allow : grammar.inf β → Bool} (guarded : Bool)
    (he : ∀ {e}, peg0 G e → canEmpty eps e = true)
    (hn : ∀ n, allow n = true → ∀ f, wfpeg G (.nt n f)) {e}
    (h : checkPEG eps allow guarded e = true) : wfpeg G e := by
  induction e with
  | empty => exact .empty
  | any => exact .any
  | tok => exact .tok
  | error => exact .error
  | nt n f => exact hn n h f
  | not a c ih => exact .not (ih h)
  | rpt a f ih =>
    simp only [checkPEG, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .rpt (ih h.1) (fun z => by simp [he z] at h)
  | choice a b f ia ib =>
    simp [checkPEG] at h
    exact .choice (ia h.1) (ib h.2)
  | seq a b f ia ib =>
    simp only [checkPEG, Bool.and_eq_true, Bool.or_eq_true] at h
    apply wfpeg.seq (ia h.1)
    intro ha
    apply ib
    simpa [he ha] using h.2

theorem sub_check {eps allow : grammar.inf β → Bool} {e : pegsym α β γ δ}
    (h : checkPEG eps allow false e = true) {x} (hx : subexprs e x) : checkPEG eps allow false x = true := by
  induction e with
  | not a c ia | rpt a c ia =>
    rcases hx with rfl | hx
    · exact h
    · apply ia _ hx
      first | exact h | (simp only [checkPEG, Bool.and_eq_true] at h; exact h.1)
  | choice a b f ia ib | seq a b f ia ib =>
    rcases hx with rfl | ha | hb
    · exact h
    · exact ia (by simp [checkPEG] at h; exact h.1) ha
    · exact ib (by simp [checkPEG] at h; exact h.2) hb
  | _ => rcases hx with rfl | h; exact ‹_›; contradiction

theorem lookup_mem {xs : List (α × β)} {m : fmap α β} {n v} (h : FLOOKUP (FUPDATE_LIST m xs) n = some v) :
    (n,v) ∈ xs ∨ FLOOKUP m n = some v := by
  induction xs generalizing m with
  | nil => exact Or.inr h
  | cons p xs ih =>
    rcases p with ⟨k,x⟩
    rcases ih (m := FUPDATE m (k,x)) h with hin | hk
    · exact Or.inl (List.mem_cons_of_mem _ hin)
    · by_cases eq : n = k
      · simp [FLOOKUP,FUPDATE,eq] at hk
        exact Or.inl (by simp [eq,hk])
      · exact Or.inr (by simpa [FLOOKUP,FUPDATE,eq] using hk)

theorem certify_peg (G : peg.peg α β γ δ) (xs : List (grammar.inf β × pegsym α β γ δ))
    (hG : G.rules = FUPDATE_LIST FEMPTY xs) (eps : grammar.inf β → Bool) (rank : grammar.inf β → Nat)
    (present : ∀ n, rank n ≠ 0 → ∃ e, FLOOKUP G.rules n = some e)
    (rules : xs.all (fun (n,e) =>
      (!canEmpty eps e || eps n) && checkPEG eps (fun k => 0 < rank k && decide (rank k < rank n)) true e &&
      checkPEG eps (fun k => 0 < rank k) false e) = true)
    (start : checkPEG eps (fun k => 0 < rank k) false G.start = true) :
    (∀ n, rank n ≠ 0 → ∀ f, wfpeg G (.nt n f)) ∧ wfG G := by
  have checks (n e) (h : FLOOKUP G.rules n = some e) :
      ((!canEmpty eps e || eps n) && checkPEG eps (fun k => 0 < rank k && decide (rank k < rank n)) true e &&
        checkPEG eps (fun k => 0 < rank k) false e) = true := by
    rw [hG] at h
    have hm := lookup_mem h
    rcases hm with hm | hm
    · exact List.all_eq_true.mp rules (n,e) hm
    · cases hm
  have nullOk {e} : peg0 G e → canEmpty eps e = true := canEmpty_sound G eps (fun n e h he => by
    have hr := checks n e h
    simp only [Bool.and_eq_true] at hr
    simpa [he] using hr.1.1)
  have ntOk (n) : rank n ≠ 0 → ∀ f, wfpeg G (.nt n f) := by
    induction h : rank n using Nat.strongRecOn generalizing n with
    | ind m ih =>
      intro hm f
      obtain ⟨e,he⟩ := present n (by omega)
      apply wfpeg.nt he
      have hr := checks n e he
      simp only [Bool.and_eq_true] at hr
      apply checkPEG_sound true nullOk _ hr.1.2
      intro k hk g
      simp at hk
      exact ih (rank k) (by omega) k rfl (by omega) g
  refine ⟨ntOk, ?_⟩
  rintro x ⟨_,⟨e,rfl,hs⟩,hx⟩
  apply checkPEG_sound (allow := fun k => decide (0 < rank k)) false nullOk (fun n hn => ntOk n (by simpa [Nat.pos_iff_ne_zero] using hn))
  apply sub_check _ hx
  change e = G.start ∨ (∃ n, FLOOKUP G.rules n = some e) at hs
  rcases hs with rfl | ⟨n,hn⟩
  · exact start
  · have hr := checks n e hn
    simp only [Bool.and_eq_true] at hr
    exact hr.2

end Aux.M3PartA
