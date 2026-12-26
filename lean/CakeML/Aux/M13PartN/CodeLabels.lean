import CakeML.Aux.M13PartN.Labels

/-! Code labels and handler labels in the output of `comp`. -/

open Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

theorem un_l {β : Type} (x : HOL.set β) : UNION EMPTY x = x := by
  funext y; simp [HOL.UNION, HOL.EMPTY]
theorem un_r {β : Type} (x : HOL.set β) : UNION x EMPTY = x := by
  funext y; simp [HOL.UNION, HOL.EMPTY]

theorem meas_code : Meas stackProps.get_code_labels EMPTY UNION := by
  constructor <;> simp only [stackProps.get_code_labels, un_l, un_r, implies_true]

theorem meas_hand (n : Nat) : Meas (stackProps.stack_get_handler_labels n) EMPTY UNION := by
  constructor <;> simp only [stackProps.stack_get_handler_labels, un_l, un_r, implies_true]

/-- The labels allowed in the output of `comp`. -/
def okLab (W : HOL.set Nat) (H : HOL.set (Nat × Nat)) (x : Nat × Nat) : Prop :=
  x = (wordLang.raise_stub_location,0) ∨ x = (wordLang.store_consts_stub_location,0) ∨
    (∃ m, x = (m,0) ∧ W m) ∨ H x

theorem okLab_mono {W W' : HOL.set Nat} {H H' : HOL.set (Nat × Nat)} {x : Nat × Nat}
    (h : okLab W H x) (h1 : ∀ y, W y → W' y) (h2 : ∀ y, H y → H' y) : okLab W' H' x := by
  rcases h with h | h | ⟨m, h, h'⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨m, h, h1 m h'⟩))
  · exact .inr (.inr (.inr (h2 _ h)))

theorem dest_lab {d : Option Nat} {as : List Nat} {kf : Nat × Nat × Nat} {q d'}
    (e : call_dest d as kf = (q, d')) (y : Nat) (h : d' = .inl y) :
    y = wordLang.raise_stub_location ∨ d = some y := by
  subst h
  cases d with
  | some d => simp [call_dest] at e; exact .inr (by rw [e.2])
  | none =>
    unfold call_dest at e; dsimp only at e
    cases h : as.getLast? with
    | none => simp [h] at e; exact .inl e.2.symm
    | some x => simp [h] at e

theorem comp_code (ac : asm_config) (perf : Bool) (p : wordLang.prog) (bs kf) (n : Nat)
    (hp : perf = false) (hg : wordConvs.good_handlers n p) :
    ∀ x, stackProps.get_code_labels (comp ac perf p bs kf).1 x →
      okLab (wordConvs.get_code_labels p)
        (stackProps.stack_get_handler_labels n (comp ac perf p bs kf).1) x := by
  have H := meas_code
  have K := meas_hand n
  fun_induction comp ac perf p bs kf
  case case2 => rw [show stackProps.get_code_labels _ = EMPTY from (by unfold wMove; exact H.moveAux _ _)]; exact fun x h => h.elim
  case case3 => rw [H.winst]; exact fun x h => h.elim
  case case4 =>
    rw [H.sload, H.free]; simp only [stackProps.get_code_labels]; exact fun x h => h.elim
  case case5 =>
    intro x h
    simp only [stackProps.get_code_labels, un_r] at h
    exact .inl (h.elim id False.elim)
  case case6 =>
    rw [H.sload, H.write1 (fun _ => by simp only [stackProps.get_code_labels])]
    exact fun x h => h.elim
  case case10 ih => exact ih hg
  case case11 e1 _ _ e2 ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    simp only [wordConvs.good_handlers] at hg
    intro x h
    simp only [H.seq, K.seq, wordConvs.get_code_labels] at h ⊢
    rcases h with h | h
    · exact okLab_mono (ih1 hg.1 x h) (fun _ => .inl) (fun _ => .inl)
    · exact okLab_mono (ih2 hg.2 x h) (fun _ => .inr) (fun _ => .inr)
  case case12 e0 _ _ e1 _ _ e2 _ _ _ e3 ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    simp only [wordConvs.good_handlers] at hg
    intro x h
    rw [H.sload] at h; rw [K.sload]
    simp only [stackProps.get_code_labels, stackProps.stack_get_handler_labels,
      wordConvs.get_code_labels] at h ⊢
    rcases h with h | h
    · exact okLab_mono (ih1 hg.1 x h) (fun _ => .inl) (fun _ => .inl)
    · exact okLab_mono (ih2 hg.2 x h) (fun _ => .inr) (fun _ => .inr)
  case case13 e0 _ _ e1 _ _ e2 _ _ ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    simp only [wordConvs.good_handlers] at hg
    intro x h
    rw [H.sload] at h; rw [K.sload]
    simp only [stackProps.get_code_labels, stackProps.stack_get_handler_labels,
      wordConvs.get_code_labels] at h ⊢
    rcases h with h | h
    · exact okLab_mono (ih1 hg.1 x h) (fun _ => .inl) (fun _ => .inl)
    · exact okLab_mono (ih2 hg.2 x h) (fun _ => .inr) (fun _ => .inr)
  case case14 e0 _ _ e1 _ _ e2 _ _ _ ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    simp only [wordConvs.good_handlers] at hg
    intro x h
    rw [H.seq, H.inst, un_l, H.sload] at h; rw [K.seq, K.inst, un_l, K.sload]
    simp only [stackProps.get_code_labels, stackProps.stack_get_handler_labels,
      wordConvs.get_code_labels] at h ⊢
    rcases h with h | h
    · exact okLab_mono (ih1 hg.1 x h) (fun _ => .inl) (fun _ => .inl)
    · exact okLab_mono (ih2 hg.2 x h) (fun _ => .inr) (fun _ => .inr)
  case case15 e1 ih1 =>
    rw [e1] at ih1
    exact ih1 hg
  case case19 => rw [H.sload, H.set]; exact fun x h => h.elim
  case case21 => rw [H.write1 (fun _ => H.get _ _)]; exact fun x h => h.elim
  case case22 d as _ _ kf q0 d' e =>
    have h1 := H.cdest d as kf
    rw [e] at h1
    intro x h
    rw [H.seq, h1, H.free, un_l] at h
    simp only [stackProps.get_code_labels, un_r] at h
    rcases d' with y | y
    · have hx : x = (y,0) := h.elim id False.elim
      rcases dest_lab e y rfl with e | e
      · exact .inl (by rw [hx, e])
      · refine .inr (.inr (.inl ⟨y, hx, ?_⟩))
        rw [e]; unfold wordConvs.get_code_labels
        exact .inl (.inl rfl)
    · exact h.elim
  case case23 d as bs kf q0 d' e vs l r a b _ _ e1 _ _ e2 _ _ _ ih =>
    have h1 := H.cdest d as kf
    have k1 := K.cdest d as kf
    rw [e] at h1 k1
    have h3 := H.live (isa_bits ac) l bs kf
    have k3 := K.live (isa_bits ac) l bs kf
    rw [e1] at h3 k3
    rw [e2] at ih
    simp only [wordConvs.good_handlers] at hg
    subst hp
    intro x h
    simp +zetaDelta only [stackProps.get_code_labels, stackProps.stack_get_handler_labels,
      wordConvs.get_code_labels, h1, k1, h3, k3, H.args, K.args, H.cret, K.cret, H.skip, K.skip,
      un_l, un_r, dite_eq_ite, if_false, Bool.false_eq_true] at h ⊢
    rcases h with h | h
    · rcases d' with y | y
      · have hx : x = (y,0) := h.elim id False.elim
        rcases dest_lab e y rfl with e | e
        · exact .inl (by rw [hx, e])
        · refine .inr (.inr (.inl ⟨y, hx, ?_⟩))
          rw [e]
          exact .inl (.inl rfl)
      · exact h.elim
    · exact okLab_mono (ih hg.1 x h) (fun _ => .inr) (fun _ => id)
  case case24 d as bs kf q0 d' e vs l r a b _ _ e1 _ _ e2 _ _ _ hc h1' h2' _ _ _ e3 _ _ ih1 ih2 =>
    have h1 := H.cdest d as kf
    have k1 := K.cdest d as kf
    rw [e] at h1 k1
    have h3 := H.live (isa_bits ac) l bs kf
    have k3 := K.live (isa_bits ac) l bs kf
    rw [e1] at h3 k3
    rw [e2] at ih1
    rw [e3] at ih2
    simp only [wordConvs.good_handlers] at hg
    obtain ⟨g1, g2, g3⟩ := hg
    subst hp
    intro x h
    simp +zetaDelta only [stackProps.get_code_labels, stackProps.stack_get_handler_labels,
      wordConvs.get_code_labels, h1, k1, h3, k3, H.push, K.push, H.hargs, K.hargs, H.cret, K.cret,
      H.pop, K.pop, H.skip, K.skip,
      un_l, un_r, dite_eq_ite, if_false, Bool.false_eq_true] at h ⊢
    rcases h with h | h | h | h
    · have hx : x = (h1',h2') := h.elim id False.elim
      refine .inr (.inr (.inr (.inr (.inl ?_))))
      rw [if_pos g2]; exact .inl hx
    · rcases d' with y | y
      · have hx : x = (y,0) := h.elim id False.elim
        rcases dest_lab e y rfl with e | e
        · exact .inl (by rw [hx, e])
        · refine .inr (.inr (.inl ⟨y, hx, ?_⟩))
          rw [e]
          exact .inl (.inl rfl)
      · exact h.elim
    · exact okLab_mono (ih1 g1 x h) (fun _ h => .inr (.inl h)) (fun _ h => .inl h)
    · exact okLab_mono (ih2 g3 x h) (fun _ h => .inr (.inr h)) (fun _ h => .inr (.inr h))
  case case25 l bs _ _ _ e1 =>
    have h3 := H.live (isa_bits ac) l bs ‹_›
    rw [e1] at h3
    rw [H.seq, h3]; simp only [stackProps.get_code_labels, un_l]; exact fun x h => h.elim
  case case26 =>
    intro x h
    simp only [stackProps.get_code_labels, un_l] at h
    exact .inr (.inl (h.elim id False.elim))
  case case27 =>
    intro x h
    rw [H.write1g (fun _ => by simp only [stackProps.get_code_labels]; rfl)] at h
    exact .inr (.inr (.inl ⟨_, h.elim id False.elim, by simp only [wordConvs.get_code_labels]; exact .inl rfl⟩))
  case case28 => rw [H.sload]; simp only [stackProps.get_code_labels]; exact fun x h => h.elim
  case case29 => rw [H.sload]; simp only [stackProps.get_code_labels]; exact fun x h => h.elim
  case case32 => rw [H.wshare]; exact fun x h => h.elim
  case case33 =>
    rw [H.sload, H.write1 (fun _ => by simp only [stackProps.get_code_labels, un_l])]
    exact fun x h => h.elim
  all_goals (simp only [stackProps.get_code_labels]; exact fun x h => h.elim)

end Aux.M13PartN
