import CakeML.Aux.M4PartA.Monotone

open Classical HOL flatLang flatSem
open semanticPrimitives (result Rval Rerr Rabort Rtimeout_error Rraise Match)
namespace Aux.M4PartA
variable {κ φ α : Type}

def replay (k : Nat) (timeout : α) (a b : state κ φ × α) : Prop :=
  (∃ t r, a = (t,r) ∧ b = ({t with clock := t.clock + k},r)) ∨
  (∃ t, a = (t,timeout) ∧ isPREFIX t.ffi.io_events b.1.ffi.io_events)

theorem replay_done {k : Nat} {timeout : α} {a b : state κ φ × α}
    (h : replay k timeout a b) (t : state κ φ) (r : α) (e : a = (t,r) ∧ r ≠ timeout) :
    b = ({t with clock := t.clock + k},r) := by
  rcases h with ⟨u,x,ha,hb⟩ | ⟨u,ha,_⟩ <;> grind

theorem replay_events {k : Nat} {timeout : α} {a b : state κ φ × α}
    (h : replay k timeout a b) : isPREFIX a.1.ffi.io_events b.1.ffi.io_events := by
  rcases h with ⟨u,x,rfl,rfl⟩ | ⟨u,rfl,hp⟩
  · exact evaluateProps.Aux.isPREFIX_refl _
  · exact hp

theorem dec_extra (t : state κ φ) (k : Nat) (h : t.clock ≠ 0) :
    dec_clock {t with clock := t.clock + k} =
      {dec_clock t with clock := (dec_clock t).clock + k} := by
  simp only [dec_clock, show t.clock + k - 1 = t.clock - 1 + k by omega]

set_option Elab.async false

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
theorem replay_all (k : Nat)
    (rows : ∀ (pes : List (pat × exp)) (s : state κ φ) x c,
      pmatch_rows pes {s with clock := c} x = pmatch_rows pes s x) :
    (∀ env (s : state κ φ) es, replay k (Rerr (Rabort Rtimeout_error))
      (evaluate env s es) (evaluate env {s with clock := s.clock + k} es)) ∧
    (∀ (s : state κ φ) e, replay k (some (Rabort Rtimeout_error))
      (evaluate_dec s e) (evaluate_dec {s with clock := s.clock + k} e)) ∧
    (∀ (s : state κ φ) es, replay k (some (Rabort Rtimeout_error))
      (evaluate_decs s es) (evaluate_decs {s with clock := s.clock + k} es)) := by
  apply flatSem.evaluate_ind
  have app (s0 : state κ φ) (s : state κ φ) (o : op) (vs : List v) (t : state κ φ) (r : result v v)
      (h : do_app s o vs = some (t,r)) (hs : isPREFIX s0.ffi.io_events s.ffi.io_events) :
      isPREFIX s0.ffi.io_events t.ffi.io_events :=
    evaluateProps.Aux.isPREFIX_trans hs ((effects s o vs 0).2 _ _ h).2.2
  rcases (flatSem.evaluate_def (κ := κ) (φ := φ)) with
    ⟨eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9, eq10, eq11, eq12, eq13, eq14, eq15, eq16, eq17, eq18⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros
    rw [eq1,eq1]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    exact Or.inl ⟨_,_,rfl,rfl⟩
  · rintro env s e f es ⟨next,ih⟩
    rw [eq2,eq2]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r with
      | Rerr => exact Or.inl ⟨_,_,rfl,rfl⟩
      | Rval vs =>
        rcases next t _ vs ⟨h,rfl⟩ with ⟨u,x,a,b⟩ | ⟨u,a,p⟩
        · simp only [a,b]
          cases x <;> exact Or.inl ⟨_,_,rfl,rfl⟩
        · simp only [a]
          refine Or.inr ⟨u,rfl,?_⟩
          grind
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      obtain ⟨m,n,q⟩ := io_mono t
      try clear next
      grind [dec_clock]
  · intros
    rw [eq3,eq3]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    exact Or.inl ⟨_,_,rfl,rfl⟩
  · rintro env s z e ih
    rw [eq4,eq4]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r <;> exact Or.inl ⟨_,_,rfl,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      grind
  · rintro env s z e pes ⟨next,ih⟩
    rw [eq5,eq5]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      rcases r with _ | (x | _)
      · exact Or.inl ⟨_,_,rfl,rfl⟩
      rotate_left
      · exact Or.inl ⟨_,_,rfl,rfl⟩
      simp only [rows]
      cases he : pmatch_rows pes t x with
      | Match m =>
        obtain ⟨bs,p,e'⟩ := m
        by_cases hd : ALL_DISTINCT (pat_bindings p)
        · simp only [hd, if_true]
          exact next t _ _ _ _ _ _ _ _ ⟨h,rfl,rfl,he,rfl,rfl,hd⟩
        · simp only [hd, if_false]
          exact Or.inl ⟨_,_,rfl,rfl⟩
      | _ => exact Or.inl ⟨_,_,rfl,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      obtain ⟨m,n,q⟩ := io_mono t
      try clear next
      grind [dec_clock]
  · rintro env s z es ih
    rw [eq6,eq6]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r <;> exact Or.inl ⟨_,_,rfl,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      grind
  · rintro env s z cn es ih
    rw [eq7,eq7]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r <;> exact Or.inl ⟨_,_,rfl,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      grind
  · intros
    rw [eq8,eq8]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    exact Or.inl ⟨_,_,rfl,rfl⟩
  · intros
    rw [eq9,eq9]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    exact Or.inl ⟨_,_,rfl,rfl⟩
  · rintro env s z o es ⟨call,ev,force,ih⟩
    rw [eq10,eq10]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r with
      | Rerr => exact Or.inl ⟨_,_,rfl,rfl⟩
      | Rval vs =>
        by_cases ho : o = Src ast.Opapp
        · simp only [if_pos ho]
          cases ha : do_opapp (REVERSE vs) with
          | none => exact Or.inl ⟨_,_,rfl,rfl⟩
          | some a =>
            obtain ⟨env',e⟩ := a
            by_cases hz : t.clock = 0
            · simp only [if_pos hz]
              refine Or.inr ⟨t,rfl,?_⟩
              have m := (io_mono t).1
              have p := evaluateProps.Aux.isPREFIX_refl t.ffi.io_events
              split
              · exact p
              · exact m _ _ _ p
            · have hn : t.clock + k ≠ 0 := by omega
              simp only [if_neg hz, if_neg hn, dec_extra t k hz]
              exact call _ _ _ _ _ _ ⟨h,rfl,ho,ha,rfl,hz⟩
        simp only [if_neg ho]
        by_cases he : o = Src ast.Eval
        · simp only [if_pos he]
          cases ha : do_eval (REVERSE vs) t.eval_config with
          | none => exact Or.inl ⟨_,_,rfl,rfl⟩
          | some a =>
            obtain ⟨ds,ec,ret⟩ := a
            let u := {t with eval_config := ec, ptr_eq_oracle := misc.shift_seq 1 t.ptr_eq_oracle}
            by_cases hz : t.clock = 0
            · simp only [if_pos hz]
              refine Or.inr ⟨u,rfl,?_⟩
              have q := (io_mono t).2.2
              have p := evaluateProps.Aux.isPREFIX_refl t.ffi.io_events
              split
              · exact p
              · have hs := q (dec_clock {u with clock := t.clock+k}) ds p
                dsimp only [u] at hs
                split <;> rename_i hw <;> rw [hw] at hs <;> exact hs
            · have hn : t.clock + k ≠ 0 := by omega
              have di := ev t _ vs _ ds _ ec ret u ⟨h,rfl,ho,he,ha,rfl,rfl,rfl,hz⟩
              rw [← dec_extra u k hz] at di
              simp only [if_neg hz, if_neg hn]
              dsimp only [u] at di
              rcases di with ⟨w,x,a,b⟩ | ⟨w,a,p⟩
              · rw [a,b]
                cases x <;> exact Or.inl ⟨_,_,rfl,rfl⟩
              · rw [a]
                refine Or.inr ⟨w,rfl,?_⟩
                split <;> rename_i hw <;> rw [hw] at p <;> exact p
        simp only [if_neg he]
        by_cases hf : o = Src (ast.ThunkOp ast.ForceThunk)
        · simp only [if_pos hf]
          cases hd : dest_thunk vs t.refs
          · exact Or.inl ⟨_,_,rfl,rfl⟩
          · exact Or.inl ⟨_,_,rfl,rfl⟩
          rename_i mode x
          cases mode
          · exact Or.inl ⟨_,_,rfl,rfl⟩
          simp only
          rcases force _ _ _ _ _ ⟨h,rfl,ho,he,hf,hd,rfl⟩ with ⟨u,y,a,b⟩ | ⟨u,a,p⟩
          · rw [a,b]
            cases y
            rotate_left
            · exact Or.inl ⟨_,_,rfl,rfl⟩
            rename_i vs'
            simp only
            cases update_thunk vs u.refs vs' <;> exact Or.inl ⟨_,_,rfl,rfl⟩
          · rw [a]
            refine Or.inr ⟨u,rfl,?_⟩
            split <;> rename_i hw <;> rw [hw] at p
            · split <;> exact p
            · exact p
        simp only [if_neg hf, (effects t o (REVERSE vs) k).1]
        cases do_app t o (REVERSE vs) with
        | none => exact Or.inl ⟨_,_,rfl,rfl⟩
        | some a => cases a; exact Or.inl ⟨_,_,rfl,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      obtain ⟨m,n,q⟩ := io_mono t
      clear call ev force rows
      specialize app t
      grind [dec_clock]
  · rintro env s z e f g' ⟨next,ih⟩
    rw [eq11,eq11]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r
      rotate_left
      · exact Or.inl ⟨_,_,rfl,rfl⟩
      rename_i vs
      simp only
      cases hd : do_if (HD vs) f g' with
      | none => exact Or.inl ⟨_,_,rfl,rfl⟩
      | some a => exact next _ _ _ _ ⟨h,rfl,hd⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      obtain ⟨m,n,q⟩ := io_mono t
      try clear next
      grind [dec_clock]
  · rintro env s z e pes ⟨next,ih⟩
    rw [eq12,eq12]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r
      rotate_left
      · exact Or.inl ⟨_,_,rfl,rfl⟩
      rename_i vs
      simp only [rows]
      cases he : pmatch_rows pes t (HD vs) with
      | Match m =>
        obtain ⟨bs,p,e'⟩ := m
        by_cases hd : ALL_DISTINCT (pat_bindings p)
        · simp only [hd, if_true]
          exact next t _ _ _ _ _ _ _ ⟨h,rfl,he,rfl,rfl,hd⟩
        · simp only [hd, if_false]
          exact Or.inl ⟨_,_,rfl,rfl⟩
      | _ => exact Or.inl ⟨_,_,rfl,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      obtain ⟨m,n,q⟩ := io_mono t
      try clear next
      grind [dec_clock]
  · rintro env s z n e f ⟨next,ih⟩
    rw [eq13,eq13]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r
      rotate_left
      · exact Or.inl ⟨_,_,rfl,rfl⟩
      rename_i vs
      exact next _ _ _ ⟨h,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      obtain ⟨m,n,q⟩ := io_mono t
      try clear next
      grind [dec_clock]
  · intro env s z fs e ih
    rw [eq14,eq14]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    split
    · apply ih; assumption
    · exact Or.inl ⟨_,_,rfl,rfl⟩
  · rintro env s z e ih
    rw [eq15,eq15]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r
      rotate_left
      · exact Or.inl ⟨_,_,rfl,rfl⟩
      rename_i vs
      by_cases hz : t.clock = 0
      · simp only [if_pos hz]
        refine Or.inr ⟨t,rfl,?_⟩
        split <;> exact evaluateProps.Aux.isPREFIX_refl _
      · have hn : t.clock + k ≠ 0 := by omega
        simp only [if_neg hz,if_neg hn,dec_extra t k hz]
        exact Or.inl ⟨_,_,rfl,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      grind [dec_clock]
  · rintro s e ih
    rw [eq16,eq16]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r
      rotate_left
      · exact Or.inl ⟨_,_,rfl,rfl⟩
      rename_i vs
      simp only
      split <;> exact Or.inl ⟨_,_,rfl,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      grind
  · intros
    rw [eq17,eq17]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    exact Or.inl ⟨_,_,rfl,rfl⟩
  · rintro s d ds ⟨next,ih⟩
    rw [eq18,eq18]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 app rows
    rcases ih with ⟨t,r,h,g⟩ | ⟨t,h,p⟩
    · rw [h,g]
      cases r with
      | none => exact next _ _ ⟨h,rfl⟩
      | some => exact Or.inl ⟨_,_,rfl,rfl⟩
    · rw [h]
      refine Or.inr ⟨t,rfl,?_⟩
      obtain ⟨m,n,q⟩ := io_mono t
      try clear next
      grind [dec_clock]

end Aux.M4PartA
