import CakeML.Compiler.Backend.Semantics.EvalSem
noncomputable section
namespace Aux.M8PartC
open Classical HOL ast «namespace» ffi evalSem
open semanticPrimitives hiding state do_eval_init do_eval declare_env reset_env_generation
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
theorem clipped {φ α : Type} {s t : state φ} {x : state φ × α} {r : α}
    (h : fix_clock s x = (t,r)) : t.clock ≤ s.clock ∧ x.2 = r := by
  refine ⟨evalSem.Aux.fix_clock_le h, ?_⟩
  cases x; cases h; rfl

def bounded {φ : Type} (s : state φ) (n : Nat) (x : state φ × result (List v) v) : Prop :=
  x.1.clock ≤ s.clock ∧ ∀ vs, x.2 = Rval vs → vs.length = n

theorem widen {φ : Type} {s t : state φ} {n x} (h : t.clock ≤ s.clock) (p : bounded t n x) :
    bounded s n x := ⟨Nat.le_trans p.1 h,p.2⟩

theorem bounds {φ : Type} (n : Nat × Nat) :
    (∀ (s : state φ) env es, (s.clock, sizeOf es) = n → bounded s es.length (evaluate s env es)) ∧
    (∀ (s : state φ) env x pes err, (s.clock, sizeOf pes) = n →
      bounded s 1 (evaluate_match s env x pes err)) ∧
    (∀ (s : state φ) env ds, (s.clock, sizeOf ds) = n → (evaluate_decs s env ds).1.clock ≤ s.clock) := by
  induction n using WellFounded.induction (inferInstanceAs (WellFoundedRelation (Nat × Nat))).wf with
  | h n ih =>
    have eIH (s : state φ) env es (h : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf es) n) :=
      (ih _ h).1 s env es rfl
    have mIH (s : state φ) env x pes err (h : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf pes) n) :=
      (ih _ h).2.1 s env x pes err rfl
    have dIH (s : state φ) env ds (h : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf ds) n) :=
      (ih _ h).2.2 s env ds rfl
    clear ih
    refine ⟨?_,?_,?_⟩
    · rintro s env (_ | ⟨a, _ | ⟨b,bs⟩⟩) rfl
      · rw [evaluate]; simp [bounded]
      · cases a <;> rw [evaluate]
        case Raise e =>
          have hb := eIH s env [e] (Prod.Lex.right _ (by simp))
          split <;> simp_all [bounded]
        case Con cn es =>
          have hb := eIH s env (REVERSE es) (Prod.Lex.right _ (by simp [REVERSE, _root_.Aux.sizeOf_reverse]; omega))
          repeat' split
          all_goals simp_all [bounded]
        case Assert e sa =>
          have hb := eIH s env [e] (Prod.Lex.right _ (by simp; omega))
          repeat' split
          all_goals simp_all [bounded]
        case Handle e pes =>
          have hb := eIH s env [e] (Prod.Lex.right _ (by simp; omega))
          split
          · rename_i t vs h
            exact ⟨(clipped h).1, by intro ys he; cases he; exact hb.2 vs (clipped h).2⟩
          · rename_i t x h
            have ht := (clipped h).1
            split
            · have hp := mIH t env x pes x (_root_.Aux.lex_le ht (by simp; omega))
              exact ⟨Nat.le_trans hp.1 ht, hp.2⟩
            · exact ⟨ht, by simp⟩
          · rename_i h; exact ⟨(clipped h).1, by simp⟩
        case Log =>
          split
          · rename_i t vs h
            have ht := (clipped h).1
            split
            · exact ⟨ht, by simp⟩
            · rename_i hl
              have := _root_.Aux.do_log_exp hl
              subst this
              apply widen ht; apply eIH; apply _root_.Aux.lex_le ht; simp; omega
            · exact ⟨ht, by simp⟩
          · rename_i h; exact ⟨(clipped h).1, by simp⟩
        case If =>
          split
          · rename_i t vs h
            have ht := (clipped h).1
            split
            · exact ⟨ht, by simp⟩
            · rename_i hi
              rcases _root_.Aux.do_if_exp hi with rfl | rfl <;>
                apply widen ht <;> apply eIH <;> apply _root_.Aux.lex_le ht <;> simp <;> omega
          · rename_i h; exact ⟨(clipped h).1, by simp⟩
        case Mat =>
          split
          · rename_i t vs h
            have ht := (clipped h).1
            split
            · apply widen ht; apply mIH; apply _root_.Aux.lex_le ht; simp; omega
            · exact ⟨ht, by simp⟩
          · rename_i h; exact ⟨(clipped h).1, by simp⟩
        case Let =>
          split
          · rename_i t vs h
            have ht := (clipped h).1
            apply widen ht; apply eIH; apply _root_.Aux.lex_le ht; simp; omega
          · rename_i h; exact ⟨(clipped h).1, by simp⟩
        case App o es =>
          split
          · rename_i t vs h
            have ht := (clipped h).1
            have call (env' : sem_env v) e (hn : t.clock ≠ 0) :=
              eIH (dec_clock t) env' [e] (Prod.Lex.left _ _ (by rw [evalSem.Aux.dec_clock_clock]; omega))
            repeat' first
              | (refine ⟨ht, ?_⟩; simp [evaluate.list_result]; try split <;> simp)
              | split
            all_goals try exact widen (show (dec_clock t).clock ≤ s.clock from
              Nat.le_trans (Nat.sub_le _ _) ht) (call _ _ (by assumption))
            · rename_i env' e he hn z u xs hu y hr
              have hb := call env' e hn
              rw [hu] at hb
              simp [bounded, evalSem.Aux.dec_clock_clock] at hb
              simp [bounded]; omega
            · rename_i env' e he hn z u xs hu y refs hr
              have hb := call env' e hn
              rw [hu] at hb
              simp [bounded, evalSem.Aux.dec_clock_clock] at hb
              simp [bounded, hb.2]; omega
            · rename_i env' e he hn z u err hu
              have hb := call env' e hn
              rw [hu] at hb
              simp [bounded, evalSem.Aux.dec_clock_clock] at hb
              simp [bounded]; omega
            · rename_i he hn
              exact ⟨Nat.le_trans (clipped he).1 ht, by simp⟩
            · rename_i he hn z u r hu w x es hx
              have := (clipped he).1
              have hc := (clipped hu).1
              rw [evalSem.Aux.dec_clock_clock] at hc
              simp [bounded]; omega
            · rename_i he hn z u r hu w hx
              have := (clipped he).1
              have hc := (clipped hu).1
              rw [evalSem.Aux.dec_clock_clock] at hc
              simp [bounded]; omega
            · rename_i he hn z u r hu
              have := (clipped he).1
              have hc := (clipped hu).1
              rw [evalSem.Aux.dec_clock_clock] at hc
              simp [bounded]; omega
            · rename_i he hn z u r ne hu
              have := (clipped he).1
              have hc := (clipped hu).1
              rw [evalSem.Aux.dec_clock_clock] at hc
              simp [bounded]; omega
            · rename_i he
              exact ⟨Nat.le_trans (clipped he).1 ht, by simp⟩
          · rename_i he
            cases hx : fix_clock s (evaluate s env (REVERSE es)) with
            | mk t r =>
              cases r with
              | Rval xs => exact False.elim (he _ _ hx)
              | Rerr err => exact ⟨(clipped hx).1, by simp⟩
        all_goals repeat' first
          | (apply eIH; apply Prod.Lex.right; simp <;> omega)
          | solve | simp [bounded]
          | split
      · rw [evaluate]
        split
        · rename_i t vs h
          have ht := evalSem.Aux.fix_clock_le h
          have ht' := eIH t env (b :: bs) (_root_.Aux.lex_le ht (by simp; omega))
          split <;> simp_all [bounded] <;> omega
        · exact ⟨evalSem.Aux.fix_clock_le (by assumption), by simp⟩
    · rintro s env x (_ | ⟨⟨p,e⟩,pes⟩) err rfl <;> rw [evaluate_match]
      · simp [bounded]
      split
      · split
        · apply mIH; apply Prod.Lex.right; simp; omega
        · simp [bounded]
        · apply eIH; apply Prod.Lex.right
          have := _root_.Aux.list_sizeOf_pos pes
          simp; omega
      · simp [bounded]
    · rintro s env (_ | ⟨a, _ | ⟨b,bs⟩⟩) rfl
      · rw [evaluate_decs]; simp
      · cases a <;> rw [evaluate_decs]
        case Dlet l p e =>
          split
          · split <;> rename_i t r h <;>
              have hb := eIH s env [e] (Prod.Lex.right _ (by simp; omega)) <;>
              rw [h] at hb <;> exact hb.1
          · exact Nat.le_refl _
        case Dmod mn ds =>
          split; rename_i t r h
          have hb := dIH s env ds (Prod.Lex.right _ (by simp; omega))
          rw [h] at hb
          exact hb
        case Dlocal =>
          split
          · rename_i t env' h
            have ht := evalSem.Aux.fix_clock_le h
            exact Nat.le_trans (dIH t _ _ (_root_.Aux.lex_le ht (by simp; omega))) ht
          · exact evalSem.Aux.fix_clock_le (by assumption)
        all_goals repeat' first | exact Nat.le_refl _ | split
      · rw [evaluate_decs]
        split
        · rename_i t env' h
          have ht := evalSem.Aux.fix_clock_le h
          have ht' := dIH t (extend_dec_env env' env) (b :: bs) (_root_.Aux.lex_le ht (by simp; omega))
          split; rename_i h'
          rw [h'] at ht'
          exact Nat.le_trans ht' ht
        · exact evalSem.Aux.fix_clock_le (by assumption)

theorem unclip {φ α : Type} (s : state φ) (x : state φ × α) (h : x.1.clock ≤ s.clock) :
    fix_clock s x = x := by
  cases x
  simp only [fix_clock, if_pos h]

theorem unclipEval {φ : Type} (s : state φ) env es :
    fix_clock s (evaluate s env es) = evaluate s env es :=
  unclip _ _ ((bounds _).1 s env es rfl).1

theorem unclipDecs {φ : Type} (s : state φ) env ds :
    fix_clock s (evaluate_decs s env ds) = evaluate_decs s env ds :=
  unclip _ _ ((bounds _).2.2 s env ds rfl)

end Aux.M8PartC
