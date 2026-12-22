import CakeML.Semantics.AltSemantics.BigStep
import CakeML.Aux.M3PartC.ExpressionDeterminism

noncomputable section
open Classical

namespace Aux.M3PartC
open HOL

theorem rtc_join {α : Type} {R : α → α → Prop} {x y z : α}
    (h : RTC R x y) (k : RTC R y z) : RTC R x z := by
  induction h with
  | refl => exact k
  | step a b c hab _ ih => exact .step a b z hab (ih k)

theorem rtc_of_tc {α : Type} {R : α → α → Prop} {x y : α} (h : TC R x y) : RTC R x y := by
  induction h with
  | base a b hab => exact .step a b b hab (.refl b)
  | step _ _ _ _ _ ih jk => exact rtc_join ih jk

theorem eq_or_tc {α : Type} {R : α → α → Prop} {x y : α} (h : RTC R x y) : x = y ∨ TC R x y := by
  induction h with
  | refl => exact .inl rfl
  | step a b c hab _ ih =>
    rcases ih with rfl | hbc
    · exact .inr (.base a b hab)
    · exact .inr (.step a b c (.base a b hab) hbc)

theorem rtc_comparable {α : Type} {R : α → α → Prop}
    (det : ∀ a b c, R a b ∧ R a c → b = c) {a b c : α}
    (h : RTC R a b) (k : RTC R a c) : RTC R b c ∨ RTC R c b := by
  induction h generalizing c with
  | refl => exact Or.inl k
  | step x y z hxy tail ih =>
    cases k with
    | refl => exact Or.inr (.step _ _ _ hxy tail)
    | step _ w _ hxw path => cases det _ _ _ ⟨hxy,hxw⟩; exact ih path

theorem rtc_terminal {α : Type} {R : α → α → Prop} {a b : α} (hn : ∀ c, ¬ R a c)
    (h : RTC R a b) : a = b := by
  cases h with
  | refl => rfl
  | step _ y _ h _ => exact (hn y h).elim

end Aux.M3PartC

namespace determ
open semanticPrimitives smallStep

/- HOL4: Rerr_to_decl_step_result (Rraise v) = Draise v ∧ Rerr_to_decl_step_result (Rabort v) = Dabort v -/
def Rerr_to_decl_step_result : error_result v → decl_step_result φ
  | .Rraise v => .Draise v
  | .Rabort a => .Dabort a

open HOL ast bigStep

set_option autoImplicit false

/- HOL4: (∀ck env ^s e r1.
     evaluate ck env s e r1 ⇒
     ∀r2. evaluate ck env s e r2 ⇒
          (r1 = r2)) ∧
  (∀ck env ^s es r1.
     evaluate_list ck env s es r1 ⇒
     ∀r2. evaluate_list ck env s es r2 ⇒
          (r1 = r2)) ∧
  (∀ck env ^s v pes err_v r1.
     evaluate_match ck env s v pes err_v r1 ⇒
     ∀r2. evaluate_match ck env s v pes err_v r2 ⇒
          (r1 = r2)) -/
theorem big_exp_determ {φ : Type} :
    (∀ ck env s e r1, bigStep.evaluate (φ := φ) ck env s e r1 → (∀ r2, bigStep.evaluate (φ := φ) ck env s e r2 →
      r1 = r2)) ∧ (∀ ck env s es r1, bigStep.evaluate_list (φ := φ) ck env s es r1 →
      (∀ r2, bigStep.evaluate_list (φ := φ) ck env s es r2 → r1 = r2)) ∧ (∀ ck env s v pes err_v r1, bigStep.evaluate_match
      (φ := φ) ck env s v pes err_v r1 → (∀ r2, bigStep.evaluate_match (φ := φ) ck env s v pes err_v r2 →
      r1 = r2)) := by
  exact Aux.M3PartC.expression_determinism

/- HOL4: (!ck env (s:'a state) d r1.
     evaluate_dec ck env s d r1 ⇒
     !r2.
       evaluate_dec ck env s d r2
       ⇒
       (r1 = r2)) ∧
  (!ck env (s:'a state) ds r1.
     evaluate_decs ck env s ds r1 ⇒
     !r2.
       evaluate_decs ck env s ds r2
       ⇒
       (r1 = r2)) -/
theorem decs_determ {φ : Type} :
    (∀ ck env s d r1, bigStep.evaluate_dec (φ := φ) ck env s d r1 → (∀ r2, bigStep.evaluate_dec (φ := φ) ck env
      s d r2 → r1 = r2)) ∧ (∀ ck env s ds r1, bigStep.evaluate_decs (φ := φ) ck env s ds r1 →
      (∀ r2, bigStep.evaluate_decs (φ := φ) ck env s ds r2 → r1 = r2)) := by
  set_option maxHeartbeats 5000000 in
  set_option maxRecDepth 4000 in
  constructor
  all_goals intro ck
  all_goals first
    | apply evaluate_dec.rec (motive_1 := fun en s e r _ => ∀ r', evaluate_dec ck en s e r' → r = r') (motive_2 := fun en s e r _ => ∀ r', evaluate_decs ck en s e r' → r = r')
    | apply evaluate_decs.rec (motive_1 := fun en s e r _ => ∀ r', evaluate_dec ck en s e r' → r = r') (motive_2 := fun en s e r _ => ∀ r', evaluate_decs ck en s e r' → r = r')
  all_goals intros; rename_i other; cases other
  all_goals first | rfl | contradiction | (solve | grind (splits := 0) [→ big_exp_determ.1])

/- HOL4: ∀R. (∀a b1 b2. R a b1 ∧ R a b2 ⇒ b1 = b2) ⇒
    ∀a b1 b2.
      R⁺ a b1 ∧ R⁺ a b2
    ⇒ (b1 = b2) ∨
      (R⁺ a b1 ∧ R⁺ b1 b2) ∨
      (R⁺ a b2 ∧ R⁺ b2 b1) -/
theorem TC_functional_confluence {α : Type} :
    ∀ (R : α → α → Prop), (∀ a b1 b2, R a b1 ∧ R a b2 → b1 = b2) → (∀ a b1 b2, TC R a b1 ∧
      TC R a b2 → b1 = b2 ∨ TC R a b1 ∧ TC R b1 b2 ∨ TC R a b2 ∧ TC R b2 b1) := by
  rintro R det a b c ⟨h,k⟩
  rcases Aux.M3PartC.rtc_comparable det (Aux.M3PartC.rtc_of_tc h) (Aux.M3PartC.rtc_of_tc k) with p | p
  · exact (Aux.M3PartC.eq_or_tc p).elim Or.inl (fun t => .inr (.inl ⟨h,t⟩))
  · exact (Aux.M3PartC.eq_or_tc p).elim (fun e => .inl e.symm) (fun t => .inr (.inr ⟨k,t⟩))

/- HOL4: ∀R. (∀a b1 b2. R a b1 ∧ R a b2 ⇒ b1 = b2) ⇒
  ∀a b1 b2.
    R⁺ a b1 ∧ R⁺ a b2 ∧
    (∀c. ¬R b1 c) ∧ (∀c. ¬R b2 c)
  ⇒ b1 = b2 -/
theorem TC_functional_deterministic {α : Type} :
    ∀ (R : α → α → Prop), (∀ a b1 b2, R a b1 ∧ R a b2 → b1 = b2) → (∀ a b1 b2, TC R a b1 ∧
      TC R a b2 ∧ (∀ c, ¬ R b1 c) ∧ (∀ c, ¬ R b2 c) → b1 = b2) := by
  rintro R det a b c ⟨h,k,hb,hc⟩
  rcases Aux.M3PartC.rtc_comparable det (Aux.M3PartC.rtc_of_tc h) (Aux.M3PartC.rtc_of_tc k) with p | p
  · exact Aux.M3PartC.rtc_terminal hb p
  · exact (Aux.M3PartC.rtc_terminal hc p).symm

/- HOL4: ∀R. (∀a b1 b2. R a b1 ∧ R a b2 ⇒ b1 = b2) ⇒
    ∀a b1 b2.
      R꙳ a b1 ∧ R꙳ a b2
    ⇒ (R꙳ a b1 ∧ R꙳ b1 b2) ∨
      (R꙳ a b2 ∧ R꙳ b2 b1) -/
theorem RTC_functional_confluence {α : Type} :
    ∀ (R : α → α → Prop), (∀ a b1 b2, R a b1 ∧ R a b2 → b1 = b2) → (∀ a b1 b2, RTC R a b1 ∧
      RTC R a b2 → RTC R a b1 ∧ RTC R b1 b2 ∨ RTC R a b2 ∧ RTC R b2 b1) := by
  rintro R det a b c ⟨h,k⟩
  exact (Aux.M3PartC.rtc_comparable det h k).elim (fun p => .inl ⟨h,p⟩) (fun p => .inr ⟨k,p⟩)

/- HOL4: ∀R. (∀a b1 b2. R a b1 ∧ R a b2 ⇒ b1 = b2) ⇒
  ∀a b1 b2.
    R꙳ a b1 ∧ R꙳ a b2 ∧
    (∀c. ¬R b1 c) ∧ (∀c. ¬R b2 c)
  ⇒ b1 = b2 -/
theorem RTC_functional_deterministic {α : Type} :
    ∀ (R : α → α → Prop), (∀ a b1 b2, R a b1 ∧ R a b2 → b1 = b2) → (∀ a b1 b2, RTC R a b1 ∧
      RTC R a b2 ∧ (∀ c, ¬ R b1 c) ∧ (∀ c, ¬ R b2 c) → b1 = b2) := by
  rintro R det a b c ⟨h,k,hb,hc⟩
  rcases Aux.M3PartC.rtc_comparable det h k with p | p
  · exact Aux.M3PartC.rtc_terminal hb p
  · exact (Aux.M3PartC.rtc_terminal hc p).symm

/- HOL4: ∀env a b1 b2. decl_step_reln env a b1 ∧ decl_step_reln env a b2 ⇒ b1 = b2 -/
theorem decl_step_reln_functional {φ : Type} :
    ∀ env a b1 b2, decl_step_reln (φ := φ) env a b1 ∧ decl_step_reln (φ := φ) env a b2 →
      b1 = b2 := by
  rintro env a b c ⟨h,k⟩
  exact decl_step_result.Dstep.inj (h.symm.trans k)

/- HOL4: ∀env a b1 b2.
    (decl_step_reln env)꙳ a b1 ∧ (decl_step_reln env)꙳ a b2 ⇒
    (decl_step_reln env)꙳ a b1 ∧ (decl_step_reln env)꙳ b1 b2 ∨ (decl_step_reln env)꙳ a b2 ∧ (decl_step_reln env)꙳ b2 b1 -/
theorem RTC_decl_step_confl {φ : Type} :
    ∀ env a b1 b2, RTC (decl_step_reln (φ := φ) env) a b1 ∧ RTC (decl_step_reln (φ := φ) env) a b2 →
      RTC (decl_step_reln (φ := φ) env) a b1 ∧ RTC (decl_step_reln (φ := φ) env) b1 b2 ∨
      RTC (decl_step_reln (φ := φ) env) a b2 ∧ RTC (decl_step_reln (φ := φ) env) b2 b1 := by
  exact fun env => RTC_functional_confluence _ (decl_step_reln_functional env)

/- HOL4: ∀env a b1 b2.
    (decl_step_reln env)꙳ a b1 ∧ (decl_step_reln env)꙳ a b2 ∧ (∀c. ¬decl_step_reln env b1 c) ∧
    (∀c. ¬decl_step_reln env b2 c) ⇒
    b1 = b2 -/
theorem RTC_decl_step_determ {φ : Type} :
    ∀ env a b1 b2, RTC (decl_step_reln (φ := φ) env) a b1 ∧ RTC (decl_step_reln (φ := φ) env) a b2 ∧
      (∀ c, ¬ decl_step_reln (φ := φ) env b1 c) ∧ (∀ c, ¬ decl_step_reln (φ := φ) env b2 c) →
      b1 = b2 := by
  exact fun env => RTC_functional_deterministic _ (decl_step_reln_functional env)

/- HOL4: (∀benv dst st e. small_eval_dec benv dst (st, Rval e) =
                   (decl_step_reln benv)꙳ dst (st, Env e, [])) ∧
  ∀benv dst st err. small_eval_dec benv dst (st, Rerr err) =
    ∃dst'.
      (decl_step_reln benv)꙳ dst (st, dst') ∧
      decl_step benv (st, dst') = Rerr_to_decl_step_result err -/
theorem small_eval_dec_def {φ ψ : Type} :
    (∀ benv dst st e, small_eval_dec (φ := φ) benv dst (st, Rval e) ↔ RTC (decl_step_reln (φ := φ) benv) dst (st,
      smallStep.Env e, [])) ∧ (∀ benv dst st err, small_eval_dec (φ := ψ) benv dst (st, Rerr err) ↔
      (∃ dst', RTC (decl_step_reln (φ := ψ) benv) dst (st, dst') ∧ decl_step (φ := ψ) benv (st, dst') = determ.Rerr_to_decl_step_result
      err)) := by
  refine ⟨fun _ _ _ _ => Iff.rfl, ?_⟩
  intro env dst st err
  cases err <;> constructor
  all_goals first
    | rintro ⟨a,b,h,k⟩; exact ⟨(a,b),h,k⟩
    | rintro ⟨⟨a,b⟩,h,k⟩; exact ⟨a,b,h,k⟩

/- HOL4: ∀env dev st res.
    small_eval_dec env dev res ⇔
      ∃dev'.
        (decl_step_reln env)꙳ dev dev' ∧
        ((∃env'. SND res = Rval env' ∧ dev' = (FST res, Env env', [])) ∨
         (∃err. SND res = Rerr err ∧ FST dev' = FST res ∧
            decl_step env dev' = Rerr_to_decl_step_result err)) -/
theorem small_eval_dec_cases {φ α : Type} :
    ∀ env dev (st : α) res, small_eval_dec (φ := φ) env dev res ↔ (∃ dev', RTC (decl_step_reln (φ := φ) env) dev
      dev' ∧ ((∃ env', Prod.snd res = Rval env' ∧ dev' = (Prod.fst res, smallStep.Env env', [])) ∨
      (∃ err, Prod.snd res = Rerr err ∧ Prod.fst dev' = Prod.fst res ∧ decl_step (φ := φ) env dev' = determ.Rerr_to_decl_step_result
      err))) := by
  rintro env dev _ ⟨s,r⟩
  cases r with
  | Rval v => simp [small_eval_dec]
  | Rerr e =>
    rw [(small_eval_dec_def (φ := φ)).2]
    simp only [Prod.fst, Prod.snd, reduceCtorEq, false_and, exists_false, false_or, result.Rerr.injEq,
      exists_eq_left']
    constructor
    · rintro ⟨q,h,k⟩; exact ⟨(s,q),h,rfl,k⟩
    · rintro ⟨⟨_,q⟩,h,rfl,k⟩; exact ⟨q,h,k⟩

/- HOL4: small_eval_dec env dev r1 ∧ small_eval_dec env dev r2
  ⇒ r1 = r2 -/
theorem small_eval_dec_determ {φ : Type} :
    ∀ env dev r1 r2, small_eval_dec (φ := φ) env dev r1 ∧ small_eval_dec (φ := φ) env dev r2 →
      r1 = r2 := by
  rintro env dev r1 r2 ⟨h1,h2⟩
  let output (q : small_decl_state φ) : Option (state φ × result (sem_env v) v) :=
    match decl_step env q with
    | Ddone => match q.2.1 with
      | smallStep.Env e => some (q.1,Rval e)
      | _ => none
    | Dabort a => some (q.1,Rerr (Rabort a))
    | Draise v => some (q.1,Rerr (Rraise v))
    | Dstep _ => none
  have endpoint (r) (h : small_eval_dec env dev r) :
      ∃ q, RTC (decl_step_reln env) dev q ∧ output q = some r := by
    rcases r with ⟨s,v | (v | a)⟩
    · exact ⟨_,h,rfl⟩
    · obtain ⟨d,c,p,k⟩ := h
      exact ⟨_,p,by simp [output,k]⟩
    · obtain ⟨d,c,p,k⟩ := h
      exact ⟨_,p,by simp [output,k]⟩
  have terminal (q : small_decl_state φ) (r) (h : output q = some r) :
      ∀ q', ¬ decl_step_reln env q q' := by
    intro q' k
    simp [output, show decl_step env q = Dstep q' from k] at h
  obtain ⟨a,pa,va⟩ := endpoint _ h1
  obtain ⟨b,pb,vb⟩ := endpoint _ h2
  cases RTC_decl_step_determ env dev a b ⟨pa,pb,terminal _ _ va,terminal _ _ vb⟩
  exact Option.some.inj (va.symm.trans vb)

end determ
