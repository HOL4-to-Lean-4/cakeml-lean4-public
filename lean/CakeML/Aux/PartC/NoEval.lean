import CakeML.Aux.PartC.EvalMono

namespace evaluateProps
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate
noncomputable section
open Classical

abbrev Aux.Oracle := Prop × List ((Nat × Nat) × v) × ((Nat × Nat) × v) → Prop × (v → store v → (Nat → Nat → Prop) → Nat)

def Aux.evalFields {φ : Type} (es : Option source_eval_state) (g : Aux.Oracle → Aux.Oracle)
    (s : state φ) : state φ :=
  {s with eval_state := es, eval_oracle := g s.eval_oracle}

def Aux.noEvalRun {φ α : Type} (es : Option source_eval_state) (g : Aux.Oracle → Aux.Oracle)
    (s : state φ) (f : state φ → state φ × result α v) (t : state φ) (r : result α v) : Prop :=
  t.eval_state = none ∧ ((r ≠ Rerr (Rabort Rtype_error) ∨ es = none) →
    f (Aux.evalFields es g s) = (Aux.evalFields es g t,r))

theorem Aux.none_eval_res {φ : Type} (s : state φ) (vs : List v) (h : s.eval_state = none) :
    fix_clock s (do_eval_res vs s) = (s, Rerr (Rabort Rtype_error)) := by
  simp [do_eval_res, do_eval, h, fix_clock]
  rw [← h]

set_option maxHeartbeats 4000000 in
/-- An evaluation starting without dynamic evaluation state preserves that fact.
The replay may install new evaluation state when the original result excludes a type error. -/
theorem Aux.noEvalRuns {φ : Type} (es : Option source_eval_state) (g : Aux.Oracle → Aux.Oracle)
    (c n : Nat) :
    (∀ (s : state φ) env xs t r, s.clock = c → sizeOf xs = n → s.eval_state = none →
      evaluate s env xs = (t,r) → Aux.noEvalRun es g s (fun u => evaluate u env xs) t r) ∧
    (∀ (s : state φ) env x ps err t r, s.clock = c → sizeOf ps = n → s.eval_state = none →
      evaluate_match s env x ps err = (t,r) → Aux.noEvalRun es g s (fun u => evaluate_match u env x ps err) t r) ∧
    (∀ (s : state φ) env ds t r, s.clock = c → sizeOf ds = n → s.eval_state = none →
      evaluate_decs s env ds = (t,r) → Aux.noEvalRun es g s (fun u => evaluate_decs u env ds) t r) := by
  have ie {s : state φ} {env xs t r} (h : evaluate s env xs = (t,r))
      (_ : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf xs) (c,n)) (hn : s.eval_state = none) :=
    (Aux.noEvalRuns es g s.clock (sizeOf xs)).1 s env xs t r rfl rfl hn h
  have im {s : state φ} {env x ps err t r} (h : evaluate_match s env x ps err = (t,r))
      (_ : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf ps) (c,n)) (hn : s.eval_state = none) :=
    (Aux.noEvalRuns es g s.clock (sizeOf ps)).2.1 s env x ps err t r rfl rfl hn h
  have id {s : state φ} {env ds t r} (h : evaluate_decs s env ds = (t,r))
      (_ : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf ds) (c,n)) (hn : s.eval_state = none) :=
    (Aux.noEvalRuns es g s.clock (sizeOf ds)).2.2 s env ds t r rfl rfl hn h
  refine ⟨?_, ?_, ?_⟩
  case' refine_1 =>
    intro s env xs t r hc hn hs h
    subst c n
    rcases xs with _ | ⟨e, _ | ⟨e', xs⟩⟩
    case' cons.nil => cases e
    case' cons.cons => have hp := _root_.Aux.list_sizeOf_pos xs
    all_goals dsimp only [Aux.noEvalRun]
    all_goals rw [evaluate] at h ⊢
  case' refine_2 =>
    intro s env x ps err t r hc hn hs h
    subst c n
    rcases ps with _ | ⟨⟨p,e⟩,ps⟩
    case' cons => have hp := _root_.Aux.list_sizeOf_pos ps
    all_goals dsimp only [Aux.noEvalRun]
    all_goals rw [evaluate_match] at h ⊢
  case' refine_3 =>
    intro s env ds t r hc hn hs h
    subst c n
    rcases ds with _ | ⟨d, _ | ⟨d', ds⟩⟩
    case' cons.nil => cases d
    case' cons.cons => have hp := _root_.Aux.list_sizeOf_pos ds
    all_goals dsimp only [Aux.noEvalRun]
    all_goals rw [evaluate_decs] at h ⊢
  all_goals
    repeat' first | rw [Aux.fix_eval] at h | rw [Aux.fix_eval_decs] at h
    repeat' first | rw [Aux.fix_eval] | rw [Aux.fix_eval_decs]
    try simp only [hs, declare_env] at h
    repeat' (split at h <;> rename_i heq <;> first
      | (guard_hyp heq : evaluate _ _ _ = (_, _)
         have hck := (Aux.eval_mono heq).1.1
         have hh := ie heq (by first | lex_sz | lex_ck) (by first | assumption | (simp only [dec_clock]; assumption))
         obtain ⟨hn, hrep⟩ := hh
         try rw [Aux.none_eval_res _ _ hn] at h
         try simp only [hn, do_eval_init] at h
         try dsimp only at hrep
         try simp only [reduceCtorEq, not_false_eq_true, true_or, forall_const] at hrep
         try (guard_hyp hrep : _ = _; rw [hrep])
         try dsimp only)
      | (guard_hyp heq : evaluate_decs _ _ _ = (_, _)
         have hck := (Aux.eval_decs_mono heq).1
         have hh := id heq (by first | lex_sz | lex_ck) (by first | assumption | (simp only [dec_clock]; assumption))
         obtain ⟨hn, hrep⟩ := hh
         try rw [Aux.none_eval_res _ _ hn] at h
         try simp only [hn, do_eval_init] at h
         try dsimp only at hrep
         try simp only [reduceCtorEq, not_false_eq_true, true_or, forall_const] at hrep
         try (guard_hyp hrep : _ = _; rw [hrep])
         try dsimp only)
      | (guard_hyp heq : do_log _ _ _ = some (Exp _); obtain rfl := _root_.Aux.do_log_exp heq)
      | (guard_hyp heq : do_if _ _ _ = some _; rcases _root_.Aux.do_if_exp heq with rfl | rfl)
      | skip)
  all_goals
    try (guard_hyp h : evaluate _ _ _ = (_, _)
         have hh := ie h (by first | lex_sz | lex_ck) (by first | assumption | (simp only [dec_clock]; assumption))
         obtain ⟨hn, hrep⟩ := hh)
    try (guard_hyp h : evaluate_match _ _ _ _ _ = (_, _)
         have hh := im h (by first | lex_sz | lex_ck) (by first | assumption | (simp only [dec_clock]; assumption))
         obtain ⟨hn, hrep⟩ := hh)
    try (guard_hyp h : evaluate_decs _ _ _ = (_, _)
         have hh := id h (by first | lex_sz | lex_ck) (by first | assumption | (simp only [dec_clock]; assumption))
         obtain ⟨hn, hrep⟩ := hh)
    try (generalize hq : evaluate_decs _ _ _ = q at h
         obtain ⟨u, rr⟩ := q
         have hh := id hq (by first | lex_sz | lex_ck) (by assumption)
         obtain ⟨hn, hrep2⟩ := hh
         dsimp only at h hrep2)
    clear ie im id
    try (injection h with ht hr; subst t r)
    constructor
    · first | rfl | assumption
    · intro hr
      try dsimp only at hrep
      try specialize hrep hr
      try simp only [result.Rerr.injEq] at hr hrep
      try specialize hrep hr
      try (have he := hrep hr; rw [he])
      try rw [hrep]
      try (specialize hrep2 (by grind [combine_dec_result]))
      try simp_all [Aux.evalFields, do_eval_init, do_eval_res, do_eval, declare_env, dec_clock, fix_clock]
      all_goals repeat' first | rw [hrep] | rw [hrep2] | rw [hrep (by grind)]
      all_goals try subst es
      all_goals try simp_all [Aux.evalFields]
      all_goals try grind
termination_by (c,n)
decreasing_by all_goals assumption

end
end evaluateProps
