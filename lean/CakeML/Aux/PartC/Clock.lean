import CakeML.Aux.PartC.StateReplay

namespace evaluateProps
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate
open Classical
noncomputable section

def Aux.trimClock {φ : Type} (d : Nat) (s : state φ) : state φ := {s with clock := s.clock - d}

/-- Removing fuel from a run either subtracts from its remaining clock or produces a
timeout whose FFI state can reach the original run's final FFI state. -/
def Aux.clockResult {α φ : Type} (d : Nat) (t : state φ) (r : result α v) (sm : state φ × result α v) : Prop :=
  (d ≤ t.clock → sm = (Aux.trimClock d t,r)) ∧
  (t.clock < d → sm = (sm.1,Rerr (Rabort Rtimeout_error)) ∧ RTC Aux.FR sm.1.ffi t.ffi)

theorem Aux.trim_res {φ : Type} (d : Nat) {s t : state φ} {vs r} (h : do_eval_res vs s = (t,r)) :
    do_eval_res vs (Aux.trimClock d s) = (Aux.trimClock d t,r) := by
  unfold do_eval_res at h ⊢
  dsimp only [Aux.trimClock] 
  repeat' split at h
  all_goals cases h <;> simp_all

set_option maxHeartbeats 10000000 in
theorem Aux.clockRuns {φ : Type} (d c n : Nat) :
    (∀ (s : state φ) env xs t r, s.clock = c → sizeOf xs = n →
      evaluate s env xs = (t,r) → d ≤ s.clock →
      Aux.clockResult d t r (evaluate (Aux.trimClock d s) env xs)) ∧
    (∀ (s : state φ) env x ps err t r, s.clock = c → sizeOf ps = n →
      evaluate_match s env x ps err = (t,r) → d ≤ s.clock →
      Aux.clockResult d t r (evaluate_match (Aux.trimClock d s) env x ps err)) ∧
    (∀ (s : state φ) env ds t r, s.clock = c → sizeOf ds = n →
      evaluate_decs s env ds = (t,r) → d ≤ s.clock →
      Aux.clockResult d t r (evaluate_decs (Aux.trimClock d s) env ds)) := by
  have ie {s : state φ} {env xs t r} (h : evaluate s env xs = (t,r))
      (_ : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf xs) (c,n)) :=
    (Aux.clockRuns d s.clock (sizeOf xs)).1 s env xs t r rfl rfl h
  have im {s : state φ} {env x ps err t r} (h : evaluate_match s env x ps err = (t,r))
      (_ : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf ps) (c,n)) :=
    (Aux.clockRuns d s.clock (sizeOf ps)).2.1 s env x ps err t r rfl rfl h
  have id {s : state φ} {env ds t r} (h : evaluate_decs s env ds = (t,r))
      (_ : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf ds) (c,n)) :=
    (Aux.clockRuns d s.clock (sizeOf ds)).2.2 s env ds t r rfl rfl h
  have commute (k : Nat) : k-d-1 = k-1-d := by omega
  refine ⟨?_, ?_, ?_⟩
  case' refine_1 =>
    intro s env xs t r hc hn h hd
    subst c n
    rcases xs with _ | ⟨e, _ | ⟨e', xs⟩⟩
    case' cons.nil => cases e
    case' cons.cons => have hp := _root_.Aux.list_sizeOf_pos xs
    all_goals rw [evaluate] at h ⊢
  case' refine_2 =>
    intro s env x ps err t r hc hn h hd
    subst c n
    rcases ps with _ | ⟨⟨p,e⟩, ps⟩
    case' cons => have hp := _root_.Aux.list_sizeOf_pos ps
    all_goals rw [evaluate_match] at h ⊢
  case' refine_3 =>
    intro s env ds t r hc hn h hd
    subst c n
    rcases ds with _ | ⟨d, _ | ⟨d', ds⟩⟩
    case' cons.nil => cases d
    case' cons.cons => have hp := _root_.Aux.list_sizeOf_pos ds
    all_goals rw [evaluate_decs] at h ⊢
  all_goals
    repeat' first | rw [Aux.fix_eval] at h | rw [Aux.fix_eval_decs] at h | rw [Aux.fix_res] at h
    repeat' first | rw [Aux.fix_eval] | rw [Aux.fix_eval_decs] | rw [Aux.fix_res]
    repeat' (split at h <;> rename_i heq <;>
      (try first | rw [Aux.fix_res] at heq | rw [Aux.fix_eval_decs] at heq) <;> first
      | (guard_hyp heq : evaluate _ _ _ = (_, _)
         have hmo := (Aux.eval_mono heq).1
         have hck := hmo.1
         have hff := hmo.2.2.2.2
         have hrp := ie heq (by first | lex_sz | lex_ck))
      | (guard_hyp heq : evaluate_decs _ _ _ = (_, _)
         have hmo := (Aux.eval_decs_mono heq)
         have hck := hmo.1
         have hff := hmo.2.2.2.2
         have hrp := id heq (by first | lex_sz | lex_ck))
      | (guard_hyp heq : do_eval_res _ _ = (_, _)
         obtain ⟨hck, hnt, hne, _, hff⟩ := Aux.do_eval_res_mono _ _ _ _ heq
         have hres := Aux.trim_res d heq)
      | (guard_hyp heq : do_app (_,_) _ _ = some ((_,_),_)
         have hm := Aux.app_mono hmo heq
         have hffApp := hm.2.2.2.2)
      | (guard_hyp heq : do_log _ _ _ = some (Exp _); obtain rfl := _root_.Aux.do_log_exp heq)
      | (guard_hyp heq : do_if _ _ _ = some _; rcases _root_.Aux.do_if_exp heq with rfl | rfl)
      | skip)
  all_goals
    try (guard_hyp h : evaluate _ _ _ = (_, _)
         have hmo := (Aux.eval_mono h).1
         have hck := hmo.1
         have hff := hmo.2.2.2.2
         have hrp := ie h (by first | lex_sz | lex_ck))
    try (guard_hyp h : evaluate_match _ _ _ _ _ = (_, _)
         have hmo := (Aux.eval_match_mono h).1
         have hck := hmo.1
         have hff := hmo.2.2.2.2
         have hrp := im h (by first | lex_sz | lex_ck))
    try (guard_hyp h : evaluate_decs _ _ _ = (_, _)
         have hmo := (Aux.eval_decs_mono h)
         have hck := hmo.1
         have hff := hmo.2.2.2.2
         have hrp := id h (by first | lex_sz | lex_ck))
    try (generalize hq : evaluate_decs _ _ _ = q at h
         obtain ⟨u, rr⟩ := q
         have hmo := Aux.eval_decs_mono hq
         have hck := hmo.1
         have hff := hmo.2.2.2.2
         have hrp2 := id hq (by first | lex_sz | lex_ck)
         dsimp only at h)
    clear ie im id
    try (injection h with ht hr; subst t r)
    simp only [Aux.clockResult, Aux.trimClock, dec_clock, commute] at *
    all_goals try grind [= Aux.fix_res, = Aux.fix_eval_decs, Aux.RTC_trans, RTC.refl, combine_dec_result]
    all_goals
      obtain ⟨hbig, hsmall⟩ := hrp hd
      constructor
      · intro hle
        rw [hbig hle]
        cases r with
        | Rval vs => exact False.elim (heq t vs h)
        | Rerr => rfl
      · intro hlt
        obtain ⟨he,hffi⟩ := hsmall hlt
        rw [he]
        exact ⟨rfl,hffi⟩
termination_by (c,n)
decreasing_by all_goals assumption

end
end evaluateProps
