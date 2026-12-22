import CakeML.Aux.PartC.NoEval

namespace evaluateProps
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate
open Classical
noncomputable section

def Aux.fields {α β : Type} (ff : ffi_state α → ffi_state β) (nt ne : Nat → Nat)
    (s : state α) : state β :=
  {s with ffi := ff s.ffi, next_type_stamp := nt s.next_type_stamp, next_exn_stamp := ne s.next_exn_stamp}

def Aux.permitsError (ok : abort → Prop) : error_result v → Prop
  | Rabort a => ok a
  | Rraise _ => True

def Aux.permits {α : Type} (ok : abort → Prop) : result α v → Prop
  | Rerr e => Aux.permitsError ok e
  | Rval _ => True

theorem Aux.permitsList (ok : abort → Prop) (r : result v v) :
    Aux.permits ok (list_result r) ↔ Aux.permits ok r := by cases r <;> rfl

theorem Aux.permitsDec (ok : abort → Prop) (env : sem_env v) (r : result (sem_env v) v) :
    Aux.permits ok (combine_dec_result env r) ↔ Aux.permits ok r := by cases r <;> rfl

theorem Aux.fix_res {α : Type} (s : state α) (vs : List v) :
    fix_clock s (do_eval_res vs s) = do_eval_res vs s := by
  generalize h : do_eval_res vs s = q
  obtain ⟨t,r⟩ := q
  have hc := (Aux.do_eval_res_mono _ _ _ _ h).1
  simp [fix_clock, Nat.le_of_eq hc]

theorem Aux.fields_res {α β : Type} (ff : ffi_state α → ffi_state β) (nt ne : Nat → Nat)
    (s : state α) (vs : List v) :
    do_eval_res vs (Aux.fields ff nt ne s) =
      (Aux.fields ff nt ne (do_eval_res vs s).1, (do_eval_res vs s).2) := by
  unfold do_eval_res
  dsimp only [Aux.fields]
  repeat' split
  all_goals rfl

theorem Aux.fields_res_of {α β : Type} (ff : ffi_state α → ffi_state β) (nt ne : Nat → Nat)
    {s t : state α} {vs r} (h : do_eval_res vs s = (t,r)) :
    do_eval_res vs (Aux.fields ff nt ne s) = (Aux.fields ff nt ne t,r) := by
  rw [Aux.fields_res, h]

theorem Aux.app_mono {α : Type} {s t : state α} {op vs refs f' r}
    (_ : Aux.Mono s t) (h : do_app (t.refs,t.ffi) op vs = some ((refs,f'),r)) :
    Aux.Mono t {t with refs := refs, ffi := f'} := by
  obtain ⟨hr, hf⟩ := Aux.do_app_shape _ _ _ _ _ _ _ h
  refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hr, ?_⟩
  rcases hf with rfl | ⟨n,c,b,b',hc⟩
  · exact RTC.refl _
  · exact RTC.step _ _ _ ⟨n,c,b,b',hc⟩ (RTC.refl _)

section
variable {α β : Type} (ff : ffi_state α → ffi_state β) (nt ne : Nat → Nat)
  (lo hi : Nat → Nat → ffi_state α → Prop) (ok : abort → Prop)

local notation "F" => Aux.fields ff nt ne

variable (bounds : ∀ (s t : state α), Aux.Mono s t → ((lo s.next_type_stamp s.next_exn_stamp s.ffi) → (lo t.next_type_stamp t.next_exn_stamp t.ffi)) ∧ ((hi t.next_type_stamp t.next_exn_stamp t.ffi) → (hi s.next_type_stamp s.next_exn_stamp s.ffi)))
  (appNone : ∀ (s : state α) op vs, do_app (s.refs,s.ffi) op vs = none →
      do_app (s.refs, ff s.ffi) op vs = none)
  (appSome : ∀ (s : state α) op vs refs f' r, do_app (s.refs,s.ffi) op vs = some ((refs,f'),r) →
      (lo s.next_type_stamp s.next_exn_stamp s.ffi) → hi s.next_type_stamp s.next_exn_stamp f' → Aux.permits ok r →
      do_app (s.refs, ff s.ffi) op vs = some ((refs,ff f'),r))
  (dtype : ∀ (s : state α) tds, (lo s.next_type_stamp s.next_exn_stamp s.ffi) → hi (s.next_type_stamp + LENGTH tds) s.next_exn_stamp s.ffi →
      nt (s.next_type_stamp + LENGTH tds) = nt s.next_type_stamp + LENGTH tds ∧
      build_tdefs (nt s.next_type_stamp) tds = build_tdefs s.next_type_stamp tds)
  (dexn : ∀ (s : state α), (lo s.next_type_stamp s.next_exn_stamp s.ffi) → hi s.next_type_stamp (s.next_exn_stamp+1) s.ffi →
      ne (s.next_exn_stamp+1) = ne s.next_exn_stamp+1 ∧ ne s.next_exn_stamp = s.next_exn_stamp)

include bounds appNone appSome dtype dexn in
set_option maxHeartbeats 5000000 in
/-- Replay evaluation with transformed stamps and FFI state. The lower bound propagates
forward through intermediate states and the upper bound propagates backward from the result. -/
theorem Aux.replay (c n : Nat) :
    (∀ (s : state α) env xs t r, s.clock = c → sizeOf xs = n →
      evaluate s env xs = (t,r) → (lo s.next_type_stamp s.next_exn_stamp s.ffi) → (hi t.next_type_stamp t.next_exn_stamp t.ffi) → Aux.permits ok r →
      evaluate (F s) env xs = (F t,r)) ∧
    (∀ (s : state α) env x ps err t r, s.clock = c → sizeOf ps = n →
      evaluate_match s env x ps err = (t,r) → (lo s.next_type_stamp s.next_exn_stamp s.ffi) → (hi t.next_type_stamp t.next_exn_stamp t.ffi) → Aux.permits ok r →
      evaluate_match (F s) env x ps err = (F t,r)) ∧
    (∀ (s : state α) env ds t r, s.clock = c → sizeOf ds = n →
      evaluate_decs s env ds = (t,r) → (lo s.next_type_stamp s.next_exn_stamp s.ffi) → (hi t.next_type_stamp t.next_exn_stamp t.ffi) → Aux.permits ok r →
      evaluate_decs (F s) env ds = (F t,r)) := by
  have ie {s : state α} {env xs t r} (h : evaluate s env xs = (t,r))
      (_ : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf xs) (c,n)) :=
    (Aux.replay s.clock (sizeOf xs)).1
      s env xs t r rfl rfl h
  have im {s : state α} {env x ps err t r} (h : evaluate_match s env x ps err = (t,r))
      (_ : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf ps) (c,n)) :=
    (Aux.replay s.clock (sizeOf ps)).2.1
      s env x ps err t r rfl rfl h
  have id {s : state α} {env ds t r} (h : evaluate_decs s env ds = (t,r))
      (_ : Prod.Lex (· < ·) (· < ·) (s.clock, sizeOf ds) (c,n)) :=
    (Aux.replay s.clock (sizeOf ds)).2.2
      s env ds t r rfl rfl h
  refine ⟨?_, ?_, ?_⟩
  case' refine_1 =>
    intro s env xs t r hc hn h hl hh hr
    subst c n
    rcases xs with _ | ⟨e, _ | ⟨e', xs⟩⟩
    case' cons.nil => cases e
    case' cons.cons => have hp := _root_.Aux.list_sizeOf_pos xs
    all_goals rw [evaluate] at h ⊢
  case' refine_2 =>
    intro s env x ps err t r hc hn h hl hh hr
    subst c n
    rcases ps with _ | ⟨⟨p,e⟩, ps⟩
    case' cons => have hp := _root_.Aux.list_sizeOf_pos ps
    all_goals rw [evaluate_match] at h ⊢
  case' refine_3 =>
    intro s env ds t r hc hn h hl hh hr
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
         obtain ⟨hlo, hhi⟩ := bounds _ _ hmo
         have hrp := ie heq (by first | lex_sz | lex_ck))
      | (guard_hyp heq : evaluate_decs _ _ _ = (_, _)
         have hmo := (Aux.eval_decs_mono heq)
         have hck := hmo.1
         obtain ⟨hlo, hhi⟩ := bounds _ _ hmo
         have hrp := id heq (by first | lex_sz | lex_ck))
      | (guard_hyp heq : do_eval_res _ _ = (_, _)
         obtain ⟨hck, hnt, hne, _, hff⟩ := Aux.do_eval_res_mono _ _ _ _ heq
         have hres := Aux.fields_res_of ff nt ne heq)
      | (guard_hyp heq : do_app (_,_) _ _ = some ((_,_),_)
         have hm := Aux.app_mono hmo heq
         have ha := appSome _ _ _ _ _ _ heq
         obtain ⟨hlo, hhi⟩ := bounds _ _ hm)
      | (guard_hyp heq : do_app (_,_) _ _ = none
         have ha := appNone _ _ _ heq)
      | (guard_hyp heq : do_log _ _ _ = some (Exp _); obtain rfl := _root_.Aux.do_log_exp heq)
      | (guard_hyp heq : do_if _ _ _ = some _; rcases _root_.Aux.do_if_exp heq with rfl | rfl)
      | skip)
  all_goals
    try (guard_hyp h : evaluate _ _ _ = (_, _)
         have hmo := (Aux.eval_mono h).1
         obtain ⟨hlo, hhi⟩ := bounds _ _ hmo
         have hrp := ie h (by first | lex_sz | lex_ck))
    try (guard_hyp h : evaluate_match _ _ _ _ _ = (_, _)
         have hmo := (Aux.eval_match_mono h).1
         obtain ⟨hlo, hhi⟩ := bounds _ _ hmo
         have hrp := im h (by first | lex_sz | lex_ck))
    try (guard_hyp h : evaluate_decs _ _ _ = (_, _)
         have hmo := (Aux.eval_decs_mono h)
         obtain ⟨hlo, hhi⟩ := bounds _ _ hmo
         have hrp := id h (by first | lex_sz | lex_ck))
    try (generalize hq : evaluate_decs _ _ _ = q at h
         obtain ⟨u, rr⟩ := q
         have hmo := Aux.eval_decs_mono hq
         obtain ⟨hlo, hhi⟩ := bounds _ _ hmo
         have hrp2 := id hq (by first | lex_sz | lex_ck)
         dsimp only at h)
    clear ie im id bounds
    try (injection h with ht hr'; subst t r)
    try (have := dtype s _ hl hh)
    try (have := dexn s hl hh)
    clear dtype dexn appNone appSome
    try simp only [Aux.permitsList, Aux.permitsDec] at hr
    try (specialize hrp hl hh hr; rw [hrp]; cases r <;> first | rfl | (exfalso; apply heq _ _ h))
    try simp only [Aux.fields, dec_clock, Aux.permits,
      Aux.permitsError, true_implies] at *
    all_goals try grind [= Aux.fix_res, = Aux.fix_eval_decs]
termination_by (c,n)
decreasing_by all_goals assumption

end
end
end evaluateProps
