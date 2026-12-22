import CakeML.Aux.M3PartA.Peg

noncomputable section
namespace Aux.M3PartA
open HOL peg pegexec location Classical

theorem sub_self (e : pegsym α β γ δ) : subexprs e e := by cases e <;> exact Or.inl rfl

def closedExpr (G : peg.peg α β γ δ) (e : pegsym α β γ δ) := ∀ x, subexprs e x → Gexprs G x

def parseClass (G : peg.peg α β γ δ) (i : List (α × locs)) (e : pegsym α β γ δ) :
    pegresult (List (α × locs)) γ δ → Prop
  | .Failure .. => pegfail G e
  | .Success j _ _ => (j = i ∧ peg0 G e) ∨ (j.length < i.length ∧ peggt0 G e)

theorem has_parse (G : peg.peg α β γ δ) (wg : wfG G) (i : List (α × locs)) (e : pegsym α β γ δ)
    (w : wfpeg G e) (cl : closedExpr G e) : ∃ r, peg_eval G (i,e) r ∧ parseClass G i e r := by
  induction hn : i.length using Nat.strongRecOn generalizing i e with
  | ind n small =>
    induction w with
    | empty => exact ⟨_,.empty,Or.inl ⟨rfl,.empty⟩⟩
    | error => exact ⟨_,.error,.error⟩
    | any =>
      cases i with
      | nil => exact ⟨_,.any_failure,.any⟩
      | cons h t => exact ⟨_,.any_success,Or.inr ⟨Nat.lt_succ_self _,.any⟩⟩
    | tok =>
      rename_i p f
      cases i with
      | nil => exact ⟨_,.tok_failureEOF,.tok⟩
      | cons a t =>
        by_cases h : p a.1
        · exact ⟨_,.tok_success h,Or.inr ⟨Nat.lt_succ_self _,.tok⟩⟩
        · exact ⟨_,.tok_failureF h,.tok⟩
    | nt hl _ ih =>
      obtain ⟨r,hr,hc⟩ := ih (fun x hx => ⟨_,⟨_,rfl,Or.inr ⟨_,hl⟩⟩,hx⟩)
      cases r with
      | Failure => exact ⟨_,.nt hl hr,pegfail.nt hl hc⟩
      | Success =>
        refine ⟨_,.nt hl hr,?_⟩
        rcases hc with ⟨h,hc⟩ | ⟨h,hc⟩
        · exact Or.inl ⟨h,.nt hl hc⟩
        · exact Or.inr ⟨h,.nt hl hc⟩
    | not _ ih =>
      obtain ⟨r,hr,hc⟩ := ih (fun x hx => cl x (Or.inr hx))
      cases r with
      | Failure => exact ⟨_,.not_success hr trivial,Or.inl ⟨rfl,.not hc⟩⟩
      | Success => exact ⟨_,.not_failure hr trivial,hc.elim (fun h => pegfail.not0 h.2) (fun h => pegfail.notGt h.2)⟩
    | choice wa wb ia ib =>
      obtain ⟨r,hr,hc⟩ := ia (fun x hx => cl x (Or.inr (Or.inl hx)))
      cases r with
      | Success => exact ⟨_,.choice_success1 hr,hc.imp (fun h => ⟨h.1,peg0.choiceL h.2⟩) (fun h => ⟨h.1,peggt0.choiceL h.2⟩)⟩
      | Failure =>
        obtain ⟨z,hz,cz⟩ := ib (fun x hx => cl x (Or.inr (Or.inr hx)))
        cases z with
        | Failure => exact ⟨_,.choice_fail hr hz,pegfail.choice hc cz⟩
        | Success => exact ⟨_,.choice_success2 hr hz,cz.imp (fun h => ⟨h.1,peg0.choiceR hc h.2⟩) (fun h => ⟨h.1,peggt0.choiceR hc h.2⟩)⟩
    | seq wa wb ia ib =>
      rename_i a b f
      have cb : closedExpr G b := fun x hx => cl x (Or.inr (Or.inr hx))
      obtain ⟨r,hr,hc⟩ := ia (fun x hx => cl x (Or.inr (Or.inl hx)))
      cases r with
      | Failure => exact ⟨_,.seq_fail1 hr,pegfail.seqL hc⟩
      | Success j v eo =>
        have next : ∃ z, peg_eval G (j,b) z ∧ parseClass G j b z := by
          rcases hc with ⟨rfl,h⟩ | ⟨h,_⟩
          · exact ib h cb
          · exact small j.length (by omega) j b (wg b (cb _ (sub_self _))) cb rfl
        obtain ⟨z,hz,cz⟩ := next
        cases z with
        | Failure => exact ⟨_,.seq_fail2 hr hz,hc.elim (fun h => pegfail.seqR0 h.2 cz) (fun h => pegfail.seqRgt h.2 cz)⟩
        | Success =>
          refine ⟨_,.seq_success hr hz,?_⟩
          rcases hc with ⟨rfl,h⟩ | ⟨hl,h⟩ <;> rcases cz with ⟨rfl,h'⟩ | ⟨hl',h'⟩
          · exact Or.inl ⟨rfl,.seq h h'⟩
          · exact Or.inr ⟨hl',.seqR h h'⟩
          · exact Or.inr ⟨hl,.seqL h h'⟩
          · exact Or.inr ⟨Nat.lt_trans hl' hl,.seqBoth h h'⟩
    | rpt wa h0 ia =>
      rename_i a f
      obtain ⟨r,hr,hc⟩ := ia (fun x hx => cl x (Or.inr hx))
      cases r with
      | Failure => exact ⟨_,.rpt (.nil hr),Or.inl ⟨rfl,peg0.rpt hc⟩⟩
      | Success j v eo =>
        rcases hc with ⟨_,h⟩ | ⟨hl,h⟩
        · contradiction
        obtain ⟨z,hz,cz⟩ := small j.length (by omega) j (.rpt a f) (.rpt wa h0) cl rfl
        cases hz with
        | rpt hlist =>
          refine ⟨_,.rpt (.cons hr hlist),Or.inr ⟨?_,peggt0.rpt h⟩⟩
          rcases cz with ⟨rfl,_⟩ | ⟨h',_⟩
          · exact hl
          · exact Nat.lt_trans h' hl

def terminates (G : peg.peg α β γ δ) (s : evalcase α β γ δ) := ∃ r, coreloop G s = some (.Result r)

theorem ev_pre (G : peg.peg α β γ δ) (e i r eo errs k fk) :
    terminates G (coreloop.step G (.EV e i r eo errs k fk)) → terminates G (.EV e i r eo errs k fk) := by
  rintro ⟨v,h⟩
  refine ⟨v,?_⟩
  unfold coreloop
  exact (owhile_step _ _ _ (by trivial)).trans h

theorem ap_pre (G : peg.peg α β γ δ) (k i r eo errs) :
    terminates G (coreloop.step G (.AP k i r eo errs)) → terminates G (.AP k i r eo errs) := by
  rintro ⟨v,h⟩
  refine ⟨v,?_⟩
  unfold coreloop
  exact (owhile_step _ _ _ (by trivial)).trans h

def execPost (G : peg.peg α β γ δ) (i : List (α × locs)) (r : List (Option γ))
    (errs : List (locs × δ)) (k fk : kont α β γ δ) : pegresult (List (α × locs)) γ δ → Prop
  | .Success j _ _ => ∀ v eo, terminates G (.AP k j (some v :: r) eo errs)
  | .Failure .. => ∀ err eo, terminates G (.AP fk i r eo (err :: errs))

def execSafe (G : peg.peg α β γ δ) (p : List (α × locs) × pegsym α β γ δ) (z : pegresult (List (α × locs)) γ δ) :=
  ∀ r eo errs k fk, execPost G p.1 r errs k fk z → terminates G (.EV p.2 p.1 r eo errs k fk)

def listSafe (G : peg.peg α β γ δ) (p : List (α × locs) × pegsym α β γ δ) (z : List (α × locs) × List γ × (locs × δ)) :=
  ∀ (acc : List γ) r eo errs (f : List γ → γ) k,
    (∀ v o, terminates G (.AP k z.1 (some v :: r) o errs)) →
    terminates G (.EV p.2 p.1 (acc.map some ++ none :: r) eo errs (.restoreEO eo (.listsym p.2 f k)) (.poplist f k))

theorem pop_shape (acc : List γ) (r : List (Option γ)) (f : List γ → γ) :
    ∃ v, poplistval f (acc.map some ++ none :: r) = some v :: r := by
  have he (l : List γ) (a : List γ) : ∃ vs, poplist_aux a (l.map some ++ none :: r) = (vs,r) := by
    induction l generalizing a with
    | nil => exact ⟨_,rfl⟩
    | cons h t ih => exact ih (h :: a)
  obtain ⟨vs,h⟩ := he acc []
  exact ⟨f vs,by simp [poplistval,h]⟩

theorem eval_safe {G : peg.peg α β γ δ} {p z} (h : peg_eval G p z) : execSafe G p z := by
  apply peg_eval.rec (motive_1 := fun p z _ => execSafe G p z)
    (motive_2 := fun p z _ => listSafe G p z) (t := h)
  case empty | any_success | any_failure | tok_failureEOF | error =>
    repeat' intro
    rename_i post
    apply ev_pre
    exact post _ _
  case tok_success =>
    intro _ _ _ _ hp r eo errs k fk post
    apply ev_pre
    simpa only [coreloop.step,if_pos hp] using post _ _
  case tok_failureF =>
    intro _ _ _ _ hp r eo errs k fk post
    apply ev_pre
    simpa only [coreloop.step,if_neg hp] using post _ _
  case nt =>
    intro _ _ _ _ z hl _ ih r eo errs k fk post
    apply ev_pre
    simp only [coreloop.step,hl]
    apply ih
    cases z with
    | Success => intro v o; apply ap_pre; exact post _ _
    | Failure => exact post
  case not_success =>
    intro _ _ _ z _ hf ih r eo errs k fk post
    cases z with
    | Success => cases hf
    | Failure =>
      apply ev_pre; apply ih
      intro er o
      apply ap_pre; apply ap_pre; apply ap_pre
      exact post _ _
  case not_failure =>
    intro _ _ _ z _ hs ih r eo errs k fk post
    cases z with
    | Failure => cases hs
    | Success =>
      apply ev_pre; apply ih
      intro v o
      apply ap_pre; apply ap_pre; apply ap_pre
      exact post _ _
  case seq_fail1 =>
    intros _ _ _ _ _ _ _ ih r eo errs k fk post
    apply ev_pre; apply ih; exact post
  case seq_fail2 =>
    intros _ _ _ _ _ _ _ _ _ _ _ ia ib r eo errs k fk post
    apply ev_pre; apply ia
    intro v o
    apply ap_pre; apply ap_pre; apply ib
    intro er o'
    apply ap_pre; apply ap_pre
    exact post _ _
  case seq_success =>
    intros _ _ _ _ _ _ _ _ _ _ _ _ ia ib r eo errs k fk post
    apply ev_pre; apply ia
    intro v o
    apply ap_pre; apply ap_pre; apply ib
    intro v' o'
    apply ap_pre
    exact post _ _
  case choice_fail =>
    intros _ _ _ _ _ _ _ _ _ _ ia ib r eo errs k fk post
    apply ev_pre; apply ia
    intro er o
    apply ap_pre; apply ap_pre; apply ib
    intro er' o'
    apply ap_pre
    exact post _ _
  case choice_success1 =>
    intros _ _ _ _ _ _ _ _ ia r eo errs k fk post
    apply ev_pre; apply ia
    intro v o
    apply ap_pre
    exact post _ _
  case choice_success2 =>
    intros _ _ _ _ _ _ _ _ _ _ _ ia ib r eo errs k fk post
    apply ev_pre; apply ia
    intro er o
    apply ap_pre; apply ap_pre; apply ib
    intro v o'
    apply ap_pre; apply ap_pre
    exact post _ _
  case rpt =>
    intros _ _ _ _ _ _ _ ih r eo errs k fk post
    apply ev_pre
    exact ih [] r eo errs _ k post
  case nil =>
    intros _ _ _ _ _ ih acc r eo errs f k post
    apply ih
    intro er o
    apply ap_pre
    obtain ⟨v,he⟩ := pop_shape acc r f
    simpa only [coreloop.step,he] using post v o
  case cons =>
    intros _ _ _ _ _ _ _ _ _ _ ia ib acc r eo errs f k post
    apply ia
    intro v o
    apply ap_pre; apply ap_pre
    exact ib (v::acc) r eo errs f k post

theorem result_stops (G : peg.peg α β γ δ) (v) : terminates G (.Result v) := by
  refine ⟨v,?_⟩
  let P := fun n => ¬ (match FUNPOW (coreloop.step G) n (.Result v) with | .Result _ => False | _ => True)
  have h : P 0 := by simp [P,FUNPOW]
  have least : LEAST P = 0 := by apply Aux.LEAST_eq; exact ⟨h,by omega⟩
  change (OLEAST P).map _ = _
  simp [OLEAST,show ∃ n, P n from ⟨0,h⟩,least,FUNPOW]

theorem start_total (G : peg.peg α β γ δ) (wg : wfG G) (i : List (α × locs)) :
    ∃ r, peg_exec G G.start i [] none [] done failed = .Result r := by
  have cl : closedExpr G G.start := fun x hx => ⟨_,⟨_,rfl,Or.inl rfl⟩,hx⟩
  obtain ⟨z,hz,_⟩ := has_parse G wg i G.start (wg _ (cl _ (sub_self _))) cl
  have hp := eval_safe hz [] none [] done failed
  have h : terminates G (.EV G.start i [] none [] done failed) := by
    apply hp
    cases z with
    | Success => intro v eo; apply ap_pre; exact result_stops _ _
    | Failure => rintro ⟨l,e⟩ eo; apply ap_pre; exact result_stops _ _
  obtain ⟨r,hr⟩ := h
  exact ⟨r,by simp [peg_exec,hr]⟩

end Aux.M3PartA
end
