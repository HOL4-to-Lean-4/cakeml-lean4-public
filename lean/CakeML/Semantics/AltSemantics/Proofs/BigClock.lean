import CakeML.Semantics.AltSemantics.Proofs.Determ
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.SemanticPrimitivesProps

noncomputable section
open Classical

namespace Aux.M3PartB

theorem lexInd {α : Type} (f : α → Nat) (P : Nat × α → Prop)
    (step : ∀ x, (∀ y, HOL.LEX (· < ·) (HOL.measure f) y x → P y) → P x)
    (x : Nat × α) : P x :=
  step x fun y h => lexInd f P step y
termination_by (x.1, f x.2)
decreasing_by
  rcases h with h | ⟨h, h'⟩
  · exact Prod.Lex.left _ _ h
  · rw [h]
    exact Prod.Lex.right _ h'

theorem lexWF {α : Type} (f : α → Nat) : HOL.WF (HOL.LEX (· < ·) (HOL.measure f) : Nat × α → _ → Prop) := by
  intro B ⟨x, hx⟩
  apply Classical.byContradiction
  intro hn
  have hall : ∀ y, ¬ B y := by
    apply lexInd f
    intro y ih hy
    exact hn ⟨y, hy, fun b hb => ih b hb⟩
  exact hall x hx

end Aux.M3PartB

namespace bigClock


/- HOL4: (∀ck env ^s e r1.
     evaluate ck env s e r1 ⇒
     ck = F
     ⇒
     SND r1 ≠ Rerr (Rabort Rtimeout_error) ∧
     s.clock = (FST r1).clock) ∧
  (∀ck env ^s es r1.
     evaluate_list ck env s es r1 ⇒
     ck = F
     ⇒
     SND r1 ≠ Rerr (Rabort Rtimeout_error) ∧
     s.clock = (FST r1).clock) ∧
  (∀ck env ^s v pes err_v r1.
     evaluate_match ck env s v pes err_v r1 ⇒
     ck = F
     ⇒
     SND r1 ≠ Rerr (Rabort Rtimeout_error) ∧
     s.clock = (FST r1).clock) -/
theorem big_unclocked_unchanged {φ : Type} :
    (∀ ck env (s : semanticPrimitives.state φ) e r1, bigStep.evaluate ck env s e r1 → ck = False
    → Prod.snd r1 ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    ∧ s.clock = (Prod.fst r1).clock)
    ∧ (∀ ck env (s : semanticPrimitives.state φ) es r1, bigStep.evaluate_list ck env s es r1 → ck = False
    → Prod.snd r1 ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    ∧ s.clock = (Prod.fst r1).clock)
    ∧ (∀ ck env (s : semanticPrimitives.state φ) v pes err_v r1, bigStep.evaluate_match ck env s v pes err_v r1
    → ck = False
    → Prod.snd r1 ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    ∧ s.clock = (Prod.fst r1).clock) := by
  let P := fun {α : Type} (s : semanticPrimitives.state φ) (r : semanticPrimitives.state φ × semanticPrimitives.result α semanticPrimitives.v) => r.2 ≠ semanticPrimitives.Rerr (.Rabort .Rtimeout_error) ∧ s.clock = r.1.clock
  repeat' apply And.intro
  all_goals first | (rintro _ env st e r h rfl; change P st r) | (rintro _ env st v ps err r h rfl; change P st r)
  all_goals
    first
    | apply bigStep.evaluate.rec (motive_1 := fun _ st _ r _ => P st r) (motive_2 := fun _ st _ r _ => P st r) (motive_3 := fun _ st _ _ _ r _ => P st r) (t := h)
    | apply bigStep.evaluate_list.rec (motive_1 := fun _ st _ r _ => P st r) (motive_2 := fun _ st _ r _ => P st r) (motive_3 := fun _ st _ _ _ r _ => P st r) (t := h)
    | apply bigStep.evaluate_match.rec (motive_1 := fun _ st _ r _ => P st r) (motive_2 := fun _ st _ r _ => P st r) (motive_3 := fun _ st _ _ _ r _ => P st r) (t := h)
  all_goals intros <;> simp_all [P] <;> grind [semanticPrimitivesProps.do_app_not_timeout]

/- HOL4: ((s with clock := c) with <| refs := r; ffi := io |>) =
  s with <| clock := c; refs := r; ffi := io |> -/
theorem «lemma» {φ ψ : Type} :
    ∀ (s : semanticPrimitives.state φ) c r (io : ffi.ffi_state ψ), ({ ({ s with clock := c } : semanticPrimitives.state φ) with refs := r, ffi := io } : semanticPrimitives.state ψ) = { s with clock := c, refs := r, ffi := io } := by
  intros
  rfl

/- HOL4: !ck. (s with clock := ck).refs = s.refs -/
theorem with_clock_refs {φ : Type} :
    ∀ (s : semanticPrimitives.state φ), ∀ ck, { s with clock := ck }.refs = s.refs := by
  intros
  rfl

/- HOL4: (∀ck env ^s e r1.
     evaluate ck env s e r1 ⇒
     !count st' r.
       r1 = (st', r) ∧
       r ≠ Rerr (Rabort Rtimeout_error)
       ⇒
       evaluate F env (s with clock := count) e (st' with clock := count, r)) ∧
  (∀ck env ^s es r1.
     evaluate_list ck env s es r1 ⇒
     !count st' r.
       r1 = (st', r) ∧
       r ≠ Rerr (Rabort Rtimeout_error)
       ⇒
       evaluate_list F env (s with clock := count) es (st' with clock := count, r)) ∧
  (∀ck env ^s v pes err_v r1.
     evaluate_match ck env s v pes err_v r1 ⇒
     !count st' r.
       r1 = (st', r) ∧
       r ≠ Rerr (Rabort Rtimeout_error)
       ⇒
       evaluate_match F env (s with clock := count) v pes err_v (st' with clock := count, r)) -/
end bigClock

namespace Aux.M3PartB
open semanticPrimitives bigStep

def setClock {φ : Type} (f : Nat → Nat) (s : state φ) : state φ := {s with clock := f s.clock}

set_option maxHeartbeats 3000000 in
theorem exprReplay {φ : Type} {ck ck' : Prop} (f : Nat → Nat)
    (positive : ∀ n, (ck → n ≠ 0) → ck' → f n ≠ 0)
    (tick : ∀ s : state φ, (ck → s.clock ≠ 0) →
      setClock f (if ck then {s with clock := s.clock-1} else s) =
        (if ck' then {(setClock f s) with clock := (setClock f s).clock-1} else setClock f s)) :
    (∀ env (s : state φ) e r, evaluate ck env s e r → r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
      evaluate ck' env (setClock f s) e (setClock f r.1,r.2)) ∧
    (∀ env (s : state φ) es r, evaluate_list ck env s es r → r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
      evaluate_list ck' env (setClock f s) es (setClock f r.1,r.2)) ∧
    (∀ env (s : state φ) v ps err r, evaluate_match ck env s v ps err r → r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
      evaluate_match ck' env (setClock f s) v ps err (setClock f r.1,r.2)) := by
  let E := fun env (s : state φ) e (r : state φ × result v v) => r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
    evaluate ck' env (setClock f s) e (setClock f r.1,r.2)
  let L := fun env (s : state φ) es (r : state φ × result (List v) v) => r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
    evaluate_list ck' env (setClock f s) es (setClock f r.1,r.2)
  let M := fun env (s : state φ) v₀ ps err (r : state φ × result v v) => r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
    evaluate_match ck' env (setClock f s) v₀ ps err (setClock f r.1,r.2)
  refine ⟨?_,?_,?_⟩
  all_goals first | (intro env s v ps err r h; change M env s v ps err r) | (intro env s e r h; first | change E env s e r | change L env s e r)
  all_goals first
    | apply evaluate.rec (motive_1 := fun env s e r _ => E env s e r) (motive_2 := fun env s es r _ => L env s es r) (motive_3 := fun env s v ps err r _ => M env s v ps err r) (t := h)
    | apply evaluate_list.rec (motive_1 := fun env s e r _ => E env s e r) (motive_2 := fun env s es r _ => L env s es r) (motive_3 := fun env s v ps err r _ => M env s v ps err r) (t := h)
    | apply evaluate_match.rec (motive_1 := fun env s e r _ => E env s e r) (motive_2 := fun env s es r _ => L env s es r) (motive_3 := fun env s v ps err r _ => M env s v ps err r) (t := h)
  all_goals intros
  all_goals simp only [E,L,M,Prod.fst,Prod.snd] at *
  all_goals intro hn
  case refine_1.conErr | refine_2.conErr | refine_3.conErr =>
    rename_i hc he ih
    exact .conErr hc (ih (by simpa using hn))
  case refine_1.appArgErr | refine_2.appArgErr | refine_3.appArgErr =>
    rename_i ih
    exact .appArgErr (ih (by simpa using hn))
  case refine_1.headError | refine_2.headError | refine_3.headError =>
    rename_i ih
    exact .headError (ih (by simpa using hn))
  all_goals try simp_all only [ne_eq,result.Rerr.injEq,reduceCtorEq,not_false_eq_true,true_imp_iff,not_true_eq_false]
  case refine_1.appCall | refine_2.appCall | refine_3.appCall =>
    rename_i hlist hop hnz heq he ih₁ ih₂
    rw [tick _ hnz] at ih₂
    exact .appCall ih₁ hop (positive _ hnz) rfl ih₂
  case refine_1.forceErr | refine_2.forceErr | refine_3.forceErr =>
    rename_i hlist heq hd hop hnz he ih₁ ih₂
    rw [tick _ hnz] at ih₂
    exact .forceErr ih₁ rfl hd hop (positive _ hnz) ih₂
  case refine_1.forceBadUpdate | refine_2.forceBadUpdate | refine_3.forceBadUpdate =>
    rename_i hlist heq hd hop hnz he hu ih₁ ih₂
    rw [tick _ hnz] at ih₂
    exact .forceBadUpdate ih₁ rfl hd hop (positive _ hnz) ih₂ hu
  case refine_1.forceValue | refine_2.forceValue | refine_3.forceValue =>
    rename_i hlist heq hd hop hnz he hu ih₁ ih₂
    rw [tick _ hnz] at ih₂
    exact .forceValue ih₁ rfl hd hop (positive _ hnz) ih₂ hu
  case refine_1.appPrimitive | refine_2.appPrimitive | refine_3.appPrimitive =>
    rename_i hlist hd h₁ h₂ h₃ h₄ ih
    exact .appPrimitive ih hd h₁ h₂ h₃ h₄
  case refine_1.ptrEq | refine_2.ptrEq | refine_3.ptrEq =>
    rename_i hlist heq hv hd ih
    exact .ptrEq ih rfl hv hd
  all_goals first
    | (apply evaluate.lit <;> solve_by_elim [positive])
    | (apply evaluate.raiseVal <;> solve_by_elim [positive])
    | (apply evaluate.raiseErr <;> solve_by_elim [positive])
    | (apply evaluate.handleVal <;> solve_by_elim [positive])
    | (apply evaluate.handleRaise <;> solve_by_elim [positive])
    | (apply evaluate.handleAbort <;> solve_by_elim [positive])
    | (apply evaluate.handleBadMatch <;> solve_by_elim [positive])
    | (apply evaluate.conVal <;> solve_by_elim [positive])
    | (apply evaluate.conBad <;> solve_by_elim [positive])
    | (apply evaluate.conErr <;> solve_by_elim [positive])
    | (apply evaluate.varFound <;> solve_by_elim [positive])
    | (apply evaluate.varMissing <;> solve_by_elim [positive])
    | (apply evaluate.fn <;> solve_by_elim [positive])
    | (apply evaluate.appCall <;> solve_by_elim [positive])
    | (apply evaluate.appTimeout <;> solve_by_elim [positive])
    | (apply evaluate.appBadCall <;> solve_by_elim [positive])
    | (apply evaluate.appPrimitive <;> solve_by_elim [positive])
    | (apply evaluate.forceBadRef <;> solve_by_elim [positive])
    | (apply evaluate.forceNotThunk <;> solve_by_elim [positive])
    | (apply evaluate.forceBadFunction <;> solve_by_elim [positive])
    | (apply evaluate.forceEvaluated <;> solve_by_elim [positive])
    | (apply evaluate.forceTimeout <;> solve_by_elim [positive])
    | (apply evaluate.forceErr <;> solve_by_elim [positive])
    | (apply evaluate.forceBadUpdate <;> solve_by_elim [positive])
    | (apply evaluate.forceValue <;> solve_by_elim [positive])
    | (apply evaluate.appFailure <;> solve_by_elim [positive])
    | (apply evaluate.ptrEq <;> solve_by_elim [positive])
    | (apply evaluate.ptrEqBad <;> solve_by_elim [positive])
    | (apply evaluate.ptrEqArity <;> solve_by_elim [positive])
    | (apply evaluate.appArgErr <;> solve_by_elim [positive])
    | (apply evaluate.logExp <;> solve_by_elim [positive])
    | (apply evaluate.logVal <;> solve_by_elim [positive])
    | (apply evaluate.logBad <;> solve_by_elim [positive])
    | (apply evaluate.logErr <;> solve_by_elim [positive])
    | (apply evaluate.ifVal <;> solve_by_elim [positive])
    | (apply evaluate.ifBad <;> solve_by_elim [positive])
    | (apply evaluate.ifErr <;> solve_by_elim [positive])
    | (apply evaluate.matVal <;> solve_by_elim [positive])
    | (apply evaluate.matErr <;> solve_by_elim [positive])
    | (apply evaluate.matBad <;> solve_by_elim [positive])
    | (apply evaluate.letVal <;> solve_by_elim [positive])
    | (apply evaluate.letErr <;> solve_by_elim [positive])
    | (apply evaluate.letrec <;> solve_by_elim [positive])
    | (apply evaluate.letrecBad <;> solve_by_elim [positive])
    | (apply evaluate.tannot <;> solve_by_elim [positive])
    | (apply evaluate.lannot <;> solve_by_elim [positive])
    | (apply evaluate.opened <;> solve_by_elim [positive])
    | (apply evaluate.openBad <;> solve_by_elim [positive])
    | (apply evaluate.assertVal <;> solve_by_elim [positive])
    | (apply evaluate.assertBad <;> solve_by_elim [positive])
    | (apply evaluate.assertErr <;> solve_by_elim [positive])
    | (apply evaluate_list.nil <;> solve_by_elim [positive])
    | (apply evaluate_list.cons <;> solve_by_elim [positive])
    | (apply evaluate_list.headError <;> solve_by_elim [positive])
    | (apply evaluate_list.tailError <;> solve_by_elim [positive])
    | (apply evaluate_match.nil <;> solve_by_elim [positive])
    | (apply evaluate_match.matched <;> solve_by_elim [positive])
    | (apply evaluate_match.noMatch <;> solve_by_elim [positive])
    | (apply evaluate_match.matchError <;> solve_by_elim [positive])
    | (apply evaluate_match.duplicate <;> solve_by_elim [positive])

end Aux.M3PartB

namespace bigClock

theorem big_unclocked_ignore {φ : Type} :
    (∀ ck env (s : semanticPrimitives.state φ) e r1, bigStep.evaluate ck env s e r1 → (∀ count st' r, r1 = (st', r)
    ∧ r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → bigStep.evaluate False env { s with clock := count } e ({ st' with clock := count }, r)))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) es r1, bigStep.evaluate_list ck env s es r1
    → (∀ count st' r, r1 = (st', r)
    ∧ r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → bigStep.evaluate_list False env { s with clock := count } es ({ st' with clock := count }, r)))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) v pes err_v r1, bigStep.evaluate_match ck env s v pes err_v r1
    → (∀ count st' r, r1 = (st', r)
    ∧ r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → bigStep.evaluate_match False env { s with clock := count } v pes err_v ({ st' with clock := count }, r))) := by
  have H (ck : Prop) (c : Nat) := Aux.M3PartB.exprReplay (φ := φ) (ck := ck) (ck' := False) (fun _ => c)
    (by simp)
    (by intro s _; by_cases hc : ck <;> simp [hc,Aux.M3PartB.setClock])
  refine ⟨?_,?_,?_⟩
  · rintro ck env st e _ h c u r ⟨rfl,hn⟩
    exact (H ck c).1 _ _ _ _ h hn
  · rintro ck env st e _ h c u r ⟨rfl,hn⟩
    exact (H ck c).2.1 _ _ _ _ h hn
  · rintro ck env st v ps err _ h c u r ⟨rfl,hn⟩
    exact (H ck c).2.2 _ _ _ _ _ _ h hn

/- HOL4: (s with clock := a) with clock := b = (s with clock := b) -/
theorem with_clock_with_clock {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) a b, { { s with clock := a } with clock := b } = { s with clock := b } := by
  intros
  rfl

/- HOL4: !s env e s' r count1 count2.
    (evaluate F env ^s e (s', r)
     ⇒
     r ≠ Rerr (Rabort Rtimeout_error) ∧
     s.clock = s'.clock) ∧
    (evaluate F env (^s with clock := count1) e (s' with clock := count1, r)
     ⇒
     evaluate F env (^s with clock := count2) e (s' with clock := count2, r)) -/
theorem big_unclocked {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) env e (s' : semanticPrimitives.state φ) r count1 count2, (bigStep.evaluate False env s e (s', r)
    → r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error) ∧ s.clock = s'.clock)
    ∧ (bigStep.evaluate False env { s with clock := count1 } e ({ s' with clock := count1 }, r)
    → bigStep.evaluate False env { s with clock := count2 } e ({ s' with clock := count2 }, r)) := by
  intro s env e u r a b
  constructor
  · exact fun h => big_unclocked_unchanged.1 _ _ _ _ _ h rfl
  · intro h
    have hn := (big_unclocked_unchanged.1 _ _ _ _ _ h rfl).1
    exact big_unclocked_ignore.1 _ _ _ _ _ h b {u with clock := a} r ⟨rfl,hn⟩

/- HOL4: (∀ck env ^s e r1.
     evaluate ck env s e r1 ⇒
     !s' r' extra.
       (r1 = (s',r')) ∧
       (r' ≠ Rerr (Rabort Rtimeout_error)) ∧
       (ck = T) ⇒
       evaluate T env (s with clock := s.clock+extra) e ((s' with clock := s'.clock+extra),r')) ∧
  (∀ck env ^s es r1.
     evaluate_list ck env s es r1 ⇒
     !s' r' extra.
       (r1 = (s',r')) ∧
       (r' ≠ Rerr (Rabort Rtimeout_error)) ∧
       (ck = T) ⇒
       evaluate_list T env (s with clock := s.clock+extra) es ((s' with clock := s'.clock+extra),r')) ∧
  (∀ck env ^s v pes err_v r1.
     evaluate_match ck env s v pes err_v r1 ⇒
     !s' r' extra.
       (r1 = (s',r')) ∧
       (r' ≠ Rerr (Rabort Rtimeout_error)) ∧
       (ck = T) ⇒
       evaluate_match T env (s with clock := s.clock+extra) v pes err_v ((s' with clock := s'.clock+extra),r')) -/
theorem add_to_counter {φ : Type} :
    (∀ ck env (s : semanticPrimitives.state φ) e r1, bigStep.evaluate ck env s e r1
    → (∀ (s' : semanticPrimitives.state φ) r' extra, r1 = (s', r')
    ∧ r' ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error) ∧ (ck ↔ True)
    → bigStep.evaluate True env { s with clock := s.clock + extra } e ({ s' with clock := s'.clock + extra }, r')))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) es r1, bigStep.evaluate_list ck env s es r1
    → (∀ (s' : semanticPrimitives.state φ) r' extra, r1 = (s', r')
    ∧ r' ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error) ∧ (ck ↔ True)
    → bigStep.evaluate_list True env { s with clock := s.clock + extra } es ({ s' with clock := s'.clock + extra }, r')))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) v pes err_v r1, bigStep.evaluate_match ck env s v pes err_v r1
    → (∀ (s' : semanticPrimitives.state φ) r' extra, r1 = (s', r')
    ∧ r' ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error) ∧ (ck ↔ True)
    → bigStep.evaluate_match True env { s with clock := s.clock + extra } v pes err_v ({ s' with clock := s'.clock + extra }, r'))) := by
  have H (ck : Prop) (hc : ck ↔ True) (c : Nat) := Aux.M3PartB.exprReplay (φ := φ) (ck := ck) (ck' := True) (fun n => n+c)
    (by intro n hn _; change n + c ≠ 0; have := hn (hc.mpr trivial); omega)
    (by intro s h; have hh := h (hc.mpr trivial); simp [hc.mpr trivial,Aux.M3PartB.setClock]; omega)
  refine ⟨?_,?_,?_⟩
  · rintro ck env st e _ h u r c ⟨rfl,hn,hc⟩
    exact (H ck hc c).1 _ _ _ _ h hn
  · rintro ck env st e _ h u r c ⟨rfl,hn,hc⟩
    exact (H ck hc c).2.1 _ _ _ _ h hn
  · rintro ck env st v ps err _ h u r c ⟨rfl,hn,hc⟩
    exact (H ck hc c).2.2 _ _ _ _ _ _ h hn

/- HOL4: (s with clock := a).clock = a -/
theorem with_clock_clock {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) a, { s with clock := a }.clock = a := by
  intros
  rfl

/- HOL4: (∀ck env ^s e r1.
     evaluate ck env s e r1 ⇒
     !s' r'.
       (r1 = (s',r')) ∧
       (ck = F) ⇒
       ∃c. evaluate T env (s with clock := c) e (s' with clock := 0,r')) ∧
  (∀ck env ^s es r1.
     evaluate_list ck env s es r1 ⇒
     !s' r'.
       (r1 = (s',r')) ∧
       (ck = F) ⇒
       ∃c. evaluate_list T env (s with clock := c) es (s' with clock := 0,r')) ∧
  (∀ck env ^s v pes err_v r1.
     evaluate_match ck env s v pes err_v r1 ⇒
     !s' r'.
       (r1 = (s',r')) ∧
       (ck = F) ⇒
       ∃c. evaluate_match T env (s with clock := c) v pes err_v (s' with clock := 0,r')) -/
end bigClock

namespace Aux.M3PartB

set_option maxHeartbeats 2600000 in
theorem fuelForExpr {φ : Type} :
    (∀ ck env (s : semanticPrimitives.state φ) e r1, bigStep.evaluate ck env s e r1
    → (∀ (s' : semanticPrimitives.state φ) r', r1 = (s', r') ∧ ck = False
    → (∃ c, bigStep.evaluate True env { s with clock := c } e ({ s' with clock := 0 }, r'))))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) es r1, bigStep.evaluate_list ck env s es r1
    → (∀ (s' : semanticPrimitives.state φ) r', r1 = (s', r') ∧ ck = False
    → (∃ c, bigStep.evaluate_list True env { s with clock := c } es ({ s' with clock := 0 }, r'))))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) v pes err_v r1, bigStep.evaluate_match ck env s v pes err_v r1
    → (∀ (s' : semanticPrimitives.state φ) r', r1 = (s', r') ∧ ck = False
    → (∃ c, bigStep.evaluate_match True env { s with clock := c } v pes err_v ({ s' with clock := 0 }, r')))) := by
  let E := fun env (s : semanticPrimitives.state φ) e (r : semanticPrimitives.state φ × semanticPrimitives.result semanticPrimitives.v semanticPrimitives.v) =>
    ∀ c, ∃ n, bigStep.evaluate True env {s with clock := n} e ({r.1 with clock := c},r.2)
  let L := fun env (s : semanticPrimitives.state φ) es (r : semanticPrimitives.state φ × semanticPrimitives.result (List semanticPrimitives.v) semanticPrimitives.v) =>
    ∀ c, ∃ n, bigStep.evaluate_list True env {s with clock := n} es ({r.1 with clock := c},r.2)
  let M := fun env (s : semanticPrimitives.state φ) v ps err (r : semanticPrimitives.state φ × semanticPrimitives.result semanticPrimitives.v semanticPrimitives.v) =>
    ∀ c, ∃ n, bigStep.evaluate_match True env {s with clock := n} v ps err ({r.1 with clock := c},r.2)
  have H : (∀ env st e r, bigStep.evaluate False env st e r → E env st e r) ∧
      (∀ env st es r, bigStep.evaluate_list False env st es r → L env st es r) ∧
      (∀ env st v ps err r, bigStep.evaluate_match False env st v ps err r → M env st v ps err r) := by
    refine ⟨?_,?_,?_⟩
    all_goals first | (intro env s v ps err r h; change M env s v ps err r) | (intro env s e r h; first | change E env s e r | change L env s e r)
    all_goals first
      | apply bigStep.evaluate.rec (motive_1 := fun env s e r _ => E env s e r) (motive_2 := fun env s es r _ => L env s es r) (motive_3 := fun env s v ps err r _ => M env s v ps err r) (t := h)
      | apply bigStep.evaluate_list.rec (motive_1 := fun env s e r _ => E env s e r) (motive_2 := fun env s es r _ => L env s es r) (motive_3 := fun env s v ps err r _ => M env s v ps err r) (t := h)
      | apply bigStep.evaluate_match.rec (motive_1 := fun env s e r _ => E env s e r) (motive_2 := fun env s es r _ => L env s es r) (motive_3 := fun env s v ps err r _ => M env s v ps err r) (t := h)
    all_goals intros
    all_goals simp only [E,L,M,Prod.fst,Prod.snd] at *
    all_goals intro c
    all_goals try contradiction
    case refine_1.lit | refine_2.lit | refine_3.lit =>
      refine ⟨c,?_⟩
      apply bigStep.evaluate.lit <;> first | assumption | rfl | (solve | simp)
    case refine_1.raiseVal | refine_2.raiseVal | refine_3.raiseVal =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.raiseVal <;> first | assumption | rfl | (solve | simp)
    case refine_1.raiseErr | refine_2.raiseErr | refine_3.raiseErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.raiseErr <;> first | assumption | rfl | (solve | simp)
    case refine_1.handleVal | refine_2.handleVal | refine_3.handleVal =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.handleVal <;> first | assumption | rfl | (solve | simp)
    case refine_1.handleRaise | refine_2.handleRaise | refine_3.handleRaise =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ m
      refine ⟨n,?_⟩
      apply bigStep.evaluate.handleRaise <;> first | assumption | rfl | (solve | simp)
    case refine_1.handleAbort | refine_2.handleAbort | refine_3.handleAbort =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.handleAbort <;> first | assumption | rfl | (solve | simp)
    case refine_1.handleBadMatch | refine_2.handleBadMatch | refine_3.handleBadMatch =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.handleBadMatch <;> first | assumption | rfl | (solve | simp)
    case refine_1.conVal | refine_2.conVal | refine_3.conVal =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.conVal <;> first | assumption | rfl | (solve | simp)
    case refine_1.conBad | refine_2.conBad | refine_3.conBad =>
      refine ⟨c,?_⟩
      apply bigStep.evaluate.conBad <;> first | assumption | rfl | (solve | simp)
    case refine_1.conErr | refine_2.conErr | refine_3.conErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.conErr <;> first | assumption | rfl | (solve | simp)
    case refine_1.varFound | refine_2.varFound | refine_3.varFound =>
      refine ⟨c,?_⟩
      apply bigStep.evaluate.varFound <;> first | assumption | rfl | (solve | simp)
    case refine_1.varMissing | refine_2.varMissing | refine_3.varMissing =>
      refine ⟨c,?_⟩
      apply bigStep.evaluate.varMissing <;> first | assumption | rfl | (solve | simp)
    case refine_1.fn | refine_2.fn | refine_3.fn =>
      refine ⟨c,?_⟩
      apply bigStep.evaluate.fn <;> first | assumption | rfl | (solve | simp)
    case refine_1.appCall | refine_2.appCall | refine_3.appCall =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ (m+1)
      refine ⟨n,?_⟩
      apply bigStep.evaluate.appCall h₁ <;> first | assumption | rfl | (solve | simp) | (simpa using h₂)
    case refine_1.appBadCall | refine_2.appBadCall | refine_3.appBadCall =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.appBadCall <;> first | assumption | rfl | (solve | simp)
    case refine_1.appPrimitive | refine_2.appPrimitive | refine_3.appPrimitive =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.appPrimitive hh <;> assumption
    case refine_1.forceBadRef | refine_2.forceBadRef | refine_3.forceBadRef =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.forceBadRef <;> first | assumption | rfl | (solve | simp)
    case refine_1.forceNotThunk | refine_2.forceNotThunk | refine_3.forceNotThunk =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.forceNotThunk <;> first | assumption | rfl | (solve | simp)
    case refine_1.forceBadFunction | refine_2.forceBadFunction | refine_3.forceBadFunction =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.forceBadFunction <;> first | assumption | rfl | (solve | simp)
    case refine_1.forceEvaluated | refine_2.forceEvaluated | refine_3.forceEvaluated =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.forceEvaluated <;> first | assumption | rfl | (solve | simp)
    case refine_1.forceErr | refine_2.forceErr | refine_3.forceErr =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ (m+1)
      refine ⟨n,?_⟩
      apply bigStep.evaluate.forceErr h₁ <;> first | assumption | rfl | (solve | simp) | (simpa using h₂)
    case refine_1.forceBadUpdate | refine_2.forceBadUpdate | refine_3.forceBadUpdate =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ (m+1)
      refine ⟨n,?_⟩
      apply bigStep.evaluate.forceBadUpdate h₁ <;> first | assumption | rfl | (solve | simp) | (simpa using h₂)
    case refine_1.forceValue | refine_2.forceValue | refine_3.forceValue =>
      rename_i s3 vs2 refs he ho hd hop hck he₂ hu ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ (m+1)
      refine ⟨n,?_⟩
      apply bigStep.evaluate.forceValue (s3 := {s3 with clock := c}) h₁ <;> first | assumption | rfl | (solve | simp) | (simpa using h₂)
    case refine_1.appFailure | refine_2.appFailure | refine_3.appFailure =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.appFailure <;> first | assumption | rfl | (solve | simp)
    case refine_1.ptrEq | refine_2.ptrEq | refine_3.ptrEq =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.ptrEq hh <;> assumption
    case refine_1.ptrEqBad | refine_2.ptrEqBad | refine_3.ptrEqBad =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.ptrEqBad <;> first | assumption | rfl | (solve | simp)
    case refine_1.ptrEqArity | refine_2.ptrEqArity | refine_3.ptrEqArity =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.ptrEqArity <;> first | assumption | rfl | (solve | simp)
    case refine_1.appArgErr | refine_2.appArgErr | refine_3.appArgErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.appArgErr <;> first | assumption | rfl | (solve | simp)
    case refine_1.logExp | refine_2.logExp | refine_3.logExp =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ m
      refine ⟨n,?_⟩
      apply bigStep.evaluate.logExp <;> first | assumption | rfl | (solve | simp)
    case refine_1.logVal | refine_2.logVal | refine_3.logVal =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.logVal <;> first | assumption | rfl | (solve | simp)
    case refine_1.logBad | refine_2.logBad | refine_3.logBad =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.logBad <;> first | assumption | rfl | (solve | simp)
    case refine_1.logErr | refine_2.logErr | refine_3.logErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.logErr <;> first | assumption | rfl | (solve | simp)
    case refine_1.ifVal | refine_2.ifVal | refine_3.ifVal =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ m
      refine ⟨n,?_⟩
      apply bigStep.evaluate.ifVal <;> first | assumption | rfl | (solve | simp)
    case refine_1.ifBad | refine_2.ifBad | refine_3.ifBad =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.ifBad <;> first | assumption | rfl | (solve | simp)
    case refine_1.ifErr | refine_2.ifErr | refine_3.ifErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.ifErr <;> first | assumption | rfl | (solve | simp)
    case refine_1.matVal | refine_2.matVal | refine_3.matVal =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ m
      refine ⟨n,?_⟩
      apply bigStep.evaluate.matVal <;> first | assumption | rfl | (solve | simp)
    case refine_1.matErr | refine_2.matErr | refine_3.matErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.matErr <;> first | assumption | rfl | (solve | simp)
    case refine_1.matBad | refine_2.matBad | refine_3.matBad =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.matBad <;> first | assumption | rfl | (solve | simp)
    case refine_1.letVal | refine_2.letVal | refine_3.letVal =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ m
      refine ⟨n,?_⟩
      apply bigStep.evaluate.letVal <;> first | assumption | rfl | (solve | simp)
    case refine_1.letErr | refine_2.letErr | refine_3.letErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.letErr <;> first | assumption | rfl | (solve | simp)
    case refine_1.letrec | refine_2.letrec | refine_3.letrec =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.letrec <;> first | assumption | rfl | (solve | simp)
    case refine_1.letrecBad | refine_2.letrecBad | refine_3.letrecBad =>
      refine ⟨c,?_⟩
      apply bigStep.evaluate.letrecBad <;> first | assumption | rfl | (solve | simp)
    case refine_1.tannot | refine_2.tannot | refine_3.tannot =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.tannot <;> first | assumption | rfl | (solve | simp)
    case refine_1.lannot | refine_2.lannot | refine_3.lannot =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.lannot <;> first | assumption | rfl | (solve | simp)
    case refine_1.opened | refine_2.opened | refine_3.opened =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.opened <;> first | assumption | rfl | (solve | simp)
    case refine_1.openBad | refine_2.openBad | refine_3.openBad =>
      refine ⟨c,?_⟩
      apply bigStep.evaluate.openBad <;> first | assumption | rfl | (solve | simp)
    case refine_1.assertVal | refine_2.assertVal | refine_3.assertVal =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.assertVal <;> first | assumption | rfl | (solve | simp)
    case refine_1.assertBad | refine_2.assertBad | refine_3.assertBad =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.assertBad <;> first | assumption | rfl | (solve | simp)
    case refine_1.assertErr | refine_2.assertErr | refine_3.assertErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate.assertErr <;> first | assumption | rfl | (solve | simp)
    case refine_1.cons | refine_2.cons | refine_3.cons =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ m
      refine ⟨n,?_⟩
      apply bigStep.evaluate_list.cons <;> first | assumption | rfl | (solve | simp)
    case refine_1.headError | refine_2.headError | refine_3.headError =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate_list.headError <;> first | assumption | rfl | (solve | simp)
    case refine_1.tailError | refine_2.tailError | refine_3.tailError =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ m
      refine ⟨n,?_⟩
      apply bigStep.evaluate_list.tailError <;> first | assumption | rfl | (solve | simp)
    case refine_1.matched | refine_2.matched | refine_3.matched =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate_match.matched <;> first | assumption | rfl | (solve | simp)
    case refine_1.noMatch | refine_2.noMatch | refine_3.noMatch =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      refine ⟨n,?_⟩
      apply bigStep.evaluate_match.noMatch <;> first | assumption | rfl | (solve | simp)
    case refine_1.matchError | refine_2.matchError | refine_3.matchError =>
      refine ⟨c,?_⟩
      apply bigStep.evaluate_match.matchError <;> first | assumption | rfl | (solve | simp)
    case refine_1.duplicate | refine_2.duplicate | refine_3.duplicate =>
      refine ⟨c,?_⟩
      apply bigStep.evaluate_match.duplicate <;> first | assumption | rfl | (solve | simp)
    all_goals first | exact ⟨c,bigStep.evaluate_list.nil⟩ | exact ⟨c,bigStep.evaluate_match.nil⟩
  refine ⟨?_,?_,?_⟩
  · rintro _ env s e _ h u r ⟨rfl,rfl⟩; exact H.1 _ _ _ _ h 0
  · rintro _ env s es _ h u r ⟨rfl,rfl⟩; exact H.2.1 _ _ _ _ h 0
  · rintro _ env s v ps err _ h u r ⟨rfl,rfl⟩; exact H.2.2 _ _ _ _ _ _ h 0

end Aux.M3PartB

namespace bigClock

theorem add_clock {φ : Type} :
    (∀ ck env (s : semanticPrimitives.state φ) e r1, bigStep.evaluate ck env s e r1
    → (∀ (s' : semanticPrimitives.state φ) r', r1 = (s', r') ∧ ck = False
    → (∃ c, bigStep.evaluate True env { s with clock := c } e ({ s' with clock := 0 }, r'))))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) es r1, bigStep.evaluate_list ck env s es r1
    → (∀ (s' : semanticPrimitives.state φ) r', r1 = (s', r') ∧ ck = False
    → (∃ c, bigStep.evaluate_list True env { s with clock := c } es ({ s' with clock := 0 }, r'))))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) v pes err_v r1, bigStep.evaluate_match ck env s v pes err_v r1
    → (∀ (s' : semanticPrimitives.state φ) r', r1 = (s', r') ∧ ck = False
    → (∃ c, bigStep.evaluate_match True env { s with clock := c } v pes err_v ({ s' with clock := 0 }, r')))) := by
  exact Aux.M3PartB.fuelForExpr

/- HOL4: (∀ck env ^s e r1.
     evaluate ck env s e r1 ⇒
     !s' r'.
       (r1 = (s',r')) ∧
       (ck = T) ⇒
       (s'.clock ≤ s.clock)) ∧
  (∀ck env ^s es r1.
     evaluate_list ck env s es r1 ⇒
     !s' r'.
       (r1 = (s',r')) ∧
       (ck = T) ⇒
       (s'.clock ≤ s.clock)) ∧
  (∀ck env ^s v pes err_v r1.
     evaluate_match ck env s v pes err_v r1 ⇒
     !s' r'.
       (r1 = (s',r')) ∧
       (ck = T) ⇒
       (s'.clock ≤ s.clock)) -/
theorem clock_monotone {φ : Type} :
    (∀ ck env (s : semanticPrimitives.state φ) e r1, bigStep.evaluate ck env s e r1
    → (∀ (s' : semanticPrimitives.state φ) r', r1 = (s', r') ∧ ck = True → s'.clock ≤ s.clock))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) es r1, bigStep.evaluate_list ck env s es r1
    → (∀ (s' : semanticPrimitives.state φ) r', r1 = (s', r') ∧ ck = True → s'.clock ≤ s.clock))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) v pes err_v r1, bigStep.evaluate_match ck env s v pes err_v r1
    → (∀ (s' : semanticPrimitives.state φ) r', r1 = (s', r') ∧ ck = True → s'.clock ≤ s.clock)) := by
  let P := fun {α : Type} (s : semanticPrimitives.state φ) (r : semanticPrimitives.state φ × semanticPrimitives.result α semanticPrimitives.v) => r.1.clock ≤ s.clock
  repeat' apply And.intro
  all_goals first | (rintro _ env st e _ h st' res ⟨rfl,rfl⟩; change P st (st',res)) | (rintro _ env st v ps err _ h st' res ⟨rfl,rfl⟩; change P st (st',res))
  all_goals
    first
    | apply bigStep.evaluate.rec (motive_1 := fun _ st _ r _ => P st r) (motive_2 := fun _ st _ r _ => P st r) (motive_3 := fun _ st _ _ _ r _ => P st r) (t := h)
    | apply bigStep.evaluate_list.rec (motive_1 := fun _ st _ r _ => P st r) (motive_2 := fun _ st _ r _ => P st r) (motive_3 := fun _ st _ _ _ r _ => P st r) (t := h)
    | apply bigStep.evaluate_match.rec (motive_1 := fun _ st _ r _ => P st r) (motive_2 := fun _ st _ r _ => P st r) (motive_3 := fun _ st _ _ _ r _ => P st r) (t := h)
  all_goals intros <;> simp_all [P] <;> omega

/- HOL4: (s with clock := s.clock) = s -/
theorem with_same_clock {φ : Type} :
    ∀ (s : semanticPrimitives.state φ), { s with clock := s.clock } = s := by
  intros
  rfl

/- HOL4: !s env e s' r1.
    evaluate F env s e (s', r1) =
    ?c. evaluate T env (s with clock := c) e (s' with clock := 0,r1) ∧
        (r1 ≠ Rerr (Rabort Rtimeout_error)) ∧
        (s.clock = s'.clock) -/
theorem big_clocked_unclocked_equiv {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) env e (s' : semanticPrimitives.state φ) r1, bigStep.evaluate False env s e (s', r1)
    ↔ (∃ c, bigStep.evaluate True env { s with clock := c } e ({ s' with clock := 0 }, r1)
    ∧ r1 ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    ∧ s.clock = s'.clock) := by
  intro s env e s' r
  constructor
  · intro h
    obtain ⟨c,hc⟩ := add_clock.1 _ _ _ _ _ h s' r ⟨rfl,rfl⟩
    exact ⟨c,hc,big_unclocked_unchanged.1 _ _ _ _ _ h rfl⟩
  · rintro ⟨c, hc, hn, he⟩
    have hu := big_unclocked_ignore.1 _ _ _ _ _ hc s.clock _ _ ⟨rfl,hn⟩
    change bigStep.evaluate False env s e ({s' with clock := s.clock},r) at hu
    rw [he] at hu
    exact hu

/- HOL4: !s env e s' r1.
    evaluate_list F env s e (s', r1) =
    ?c. evaluate_list T env (s with clock := c) e (s' with clock := 0,r1) ∧
        (r1 ≠ Rerr (Rabort Rtimeout_error)) ∧
        (s.clock = s'.clock) -/
theorem big_clocked_unclocked_equiv_list {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) env e (s' : semanticPrimitives.state φ) r1, bigStep.evaluate_list False env s e (s', r1)
    ↔ (∃ c, bigStep.evaluate_list True env { s with clock := c } e ({ s' with clock := 0 }, r1)
    ∧ r1 ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    ∧ s.clock = s'.clock) := by
  intro s env e s' r
  constructor
  · intro h
    obtain ⟨c,hc⟩ := add_clock.2.1 _ _ _ _ _ h s' r ⟨rfl,rfl⟩
    exact ⟨c,hc,big_unclocked_unchanged.2.1 _ _ _ _ _ h rfl⟩
  · rintro ⟨c, hc, hn, he⟩
    have hu := big_unclocked_ignore.2.1 _ _ _ _ _ hc s.clock _ _ ⟨rfl,hn⟩
    change bigStep.evaluate_list False env s e ({s' with clock := s.clock},r) at hu
    rw [he] at hu
    exact hu

/- HOL4: WF (($< :(num->num->bool)) LEX measure exp_size) -/
theorem wf_lem :
    HOL.WF (HOL.LEX (fun (m n : Nat) => m < n) (HOL.measure ast.exp_size)) := by
  exact Aux.M3PartB.lexWF _

/- HOL4: ∀P. (∀x. (∀y. (($< :num -> num -> bool) LEX measure exp_size) y x ⇒ P y) ⇒ P x) ⇒ ∀x. P x -/
theorem ind :
    ∀ (P : Nat × ast.exp → Prop), (∀ x, (∀ y, HOL.LEX (fun (m n : Nat) => m < n) (HOL.measure ast.exp_size) y x
    → P y) → P x) → (∀ x, P x) := by
  exact Aux.M3PartB.lexInd _

/- HOL4: ∀^s env l i count'.
  (∀p_1 p_2.
     p_1 < count' ∨ p_1 = count' ∧ exp_size p_2 < exp_size (Con i l) ⇒
     ∀^s' env'.
    ∃s1 r1.
      evaluate T env' (s' with clock := p_1) p_2 (s1,r1))
  ⇒
  ?s2 r2. evaluate_list T env (s with clock := count') l (s2,r2) -/
end bigClock

namespace Aux.M3PartB

theorem conMemberSize (cn) {x : ast.exp} (xs) (h : x ∈ xs) :
    ast.exp_size x < ast.exp_size (ast.Con cn xs) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [ast.exp_size]
    change _ < 1 + (_ + (1 + ast.exp_size y + _))
    rcases List.mem_cons.mp h with h | h
    · subst x
      omega
    · have hh := ih h
      rw [ast.exp_size] at hh
      omega

theorem appMemberSize (op) {x : ast.exp} (xs) (h : x ∈ xs) :
    ast.exp_size x < ast.exp_size (ast.App op xs) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [ast.exp_size]
    change _ < 1 + (_ + (1 + ast.exp_size y + _))
    rcases List.mem_cons.mp h with h | h
    · subst x
      omega
    · have hh := ih h
      rw [ast.exp_size] at hh
      omega

theorem matMemberSize (e) {x : ast.exp} (p : ast.pat) (xs) (h : (p,x) ∈ xs) :
    ast.exp_size x < ast.exp_size (ast.Mat e xs) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases y with ⟨q,v⟩
    rw [ast.exp_size]
    change _ < 1 + (_ + (1 + (1 + (ast.pat_size q + ast.exp_size v)) + _))
    rcases List.mem_cons.mp h with h | h
    · cases h
      omega
    · have hh := ih h
      rw [ast.exp_size] at hh
      omega

theorem exprListTotal {φ : Type} (env) (bound : Nat) (xs)
    (member : ∀ e ∈ xs, ∀ (s : semanticPrimitives.state φ), s.clock ≤ bound →
      ∃ u r, bigStep.evaluate True env s e (u,r)) (s : semanticPrimitives.state φ) (hs : s.clock ≤ bound) :
    ∃ u r, bigStep.evaluate_list True env s xs (u,r) := by
  induction xs generalizing s with
  | nil => exact ⟨_,_,.nil⟩
  | cons e es ih =>
    obtain ⟨u,r,he⟩ := member e (by simp) s hs
    cases r with
    | Rerr _ => exact ⟨_,_,.headError he⟩
    | Rval v =>
      have hu := bigClock.clock_monotone.1 _ _ _ _ _ he _ _ ⟨rfl,rfl⟩
      obtain ⟨w,r',ht⟩ := ih (fun e h => member e (by simp [h])) u (Nat.le_trans hu hs)
      cases r' <;> first | exact ⟨_,_,.cons he ht⟩ | exact ⟨_,_,.tailError he ht⟩

theorem matchTotal {φ : Type} (env) (s : semanticPrimitives.state φ) (v ps err)
    (member : ∀ p e, (p,e) ∈ ps → ∀ env', ∃ u r, bigStep.evaluate True env' s e (u,r)) :
    ∃ u r, bigStep.evaluate_match True env s v ps err (u,r) := by
  induction ps with
  | nil => exact ⟨_,_,.nil⟩
  | cons pe ps ih =>
    rcases pe with ⟨p,e⟩
    by_cases hd : HOL.ALL_DISTINCT (ast.pat_bindings p)
    · cases hm : semanticPrimitives.pmatch env.c s.refs p v [] with
      | Match bindings =>
        obtain ⟨u,r,h⟩ := member p e (by simp) {env with v := «namespace».nsAppend («namespace».alist_to_ns bindings) env.v}
        exact ⟨u,r,.matched hd hm h⟩
      | No_match =>
        obtain ⟨u,r,h⟩ := ih fun p e hx => member p e (by simp [hx])
        exact ⟨u,r,.noMatch hd hm h⟩
      | Match_type_error => exact ⟨_,_,.matchError hm⟩
    · exact ⟨_,_,.duplicate hd⟩

end Aux.M3PartB

namespace bigClock

theorem eval_list_total {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) env l i count', (∀ p_1 p_2, p_1 < count' ∨ p_1 = count'
    ∧ ast.exp_size p_2 < ast.exp_size (ast.Con i l)
    → (∀ (s' : semanticPrimitives.state φ) env', ∃ s1 r1, bigStep.evaluate True env' { s' with clock := p_1 } p_2 (s1, r1)))
    → (∃ s2 r2, bigStep.evaluate_list True env { s with clock := count' } l (s2, r2)) := by
  intro s env es cn k h
  apply Aux.M3PartB.exprListTotal env k _ _ _ (Nat.le_refl k)
  intro e he u hu
  exact h u.clock e (by have hs := Aux.M3PartB.conMemberSize cn _ he; omega) u env

/- HOL4: ∀^s env es i count'.
  (∀p_1 p_2.
     p_1 < count' ∨ p_1 = count' ∧ exp_size p_2 < exp_size (App op es) ⇒
     ∀^s' env'.
    ∃s1 r1.
      evaluate T env' (s' with clock := p_1) p_2 (s1,r1))
  ⇒
  ?s2 r2. evaluate_list T env (s with clock := count') es (s2,r2) -/
theorem eval_list_total_app {α φ : Type} :
    ∀ op, ∀ (s : semanticPrimitives.state φ) env es (i : α) count', (∀ p_1 p_2, p_1 < count' ∨ p_1 = count'
    ∧ ast.exp_size p_2 < ast.exp_size (ast.App op es)
    → (∀ (s' : semanticPrimitives.state φ) env', ∃ s1 r1, bigStep.evaluate True env' { s' with clock := p_1 } p_2 (s1, r1)))
    → (∃ s2 r2, bigStep.evaluate_list True env { s with clock := count' } es (s2, r2)) := by
  intro op s env es _ k h
  apply Aux.M3PartB.exprListTotal env k _ _ _ (Nat.le_refl k)
  intro e he u hu
  exact h u.clock e (by have hs := Aux.M3PartB.appMemberSize op _ he; omega) u env

/- HOL4: ∀^s env l i count' v err_v.
  (∀p_1 p_2.
     p_1 < count' ∨ p_1 = count' ∧ exp_size p_2 < exp_size (Mat e' l) ⇒
     ∀^s env.
    ∃s' r.
      evaluate T env (s with clock := p_1) p_2 (s',r)) ∧
  s.clock ≤ count'
  ⇒
  ?s2 r2. evaluate_match T env s v l err_v (s2,r2) -/
theorem eval_match_total {α φ : Type} :
    ∀ e', ∀ (s : semanticPrimitives.state φ) env l (i : α) count' v err_v, (∀ p_1 p_2, p_1 < count' ∨ p_1 = count'
    ∧ ast.exp_size p_2 < ast.exp_size (ast.Mat e' l)
    → (∀ (s : semanticPrimitives.state φ) env, ∃ (s' : semanticPrimitives.state φ), ∃ r, bigStep.evaluate True env { s with clock := p_1 } p_2 (s', r)))
    ∧ s.clock ≤ count' → (∃ s2 r2, bigStep.evaluate_match True env s v l err_v (s2, r2)) := by
  rintro e s env ps _ k v err ⟨h,hs⟩
  apply Aux.M3PartB.matchTotal
  intro p x hx env'
  exact h s.clock x (by have hm := Aux.M3PartB.matMemberSize e p ps hx; omega) s env'

/- HOL4: ∀env ^s l i count' v err_v.
    (∀p_1 p_2.
       p_1 < count' ∨ p_1 = count' ∧
       exp_size p_2 < exp_size e' + (list_size (pair_size pat_size exp_size) l + 1) ⇒
       ∀^s env.
      ∃s' r.
        evaluate T env (s with clock := p_1) p_2 (s',r)) ∧
    s.clock ≤ count'
    ⇒
    ?s2 r2. evaluate_match T env s v l err_v (s2,r2) -/
theorem eval_handle_total {α φ : Type} :
    ∀ e', ∀ env (s : semanticPrimitives.state φ) l (i : α) count' v err_v, (∀ p_1 p_2, p_1 < count' ∨ p_1 = count'
    ∧ ast.exp_size p_2 < ast.exp_size e' + (HOL.list_size (HOL.pair_size ast.pat_size ast.exp_size) l + 1)
    → (∀ (s : semanticPrimitives.state φ) env, ∃ (s' : semanticPrimitives.state φ), ∃ r, bigStep.evaluate True env { s with clock := p_1 } p_2 (s', r)))
    ∧ s.clock ≤ count' → (∃ s2 r2, bigStep.evaluate_match True env s v l err_v (s2, r2)) := by
  rintro e env s ps _ k v err ⟨h,hs⟩
  apply Aux.M3PartB.matchTotal
  intro p x hx env'
  have hm : ast.exp_size x < HOL.list_size (HOL.pair_size ast.pat_size ast.exp_size) ps := by
    clear h
    induction ps with
    | nil => cases hx
    | cons pe ps ih =>
      rcases pe with ⟨q,y⟩
      rcases List.mem_cons.mp hx with he | ht
      · cases he; simp only [HOL.list_size,HOL.pair_size]; omega
      · have hh := ih ht; simp only [HOL.list_size]; omega
  exact h s.clock x (by omega) s env'

/- HOL4: !ck s env x cn.
    ?err. evaluate ck env s (Raise (Con cn [])) (s, Rerr err) -/
theorem evaluate_raise_empty_ctor {α φ : Type} :
    ∀ ck (s : semanticPrimitives.state φ) env (x : α) cn, ∃ err, bigStep.evaluate ck env s (ast.Raise (ast.Con cn [])) (s, semanticPrimitives.Rerr err) := by
  intro ck s env _ cn
  by_cases hc : semanticPrimitives.do_con_check env.c cn (HOL.LENGTH ([] : List ast.exp))
  · obtain ⟨v,hv⟩ := semanticPrimitivesProps.do_con_check_build_conv env.c cn [] _ hc
    exact ⟨_,.raiseVal (.conVal (vs := []) hc hv .nil)⟩
  · exact ⟨_,.raiseErr (.conBad hc)⟩

/- HOL4: !count_e env s.
    ∃s' r. evaluate T env (s with clock := FST count_e) (SND count_e) (s', r) -/
end bigClock

namespace Aux.M3PartB
open semanticPrimitives bigStep bigClock HOL

set_option maxHeartbeats 1600000 in
theorem totalClock {φ : Type} (p : Nat × ast.exp) :
    ∀ env (s : state φ), s.clock = p.1 → ∃ u r, evaluate True env s p.2 (u,r) := by
  induction p using bigClock.ind with
  | _ p ih =>
    obtain ⟨k,e⟩ := p
    intro env s hclock
    change s.clock = k at hclock
    subst k
    change ∃ u r, evaluate True env s e (u,r)
    have small (x) (hx : ast.exp_size x < ast.exp_size e) env' (u : state φ) (hu : u.clock ≤ s.clock) :
        ∃ w r, evaluate True env' u x (w,r) :=
      ih (u.clock,x) (show u.clock < s.clock ∨ u.clock = s.clock ∧ ast.exp_size x < ast.exp_size e by omega) env' u rfl
    have fuel (x) env' (u : state φ) (hu : u.clock < s.clock) :
        ∃ w r, evaluate True env' u x (w,r) := ih (u.clock,x) (Or.inl hu) env' u rfl
    have mono {env' x st u r} (h : evaluate True env' (st : state φ) x (u,r)) := clock_monotone.1 _ _ _ _ _ h u r ⟨rfl,rfl⟩
    cases e with
    | Lit => exact ⟨_,_,.lit⟩
    | Fun => exact ⟨_,_,.fn⟩
    | Ident n =>
      cases he : «namespace».nsLookup env.v n <;> first | exact ⟨_,_,.varFound he⟩ | exact ⟨_,_,.varMissing he⟩
    | Raise x =>
      obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]) env s (Nat.le_refl _)
      cases r <;> first | exact ⟨_,_,.raiseVal he⟩ | exact ⟨_,_,.raiseErr he⟩
    | Tannot x t =>
      obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) env s (Nat.le_refl _)
      exact ⟨_,_,.tannot he⟩
    | Lannot x l =>
      obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) env s (Nat.le_refl _)
      exact ⟨_,_,.lannot he⟩
    | Assert x sa =>
      obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) env s (Nat.le_refl _)
      cases r with
      | Rerr _ => exact ⟨_,_,.assertErr he⟩
      | Rval v => by_cases hc : check_shape env.c sa v <;> first | exact ⟨_,_,.assertVal he hc⟩ | exact ⟨_,_,.assertBad he hc⟩
    | Open path x =>
      cases ho : open_dec_env path env with
      | none => exact ⟨_,_,.openBad ho⟩
      | some v =>
        obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) (extend_dec_env v env) s (Nat.le_refl _)
        exact ⟨_,_,.opened ho he⟩
    | Let n x y =>
      obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) env s (Nat.le_refl _)
      cases r with
      | Rerr _ => exact ⟨_,_,.letErr he⟩
      | Rval v =>
        obtain ⟨w,r,ht⟩ := small y (by simp [ast.exp_size]; omega) {env with v := «namespace».nsOptBind n v env.v} u (mono he)
        exact ⟨_,_,.letVal he ht⟩
    | Letrec fs x =>
      by_cases hd : ALL_DISTINCT (fs.map Prod.fst)
      · obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) {env with v := build_rec_env fs env env.v} s (Nat.le_refl _)
        exact ⟨_,_,.letrec hd he⟩
      · exact ⟨_,_,.letrecBad hd⟩
    | Log op x y =>
      obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) env s (Nat.le_refl _)
      cases r with
      | Rerr _ => exact ⟨_,_,.logErr he⟩
      | Rval v =>
        cases hl : do_log op v y with
        | none => exact ⟨_,_,.logBad he hl⟩
        | some z =>
          cases z with
          | Val _ => exact ⟨_,_,.logVal he hl⟩
          | Exp z =>
            have eq : y = z := by unfold do_log at hl; split at hl <;> simp_all <;> split at hl <;> simp_all
            subst z
            obtain ⟨w,r,ht⟩ := small y (by simp [ast.exp_size]; omega) env u (mono he)
            exact ⟨_,_,.logExp he hl ht⟩
    | If x y z =>
      obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) env s (Nat.le_refl _)
      cases r with
      | Rerr _ => exact ⟨_,_,.ifErr he⟩
      | Rval v =>
        cases hf : do_if v y z with
        | none => exact ⟨_,_,.ifBad he hf⟩
        | some a =>
          have hy : a = y ∨ a = z := by unfold do_if at hf; split at hf <;> simp_all <;> split at hf <;> simp_all
          obtain ⟨w,r,ht⟩ := small a (by rcases hy with rfl|rfl <;> simp [ast.exp_size] <;> omega) env u (mono he)
          exact ⟨_,_,.ifVal he hf ht⟩
    | Mat x ps =>
      obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) env s (Nat.le_refl _)
      cases r with
      | Rerr _ => exact ⟨_,_,.matErr he⟩
      | Rval v =>
        by_cases hc : can_pmatch_all env.c u.refs (MAP Prod.fst ps) v
        · obtain ⟨w,r,ht⟩ := matchTotal env u v ps bind_exn_v (fun p e hm env' => small e (matMemberSize x p ps hm) env' u (mono he))
          exact ⟨_,_,.matVal he ht hc⟩
        · exact ⟨_,_,.matBad he hc⟩
    | Handle x ps =>
      obtain ⟨u,r,he⟩ := small x (by simp [ast.exp_size]; omega) env s (Nat.le_refl _)
      cases r with
      | Rval _ => exact ⟨_,_,.handleVal he⟩
      | Rerr er =>
        cases er with
        | Rabort _ => exact ⟨_,_,.handleAbort he⟩
        | Rraise v =>
          by_cases hc : can_pmatch_all env.c u.refs (MAP Prod.fst ps) v
          · obtain ⟨w,r,ht⟩ := matchTotal env u v ps v (fun p e hm env' => small e (by
              have h := matMemberSize x p ps hm
              simpa only [ast.exp_size] using h) env' u (mono he))
            exact ⟨_,_,.handleRaise he ht hc⟩
          · exact ⟨_,_,.handleBadMatch he hc⟩
    | Con cn es =>
      by_cases hd : do_con_check env.c cn (LENGTH es)
      · obtain ⟨u,r,he⟩ := exprListTotal env s.clock (REVERSE es) (fun e hm => small e (conMemberSize cn es (by simpa [REVERSE] using hm)) env) s (Nat.le_refl _)
        cases r with
        | Rerr _ => exact ⟨_,_,.conErr hd he⟩
        | Rval vs =>
          have hc : ∃ v, build_conv env.c cn (REVERSE vs) = some v := by
            cases cn with
            | none => exact ⟨_,rfl⟩
            | some id => cases hl : «namespace».nsLookup env.c id <;> simp_all [do_con_check,build_conv]
          obtain ⟨v,hv⟩ := hc
          exact ⟨_,_,.conVal hd hv he⟩
      · exact ⟨_,_,.conBad hd⟩
    | App op es =>
      obtain ⟨u,r,he⟩ := exprListTotal env s.clock (REVERSE es) (fun e hm => small e (appMemberSize op es (by simpa [REVERSE] using hm)) env) s (Nat.le_refl _)
      cases r with
      | Rerr _ => exact ⟨_,_,.appArgErr he⟩
      | Rval vs =>
        have hu := clock_monotone.2.1 _ _ _ _ _ he _ _ ⟨rfl,rfl⟩
        have body (x env') (hn : u.clock ≠ 0) :=
          fuel x env' {u with clock := u.clock-1} (by change u.clock-1 < s.clock; omega)
        by_cases hop : op = ast.Opapp
        · cases hc : do_opapp (REVERSE vs) with
          | none => exact ⟨_,_,.appBadCall he hc hop⟩
          | some p =>
            rcases p with ⟨env',x⟩
            by_cases hz : u.clock = 0
            · exact ⟨_,_,.appTimeout he hc hz hop trivial⟩
            · obtain ⟨w,r,h⟩ := body x env' hz
              exact ⟨_,_,.appCall he hc (fun _ => hz) hop (by simpa using h)⟩
        by_cases hf : op = ast.ThunkOp ast.ForceThunk
        · cases ht : dest_thunk (REVERSE vs) u.refs with
          | BadRef => exact ⟨_,_,.forceBadRef he hf ht⟩
          | NotThunk => exact ⟨_,_,.forceNotThunk he hf ht⟩
          | IsThunk tag v =>
            cases tag with
            | Evaluated => exact ⟨_,_,.forceEvaluated he hf ht⟩
            | NotEvaluated =>
              cases hc : do_opapp [v,Conv none []] with
              | none => exact ⟨_,_,.forceBadFunction he hf ht hc⟩
              | some p =>
                rcases p with ⟨env',x⟩
                by_cases hz : u.clock = 0
                · exact ⟨_,_,.forceTimeout he hf ht hc trivial hz⟩
                · obtain ⟨w,r,h⟩ := body x env' hz
                  cases r with
                  | Rerr _ => exact ⟨_,_,.forceErr he hf ht hc (fun _ => hz) (by simpa using h)⟩
                  | Rval v₂ =>
                    cases h₂ : update_thunk (REVERSE vs) w.refs [v₂] <;> first
                      | exact ⟨_,_,.forceBadUpdate he hf ht hc (fun _ => hz) (by simpa using h) h₂⟩
                      | exact ⟨_,_,.forceValue he hf ht hc (fun _ => hz) (by simpa using h) h₂⟩
        by_cases hp : op = ast.PtrEq
        · by_cases hh : (REVERSE vs).length = 2
          · obtain ⟨a,b,hl⟩ : ∃ a b, REVERSE vs = [a,b] := by
              generalize hz : REVERSE vs = xs at hh ⊢
              cases xs with
              | nil => simp at hh
              | cons a xs => cases xs with
                | nil => simp at hh
                | cons b xs => cases xs <;> simp_all
            cases hd : do_eq a b <;> first | exact ⟨_,_,.ptrEq he hp hl hd⟩ | exact ⟨_,_,.ptrEqBad he hp hl hd⟩
          · exact ⟨_,_,.ptrEqArity he hp (by simpa [LENGTH,REVERSE] using hh)⟩
        cases hd : do_app (u.refs,u.ffi) op (REVERSE vs) with
        | none => exact ⟨_,_,.appFailure he hd hop hf hp⟩
        | some p =>
          rcases p with ⟨⟨rs,ffi'⟩,r⟩
          have hn : op ≠ ast.Eval := by
            rintro rfl
            have hz : do_app (u.refs,u.ffi) ast.Eval (REVERSE vs) = none := rfl
            rw [hz] at hd
            contradiction
          exact ⟨_,_,.appPrimitive he hd hop hf hp hn⟩

end Aux.M3PartB

namespace bigClock

theorem big_clocked_total_lem {φ : Type} :
    ∀ count_e env (s : semanticPrimitives.state φ), ∃ (s' : semanticPrimitives.state φ), ∃ r, bigStep.evaluate True env { s with clock := Prod.fst count_e } (Prod.snd count_e) (s', r) := by
  intro p env s
  exact Aux.M3PartB.totalClock p env {s with clock := p.1} rfl

/- HOL4: !s env e.
    ∃s' r. evaluate T env s e (s', r) -/
theorem big_clocked_total {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) env e, ∃ (s' : semanticPrimitives.state φ), ∃ r, bigStep.evaluate True env s e (s', r) := by
  intro s env e
  exact big_clocked_total_lem (s.clock,e) env s

/- HOL4: ∀es env s. ∃r. evaluate_list T env s es r -/
theorem big_clocked_list_total {φ : Type} :
    ∀ es env (s : semanticPrimitives.state φ), ∃ r, bigStep.evaluate_list True env s es r := by
  intro es env
  induction es with
  | nil => exact fun _ => ⟨_, .nil⟩
  | cons e es ih =>
    intro s
    obtain ⟨s₁,r,h⟩ := big_clocked_total s env e
    cases r with
    | Rerr err => exact ⟨_,.headError h⟩
    | Rval v =>
      obtain ⟨⟨s₂,r₂⟩,ht⟩ := ih s₁
      cases r₂ with
      | Rerr err => exact ⟨_,.tailError h ht⟩
      | Rval vs => exact ⟨_,.cons h ht⟩

/- HOL4: (∀ck env ^s e r1.
     evaluate ck env s e r1 ⇒
     !s'.
       (r1 = (s',Rerr (Rabort Rtimeout_error))) ∧
       (ck = T)
       ⇒
       (s'.clock = 0)) ∧
  (∀ck env ^s es r1.
     evaluate_list ck env s es r1 ⇒
     !s'.
       (r1 = (s',Rerr (Rabort Rtimeout_error))) ∧
       (ck = T)
       ⇒
       (s'.clock = 0)) ∧
  (∀ck env ^s v pes err_v r1.
     evaluate_match ck env s v pes err_v r1 ⇒
     !s'.
       (r1 = (s',Rerr (Rabort Rtimeout_error))) ∧
       (ck = T)
       ⇒
       (s'.clock = 0)) -/
theorem big_clocked_timeout_0 {φ : Type} :
    (∀ ck env (s : semanticPrimitives.state φ) e r1, bigStep.evaluate ck env s e r1
    → (∀ (s' : semanticPrimitives.state φ), r1 = (s', semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error))
    ∧ (ck ↔ True) → s'.clock = 0))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) es r1, bigStep.evaluate_list ck env s es r1
    → (∀ (s' : semanticPrimitives.state φ), r1 = (s', semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error))
    ∧ (ck ↔ True) → s'.clock = 0))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) v pes err_v r1, bigStep.evaluate_match ck env s v pes err_v r1
    → (∀ (s' : semanticPrimitives.state φ), r1 = (s', semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error))
    ∧ (ck ↔ True) → s'.clock = 0)) := by
  let P := fun {α : Type} (r : semanticPrimitives.state φ × semanticPrimitives.result α semanticPrimitives.v) => r.2 = semanticPrimitives.Rerr (.Rabort .Rtimeout_error) → r.1.clock = 0
  repeat' apply And.intro
  all_goals first | (rintro ck env st v ps err _ h u ⟨rfl,hck⟩) | (rintro ck env st e _ h u ⟨rfl,hck⟩)
  all_goals
    have he := propext hck
    subst ck
    first
    | guard_hyp h : bigStep.evaluate_list _ _ _ _ _
      suffices hh : @P (List semanticPrimitives.v) (u,semanticPrimitives.Rerr (.Rabort .Rtimeout_error)) from hh rfl
    | suffices hh : @P semanticPrimitives.v (u,semanticPrimitives.Rerr (.Rabort .Rtimeout_error)) from hh rfl
  all_goals
    first
    | apply bigStep.evaluate.rec (motive_1 := fun _ st _ r _ => P r) (motive_2 := fun _ st _ r _ => P r) (motive_3 := fun _ st _ _ _ r _ => P r) (t := h)
    | apply bigStep.evaluate_list.rec (motive_1 := fun _ st _ r _ => P r) (motive_2 := fun _ st _ r _ => P r) (motive_3 := fun _ st _ _ _ r _ => P r) (t := h)
    | apply bigStep.evaluate_match.rec (motive_1 := fun _ st _ r _ => P r) (motive_2 := fun _ st _ r _ => P r) (motive_3 := fun _ st _ _ _ r _ => P r) (t := h)
  all_goals intros <;> simp_all [P] <;> grind [semanticPrimitivesProps.do_app_not_timeout]

/- HOL4: !s env e.
    (!r. ¬evaluate F env s e r) =
    (∀c. ?s'. evaluate T env (s with clock := c) e (s',Rerr (Rabort Rtimeout_error)) ∧ s'.clock = 0) -/
theorem big_clocked_unclocked_equiv_timeout {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) env e, (∀ r, ¬ bigStep.evaluate False env s e r)
    ↔ (∀ c, ∃ (s' : semanticPrimitives.state φ), bigStep.evaluate True env { s with clock := c } e (s', semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error))
    ∧ s'.clock = 0) := by
  intro s env e
  constructor
  · intro hu c
    obtain ⟨u,r,h⟩ := big_clocked_total {s with clock := c} env e
    by_cases hr : r = semanticPrimitives.Rerr (.Rabort .Rtimeout_error)
    · subst r
      exact ⟨u,h,big_clocked_timeout_0.1 _ _ _ _ _ h u ⟨rfl,Iff.rfl⟩⟩
    · exact False.elim (hu _ (big_unclocked_ignore.1 _ _ _ _ _ h s.clock u r ⟨rfl,hr⟩))
  · rintro ht ⟨u,r⟩ hu
    obtain ⟨c, hc, hn, _⟩ := (big_clocked_unclocked_equiv _ _ _ _ _).mp hu
    obtain ⟨_, h, _⟩ := ht c
    exact hn (congrArg Prod.snd (determ.big_exp_determ.1 _ _ _ _ _ hc _ h))

/- HOL4: (∀ck env ^s e r1.
     evaluate ck env s e r1 ⇒
     !count count' s' r'.
       (s.clock = count+extra) ∧
       (r1 = (s',r')) ∧
       s'.clock = count' + extra ∧
       (ck = T) ⇒
       evaluate T env (s with clock := count) e (s' with clock := count',r')) ∧
  (∀ck env ^s es r1.
     evaluate_list ck env s es r1 ⇒
     !count count' s' r'.
       (s.clock = count+extra) ∧
       (r1 = (s',r')) ∧
       s'.clock = count' + extra ∧
       (ck = T) ⇒
       evaluate_list T env (s with clock := count) es (s' with clock := count',r')) ∧
  (∀ck env ^s v pes err_v r1.
     evaluate_match ck env s v pes err_v r1 ⇒
     !count count' s' r'.
       (s.clock = count+extra) ∧
       (r1 = (s',r')) ∧
       s'.clock = count' + extra ∧
       (ck = T) ⇒
       evaluate_match T env (s with clock := count) v pes err_v (s' with clock := count',r')) -/
theorem sub_from_counter {φ : Type} :
    ∀ extra, (∀ ck env (s : semanticPrimitives.state φ) e r1, bigStep.evaluate ck env s e r1
    → (∀ count count' (s' : semanticPrimitives.state φ) r', s.clock = count + extra ∧ r1 = (s', r')
    ∧ s'.clock = count' + extra ∧ (ck ↔ True)
    → bigStep.evaluate True env { s with clock := count } e ({ s' with clock := count' }, r')))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) es r1, bigStep.evaluate_list ck env s es r1
    → (∀ count count' (s' : semanticPrimitives.state φ) r', s.clock = count + extra ∧ r1 = (s', r')
    ∧ s'.clock = count' + extra ∧ (ck ↔ True)
    → bigStep.evaluate_list True env { s with clock := count } es ({ s' with clock := count' }, r')))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) v pes err_v r1, bigStep.evaluate_match ck env s v pes err_v r1
    → (∀ count count' (s' : semanticPrimitives.state φ) r', s.clock = count + extra ∧ r1 = (s', r')
    ∧ s'.clock = count' + extra ∧ (ck ↔ True)
    → bigStep.evaluate_match True env { s with clock := count } v pes err_v ({ s' with clock := count' }, r'))) := by
  intro extra
  have H {α : Type} (E : Prop → semanticPrimitives.state φ → semanticPrimitives.state φ × semanticPrimitives.result α semanticPrimitives.v → Prop)
      (det : ∀ s u v, E True s u → E True s v → u = v)
      (timeout : ∀ s u, E True s (u,.Rerr (.Rabort .Rtimeout_error)) → u.clock = 0)
      (unclk : ∀ s u r, E True s (u,r) → r ≠ .Rerr (.Rabort .Rtimeout_error) →
        E False {s with clock := 0} ({u with clock := 0},r))
      (zero : ∀ s u r, E False s (u,r) → ∃ n, E True {s with clock := n} ({u with clock := 0},r))
      (add : ∀ s u r n, E True s (u,r) → r ≠ .Rerr (.Rabort .Rtimeout_error) →
        E True {s with clock := s.clock+n} ({u with clock := u.clock+n},r))
      (s u r a b) (hs : s.clock = a+extra) (hu : u.clock = b+extra) (h : E True s (u,r)) :
      E True {s with clock := a} ({u with clock := b},r) := by
    by_cases hn : r = .Rerr (.Rabort .Rtimeout_error)
    · subst r
      have hz := timeout _ _ h
      have ha : a = s.clock := by omega
      have hb : b = u.clock := by omega
      simpa [ha,hb] using h
    · obtain ⟨m,hz⟩ := zero _ _ _ (unclk _ _ _ h hn)
      have hz' : E True {s with clock := m} ({u with clock := 0},r) := hz
      have h₁ := add _ _ _ s.clock hz' hn
      have h₂ := add _ _ _ m h hn
      have hr := det _ _ _ h₂ (by simpa [Nat.add_comm] using h₁)
      have he := congrArg (fun (z : semanticPrimitives.state φ × semanticPrimitives.result α semanticPrimitives.v) => z.1.clock) hr
      change u.clock + m = s.clock at he
      have eq : m+b = a := by omega
      simpa [eq] using add _ _ _ b hz' hn
  refine ⟨?_,?_,?_⟩
  · rintro ck env s e _ h a b u r ⟨hs,rfl,hu,hck⟩
    have hc := propext hck
    subst ck
    refine H (fun k s r => bigStep.evaluate k env s e r) ?_ ?_ ?_ ?_ ?_ s u r a b hs hu h
    · exact fun s u v h₁ h₂ => determ.big_exp_determ.1 _ _ _ _ _ h₁ _ h₂
    · exact fun s u ht => big_clocked_timeout_0.1 _ _ _ _ _ ht u ⟨rfl,Iff.rfl⟩
    · exact fun s u r h hn => big_unclocked_ignore.1 _ _ _ _ _ h 0 u r ⟨rfl,hn⟩
    · exact fun s u r h => add_clock.1 _ _ _ _ _ h u r ⟨rfl,rfl⟩
    · exact fun s u r n h hn => add_to_counter.1 _ _ _ _ _ h u r n ⟨rfl,hn,Iff.rfl⟩
  · rintro ck env s e _ h a b u r ⟨hs,rfl,hu,hck⟩
    have hc := propext hck
    subst ck
    refine H (fun k s r => bigStep.evaluate_list k env s e r) ?_ ?_ ?_ ?_ ?_ s u r a b hs hu h
    · exact fun s u v h₁ h₂ => determ.big_exp_determ.2.1 _ _ _ _ _ h₁ _ h₂
    · exact fun s u ht => big_clocked_timeout_0.2.1 _ _ _ _ _ ht u ⟨rfl,Iff.rfl⟩
    · exact fun s u r h hn => big_unclocked_ignore.2.1 _ _ _ _ _ h 0 u r ⟨rfl,hn⟩
    · exact fun s u r h => add_clock.2.1 _ _ _ _ _ h u r ⟨rfl,rfl⟩
    · exact fun s u r n h hn => add_to_counter.2.1 _ _ _ _ _ h u r n ⟨rfl,hn,Iff.rfl⟩
  · rintro ck env s v ps err _ h a b u r ⟨hs,rfl,hu,hck⟩
    have hc := propext hck
    subst ck
    refine H (fun k s r => bigStep.evaluate_match k env s v ps err r) ?_ ?_ ?_ ?_ ?_ s u r a b hs hu h
    · exact fun s u v h₁ h₂ => determ.big_exp_determ.2.2 _ _ _ _ _ _ _ h₁ _ h₂
    · exact fun s u ht => big_clocked_timeout_0.2.2 _ _ _ _ _ _ _ ht u ⟨rfl,Iff.rfl⟩
    · exact fun s u r h hn => big_unclocked_ignore.2.2 _ _ _ _ _ _ _ h 0 u r ⟨rfl,hn⟩
    · exact fun s u r h => add_clock.2.2 _ _ _ _ _ _ _ h u r ⟨rfl,rfl⟩
    · exact fun s u r n h hn => add_to_counter.2.2 _ _ _ _ _ _ _ h u r n ⟨rfl,hn,Iff.rfl⟩

/- HOL4: !s env e s' r'.
    evaluate T env s e (s',r')
    ⇒
    evaluate T env (s with clock := s.clock - s'.clock) e (s' with clock := 0, r') -/
theorem clocked_min_counter {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) env e (s' : semanticPrimitives.state φ) r', bigStep.evaluate True env s e (s', r')
    → bigStep.evaluate True env { s with clock := s.clock - s'.clock } e ({ s' with clock := 0 }, r') := by
  intro s env e u r h
  have hm := clock_monotone.1 _ _ _ _ _ h u r ⟨rfl,rfl⟩
  exact (sub_from_counter u.clock).1 _ _ _ _ _ h _ _ u r ⟨by omega,rfl,by omega,Iff.rfl⟩

/- HOL4: ∀s env e s' r'.
    evaluate_list T env s e (s',r')
  ⇒ evaluate_list T env (s with clock := s.clock - s'.clock) e (s' with clock := 0, r') -/
theorem clocked_min_counter_list {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) env e (s' : semanticPrimitives.state φ) r', bigStep.evaluate_list True env s e (s', r')
    → bigStep.evaluate_list True env { s with clock := s.clock - s'.clock } e ({ s' with clock := 0 }, r') := by
  intro s env e u r h
  have hm := clock_monotone.2.1 _ _ _ _ _ h u r ⟨rfl,rfl⟩
  exact (sub_from_counter u.clock).2.1 _ _ _ _ _ h _ _ u r ⟨by omega,rfl,by omega,Iff.rfl⟩

/- HOL4: evaluate T env s e (s',r) ∧
  r ≠ Rerr (Rabort Rtimeout_error) ⇒
  evaluate F env s e (s' with clock := s.clock, r) -/
theorem big_clocked_to_unclocked {φ : Type} :
    ∀ env (s : semanticPrimitives.state φ) e (s' : semanticPrimitives.state φ) r, bigStep.evaluate True env s e (s', r)
    ∧ r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → bigStep.evaluate False env s e ({ s' with clock := s.clock }, r) := by
  rintro env s e u r ⟨h,hn⟩
  exact big_unclocked_ignore.1 _ _ _ _ _ h s.clock u r ⟨rfl,hn⟩

/- HOL4: ∀env s e r.
  evaluate_list T env s e r ∧
  SND r ≠ Rerr (Rabort Rtimeout_error) ⇒
  evaluate_list F env s e (FST r with clock := s.clock, SND r) -/
theorem big_clocked_to_unclocked_list {φ : Type} :
    ∀ env (s : semanticPrimitives.state φ) e r, bigStep.evaluate_list True env s e r
    ∧ Prod.snd r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → bigStep.evaluate_list False env s e ({ Prod.fst r with clock := s.clock }, Prod.snd r) := by
  rintro env s es ⟨u,r⟩ ⟨h,hn⟩
  exact big_unclocked_ignore.2.1 _ _ _ _ _ h s.clock u r ⟨rfl,hn⟩

/- HOL4: (∀ck env (st:'ffi semanticPrimitives$state) d res.
    evaluate_dec ck env st d res ⇒ ck ∧
    SND res ≠ Rerr (Rabort Rtimeout_error)
  ⇒ ∀c. evaluate_dec F env (st with clock := c) d
          (FST res with clock := c, SND res)) ∧
  (∀ck env (st:'ffi semanticPrimitives$state) ds res.
    evaluate_decs ck env st ds res ⇒ ck ∧
    SND res ≠ Rerr (Rabort Rtimeout_error)
  ⇒ ∀c. evaluate_decs F env (st with clock := c) ds
          (FST res with clock := c, SND res)) -/
end bigClock

namespace Aux.M3PartB
open semanticPrimitives bigStep

theorem decReplay {φ : Type} {ck ck' : Prop} (f : Nat → Nat) (ok : Nat → Prop)
    (back : ∀ env (s : state φ) ds r, evaluate_decs ck env s ds r → ok r.1.clock → ok s.clock)
    (liftE : ∀ env (s : state φ) e u r, evaluate ck env s e (u,r) → ok u.clock → r ≠ .Rerr (.Rabort .Rtimeout_error) →
      evaluate ck' env {s with clock := f s.clock} e ({u with clock := f u.clock},r)) :
    (∀ env (s : state φ) d r, evaluate_dec ck env s d r → ok r.1.clock → r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
      evaluate_dec ck' env {s with clock := f s.clock} d ({r.1 with clock := f r.1.clock},r.2)) ∧
    (∀ env (s : state φ) ds r, evaluate_decs ck env s ds r → ok r.1.clock → r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
      evaluate_decs ck' env {s with clock := f s.clock} ds ({r.1 with clock := f r.1.clock},r.2)) := by
  let D := fun env (s : state φ) d (r : state φ × result (sem_env v) v) => ok r.1.clock → r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
    evaluate_dec ck' env {s with clock := f s.clock} d ({r.1 with clock := f r.1.clock},r.2)
  let L := fun env (s : state φ) ds (r : state φ × result (sem_env v) v) => ok r.1.clock → r.2 ≠ .Rerr (.Rabort .Rtimeout_error) →
    evaluate_decs ck' env {s with clock := f s.clock} ds ({r.1 with clock := f r.1.clock},r.2)
  constructor <;> intro env st d r h
  all_goals first
    | apply evaluate_dec.rec (motive_1 := fun env s d r _ => D env s d r) (motive_2 := fun env s ds r _ => L env s ds r) (t := h)
    | apply evaluate_decs.rec (motive_1 := fun env s d r _ => D env s d r) (motive_2 := fun env s ds r _ => L env s ds r) (t := h)
  all_goals intros
  all_goals simp only [D,L,Prod.fst,Prod.snd] at *
  all_goals intro hok hn
  all_goals first
    | apply evaluate_dec.letVal <;> solve_by_elim [liftE]
    | apply evaluate_dec.letNoMatch <;> solve_by_elim [liftE]
    | apply evaluate_dec.letTypeError <;> solve_by_elim [liftE]
    | apply evaluate_dec.letBad <;> solve_by_elim [liftE]
    | apply evaluate_dec.letErr <;> solve_by_elim [liftE]
    | apply evaluate_dec.letrec <;> solve_by_elim [liftE]
    | apply evaluate_dec.letrecBad <;> solve_by_elim [liftE]
    | apply evaluate_dec.typeDecl <;> solve_by_elim [liftE]
    | apply evaluate_dec.typeBad <;> solve_by_elim [liftE]
    | apply evaluate_dec.envDecl <;> solve_by_elim [liftE]
    | apply evaluate_dec.envBad <;> solve_by_elim [liftE]
    | apply evaluate_dec.typeAbbrev <;> solve_by_elim [liftE]
    | apply evaluate_dec.exn <;> solve_by_elim [liftE]
    | apply evaluate_dec.opened <;> solve_by_elim [liftE]
    | apply evaluate_dec.openMissing <;> solve_by_elim [liftE]
    | apply evaluate_dec.modVal <;> solve_by_elim [liftE]
    | apply evaluate_dec.modErr <;> solve_by_elim [liftE]
    | apply evaluate_dec.localVal <;> solve_by_elim [liftE]
    | apply evaluate_dec.localErr <;> solve_by_elim [liftE]
    | apply evaluate_decs.nil <;> solve_by_elim [liftE]
    | apply evaluate_decs.headError <;> solve_by_elim [liftE]
    | apply evaluate_decs.cons <;> solve_by_elim [liftE]
    | skip
  all_goals try solve | apply evaluate_dec.letVal <;> first | assumption | (apply liftE <;> first | assumption | simp)
  all_goals try solve | apply evaluate_dec.letNoMatch <;> first | assumption | (apply liftE <;> first | assumption | simp)
  all_goals try solve | apply evaluate_dec.letTypeError <;> first | assumption | (apply liftE <;> first | assumption | simp)
  all_goals try solve | apply evaluate_dec.letErr <;> first | assumption | (apply liftE <;> first | assumption | simpa using hn)
  all_goals first
    | (rename_i ih; exact evaluate_dec.modVal (ih hok (by simp)))
    | (rename_i ih₁ ih₂; exact evaluate_dec.localVal (ih₁ (back _ _ _ _ (by assumption) hok) (by simp)) (ih₂ hok hn))
    | (rename_i ih₁ ih₂; exact evaluate_decs.cons (ih₁ (back _ _ _ _ (by assumption) hok) (by simp)) (ih₂ hok (by rintro rfl; exact hn rfl)))

end Aux.M3PartB

namespace bigClock

theorem evaluate_decs_clocked_to_unclocked_lemma {φ : Type} :
    (∀ ck env (st : semanticPrimitives.state φ) d res, bigStep.evaluate_dec ck env st d res → ck
    ∧ Prod.snd res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ c, bigStep.evaluate_dec False env { st with clock := c } d ({ Prod.fst res with clock := c }, Prod.snd res)))
    ∧ (∀ ck env (st : semanticPrimitives.state φ) ds res, bigStep.evaluate_decs ck env st ds res → ck
    ∧ Prod.snd res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ c, bigStep.evaluate_decs False env { st with clock := c } ds ({ Prod.fst res with clock := c }, Prod.snd res))) := by
  constructor <;> rintro ck env st d r h ⟨hc,hn⟩ c
  · exact (Aux.M3PartB.decReplay (fun _ => c) (fun _ => True) (by intros; trivial) (fun env st e u r h _ hn => big_unclocked_ignore.1 ck env st e _ h c u r ⟨rfl,hn⟩)).1 env st d r h trivial hn
  · exact (Aux.M3PartB.decReplay (fun _ => c) (fun _ => True) (by intros; trivial) (fun env st e u r h _ hn => big_unclocked_ignore.1 ck env st e _ h c u r ⟨rfl,hn⟩)).2 env st d r h trivial hn

/- HOL4: (∀env st d p_1 p_2.
     evaluate_dec T env st d (p_1,p_2) ∧ p_2 ≠ Rerr (Rabort Rtimeout_error) ⇒
     ∀c. evaluate_dec F env (st with clock := c) d (p_1 with clock := c,p_2)) ∧
  ∀env st ds p_1 p_2.
    evaluate_decs T env st ds (p_1,p_2) ∧ p_2 ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀c. evaluate_decs F env (st with clock := c) ds (p_1 with clock := c,p_2) -/
theorem evaluate_decs_clocked_to_unclocked {φ : Type} :
    (∀ env (st : semanticPrimitives.state φ) d p_1 p_2, bigStep.evaluate_dec True env st d (p_1, p_2)
    ∧ p_2 ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ c, bigStep.evaluate_dec False env { st with clock := c } d ({ p_1 with clock := c }, p_2)))
    ∧ (∀ env (st : semanticPrimitives.state φ) ds p_1 p_2, bigStep.evaluate_decs True env st ds (p_1, p_2)
    ∧ p_2 ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ c, bigStep.evaluate_decs False env { st with clock := c } ds ({ p_1 with clock := c }, p_2))) := by
  constructor
  · rintro env st d s' r ⟨h,hn⟩
    exact evaluate_decs_clocked_to_unclocked_lemma.1 _ _ _ _ _ h ⟨trivial,hn⟩
  · rintro env st d s' r ⟨h,hn⟩
    exact evaluate_decs_clocked_to_unclocked_lemma.2 _ _ _ _ _ h ⟨trivial,hn⟩

/- HOL4: (∀ck env (st:'ffi semanticPrimitives$state) d res.
    evaluate_dec ck env st d res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error)
  ⇒ ∀extra. evaluate_dec T env (st with clock := st.clock + extra) d
          (FST res with clock := (FST res).clock + extra, SND res)) ∧
  (∀ck env (st:'ffi semanticPrimitives$state) ds res.
    evaluate_decs ck env st ds res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error)
  ⇒ ∀extra. evaluate_decs T env (st with clock := st.clock + extra) ds
          (FST res with clock := (FST res).clock + extra, SND res)) -/
theorem evaluate_decs_add_to_clock_lemma {φ : Type} :
    (∀ ck env (st : semanticPrimitives.state φ) d res, bigStep.evaluate_dec ck env st d res → ck
    ∧ Prod.snd res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ extra, bigStep.evaluate_dec True env { st with clock := st.clock + extra } d ({ Prod.fst res with clock := (Prod.fst res).clock + extra }, Prod.snd res)))
    ∧ (∀ ck env (st : semanticPrimitives.state φ) ds res, bigStep.evaluate_decs ck env st ds res → ck
    ∧ Prod.snd res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ extra, bigStep.evaluate_decs True env { st with clock := st.clock + extra } ds ({ Prod.fst res with clock := (Prod.fst res).clock + extra }, Prod.snd res))) := by
  constructor <;> rintro ck env st d r h ⟨hc,hn⟩ c
  · exact (Aux.M3PartB.decReplay (fun n => n + c) (fun _ => True) (by intros; trivial) (fun env st e u r h _ hn => add_to_counter.1 ck env st e _ h u r c ⟨rfl,hn,iff_true_intro hc⟩)).1 env st d r h trivial hn
  · exact (Aux.M3PartB.decReplay (fun n => n + c) (fun _ => True) (by intros; trivial) (fun env st e u r h _ hn => add_to_counter.1 ck env st e _ h u r c ⟨rfl,hn,iff_true_intro hc⟩)).2 env st d r h trivial hn

/- HOL4: (∀env st d p_1 p_2.
     evaluate_dec T env st d (p_1,p_2) ∧ p_2 ≠ Rerr (Rabort Rtimeout_error) ⇒
     ∀extra. evaluate_dec T env (st with clock := st.clock + extra) d (p_1 with clock := p_1.clock + extra,p_2)) ∧
  ∀env st ds p_1 p_2.
    evaluate_decs T env st ds (p_1,p_2) ∧ p_2 ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀extra. evaluate_decs T env (st with clock := st.clock + extra) ds (p_1 with clock := p_1.clock + extra,p_2) -/
theorem evaluate_decs_add_to_clock {φ : Type} :
    (∀ env (st : semanticPrimitives.state φ) d p_1 p_2, bigStep.evaluate_dec True env st d (p_1, p_2)
    ∧ p_2 ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ extra, bigStep.evaluate_dec True env { st with clock := st.clock + extra } d ({ p_1 with clock := p_1.clock + extra }, p_2)))
    ∧ (∀ env (st : semanticPrimitives.state φ) ds p_1 p_2, bigStep.evaluate_decs True env st ds (p_1, p_2)
    ∧ p_2 ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ extra, bigStep.evaluate_decs True env { st with clock := st.clock + extra } ds ({ p_1 with clock := p_1.clock + extra }, p_2))) := by
  constructor
  · rintro env st d s' r ⟨h,hn⟩
    exact evaluate_decs_add_to_clock_lemma.1 _ _ _ _ _ h ⟨trivial,hn⟩
  · rintro env st d s' r ⟨h,hn⟩
    exact evaluate_decs_add_to_clock_lemma.2 _ _ _ _ _ h ⟨trivial,hn⟩

/- HOL4: (∀ck env (st:'ffi semanticPrimitives$state) d res.
    evaluate_dec ck env st d res ⇒ ck ⇒ (FST res).clock ≤ st.clock) ∧
  (∀ck env (st:'ffi semanticPrimitives$state) ds res.
    evaluate_decs ck env st ds res ⇒ ck ⇒ (FST res).clock ≤ st.clock) -/
theorem evaluate_decs_clock_mono_lemma {φ : Type} :
    (∀ ck env (st : semanticPrimitives.state φ) d res, bigStep.evaluate_dec ck env st d res → ck
    → (Prod.fst res).clock ≤ st.clock)
    ∧ (∀ ck env (st : semanticPrimitives.state φ) ds res, bigStep.evaluate_decs ck env st ds res → ck
    → (Prod.fst res).clock ≤ st.clock) := by
  let P := fun {α : Type} (s : semanticPrimitives.state φ) (r : semanticPrimitives.state φ × semanticPrimitives.result α semanticPrimitives.v) => r.1.clock ≤ s.clock
  constructor <;> intro ck env st d r h hc <;> have he := propext (iff_true_intro hc) <;> subst ck <;> change P st r
  all_goals
    first
    | apply bigStep.evaluate_dec.rec (motive_1 := fun _ st _ r _ => P st r) (motive_2 := fun _ st _ r _ => P st r) (t := h)
    | apply bigStep.evaluate_decs.rec (motive_1 := fun _ st _ r _ => P st r) (motive_2 := fun _ st _ r _ => P st r) (t := h)
  all_goals intros <;> simp_all [P] <;> first | omega | (have hm := clock_monotone.1 _ _ _ _ _ (by assumption) _ _ ⟨rfl,rfl⟩; exact hm)

/- HOL4: (∀env st d p_1 p_2. evaluate_dec T env st d (p_1,p_2) ⇒ p_1.clock ≤ st.clock) ∧
  ∀env st ds p_1 p_2. evaluate_decs T env st ds (p_1,p_2) ⇒ p_1.clock ≤ st.clock -/
theorem evaluate_decs_clock_mono {φ : Type} :
    (∀ env (st : semanticPrimitives.state φ) d p_1 p_2, bigStep.evaluate_dec True env st d (p_1, p_2)
    → p_1.clock ≤ st.clock)
    ∧ (∀ env (st : semanticPrimitives.state φ) ds p_1 p_2, bigStep.evaluate_decs True env st ds (p_1, p_2)
    → p_1.clock ≤ st.clock) := by
  constructor
  · intro env st d u r h
    exact evaluate_decs_clock_mono_lemma.1 _ _ _ _ _ h trivial
  · intro env st d u r h
    exact evaluate_decs_clock_mono_lemma.2 _ _ _ _ _ h trivial

/- HOL4: (∀ck env (st:'ffi semanticPrimitives$state) d res.
    evaluate_dec ck env st d res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀c. c ≤ st.clock ∧ c ≤ (FST res).clock
  ⇒ evaluate_dec T env (st with clock := st.clock - c) d
          (FST res with clock := (FST res).clock - c, SND res)) ∧
  (∀ck env (st:'ffi semanticPrimitives$state) ds res.
    evaluate_decs ck env st ds res ⇒ ck ∧ SND res ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀c. c ≤ st.clock ∧ c ≤ (FST res).clock
  ⇒ evaluate_decs T env (st with clock := st.clock - c) ds
          (FST res with clock := (FST res).clock - c, SND res)) -/
theorem evaluate_decs_min_clock_lemma {φ : Type} :
    (∀ ck env (st : semanticPrimitives.state φ) d res, bigStep.evaluate_dec ck env st d res → ck
    ∧ Prod.snd res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ c, c ≤ st.clock ∧ c ≤ (Prod.fst res).clock
    → bigStep.evaluate_dec True env { st with clock := st.clock - c } d ({ Prod.fst res with clock := (Prod.fst res).clock - c }, Prod.snd res)))
    ∧ (∀ ck env (st : semanticPrimitives.state φ) ds res, bigStep.evaluate_decs ck env st ds res → ck
    ∧ Prod.snd res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → (∀ c, c ≤ st.clock ∧ c ≤ (Prod.fst res).clock
    → bigStep.evaluate_decs True env { st with clock := st.clock - c } ds ({ Prod.fst res with clock := (Prod.fst res).clock - c }, Prod.snd res))) := by
  have H (c : Nat) := Aux.M3PartB.decReplay (φ := φ) (ck := True) (ck' := True)
    (fun n => n - c) (fun n => c ≤ n)
    (fun env s ds r h hc => Nat.le_trans hc (evaluate_decs_clock_mono_lemma.2 _ _ _ _ _ h trivial))
    (by
      intro env st e u r h hu _
      have hm := clock_monotone.1 _ _ _ _ _ h _ _ ⟨rfl,rfl⟩
      exact (sub_from_counter c).1 _ _ _ _ _ h _ _ u r ⟨(Nat.sub_add_cancel (Nat.le_trans hu hm)).symm,rfl,(Nat.sub_add_cancel hu).symm,Iff.rfl⟩)
  constructor <;> rintro ck env st d r h ⟨hc,hn⟩ c ⟨_,hu⟩ <;> have he := propext (iff_true_intro hc) <;> subst ck
  · exact (H c).1 _ _ _ _ h hu hn
  · exact (H c).2 _ _ _ _ h hu hn

/- HOL4: (∀ck env (st:'ffi semanticPrimitives$state) d st' res.
    evaluate_dec T env st d (st', res) ∧
    res ≠ Rerr (Rabort Rtimeout_error)
  ⇒ evaluate_dec T env (st with clock := st.clock - st'.clock) d
      (st' with clock := 0, res)) ∧
  (∀ck env (st:'ffi semanticPrimitives$state) ds st' res.
    evaluate_decs T env st ds (st', res) ∧
    res ≠ Rerr (Rabort Rtimeout_error)
  ⇒ evaluate_decs T env (st with clock := st.clock - st'.clock) ds
      (st' with clock := 0, res)) -/
theorem evaluate_decs_min_clock {α β φ : Type} :
    (∀ (ck : α) env (st : semanticPrimitives.state φ) d st' res, bigStep.evaluate_dec True env st d (st', res)
    ∧ res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → bigStep.evaluate_dec True env { st with clock := st.clock - st'.clock } d ({ st' with clock := 0 }, res))
    ∧ (∀ (ck : β) env (st : semanticPrimitives.state φ) ds st' res, bigStep.evaluate_decs True env st ds (st', res)
    ∧ res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)
    → bigStep.evaluate_decs True env { st with clock := st.clock - st'.clock } ds ({ st' with clock := 0 }, res)) := by
  constructor
  · rintro _ env st d u r ⟨h,hn⟩
    have hm := evaluate_decs_clock_mono.1 _ _ _ _ _ h
    simpa using evaluate_decs_min_clock_lemma.1 _ _ _ _ _ h ⟨trivial,hn⟩ u.clock ⟨hm,Nat.le_refl _⟩
  · rintro _ env st d u r ⟨h,hn⟩
    have hm := evaluate_decs_clock_mono.2 _ _ _ _ _ h
    simpa using evaluate_decs_min_clock_lemma.2 _ _ _ _ _ h ⟨trivial,hn⟩ u.clock ⟨hm,Nat.le_refl _⟩

/- HOL4: (∀ck env (st:'ffi semanticPrimitives$state) d res.
    evaluate_dec ck env st d res ⇒ ¬ck
  ⇒ ∃c c'. evaluate_dec T env (st with clock := c) d
          (FST res with clock := c', SND res)) ∧
  (∀ck env (st:'ffi semanticPrimitives$state) ds res.
    evaluate_decs ck env st ds res ⇒ ¬ck
  ⇒ ∃c c'. evaluate_decs T env (st with clock := c) ds
          (FST res with clock := c', SND res)) -/
theorem evaluate_decs_unclocked_to_clocked_lemma {φ : Type} :
    (∀ ck env (st : semanticPrimitives.state φ) d res, bigStep.evaluate_dec ck env st d res → ¬ ck
    → (∃ c c', bigStep.evaluate_dec True env { st with clock := c } d ({ Prod.fst res with clock := c' }, Prod.snd res)))
    ∧ (∀ ck env (st : semanticPrimitives.state φ) ds res, bigStep.evaluate_decs ck env st ds res → ¬ ck
    → (∃ c c', bigStep.evaluate_decs True env { st with clock := c } ds ({ Prod.fst res with clock := c' }, Prod.snd res))) := by
  have expr env (s : semanticPrimitives.state φ) e u r (h : bigStep.evaluate False env s e (u,r)) (c : Nat) :
      ∃ n, bigStep.evaluate True env {s with clock := n} e ({u with clock := c},r) := by
    obtain ⟨n,he⟩ := add_clock.1 _ _ _ _ _ h u r ⟨rfl,rfl⟩
    have hn := (big_unclocked_unchanged.1 _ _ _ _ _ h rfl).1
    exact ⟨n+c,by simpa using add_to_counter.1 _ _ _ _ _ he _ _ c ⟨rfl,hn,Iff.rfl⟩⟩
  let D := fun env (s : semanticPrimitives.state φ) d (r : semanticPrimitives.state φ × semanticPrimitives.result (semanticPrimitives.sem_env semanticPrimitives.v) semanticPrimitives.v) =>
    ∀ c, ∃ n, bigStep.evaluate_dec True env {s with clock := n} d ({r.1 with clock := c},r.2)
  let L := fun env (s : semanticPrimitives.state φ) ds (r : semanticPrimitives.state φ × semanticPrimitives.result (semanticPrimitives.sem_env semanticPrimitives.v) semanticPrimitives.v) =>
    ∀ c, ∃ n, bigStep.evaluate_decs True env {s with clock := n} ds ({r.1 with clock := c},r.2)
  have H : (∀ env st d r, bigStep.evaluate_dec False env st d r → D env st d r) ∧
      (∀ env st ds r, bigStep.evaluate_decs False env st ds r → L env st ds r) := by
    constructor <;> intro env st d r h
    all_goals first
      | apply bigStep.evaluate_dec.rec (motive_1 := fun env s d r _ => D env s d r) (motive_2 := fun env s ds r _ => L env s ds r) (t := h)
      | apply bigStep.evaluate_decs.rec (motive_1 := fun env s d r _ => D env s d r) (motive_2 := fun env s ds r _ => L env s ds r) (t := h)
    all_goals intros
    all_goals simp only [D,L,Prod.fst,Prod.snd] at *
    all_goals intro c
    case left.letVal | right.letVal =>
      rename_i ee hd hc hp
      obtain ⟨n,ev⟩ := expr _ _ _ _ _ ee c
      refine ⟨n,?_⟩; apply bigStep.evaluate_dec.letVal <;> assumption
    case left.letNoMatch | right.letNoMatch =>
      rename_i ee hd hc hp
      obtain ⟨n,ev⟩ := expr _ _ _ _ _ ee c
      refine ⟨n,?_⟩; apply bigStep.evaluate_dec.letNoMatch <;> assumption
    case left.letTypeError | right.letTypeError =>
      rename_i ee hd hc hp
      obtain ⟨n,ev⟩ := expr _ _ _ _ _ ee c
      refine ⟨n,?_⟩; apply bigStep.evaluate_dec.letTypeError <;> assumption
    case left.letBad | right.letBad =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.letBad <;> assumption
    case left.letErr | right.letErr =>
      rename_i ee hd hc
      obtain ⟨n,ev⟩ := expr _ _ _ _ _ ee c
      refine ⟨n,?_⟩; apply bigStep.evaluate_dec.letErr <;> assumption
    case left.letrec | right.letrec =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.letrec <;> assumption
    case left.letrecBad | right.letrecBad =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.letrecBad <;> assumption
    case left.typeDecl | right.typeDecl =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.typeDecl <;> assumption
    case left.typeBad | right.typeBad =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.typeBad <;> assumption
    case left.envDecl | right.envDecl =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.envDecl <;> assumption
    case left.envBad | right.envBad =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.envBad <;> assumption
    case left.typeAbbrev | right.typeAbbrev =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.typeAbbrev <;> assumption
    case left.exn | right.exn =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.exn <;> assumption
    case left.opened | right.opened =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.opened <;> assumption
    case left.openMissing | right.openMissing =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_dec.openMissing <;> assumption
    case left.modVal | right.modVal =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      exact ⟨n,bigStep.evaluate_dec.modVal hh⟩
    case left.modErr | right.modErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      exact ⟨n,bigStep.evaluate_dec.modErr hh⟩
    case left.localVal | right.localVal =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ m
      exact ⟨n,bigStep.evaluate_dec.localVal h₁ h₂⟩
    case left.localErr | right.localErr =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      exact ⟨n,bigStep.evaluate_dec.localErr hh⟩
    case left.nil | right.nil =>
      refine ⟨c,?_⟩; apply bigStep.evaluate_decs.nil <;> assumption
    case left.headError | right.headError =>
      rename_i ih
      obtain ⟨n,hh⟩ := ih c
      exact ⟨n,bigStep.evaluate_decs.headError hh⟩
    case left.cons | right.cons =>
      rename_i ih₁ ih₂
      obtain ⟨m,h₂⟩ := ih₂ c
      obtain ⟨n,h₁⟩ := ih₁ m
      exact ⟨n,bigStep.evaluate_decs.cons h₁ h₂⟩
  constructor <;> intro ck env st d r h hn <;> have he := propext (iff_false_intro hn) <;> subst ck
  · obtain ⟨n,h⟩ := H.1 _ _ _ _ h 0; exact ⟨n,0,h⟩
  · obtain ⟨n,h⟩ := H.2 _ _ _ _ h 0; exact ⟨n,0,h⟩

/- HOL4: (∀env st d p_1 p_2.
     evaluate_dec F env st d (p_1,p_2) ⇒ ∃c c'. evaluate_dec T env (st with clock := c) d (p_1 with clock := c',p_2)) ∧
  ∀env st ds p_1 p_2.
    evaluate_decs F env st ds (p_1,p_2) ⇒ ∃c c'. evaluate_decs T env (st with clock := c) ds (p_1 with clock := c',p_2) -/
theorem evaluate_decs_unclocked_to_clocked {φ : Type} :
    (∀ env (st : semanticPrimitives.state φ) d p_1 p_2, bigStep.evaluate_dec False env st d (p_1, p_2)
    → (∃ c c', bigStep.evaluate_dec True env { st with clock := c } d ({ p_1 with clock := c' }, p_2)))
    ∧ (∀ env (st : semanticPrimitives.state φ) ds p_1 p_2, bigStep.evaluate_decs False env st ds (p_1, p_2)
    → (∃ c c', bigStep.evaluate_decs True env { st with clock := c } ds ({ p_1 with clock := c' }, p_2))) := by
  constructor
  · intro env st d u r h
    exact evaluate_decs_unclocked_to_clocked_lemma.1 _ _ _ _ _ h id
  · intro env st d u r h
    exact evaluate_decs_unclocked_to_clocked_lemma.2 _ _ _ _ _ h id

/- HOL4: WF $ ($< : num -> num -> bool) LEX measure dec_size -/
theorem wf_dec_lem :
    HOL.WF (HOL.LEX (fun (m n : Nat) => m < n) (HOL.measure ast.dec_size)) := by
  exact Aux.M3PartB.lexWF _

/- HOL4: ∀P. (∀x. (∀y. (($< :num -> num -> bool) LEX measure dec_size) y x ⇒ P y) ⇒ P x) ⇒ ∀x. P x -/
theorem dec_ind :
    ∀ (P : Nat × ast.dec → Prop), (∀ x, (∀ y, HOL.LEX (fun (m n : Nat) => m < n) (HOL.measure ast.dec_size) y x
    → P y) → P x) → (∀ x, P x) := by
  exact Aux.M3PartB.lexInd _

/- HOL4: ∀ds env ^s clk.
    (∀clk' d env ^s. clk' < clk ⇒
      ∃s' r. evaluate_dec T env (s with clock := clk') d (s', r)) ∧
    (∀d env ^s. MEM d ds ⇒
      ∃s' r. evaluate_dec T env (s with clock := clk) d (s', r))
  ⇒ ∃s' r. evaluate_decs T env (s with clock := clk) ds (s',r) -/
theorem evaluate_decs_total_lemma {φ : Type} :
    ∀ ds env (s : semanticPrimitives.state φ) clk, (∀ clk' d env (s : semanticPrimitives.state φ), clk' < clk
    → (∃ (s' : semanticPrimitives.state φ), ∃ r, bigStep.evaluate_dec True env { s with clock := clk' } d (s', r)))
    ∧ (∀ d env (s : semanticPrimitives.state φ), HOL.MEM d ds
    → (∃ (s' : semanticPrimitives.state φ), ∃ r, bigStep.evaluate_dec True env { s with clock := clk } d (s', r)))
    → (∃ (s' : semanticPrimitives.state φ), ∃ r, bigStep.evaluate_decs True env { s with clock := clk } ds (s', r)) := by
  rintro ds env s k ⟨small,member⟩
  have aux (xs : List ast.dec) (hx : ∀ d ∈ xs, d ∈ ds) (env) (u : semanticPrimitives.state φ) (hu : u.clock ≤ k) : ∃ w r, bigStep.evaluate_decs True env u xs (w,r) := by
    induction xs generalizing env u with
    | nil => exact ⟨_,_,.nil⟩
    | cons d xs ih =>
      have hd : ∃ w r, bigStep.evaluate_dec True env u d (w,r) := by
        by_cases he : u.clock = k
        · subst k; exact member d env u (hx d (by simp))
        · exact small u.clock d env u (by omega)
      obtain ⟨w,r,he⟩ := hd
      cases r with
      | Rerr _ => exact ⟨_,_,.headError he⟩
      | Rval v =>
        have hw := evaluate_decs_clock_mono.1 _ _ _ _ _ he
        obtain ⟨z,r,ht⟩ := ih (fun d h => hx d (by simp [h])) (semanticPrimitives.extend_dec_env v env) w (Nat.le_trans hw hu)
        exact ⟨_,_,.cons he ht⟩
  exact aux ds (fun _ h => h) env _ (Nat.le_refl k)

/- HOL4: ∀env st d.  ∃r. evaluate_dec T env st d r -/
theorem big_clocked_dec_total {φ : Type} :
    ∀ env (st : semanticPrimitives.state φ) d, ∃ r, bigStep.evaluate_dec True env st d r := by
  intro env st d
  induction d using ast.dec.rec (motive_2 := fun ds => ∀ env (st : semanticPrimitives.state φ), ∃ r, bigStep.evaluate_decs True env st ds r) generalizing env st with
  | Dlet l p e =>
    by_cases hg : HOL.ALL_DISTINCT (ast.pat_bindings p) ∧ semanticPrimitives.check_exp_constructors env.c e
    · obtain ⟨u,r,he⟩ := big_clocked_total st env e
      cases r with
      | Rerr er => exact ⟨_,.letErr he hg.1 hg.2⟩
      | Rval v =>
        cases hm : semanticPrimitives.pmatch env.c u.refs p v [] with
        | Match _ => exact ⟨_,.letVal he hg.1 hg.2 hm⟩
        | No_match => exact ⟨_,.letNoMatch he hg.1 hg.2 hm⟩
        | Match_type_error => exact ⟨_,.letTypeError he hg.1 hg.2 hm⟩
    · exact ⟨_,.letBad hg⟩
  | Dletrec l fs =>
    by_cases h : HOL.ALL_DISTINCT (fs.map (fun p => p.1)) ∧ HOL.EVERY (fun p => semanticPrimitives.check_exp_constructors env.c p.2.2) fs
    · exact ⟨_,.letrec h.1 h.2⟩
    · exact ⟨_,.letrecBad h⟩
  | Dtype l ds => by_cases h : HOL.EVERY semanticPrimitives.check_dup_ctors ds <;> first | exact ⟨_,.typeDecl h⟩ | exact ⟨_,.typeBad h⟩
  | Dtabbrev => exact ⟨_,.typeAbbrev⟩
  | Dexn => exact ⟨_,.exn⟩
  | Dmod mn ds ih =>
    obtain ⟨⟨u,r⟩,he⟩ := ih env st
    cases r <;> first | exact ⟨_,.modVal he⟩ | exact ⟨_,.modErr he⟩
  | Dlocal ls ds hl hd =>
    obtain ⟨⟨u,r⟩,he⟩ := hl env st
    cases r with
    | Rerr _ => exact ⟨_,.localErr he⟩
    | Rval v => obtain ⟨_,hh⟩ := hd (semanticPrimitives.extend_dec_env v env) u; exact ⟨_,.localVal he hh⟩
  | Denv n =>
    cases h : semanticPrimitives.declare_env st.eval_state env with
    | none => exact ⟨_,.envBad h⟩
    | some p => rcases p with ⟨_,_⟩; exact ⟨_,.envDecl h⟩
  | Dopen l path => cases h : semanticPrimitives.open_dec_env path env <;> first | exact ⟨_,.openMissing h⟩ | exact ⟨_,.opened h⟩
  | nil => exact ⟨_,.nil⟩
  | cons d ds ih it =>
    rename_i env st
    obtain ⟨⟨u,r⟩,he⟩ := ih env st
    cases r with
    | Rerr _ => exact ⟨_,.headError he⟩
    | Rval v => obtain ⟨⟨_,_⟩,hh⟩ := it (semanticPrimitives.extend_dec_env v env) u; exact ⟨_,.cons he hh⟩

/- HOL4: ∀ds env st. ∃r. evaluate_decs T env st ds r -/
theorem big_clocked_decs_total {φ : Type} :
    ∀ ds env (st : semanticPrimitives.state φ), ∃ r, bigStep.evaluate_decs True env st ds r := by
  intro ds
  induction ds with
  | nil => exact fun _ _ => ⟨_,.nil⟩
  | cons d ds ih =>
    intro env st
    obtain ⟨⟨u,r⟩,h⟩ := big_clocked_dec_total env st d
    cases r with
    | Rerr err => exact ⟨_,.headError h⟩
    | Rval newEnv =>
      obtain ⟨⟨_,_⟩,ht⟩ := ih (semanticPrimitives.extend_dec_env newEnv env) u
      exact ⟨_,.cons h ht⟩

/- HOL4: (∀ck env ^s d r.
    evaluate_dec ck env s d r ⇒ ¬ck ⇒ SND r ≠ Rerr (Rabort Rtimeout_error)) ∧
  (∀ck env ^s ds r.
    evaluate_decs ck env s ds r ⇒ ¬ck ⇒ SND r ≠ Rerr (Rabort Rtimeout_error)) -/
theorem big_dec_unclocked_no_timeout {φ : Type} :
    (∀ ck env (s : semanticPrimitives.state φ) d r, bigStep.evaluate_dec ck env s d r → ¬ ck
    → Prod.snd r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error))
    ∧ (∀ ck env (s : semanticPrimitives.state φ) ds r, bigStep.evaluate_decs ck env s ds r → ¬ ck
    → Prod.snd r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error)) := by
  let P := fun (r : semanticPrimitives.state φ × semanticPrimitives.result (semanticPrimitives.sem_env semanticPrimitives.v) semanticPrimitives.v) => r.2 ≠ semanticPrimitives.Rerr (.Rabort .Rtimeout_error)
  constructor <;> intro ck env st d r h hc <;> have he := propext (iff_false_intro hc) <;> subst ck <;> change P r
  all_goals
    first
    | apply bigStep.evaluate_dec.rec (motive_1 := fun _ st _ r _ => P r) (motive_2 := fun _ st _ r _ => P r) (t := h)
    | apply bigStep.evaluate_decs.rec (motive_1 := fun _ st _ r _ => P r) (motive_2 := fun _ st _ r _ => P r) (t := h)
  all_goals intros <;> simp_all [P,semanticPrimitives.combine_dec_result] <;> first | (have hn := (big_unclocked_unchanged.1 _ _ _ _ _ (by assumption) rfl).1; simpa using hn) | grind [cases semanticPrimitives.result]

end bigClock
