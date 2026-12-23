import CakeML.Aux.M8PartC.Steps
/-! A run of the `evalSem` evaluator without an eval state does not depend on the eval state. -/
noncomputable section
namespace Aux.M8PartC
open Classical HOL ast «namespace» ffi evalSem
open semanticPrimitives hiding state do_eval_init do_eval declare_env reset_env_generation
open evaluate (list_result)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
variable {φ : Type}

abbrev typeError {α : Type} : result α v := Rerr (Rabort Rtype_error)

abbrev withEval (es : Option eval_state) (t : state φ) : state φ := { t with eval_state := es }

/-- `y` is the run `x`, which has no eval state, with eval state `es`. -/
def carries {α : Type} (es : Option eval_state) (x y : state φ × result α v) : Prop :=
  x.2 ≠ typeError → x.1.eval_state = none ∧ y = (withEval es x.1, x.2)

theorem carries_leaf {α : Type} (es : Option eval_state) (t : state φ) (r : result α v)
    (h : t.eval_state = none) : carries es (t,r) (withEval es t,r) := fun _ => ⟨h, rfl⟩
theorem carries_bad {α : Type} (es : Option eval_state) (t : state φ) (y : state φ × result α v) :
    carries es (t,typeError) y := fun h => absurd rfl h

theorem carriesBind {α β : Type} {K : state φ × result α v → state φ × result β v}
    {es : Option eval_state} {c : Nat} (ht : ∀ t, K (t,typeError) = (t,typeError))
    (hk : ∀ t r, t.clock ≤ c → t.eval_state = none → carries es (K (t,r)) (K (withEval es t,r))) :
    ∀ x y : state φ × result α v, carries es x y → x.1.clock ≤ c → carries es (K x) (K y) := by
  rintro ⟨t,r⟩ ⟨u,q⟩ h hc
  by_cases hr : r = typeError
  · subst hr; rw [ht]; exact carries_bad _ _ _
  · obtain ⟨hn, e⟩ := h hr
    cases e
    exact hk _ _ hc hn

set_option hygiene false in
macro "carE " s:term:max u:term:max e:term:max xs:term:max h:term:max : tactic => `(tactic| (
  have a__ := $h
  have b__ : (evaluate $s $e $xs).1.clock ≤ ($s).clock := evalClock rfl
  revert a__ b__
  generalize evaluate $s $e $xs = x__
  generalize evaluate $u $e $xs = y__
  revert x__ y__
  refine carriesBind ?_ ?_
  · intro t; rfl))
set_option hygiene false in
macro "carD " s:term:max u:term:max e:term:max xs:term:max h:term:max : tactic => `(tactic| (
  have a__ := $h
  have b__ : (evaluate_decs $s $e $xs).1.clock ≤ ($s).clock := decsClock rfl
  revert a__ b__
  generalize evaluate_decs $s $e $xs = x__
  generalize evaluate_decs $u $e $xs = y__
  revert x__ y__
  refine carriesBind ?_ ?_
  · intro t; rfl))
macro "carleaf" : tactic => `(tactic| first | exact carries_leaf _ _ _ (by assumption) | exact carries_bad _ _ _)

theorem carriesApply (es : Option eval_state) (c : Nat) (o : op) (vs : List v) (t : state φ)
    (hc : t.clock ≤ c) (hn : t.eval_state = none)
    (ie : ∀ (t : state φ) en xs, t.clock < c → t.eval_state = none →
      carries es (evaluate t en xs) (evaluate (withEval es t) en xs)) :
    carries es (applyOp o vs t) (applyOp o vs (withEval es t)) := by
  have call (en e) (h : ¬ t.clock = 0) :
      carries es (evaluate (dec_clock t) en [e]) (evaluate (withEval es (dec_clock t)) en [e]) :=
    ie (dec_clock t) en [e] (by rw [evalSem.Aux.dec_clock_clock]; omega) hn
  unfold applyOp
  split
  · split
    · dsimp only
      split
      · carleaf
      · exact call _ _ (by assumption)
    · carleaf
  split
  · dsimp only
    split <;> try carleaf
    split <;> try carleaf
    rename_i en e _
    split
    · carleaf
    · rename_i h
      rw [show dec_clock (withEval es t) = withEval es (dec_clock t) from rfl]
      carE (dec_clock t) (withEval es (dec_clock t)) en [e] (call en e h)
      rintro t (x | x) _ hn
      · dsimp only; split <;> carleaf
      · carleaf
  split
  · have hr : do_eval_res vs t = (t, typeError) := by
      unfold do_eval_res; rw [hn]; simp [do_eval]
    rw [hn] at *
    simp only [do_eval_init, do_eval_fail, hr]
    exact carries_bad _ _ _
  split
  · dsimp only
    split
    · split
      · carleaf
      · exact fun _ => ⟨hn, rfl⟩
    · carleaf
  · dsimp only
    split
    · carleaf
    · exact fun _ => ⟨hn, rfl⟩

theorem noEval (es : Option eval_state) :
    (∀ (s : state φ) env xs, s.eval_state = none →
      carries es (evaluate s env xs) (evaluate (withEval es s) env xs)) ∧
    (∀ (s : state φ) env x pes err, s.eval_state = none →
      carries es (evaluate_match s env x pes err) (evaluate_match (withEval es s) env x pes err)) ∧
    (∀ (s : state φ) env ds, s.eval_state = none →
      carries es (evaluate_decs s env ds) (evaluate_decs (withEval es s) env ds)) := by
  apply runInd (σ := state φ) state.clock
  case hnil => intro s env hn; rw [evaluate, evaluate]; carleaf
  case hcons =>
    intro s env a b bs ih k hn
    rw [stepCons, stepCons]
    carE s (withEval es s) env [a] (ih hn)
    rintro t (x | e) hc hn
    · dsimp only
      carE t (withEval es t) env (b :: bs) (k t hc hn)
      rintro t (x | e) _ hn <;> carleaf
    · carleaf
  case hhandle =>
    intro s env e pes ih k hn
    rw [stepHandle, stepHandle]
    carE s (withEval es s) env [e] (ih hn)
    rintro t (x | x | a) hc hn
    · carleaf
    · dsimp only
      split
      · exact k _ _ _ hc hn
      · carleaf
    · carleaf
  case happ =>
    intro s env o xs ih ie id hn
    rw [stepApp, stepApp]
    carE s (withEval es s) env (REVERSE xs) (ih hn)
    rintro t (x | a) hc hn
    · exact carriesApply _ _ _ _ _ hc hn ie
    · carleaf
  case hlog =>
    intro s env l a b ih k hn
    rw [stepLog, stepLog]
    carE s (withEval es s) env [a] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only
      split
      · carleaf
      · exact k _ hc hn
      · carleaf
    · carleaf
  case hif =>
    intro s env a b c ih k l hn
    rw [stepIf, stepIf]
    carE s (withEval es s) env [a] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only
      split
      · carleaf
      · rename_i hi
        rcases _root_.Aux.do_if_exp hi with rfl | rfl
        · exact k _ hc hn
        · exact l _ hc hn
    · carleaf
  case hmat =>
    intro s env e pes ih k hn
    rw [stepMat, stepMat]
    carE s (withEval es s) env [e] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only
      split
      · exact k _ _ _ hc hn
      · carleaf
    · carleaf
  case hlet =>
    intro s env xo a b ih k hn
    rw [stepLet, stepLet]
    carE s (withEval es s) env [a] (ih hn)
    rintro t (x | a) hc hn
    · exact k _ _ hc hn
    · carleaf
  case hcon =>
    intro s env cn xs ih hn
    rw [evaluate, evaluate]
    split
    · carE s (withEval es s) env (REVERSE xs) (ih hn)
      rintro t (x | a) hc hn
      · dsimp only; split <;> carleaf
      · carleaf
    · carleaf
  case hraise =>
    intro s env e ih hn
    rw [evaluate, evaluate]
    carE s (withEval es s) env [e] (ih hn)
    rintro t (x | a) hc hn <;> carleaf
  case hassert =>
    intro s env e sa ih hn
    rw [evaluate, evaluate]
    carE s (withEval es s) env [e] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only; split <;> carleaf
    · carleaf
  case hletrec => intro s env funs e ih hn; rw [evaluate, evaluate]; split; exact ih _ hn; carleaf
  case hopen => intro s env p e ih hn; rw [evaluate, evaluate]; split; carleaf; exact ih _ hn
  case htan => intro s env e t ih hn; rw [evaluate, evaluate]; exact ih hn
  case hlan => intro s env e t ih hn; rw [evaluate, evaluate]; exact ih hn
  case mnil => intro s env x err hn; rw [evaluate_match, evaluate_match]; carleaf
  case mcons =>
    intro s env x p e pes err ih k hn
    rw [evaluate_match, evaluate_match]
    split
    · dsimp only
      split
      · exact k hn
      · carleaf
      · exact ih _ hn
    · carleaf
  case dnil => intro s env hn; rw [evaluate_decs, evaluate_decs]; carleaf
  case dcons =>
    intro s env a b ds ih k hn
    rw [stepDecs, stepDecs]
    carD s (withEval es s) env [a] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only
      carD t (withEval es t) (extend_dec_env x env) (b :: ds) (k t (extend_dec_env x env) hc hn)
      intro t r _ hn; carleaf
    · carleaf
  case dlet =>
    intro s env l p e ih hn
    rw [evaluate_decs, evaluate_decs]
    split
    · carE s (withEval es s) env [e] (ih hn)
      rintro t (x | a) hc hn <;> carleaf
    · carleaf
  case dmod =>
    intro s env mn ds ih hn
    rw [evaluate_decs, evaluate_decs]
    carD s (withEval es s) env ds (ih hn)
    intro t r _ hn; carleaf
  case dlocal =>
    intro s env xs ys ih k hn
    rw [stepLocal, stepLocal]
    carD s (withEval es s) env xs (ih hn)
    rintro t (x | a) hc hn
    · exact k _ _ hc hn
    · carleaf
  case denv =>
    intro s env n hn
    rw [evaluate_decs, evaluate_decs, hn]
    exact carries_bad _ _ _
  all_goals
    intros
    first | rw [evaluate, evaluate] | rw [evaluate_decs, evaluate_decs]
    try dsimp only
    repeat' first | carleaf | exact fun _ => ⟨by assumption, rfl⟩ | split

end Aux.M8PartC
