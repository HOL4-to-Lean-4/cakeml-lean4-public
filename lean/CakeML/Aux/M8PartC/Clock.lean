import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Aux.M8PartC.Steps
/-! Extra clock for the `evalSem` evaluator: results without a timeout are kept, and the events of
the shorter run are a prefix of the events of the longer run. -/
noncomputable section
namespace Aux.M8PartC
open Classical HOL ast «namespace» ffi evalSem
open semanticPrimitives hiding state do_eval_init do_eval declare_env reset_env_generation
open evaluate (list_result)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
variable {φ : Type}

def pre (s t : state φ) : Prop := isPREFIX s.ffi.io_events t.ffi.io_events

theorem pre_refl (s : state φ) : pre s s := evaluateProps.Aux.isPREFIX_refl _
theorem pre_trans {s t u : state φ} (h : pre s t) (g : pre t u) : pre s u :=
  evaluateProps.Aux.isPREFIX_trans h g
theorem pre_of {s t u : state φ} (h : pre s t) (e : t.ffi = u.ffi) : pre s u := by
  unfold pre at *; rw [← e]; exact h

theorem preBind {α β : Type} {K : state φ × result α v → state φ × result β v} {s : state φ} {c : Nat}
    (hk : ∀ t r, t.clock ≤ c → pre t (K (t,r)).1) :
    ∀ x : state φ × result α v, pre s x.1 → x.1.clock ≤ c → pre s (K x).1 :=
  fun x h hc => pre_trans h (hk x.1 x.2 hc)

theorem evalClock' (s : state φ) env es : (evaluate s env es).1.clock ≤ s.clock := evalClock rfl
theorem decsClock' (s : state φ) env ds : (evaluate_decs s env ds).1.clock ≤ s.clock := decsClock rfl

set_option hygiene false in
macro "chainE " s:term:max e:term:max xs:term:max h:term:max : tactic => `(tactic| (
  have a__ := $h
  have b__ := evalClock' $s $e $xs
  revert a__ b__
  generalize evaluate $s $e $xs = x__
  revert x__
  refine preBind ?_))
set_option hygiene false in
macro "chainD " s:term:max e:term:max xs:term:max h:term:max : tactic => `(tactic| (
  have a__ := $h
  have b__ := decsClock' $s $e $xs
  revert a__ b__
  generalize evaluate_decs $s $e $xs = x__
  revert x__
  refine preBind ?_))

theorem preApply (o : op) (vs : List v) (t : state φ) (c : Nat) (hc : t.clock ≤ c)
    (ie : ∀ (t : state φ) en xs, t.clock < c → pre t (evaluate t en xs).1)
    (id : ∀ (t : state φ) en ds, t.clock < c → pre t (evaluate_decs t en ds).1) :
    pre t (applyOp o vs t).1 := by
  have call (en e) (h : ¬ t.clock = 0) : pre t (evaluate (dec_clock t) en [e]).1 :=
    ie (dec_clock t) en [e] (by rw [evalSem.Aux.dec_clock_clock]; omega)
  unfold applyOp
  split
  · repeat' first | exact pre_refl _ | exact call _ _ (by assumption) | split
  split
  · split <;> try exact pre_refl _
    split <;> try exact pre_refl _
    split <;> try exact pre_refl _
    rename_i en e _ hn
    have h := call en e hn
    generalize evaluate (dec_clock t) en [e] = p at h ⊢
    rcases p with ⟨u, xs | x⟩
    · dsimp only
      split <;> exact h
    · exact h
  split
  · split <;> try exact pre_refl _
    split <;> try exact pre_refl _
    have hr := resFields vs t
    generalize do_eval_res vs t = p at hr ⊢
    rcases p with ⟨u, ⟨en,ds⟩ | e⟩
    · have hu : pre t u := pre_of (pre_refl t) hr.2.symm
      dsimp only at hr ⊢
      split
      · exact hu
      · have h := id (dec_clock u) en ds (by rw [evalSem.Aux.dec_clock_clock]; omega)
        have h : pre t (evaluate_decs (dec_clock u) en ds).1 := pre_trans hu h
        generalize evaluate_decs (dec_clock u) en ds = p at h ⊢
        rcases p with ⟨w, en' | x | a⟩
        · dsimp only
          split <;> exact h
        · exact h
        · exact h
    · exact pre_of (pre_refl t) hr.2.symm
  split
  · repeat' first | exact pre_refl _ | split
  · split
    · exact pre_refl _
    · rename_i h
      exact (evaluateProps.do_app_io_events_mono _ _ _ _ _ _ _ h).1

theorem mono :
    (∀ (s : state φ) env es, pre s (evaluate s env es).1) ∧
    (∀ (s : state φ) env x pes err, pre s (evaluate_match s env x pes err).1) ∧
    (∀ (s : state φ) env ds, pre s (evaluate_decs s env ds).1) := by
  apply runInd (σ := state φ) state.clock
  case hnil => intro s env; rw [evaluate]; exact pre_refl _
  case hcons =>
    intro s env a b es ih k
    rw [stepCons]
    chainE s env [a] ih
    rintro t (x | e) hc
    · have h := k t hc
      dsimp only
      generalize evaluate t env (b :: es) = p at h ⊢
      rcases p with ⟨u, y | y⟩ <;> exact h
    · exact pre_refl _
  case hhandle =>
    intro s env e pes ih k
    rw [stepHandle]
    chainE s env [e] ih
    rintro t (x | x | a) hc
    · exact pre_refl _
    · dsimp only
      split
      · exact k _ _ _ hc
      · exact pre_refl _
    · exact pre_refl _
  case happ =>
    intro s env o es ih ie id
    rw [stepApp]
    chainE s env (REVERSE es) ih
    rintro t (x | a) hc
    · exact preApply _ _ _ _ hc ie id
    · exact pre_refl _
  case hlog =>
    intro s env l a b ih k
    rw [stepLog]
    chainE s env [a] ih
    rintro t (x | a) hc
    · dsimp only
      split
      · exact pre_refl _
      · exact k _ hc
      · exact pre_refl _
    · exact pre_refl _
  case hif =>
    intro s env a b c ih k l
    rw [stepIf]
    chainE s env [a] ih
    rintro t (x | a) hc
    · dsimp only
      split
      · exact pre_refl _
      · rename_i hi
        rcases _root_.Aux.do_if_exp hi with rfl | rfl
        · exact k _ hc
        · exact l _ hc
    · exact pre_refl _
  case hmat =>
    intro s env e pes ih k
    rw [stepMat]
    chainE s env [e] ih
    rintro t (x | a) hc
    · dsimp only
      split
      · exact k _ _ _ hc
      · exact pre_refl _
    · exact pre_refl _
  case hlet =>
    intro s env xo a b ih k
    rw [stepLet]
    chainE s env [a] ih
    rintro t (x | a) hc
    · exact k _ _ hc
    · exact pre_refl _
  case hcon =>
    intro s env cn es ih
    rw [evaluate]
    split
    · chainE s env (REVERSE es) ih
      rintro t (x | a) hc
      · dsimp only; split <;> exact pre_refl _
      · exact pre_refl _
    · exact pre_refl _
  case hraise =>
    intro s env e ih
    rw [evaluate]
    chainE s env [e] ih
    rintro t (x | a) hc <;> exact pre_refl _
  case hassert =>
    intro s env e sa ih
    rw [evaluate]
    chainE s env [e] ih
    rintro t (x | a) hc
    · dsimp only; split <;> exact pre_refl _
    · exact pre_refl _
  case hletrec => intro s env funs e ih; rw [evaluate]; split; exact ih _; exact pre_refl _
  case hopen => intro s env p e ih; rw [evaluate]; split; exact pre_refl _; exact ih _
  case htan => intro s env e t ih; rw [evaluate]; exact ih
  case hlan => intro s env e t ih; rw [evaluate]; exact ih
  case mnil => intro s env x err; rw [evaluate_match]; exact pre_refl _
  case mcons =>
    intro s env x p e pes err ih k
    rw [evaluate_match]
    split
    · split
      · exact k
      · exact pre_refl _
      · exact ih _
    · exact pre_refl _
  case dnil => intro s env; rw [evaluate_decs]; exact pre_refl _
  case dcons =>
    intro s env a b ds ih k
    rw [stepDecs]
    chainD s env [a] ih
    rintro t (x | a) hc
    · exact k _ _ hc
    · exact pre_refl _
  case dlet =>
    intro s env l p e ih
    rw [evaluate_decs]
    split
    · chainE s env [e] ih
      rintro t (x | a) hc <;> exact pre_refl _
    · exact pre_refl _
  case dmod => intro s env mn ds ih; rw [evaluate_decs]; exact ih
  case dlocal =>
    intro s env xs ys ih k
    rw [stepLocal]
    chainD s env xs ih
    rintro t (x | a) hc
    · exact k _ _ hc
    · exact pre_refl _
  all_goals
    intros
    first | rw [evaluate] | rw [evaluate_decs]
    repeat' first | exact pre_refl _ | split

abbrev up (n : Nat) (t : state φ) : state φ := { t with clock := t.clock + n }

abbrev timeout {α : Type} : result α v := Rerr (Rabort Rtimeout_error)

/-- `y` is the run `x` with `n` more units of clock. -/
def longer {α : Type} (n : Nat) (x y : state φ × result α v) : Prop :=
  pre x.1 y.1 ∧ (x.2 ≠ timeout → y = (up n x.1, x.2))

theorem longer_leaf {α : Type} (n : Nat) (t : state φ) (r : result α v) : longer n (t,r) (up n t,r) :=
  ⟨pre_refl _, fun _ => rfl⟩

theorem longerBind {α β : Type} {K : state φ × result α v → state φ × result β v} {n c : Nat}
    (ht : ∀ t, K (t,timeout) = (t,timeout)) (hm : ∀ t r, pre t (K (t,r)).1)
    (hk : ∀ t r, t.clock ≤ c → longer n (K (t,r)) (K (up n t,r))) :
    ∀ x y : state φ × result α v, longer n x y → x.1.clock ≤ c → longer n (K x) (K y) := by
  rintro ⟨t,r⟩ ⟨u,q⟩ h hc
  by_cases hr : r = timeout
  · subst hr
    rw [ht]
    exact ⟨pre_trans h.1 (hm _ _), fun h => absurd rfl h⟩
  · have := h.2 hr
    cases this
    exact hk _ _ hc

set_option hygiene false in
macro "longE " s:term:max u:term:max e:term:max xs:term:max h:term:max : tactic => `(tactic| (
  have a__ := $h
  have b__ := evalClock' $s $e $xs
  revert a__ b__
  generalize evaluate $s $e $xs = x__
  generalize evaluate $u $e $xs = y__
  revert x__ y__
  refine longerBind ?_ ?_ ?_
  · intro t; rfl))
set_option hygiene false in
macro "longD " s:term:max u:term:max e:term:max xs:term:max h:term:max : tactic => `(tactic| (
  have a__ := $h
  have b__ := decsClock' $s $e $xs
  revert a__ b__
  generalize evaluate_decs $s $e $xs = x__
  generalize evaluate_decs $u $e $xs = y__
  revert x__ y__
  refine longerBind ?_ ?_ ?_
  · intro t; rfl))

theorem resUp (vs : List v) (s : state φ) (n : Nat) :
    do_eval_res vs (up n s) = (up n (do_eval_res vs s).1, (do_eval_res vs s).2) := by
  simp only [do_eval_res]
  split <;> try rfl
  all_goals split <;> try rfl
  all_goals split <;> rfl

theorem decUp {t : state φ} (n : Nat) (h : ¬ t.clock = 0) : dec_clock (up n t) = up n (dec_clock t) := by
  unfold dec_clock up; congr 1; simp only; omega

theorem longerApply (n c : Nat) (o : op) (vs : List v) (t : state φ) (hc : t.clock ≤ c)
    (ie : ∀ (t : state φ) en xs, t.clock < c → longer n (evaluate t en xs) (evaluate (up n t) en xs))
    (id : ∀ (t : state φ) en ds, t.clock < c → longer n (evaluate_decs t en ds) (evaluate_decs (up n t) en ds)) :
    longer n (applyOp o vs t) (applyOp o vs (up n t)) := by
  have call (en e) (h : ¬ t.clock = 0) :
      longer n (evaluate (dec_clock t) en [e]) (evaluate (up n (dec_clock t)) en [e]) :=
    ie (dec_clock t) en [e] (by rw [evalSem.Aux.dec_clock_clock]; omega)
  have pos (u : state φ) (h : ¬ u.clock = 0) : ¬ (u.clock + n = 0) := by omega
  unfold applyOp
  split
  · split
    · dsimp only
      split
      · refine ⟨?_, fun h => absurd rfl h⟩
        split
        · exact pre_refl _
        · exact mono.1 (dec_clock (up n t)) _ _
      · rename_i hn
        rw [if_neg (pos _ hn), decUp n hn]; exact call _ _ hn
    · exact longer_leaf _ _ _
  split
  · dsimp only
    split <;> try exact longer_leaf _ _ _
    split <;> try exact longer_leaf _ _ _
    rename_i en e _
    split
    · refine ⟨?_, fun h => absurd rfl h⟩
      split
      · exact pre_refl _
      · have h : pre t _ := mono.1 (dec_clock (up n t)) en [e]
        dsimp only at h ⊢
        generalize evaluate _ en [e] = p at h ⊢
        rcases p with ⟨u, xs | x⟩
        · dsimp only
          split <;> exact h
        · exact h
    · rename_i hn
      rw [if_neg (pos _ hn), decUp n hn]
      longE (dec_clock t) (up n (dec_clock t)) en [e] (call en e hn)
      · rintro t (x | x)
        · dsimp only; split <;> exact pre_refl _
        · exact pre_refl _
      · rintro t (x | x) _
        · dsimp only; split <;> exact longer_leaf _ _ _
        · exact longer_leaf _ _ _
  split
  · dsimp only
    split <;> try exact longer_leaf _ _ _
    split <;> try exact longer_leaf _ _ _
    rw [resUp]
    have hr := resFields vs t
    generalize do_eval_res vs t = p at hr ⊢
    rcases p with ⟨u, ⟨en,ds⟩ | e⟩
    · dsimp only at hr ⊢
      split
      · refine ⟨?_, fun h => absurd rfl h⟩
        split
        · exact pre_refl _
        · have h : pre u _ := mono.2.2 (dec_clock (up n u)) en ds
          dsimp only at h ⊢
          generalize evaluate_decs _ en ds = p at h ⊢
          rcases p with ⟨w, en' | x | a⟩
          · dsimp only
            split <;> exact h
          · exact h
          · exact h
      · rename_i hn
        rw [if_neg (pos _ hn), decUp n hn]
        longD (dec_clock u) (up n (dec_clock u)) en ds
          (id (dec_clock u) en ds (by rw [evalSem.Aux.dec_clock_clock]; omega))
        · rintro w (en' | x | a)
          · dsimp only
            split <;> exact pre_refl _
          · exact pre_refl _
          · exact pre_refl _
        · rintro w (en' | x | a) _
          · dsimp only
            split <;> exact longer_leaf _ _ _
          · exact longer_leaf _ _ _
          · exact longer_leaf _ _ _
    · exact longer_leaf _ _ _
  split
  · dsimp only
    split
    · split <;> exact longer_leaf _ _ _
    · exact longer_leaf _ _ _
  · dsimp only
    split <;> exact longer_leaf _ _ _

theorem preApply' (o : op) (vs : List v) (t : state φ) : pre t (applyOp o vs t).1 :=
  preApply o vs t (t.clock + 1) (Nat.le_succ _) (fun t en xs _ => mono.1 t en xs)
    (fun t en ds _ => mono.2.2 t en ds)

theorem moreClock (n : Nat) :
    (∀ (s : state φ) env es, longer n (evaluate s env es) (evaluate (up n s) env es)) ∧
    (∀ (s : state φ) env x pes err,
      longer n (evaluate_match s env x pes err) (evaluate_match (up n s) env x pes err)) ∧
    (∀ (s : state φ) env ds, longer n (evaluate_decs s env ds) (evaluate_decs (up n s) env ds)) := by
  apply runInd (σ := state φ) state.clock
  case hnil => intro s env; rw [evaluate, evaluate]; exact longer_leaf _ _ _
  case hcons =>
    intro s env a b es ih k
    rw [stepCons, stepCons]
    longE s (up n s) env [a] ih
    · rintro t (x | e)
      · have h := mono.1 t env (b :: es)
        dsimp only
        generalize evaluate t env (b :: es) = p at h ⊢
        rcases p with ⟨u, y | y⟩ <;> exact h
      · exact pre_refl _
    · rintro t (x | e) hc
      · dsimp only
        longE t (up n t) env (b :: es) (k t hc)
        · rintro t (x | e) <;> exact pre_refl _
        · rintro t (x | e) _ <;> exact longer_leaf _ _ _
      · exact longer_leaf _ _ _
  case hhandle =>
    intro s env e pes ih k
    rw [stepHandle, stepHandle]
    longE s (up n s) env [e] ih
    · rintro t (x | x | a)
      · exact pre_refl _
      · dsimp only
        split
        · exact mono.2.1 _ _ _ _ _
        · exact pre_refl _
      · exact pre_refl _
    · rintro t (x | x | a) hc
      · exact longer_leaf _ _ _
      · dsimp only
        split
        · exact k _ _ _ hc
        · exact longer_leaf _ _ _
      · exact longer_leaf _ _ _
  case happ =>
    intro s env o es ih ie id
    rw [stepApp, stepApp]
    longE s (up n s) env (REVERSE es) ih
    · rintro t (x | a)
      · exact preApply' _ _ _
      · exact pre_refl _
    · rintro t (x | a) hc
      · exact longerApply _ _ _ _ _ hc ie id
      · exact longer_leaf _ _ _
  case hlog =>
    intro s env l a b ih k
    rw [stepLog, stepLog]
    longE s (up n s) env [a] ih
    · rintro t (x | a)
      · dsimp only
        split
        · exact pre_refl _
        · exact mono.1 _ _ _
        · exact pre_refl _
      · exact pre_refl _
    · rintro t (x | a) hc
      · dsimp only
        split
        · exact longer_leaf _ _ _
        · exact k _ hc
        · exact longer_leaf _ _ _
      · exact longer_leaf _ _ _
  case hif =>
    intro s env a b c ih k l
    rw [stepIf, stepIf]
    longE s (up n s) env [a] ih
    · rintro t (x | a)
      · dsimp only
        split
        · exact pre_refl _
        · exact mono.1 _ _ _
      · exact pre_refl _
    · rintro t (x | a) hc
      · dsimp only
        split
        · exact longer_leaf _ _ _
        · rename_i hi
          rcases _root_.Aux.do_if_exp hi with rfl | rfl
          · exact k _ hc
          · exact l _ hc
      · exact longer_leaf _ _ _
  case hmat =>
    intro s env e pes ih k
    rw [stepMat, stepMat]
    longE s (up n s) env [e] ih
    · rintro t (x | a)
      · dsimp only
        split
        · exact mono.2.1 _ _ _ _ _
        · exact pre_refl _
      · exact pre_refl _
    · rintro t (x | a) hc
      · dsimp only
        split
        · exact k _ _ _ hc
        · exact longer_leaf _ _ _
      · exact longer_leaf _ _ _
  case hlet =>
    intro s env xo a b ih k
    rw [stepLet, stepLet]
    longE s (up n s) env [a] ih
    · rintro t (x | a)
      · exact mono.1 _ _ _
      · exact pre_refl _
    · rintro t (x | a) hc
      · exact k _ _ hc
      · exact longer_leaf _ _ _
  case hcon =>
    intro s env cn es ih
    rw [evaluate, evaluate]
    split
    · longE s (up n s) env (REVERSE es) ih
      · rintro t (x | a)
        · dsimp only; split <;> exact pre_refl _
        · exact pre_refl _
      · rintro t (x | a) hc
        · dsimp only; split <;> exact longer_leaf _ _ _
        · exact longer_leaf _ _ _
    · exact longer_leaf _ _ _
  case hraise =>
    intro s env e ih
    rw [evaluate, evaluate]
    longE s (up n s) env [e] ih
    · rintro t (x | a) <;> exact pre_refl _
    · rintro t (x | a) hc <;> exact longer_leaf _ _ _
  case hassert =>
    intro s env e sa ih
    rw [evaluate, evaluate]
    longE s (up n s) env [e] ih
    · rintro t (x | a)
      · dsimp only; split <;> exact pre_refl _
      · exact pre_refl _
    · rintro t (x | a) hc
      · dsimp only; split <;> exact longer_leaf _ _ _
      · exact longer_leaf _ _ _
  case hletrec =>
    intro s env funs e ih; rw [evaluate, evaluate]; split; exact ih _; exact longer_leaf _ _ _
  case hopen => intro s env p e ih; rw [evaluate, evaluate]; split; exact longer_leaf _ _ _; exact ih _
  case htan => intro s env e t ih; rw [evaluate, evaluate]; exact ih
  case hlan => intro s env e t ih; rw [evaluate, evaluate]; exact ih
  case mnil => intro s env x err; rw [evaluate_match, evaluate_match]; exact longer_leaf _ _ _
  case mcons =>
    intro s env x p e pes err ih k
    rw [evaluate_match, evaluate_match]
    split
    · dsimp only
      split
      · exact k
      · exact longer_leaf _ _ _
      · exact ih _
    · exact longer_leaf _ _ _
  case dnil => intro s env; rw [evaluate_decs, evaluate_decs]; exact longer_leaf _ _ _
  case dcons =>
    intro s env a b ds ih k
    rw [stepDecs, stepDecs]
    longD s (up n s) env [a] ih
    · rintro t (x | a)
      · exact mono.2.2 _ _ _
      · exact pre_refl _
    · rintro t (x | a) hc
      · dsimp only
        longD t (up n t) (extend_dec_env x env) (b :: ds) (k t (extend_dec_env x env) hc)
        · intro t r; exact pre_refl _
        · intro t r _; exact longer_leaf _ _ _
      · exact longer_leaf _ _ _
  case dlet =>
    intro s env l p e ih
    rw [evaluate_decs, evaluate_decs]
    split
    · longE s (up n s) env [e] ih
      · rintro t (x | a) <;> exact pre_refl _
      · rintro t (x | a) hc <;> exact longer_leaf _ _ _
    · exact longer_leaf _ _ _
  case dmod =>
    intro s env mn ds ih
    rw [evaluate_decs, evaluate_decs]
    longD s (up n s) env ds ih
    · intro t r; exact pre_refl _
    · intro t r _; exact longer_leaf _ _ _
  case dlocal =>
    intro s env xs ys ih k
    rw [stepLocal, stepLocal]
    longD s (up n s) env xs ih
    · rintro t (x | a)
      · exact mono.2.2 _ _ _
      · exact pre_refl _
    · rintro t (x | a) hc
      · exact k _ _ hc
      · exact longer_leaf _ _ _
  all_goals
    intros
    first | rw [evaluate, evaluate] | rw [evaluate_decs, evaluate_decs]
    try dsimp only
    repeat' first | exact longer_leaf _ _ _ | split

end Aux.M8PartC
