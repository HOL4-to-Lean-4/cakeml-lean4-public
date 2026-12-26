import CakeML.Aux.M11PartE.Wrap

/-! Evaluation equations in bind form, sizes, and the simulation goal of the main induction. -/

open Classical HOL bvi_tmc backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel exc_rel)
noncomputable section
namespace Aux.M11PartE

/-! Sizes -/

theorem size_if (a b c : bvi.exp) :
    bvi.exp_size (.If a b c) = 1 + bvi.exp_size a + bvi.exp_size b + bvi.exp_size c := by
  simp only [bvi.exp_size, bvi.exp_size_fuel]
  rw [size_fuel a _ (sizeOf a + 1) (by simp only [bvi.exp.If.sizeOf_spec]; omega) (by omega),
    size_fuel b _ (sizeOf b + 1) (by simp only [bvi.exp.If.sizeOf_spec]; omega) (by omega),
    size_fuel c _ (sizeOf c + 1) (by simp only [bvi.exp.If.sizeOf_spec]; omega) (by omega)]

theorem size_raise (e : bvi.exp) : bvi.exp_size (.Raise e) = 1 + bvi.exp_size e := by
  simp only [bvi.exp_size, bvi.exp_size_fuel]
  rw [size_fuel e _ (sizeOf e + 1) (by simp only [bvi.exp.Raise.sizeOf_spec]; omega) (by omega)]

theorem size_tick (e : bvi.exp) : bvi.exp_size (.Tick e) = 1 + bvi.exp_size e := by
  simp only [bvi.exp_size, bvi.exp_size_fuel]
  rw [size_fuel e _ (sizeOf e + 1) (by simp only [bvi.exp.Tick.sizeOf_spec]; omega) (by omega)]

theorem size_return (es : List bvi.exp) : bvi.exp_size (.Return es) = 1 + HOL.list_size bvi.exp_size es := by
  simp only [bvi.exp_size, bvi.exp_size_fuel]
  rw [sizes_list es _ (by simp only [bvi.exp.Return.sizeOf_spec]; omega)]

theorem size_call_args (k : Nat) (d : Option Nat) (es : List bvi.exp) (h : Option bvi.exp) :
    HOL.list_size bvi.exp_size es < bvi.exp_size (.Call k d es h) := by
  simp only [bvi.exp_size, bvi.exp_size_fuel]
  rw [sizes_list es _ (by simp only [bvi.exp.Call.sizeOf_spec]; omega)]
  omega

theorem size_call_handler (k : Nat) (d : Option Nat) (es : List bvi.exp) (e : bvi.exp) :
    bvi.exp_size e < bvi.exp_size (.Call k d es (some e)) := by
  simp only [bvi.exp_size, bvi.exp_size_fuel, HOL.option_size]
  rw [size_fuel e (sizeOf (bvi.exp.Call k d es (some e))) (sizeOf e + 1)
    (by simp only [bvi.exp.Call.sizeOf_spec, Option.some.sizeOf_spec]; omega) (by omega)]
  omega

theorem size_letcall (r k d : Nat) (es : List bvi.exp) (e : bvi.exp) :
    bvi.exp_size (.LetCall r k d es e) = 1 + r + k + d + HOL.list_size bvi.exp_size es + bvi.exp_size e := by
  simp only [bvi.exp_size, bvi.exp_size_fuel]
  rw [sizes_list es _ (by simp only [bvi.exp.LetCall.sizeOf_spec]; omega),
    size_fuel e _ (sizeOf e + 1) (by simp only [bvi.exp.LetCall.sizeOf_spec]; omega) (by omega)]

theorem size_sing (e : bvi.exp) : HOL.list_size bvi.exp_size [e] = 1 + bvi.exp_size e := by
  simp [HOL.list_size]

/-! Evaluation equations -/

section
variable {κ φ : Type}

theorem cons_eq (x y : bvi.exp) (xs : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate (x :: y :: xs, env, s) = bind_result (bviSem.evaluate ([x], env, s)) (fun v u =>
      bind_result (bviSem.evaluate (y :: xs, env, u)) (fun vs w => (Rval (HD v :: vs), w))) := by
  rw [bviSem.evaluate_def.2.1]
  rcases bviSem.evaluate ([x], env, s) with ⟨r, u⟩
  cases r with
  | Rerr _ => rfl
  | Rval v =>
    dsimp only [bind_result]
    rcases bviSem.evaluate (y :: xs, env, u) with ⟨r, w⟩
    cases r <;> rfl

theorem if_eq (a b c : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.If a b c], env, s) = bind_result (bviSem.evaluate ([a], env, s)) (fun vs u =>
      if bvlSem.Boolv True = HD vs then bviSem.evaluate ([b], env, u)
      else if bvlSem.Boolv False = HD vs then bviSem.evaluate ([c], env, u) else (TE, u)) := by
  rw [bviSem.evaluate_def.2.2.2.1]
  rcases bviSem.evaluate ([a], env, s) with ⟨r, u⟩
  cases r <;> rfl

theorem let_eq (xs : List bvi.exp) (x : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Let xs x], env, s) = bind_result (bviSem.evaluate (xs, env, s)) (fun vs u =>
      bviSem.evaluate ([x], vs ++ env, u)) := by
  rw [bviSem.evaluate_def.2.2.2.2.1]
  rcases bviSem.evaluate (xs, env, s) with ⟨r, u⟩
  cases r <;> rfl

theorem raise_eq (x : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Raise x], env, s) = bind_result (bviSem.evaluate ([x], env, s)) (fun vs u =>
      (Rerr (Rraise (.Exn (HD vs))), u)) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.1]
  rcases bviSem.evaluate ([x], env, s) with ⟨r, u⟩
  cases r <;> rfl

theorem return_eq (xs : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Return xs], env, s) = bind_result (bviSem.evaluate (xs, env, s)) (fun vs u =>
      (Rerr (Rraise (.Ret vs)), u)) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.2.1]
  rcases bviSem.evaluate (xs, env, s) with ⟨r, u⟩
  cases r <;> rfl

def appK (op : closLang.op) (vs : List bvlSem.v) (u : bviSem.state κ φ) : bviSem.bvi_result × bviSem.state κ φ :=
  match bviSem.do_app op (REVERSE vs) u with
  | .Rval (v, w) => (Rval [v], w)
  | .Rerr e => (Rerr e, u)

theorem op_eq (op : closLang.op) (xs : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Op op xs], env, s) = bind_result (bviSem.evaluate (xs, env, s)) (appK op) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.2.2.1]
  rcases bviSem.evaluate (xs, env, s) with ⟨r, u⟩
  cases r with
  | Rerr _ => rfl
  | Rval vs =>
    dsimp only [bind_result, appK]
    cases bviSem.do_app op (REVERSE vs) u <;> rfl

theorem tick_eq (x : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Tick x], env, s) =
      if s.clock = 0 then (Rerr (Rabort Rtimeout_error), s) else bviSem.evaluate ([x], env, bviSem.dec_clock 1 s) :=
  bviSem.evaluate_def.2.2.2.2.2.2.2.2.1 x s env

theorem force_eq (loc n : Nat) (env : List bvlSem.v) (s : bviSem.state κ φ) (hn : n < env.length) (a : bvlSem.v)
    (h : bviSem.dest_thunk (EL n env) s.refs = .IsThunk .NotEvaluated a) :
    bviSem.evaluate ([bvi.exp.Force loc n], env, s) = noRet (callB 0 (some loc) [EL n env, a] s) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.1, if_neg (fun h => h hn)]
  dsimp only
  rw [h]
  dsimp only [callB]
  cases bvlSem.find_code (some loc) [EL n env, a] s.code with
  | none => rfl
  | some q =>
    obtain ⟨args, e⟩ := q
    dsimp only
    by_cases hc : s.clock = 0
    · rw [if_pos hc, if_pos (by omega)]; rfl
    · rw [if_neg hc, if_neg (by omega)]
      rcases bviSem.evaluate ([e], args, bviSem.dec_clock (0 + 1) s) with ⟨r, w⟩
      rcases r with v | (v | v) | a <;> rfl

theorem force_done (loc n : Nat) (env : List bvlSem.v) (s : bviSem.state κ φ) (hn : n < env.length) (a : bvlSem.v)
    (h : bviSem.dest_thunk (EL n env) s.refs = .IsThunk .Evaluated a) :
    bviSem.evaluate ([bvi.exp.Force loc n], env, s) = (Rval [a], s) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.1, if_neg (fun h => h hn)]
  dsimp only
  rw [h]

/-- What a call does with the outcome of the called body. -/
def handle (h : Option bvi.exp) (env : List bvlSem.v) (x : bviSem.bvi_result × bviSem.state κ φ) :
    bviSem.bvi_result × bviSem.state κ φ :=
  match x, h with
  | (.Rerr (.Rraise (.Exn v)), u), some e => noRet (bviSem.evaluate ([e], v :: env, u))
  | y, _ => noRet y

theorem call_eq (ticks : Nat) (dest : Option Nat) (xs : List bvi.exp) (h : Option bvi.exp) (env : List bvlSem.v)
    (s : bviSem.state κ φ) (hd : ¬ (dest = none ∧ h.isSome)) :
    bviSem.evaluate ([bvi.exp.Call ticks dest xs h], env, s) =
      bind_result (bviSem.evaluate (xs, env, s)) (fun vs u => handle h env (callB ticks dest vs u)) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1, if_neg hd]
  rcases bviSem.evaluate (xs, env, s) with ⟨r, u⟩
  cases r with
  | Rerr e => rfl
  | Rval vs =>
    dsimp only [bind_result, callB]
    rcases bvlSem.find_code dest vs u.code with _ | ⟨args, e⟩
    · cases h <;> rfl
    · dsimp only
      split
      · cases h <;> rfl
      · rcases bviSem.evaluate ([e], args, bviSem.dec_clock (ticks + 1) u) with ⟨r, w⟩
        rcases r with v | (v | v) | a <;> cases h <;> rfl

/-- What a let-call does with the outcome of the called body. -/
def letK (rets : Nat) (y : bvi.exp) (env : List bvlSem.v) (x : bviSem.bvi_result × bviSem.state κ φ) :
    bviSem.bvi_result × bviSem.state κ φ :=
  match x with
  | (.Rval _, u) => (TE, u)
  | (.Rerr (.Rraise (.Ret vs)), u) => if vs.length = rets then bviSem.evaluate ([y], vs ++ env, u) else (TE, u)
  | z => z

theorem letcall_eq (rets ticks dest : Nat) (xs : List bvi.exp) (y : bvi.exp) (env : List bvlSem.v)
    (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.LetCall rets ticks dest xs y], env, s) =
      bind_result (bviSem.evaluate (xs, env, s)) (fun vs u => letK rets y env (callB ticks (some dest) vs u)) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2]
  rcases bviSem.evaluate (xs, env, s) with ⟨r, u⟩
  cases r with
  | Rerr e => rfl
  | Rval vs =>
    dsimp only [bind_result, callB]
    rcases bvlSem.find_code (some dest) vs u.code with _ | ⟨args, e⟩
    · rfl
    · dsimp only
      split
      · rfl
      · rcases bviSem.evaluate ([e], args, bviSem.dec_clock (ticks + 1) u) with ⟨r, w⟩
        rcases r with v | (v | v) | a <;> rfl

end

/-! The goal -/

section
variable (X : Rels) {κ φ : Type}

/-- The outcome `out` simulates `(r, t)`: plainly, or by filling the hole named by the mode. -/
def GoalR (m : Option Nat) (f : Fm) (refs : Rf) (r : bviSem.bvi_result) (t : bviSem.state (Nat × κ) φ)
    (out : bviSem.bvi_result × bviSem.state κ φ) : Prop :=
  ∃ t' f' r', out = (r', t') ∧
    match m with
    | none => Plain X f refs r t r' t' f'
    | some hp => Fill X f refs hp r t r' t' f'

def ModeOk (m : Option Nat) (f : Fm) : Prop := ∀ hp, m = some hp → ¬ hp ∈ FRANGE f

def SimP (xs : List bvi.exp) (s : bviSem.state (Nat × κ) φ) : Prop :=
  ∀ (env1 env2 : List bvlSem.v) (f : Fm) (s' : bviSem.state κ φ) (r : bviSem.bvi_result) (t : bviSem.state (Nat × κ) φ),
    bviSem.evaluate (xs, env1, s) = (r, t) → r ≠ TE → EnvRel X False f env1 env2 → (∀ x ∈ xs, X.N x) →
    StateRel X f s s' → GoalR X none f s'.refs r t (bviSem.evaluate (xs, env2, s'))

def SimW (x : bvi.exp) (s : bviSem.state (Nat × κ) φ) : Prop :=
  ∀ (env1 env2 : List bvlSem.v) (f : Fm) (s' : bviSem.state κ φ) (r : bviSem.bvi_result) (t : bviSem.state (Nat × κ) φ)
    (loc lo : Nat) (w : bvi.exp),
    bviSem.evaluate ([x], env1, s) = (r, t) → r ≠ TE → EnvRel X False f env1 env2 → X.N x →
    StateRel X f s s' → OptCode loc lo s.code s'.code → rewrite_wrapper loc lo env1.length x = some w →
    GoalR X none f s'.refs r t (bviSem.evaluate ([w], env2, s'))

/-- The environment holds at `p` the pointer to the unfinalised hole `hp`, and its index next to it. -/
def Hole (f : Fm) (env2 : List bvlSem.v) (refs : Rf) (p hp : Nat) : Prop :=
  ¬ hp ∈ FRANGE f ∧ p + 1 < env2.length ∧ EL p env2 = .RefPtr False hp ∧ ∃ tag l c rr,
    FLOOKUP refs hp = some (.MutBlock tag False l c rr) ∧ EL (p + 1) env2 = .Number (Int.ofNat l.length) ∧
    small_enough_int (Int.ofNat l.length)

def SimK (x : bvi.exp) (s : bviSem.state (Nat × κ) φ) : Prop :=
  ∀ (env1 env2 : List bvlSem.v) (f : Fm) (s' : bviSem.state κ φ) (r : bviSem.bvi_result) (t : bviSem.state (Nat × κ) φ)
    (loc lo p hp : Nat),
    bviSem.evaluate ([x], env1, s) = (r, t) → r ≠ TE → EnvRel X False f env1 env2 → X.N x →
    StateRel X f s s' → OptCode loc lo s.code s'.code → Hole f env2 s'.refs p hp →
    GoalR X (some hp) f s'.refs r t (bviSem.evaluate ([rewrite_worker loc lo p (p + 1) env1.length x], env2, s'))

def All (xs : List bvi.exp) (s : bviSem.state (Nat × κ) φ) : Prop :=
  SimP X xs s ∧ ∀ x, xs = [x] → SimW X x s ∧ SimK X x s

/-- The induction hypothesis: smaller clocks, or smaller expressions at no larger clock. -/
def IH (xs : List bvi.exp) (s : bviSem.state (Nat × κ) φ) : Prop :=
  ∀ ys (u : bviSem.state (Nat × κ) φ), u.clock < s.clock ∨
    (u.clock ≤ s.clock ∧ HOL.list_size bvi.exp_size ys < HOL.list_size bvi.exp_size xs) → All X ys u

variable {X}

theorem all_sing {x : bvi.exp} {s : bviSem.state (Nat × κ) φ} (h1 : SimP X [x] s) (h2 : SimW X x s) (h3 : SimK X x s) :
    All X [x] s := ⟨h1, by intro y hy; cases hy; exact ⟨h2, h3⟩⟩

theorem fill_goal {f : Fm} {hp : Nat} {e : bvi.exp} {env : List bvlSem.v} {s : bviSem.state κ φ} {r : bviSem.bvi_result}
    {t : bviSem.state (Nat × κ) φ} (h : FillEx X f hp e env s r t) :
    GoalR X (some hp) f s.refs r t (bviSem.evaluate ([e], env, s)) := by
  obtain ⟨ra, fa, ta, h1, h2⟩ := h
  exact ⟨ta, fa, ra, h1, h2⟩

theorem goal_lift (F : Facts X) {m : Option Nat} {f f1 : Fm} {r0 r1 : Rf} {r : bviSem.bvi_result}
    {t : bviSem.state (Nat × κ) φ} {out : bviSem.bvi_result × bviSem.state κ φ} (h : GoalR X m f1 r1 r t out)
    (he : Ext f f1 r0 r1) (hd : SUBSET (FDOM r0) (FDOM r1)) (hm : ModeOk m f) : GoalR X m f r0 r t out := by
  obtain ⟨t', f', r', ho, h⟩ := h
  refine ⟨t', f', r', ho, ?_⟩
  cases m with
  | none => exact plain_lift h he hd
  | some hp => exact fill_lift F h he hd (hm hp rfl)

theorem goal_err {m : Option Nat} {f f' : Fm} {refs : Rf} {e : semanticPrimitives.error_result bviSem.exn_or_ret}
    {r' : bviSem.bvi_result} {t : bviSem.state (Nat × κ) φ} {t' : bviSem.state κ φ}
    (h : Plain X f refs (Rerr e) t r' t' f') : GoalR X m f refs (Rerr e) t (r', t') := by
  refine ⟨t', f', r', rfl, ?_⟩
  cases m with
  | none => exact h
  | some hp => exact fill_err h

/-- Sequencing after the simulation of the arguments. -/
theorem goal_bind (F : Facts X) (m : Option Nat) {xs : List bvi.exp} {env1 env2 : List bvlSem.v} {f : Fm}
    {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ} {r : bviSem.bvi_result}
    {k1 : List bvlSem.v → bviSem.state (Nat × κ) φ → bviSem.bvi_result × bviSem.state (Nat × κ) φ}
    {k2 : List bvlSem.v → bviSem.state κ φ → bviSem.bvi_result × bviSem.state κ φ}
    (hP : SimP X xs s) (he : bind_result (bviSem.evaluate (xs, env1, s)) k1 = (r, t)) (hr : r ≠ TE)
    (hen : EnvRel X False f env1 env2) (hN : ∀ x ∈ xs, X.N x) (hs : StateRel X f s s') (hm : ModeOk m f)
    (hk : ∀ vs s1 vs' s1' f1, bviSem.evaluate (xs, env1, s) = (Rval vs, s1) →
      bviSem.evaluate (xs, env2, s') = (Rval vs', s1') → k1 vs s1 = (r, t) → LIST_REL (X.V f1) vs vs' →
      StateRel X f1 s1 s1' → Ext f f1 s'.refs s1'.refs → GoalR X m f1 s1'.refs r t (k2 vs' s1')) :
    GoalR X m f s'.refs r t (bind_result (bviSem.evaluate (xs, env2, s')) k2) := by
  cases h1 : bviSem.evaluate (xs, env1, s) with
  | mk r1 s1 =>
  rw [h1] at he
  have hr1 : r1 ≠ TE := by rintro rfl; cases he; exact hr rfl
  obtain ⟨s1', f1, r1', h2, hp⟩ := hP env1 env2 f s' r1 s1 h1 hr1 hen hN hs
  rw [h2]
  cases r1 with
  | Rerr e =>
    cases he
    obtain ⟨e', rfl, _⟩ := result_err hp.1
    exact goal_err hp
  | Rval vs =>
    obtain ⟨vs', rfl, hv⟩ := result_val hp.1
    exact goal_lift F (hk vs s1 vs' s1' f1 h1 h2 he hv hp.2.1 hp.2.2) hp.2.2 (eval_dom h2) hm

theorem mode_none (f : Fm) : ModeOk none f := by intro hp h; cases h

theorem mode_some {f : Fm} {hp : Nat} (h : ¬ hp ∈ FRANGE f) : ModeOk (some hp) f := by
  intro q hq; cases hq; exact h

theorem hole_ext {f f1 : Fm} {env2 vs : List bvlSem.v} {r r1 : Rf} {p hp : Nat} (h : Hole f env2 r p hp)
    (he : Ext f f1 r r1) : Hole f1 (vs ++ env2) r1 (p + vs.length) hp := by
  obtain ⟨h1, h2, h3, tag, l, c, rr, h4, h5, h6⟩ := h
  obtain ⟨c', hl, _⟩ := hole_after he.2.2.1 he.2.2.2 h1 h4
  refine ⟨fresh_not_range he.2.1 (lookup_dom _ _ _ h4) h1, by simp; omega, ?_, tag, l, c', rr, hl, ?_, h6⟩
  · rw [el_append_right vs env2 p]; exact h3
  · rw [Nat.add_right_comm, el_append_right vs env2 (p + 1)]; exact h5

theorem opt_mono {loc lo : Nat} {s s1 : bviSem.state (Nat × κ) φ} {s' s1' : bviSem.state κ φ} {xs ys : List bvi.exp}
    {e1 e2 : List bvlSem.v} {r r' : bviSem.bvi_result} (h : OptCode loc lo s.code s'.code)
    (h1 : bviSem.evaluate (xs, e1, s) = (r, s1)) (h2 : bviSem.evaluate (ys, e2, s') = (r', s1')) :
    OptCode loc lo s1.code s1'.code := by
  obtain ⟨arity, body, wrap, work, md, ha, hb, hc, hd, he⟩ := h
  have hm := bviProps.evaluate_code_mono _ _ _ _ _ h1
  have hm' := bviProps.evaluate_code_mono _ _ _ _ _ h2
  exact ⟨arity, body, wrap, work, md, Aux.subspt_lookup _ _ loc _ hm ha, Aux.subspt_lookup _ _ loc _ hm' hb,
    Aux.subspt_lookup _ _ lo _ hm' hc, hd, he⟩

theorem every_mem {P : bvi.exp → Prop} {xs : List bvi.exp} (h : EVERY P xs) : ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact ih h.2 y hy

/-- The simulation gives the induction hypothesis in the form of the proof file. -/
theorem all_hyp {xs : List bvi.exp} {s : bviSem.state (Nat × κ) φ} (h : All X xs s) (clock : Nat) : Hyp X xs s clock := by
  rintro _ env1 r t opt f s3 env2 loc ⟨he, hen, hN, hs, hopt, hr⟩
  obtain ⟨t2, f2, r2, h1, h2, h3, h4, h5, h6, h7⟩ := h.1 env1 env2 f s3 r t he hr (env_relax hen) (every_mem hN) hs
  refine ⟨t2, f2, r2, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro lo ho
  constructor
  · rintro wrap ⟨hl, hw⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨t2, f2, r2, h1, h2, h3, h4, h5, h6, h7⟩ :=
      (h.2 x rfl).1 env1 env2 f s3 r t loc lo wrap he hr (env_relax hen) (hN.1) hs ho hw
    exact ⟨t2, f2, r2, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro hop hp ⟨⟨c, hlen, hp', tag, fin, l, rr, e0, e1, hsm, hrange, hl⟩, ⟨tag', l', c', rr', hl'⟩, e0'⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hopt hop)
    have hpe : hp' = hp := by
      have := e0.symm.trans e0'
      simp only [bvlSem.v.RefPtr.injEq, true_and] at this
      exact this
    subst hpe
    rw [hl'] at hl
    simp only [Option.some.injEq, bvlSem.ref.MutBlock.injEq] at hl
    obtain ⟨rfl, _, rfl, rfl, rfl⟩ := hl
    obtain ⟨ta, fa, ra, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      (h.2 x rfl).2 env1 env2 f s3 r t loc lo env1.length hp' he hr (env_relax hen) (hN.1) hs ho
        ⟨hrange, by omega, e0, _, _, _, _, hl', e1, hsm⟩
    refine ⟨ra, fa, ta, h1, h2, h3, h4, h5, h6, h7, ?_⟩
    intro v hv
    obtain ⟨v', hm, hlv⟩ := h8 v hv
    exact ⟨v', hm, hlen, hp', _, _, _, _, e0, e1, hsm, hrange, hlv _ _ _ _ hl'⟩

theorem ih_hyps {xs : List bvi.exp} {s : bviSem.state (Nat × κ) φ} (h : IH X xs s) : Hyps X κ φ s.clock :=
  fun ys u hu => all_hyp (h ys u (Or.inl hu)) s.clock hu

/-- The default of the worker: evaluate plainly, then write the value into the hole. -/
theorem fill_default (F : Facts X) {x : bvi.exp} {env1 env2 : List bvlSem.v} {f : Fm}
    {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ} {r : bviSem.bvi_result} {p hp : Nat}
    (hP : SimP X [x] s) (he : bviSem.evaluate ([x], env1, s) = (r, t)) (hr : r ≠ TE)
    (hen : EnvRel X False f env1 env2) (hN : X.N x) (hs : StateRel X f s s') (hh : Hole f env2 s'.refs p hp) :
    GoalR X (some hp) f s'.refs r t (bviSem.evaluate ([fill_hole p (p + 1) x], env2, s')) := by
  obtain ⟨t1, f1, r1, h1, hpl⟩ := hP env1 env2 f s' r t he hr hen (by simpa using hN) hs
  obtain ⟨hrange, hlen, e0, tag, l, c, rr, hl, e1, hsm⟩ := hh
  rw [fill_eval x p env2 s' t1 r1 h1 hlen]
  cases r with
  | Rerr e =>
    obtain ⟨e', rfl, _⟩ := result_err hpl.1
    exact goal_err hpl
  | Rval vs =>
    obtain ⟨vs', rfl, hv⟩ := result_val hpl.1
    obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ he
    obtain ⟨v', rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ h1
    obtain ⟨hst, hsub, hfr, hun, hsti⟩ := hpl.2
    obtain ⟨c', hl', _⟩ := hole_after hun hsti hrange hl
    have hrange1 := fresh_not_range hfr (lookup_dom _ _ _ hl) hrange
    refine ⟨{t1 with refs := FUPDATE t1.refs (hp, .MutBlock tag False l v' rr)}, f1, Rval [.Block 0 []], ?_, trivial,
      state_update hst hrange1 _, hsub, hfr, ?_, ?_, ?_⟩
    · simp [bviSem.do_app, bviSem.do_app_aux, e0, e1, HD, hl', bvlSem.Unit, tuple_tag]
    · intro q tg fin l0 c0 r0 hq hlq
      by_cases h : q = hp
      · subst q
        rw [hl] at hlq
        cases hlq
        exact ⟨False, v', look_update_eq _ _ _, fun h => (h (Or.inl rfl)).elim⟩
      · obtain ⟨fin', c1, hl1, hc⟩ := hun q tg fin l0 c0 r0 hq hlq
        exact ⟨fin', c1, (look_update_ne _ _ _ _ h).trans hl1, fun _ => hc fun h => h⟩
    · intro q hq hn
      by_cases h : q = hp
      · subst q; exact ⟨_, _, _, _, look_update_eq _ _ _⟩
      · obtain ⟨a, b, c, d, hlq⟩ := hsti q hq hn
        exact ⟨a, b, c, d, (look_update_ne _ _ _ _ h).trans hlq⟩
    · intro w hw
      cases hw
      refine ⟨v', F.M_base _ _ _ _ _ hv.1, ?_⟩
      intro tg l0 c0 r0 hlq
      rw [hl] at hlq
      cases hlq
      exact look_update_eq _ _ _

end
end Aux.M11PartE
