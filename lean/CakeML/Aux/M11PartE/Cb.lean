import CakeML.Aux.M11PartE.Sim

/-! Simulation of call blocks: the plain block, the wrapper and the worker. -/

open Classical HOL bvi_tmc backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel exc_rel)
noncomputable section
namespace Aux.M11PartE

/-! Evaluation of the generated code -/

theorem small_nat {n m : Nat} (h : small_enough_int (Int.ofNat n)) (hm : m ≤ n) :
    small_enough_int (Int.ofNat m) := by
  simp only [small_enough_int] at *
  have : (Int.ofNat m) ≤ Int.ofNat n := Int.ofNat_le.mpr hm
  have : (0 : Int) ≤ Int.ofNat m := Int.natCast_nonneg m
  omega

theorem small_zero : small_enough_int 0 := by simp [small_enough_int]

section
variable {κ φ : Type}

theorem const_eval (i : Int) (h : small_enough_int i) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Op (.IntOp (.Const i)) []], env, s) = (Rval [.Number i], s) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.2.2.1, bviSem.evaluate_def.1]
  simp [bviSem.do_app, bviSem.do_app_aux, h, HOL.REVERSE]

theorem var_eval (n : Nat) (env : List bvlSem.v) (h : n < env.length) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Var n], env, s) = (Rval [EL n env], s) := by
  rw [bviSem.evaluate_def.2.2.1]
  exact if_pos h

theorem mut_eval (tag : Nat) (lv rv : List Nat) (env : List bvlSem.v) (s : bviSem.state κ φ) (L R : List bvlSem.v)
    (hl : ∀ u : bviSem.state κ φ, bviSem.evaluate (lv.map bvi.exp.Var, env, u) = (Rval L, u))
    (hr : ∀ u : bviSem.state κ φ, bviSem.evaluate (rv.map bvi.exp.Var, env, u) = (Rval R, u))
    (hn : R.length = rv.length) :
    bviSem.evaluate ([mut_cons tag lv rv], env, s) =
      (Rval [.RefPtr False (LEAST fun p => ¬ FDOM s.refs p)],
        {s with refs := FUPDATE s.refs (LEAST (fun p => ¬ FDOM s.refs p),
          .MutBlock tag False R.reverse (.Number 0) L.reverse)}) := by
  rw [mut_cons, bviSem.evaluate_def.2.2.2.2.2.2.2.1, bviProps.evaluate_APPEND, bviProps.evaluate_APPEND, hl]
  dsimp only
  rw [const_eval 0 small_zero]
  dsimp only
  rw [hr]
  have he : HOL.REVERSE (L ++ [bvlSem.v.Number 0] ++ R) = R.reverse ++ .Number 0 :: L.reverse := by
    simp [HOL.REVERSE]
  have h1 : (R.reverse ++ bvlSem.v.Number 0 :: L.reverse).take rv.length = R.reverse := by
    rw [← hn, ← List.length_reverse (as := R), List.take_left]
  have h2 : (R.reverse ++ bvlSem.v.Number 0 :: L.reverse).drop (rv.length + 1) = L.reverse := by
    rw [← hn, ← List.length_reverse (as := R), ← List.drop_drop, List.drop_left]
    rfl
  have h3 : EL rv.length (R.reverse ++ bvlSem.v.Number 0 :: L.reverse) = .Number 0 := by
    have := el_append_right R.reverse (bvlSem.v.Number 0 :: L.reverse) 0
    rw [List.length_reverse, hn, Nat.zero_add] at this
    exact this
  have h4 : ¬ rv.length ≥ (R.reverse ++ bvlSem.v.Number 0 :: L.reverse).length := by
    simp; omega
  dsimp only
  rw [he]
  simp only [bviSem.do_app, bviSem.do_app_aux, reduceCtorEq, if_false, if_neg h4, h1, h2, h3]

theorem upd_eval (ep ei ev : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) (p tag : Nat)
    (l r : List bvlSem.v) (c v : bvlSem.v)
    (hv : bviSem.evaluate ([ev], env, s) = (Rval [v], s))
    (hi : bviSem.evaluate ([ei], env, s) = (Rval [.Number (Int.ofNat l.length)], s))
    (hp : bviSem.evaluate ([ep], env, s) = (Rval [.RefPtr False p], s))
    (hl : FLOOKUP s.refs p = some (.MutBlock tag False l c r)) :
    bviSem.evaluate ([update_cons ep ei ev], env, s) =
      (Rval [.Block 0 []], {s with refs := FUPDATE s.refs (p, .MutBlock tag False l v r)}) := by
  rw [update_cons, bviSem.evaluate_def.2.2.2.2.2.2.2.1, bviProps.evaluate_CONS, hv]
  dsimp only
  rw [bviProps.evaluate_CONS, hi]
  dsimp only
  rw [hp]
  simp [bviSem.do_app, bviSem.do_app_aux, HOL.REVERSE, HD, hl, bvlSem.Unit, tuple_tag]

/-! Calls -/

/-- Run the body of the called function. -/
def callB (ticks : Nat) (dest : Option Nat) (vs : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.bvi_result × bviSem.state κ φ :=
  match bvlSem.find_code dest vs s.code with
  | none => (TE, s)
  | some (args, e) =>
    if s.clock < ticks + 1 then (Rerr (Rabort Rtimeout_error), {s with clock := 0})
    else bviSem.evaluate ([e], args, bviSem.dec_clock (ticks + 1) s)

def noRet (x : bviSem.bvi_result × bviSem.state κ φ) : bviSem.bvi_result × bviSem.state κ φ :=
  match x with
  | (.Rerr (.Rraise (.Ret _)), s) => (TE, s)
  | y => y

theorem noRet_inv {x : bviSem.bvi_result × bviSem.state κ φ} {r : bviSem.bvi_result} {t : bviSem.state κ φ}
    (h : noRet x = (r, t)) (hr : r ≠ TE) : x = (r, t) ∧ ∀ vs, r ≠ Rerr (Rraise (.Ret vs)) := by
  rcases x with ⟨r', t'⟩
  unfold noRet at h
  split at h
  · cases h; exact (hr rfl).elim
  · next y hy =>
    refine ⟨h, ?_⟩
    rintro vs rfl
    exact hy _ _ h

theorem noRet_id {r : bviSem.bvi_result} {t : bviSem.state κ φ} (h : ∀ vs, r ≠ Rerr (Rraise (.Ret vs))) :
    noRet (r, t) = (r, t) := by
  unfold noRet
  split
  · next he => cases he; exact (h _ rfl).elim
  · rfl

theorem call_none (ticks : Nat) (dest : Option Nat) (xs : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Call ticks dest xs none], env, s) =
      bind_result (bviSem.evaluate (xs, env, s)) (fun vs u => noRet (callB ticks dest vs u)) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
  simp only [Option.isSome_none, Bool.false_eq_true, and_false, if_false]
  rcases bviSem.evaluate (xs, env, s) with ⟨r, u⟩
  cases r with
  | Rerr e => rfl
  | Rval vs =>
    dsimp only [bind_result, callB]
    rcases bvlSem.find_code dest vs u.code with _ | ⟨args, e⟩
    · rfl
    · dsimp only
      split
      · rfl
      · rcases bviSem.evaluate ([e], args, bviSem.dec_clock (ticks + 1) u) with ⟨r, w⟩
        rcases r with v | (v | v) | a <;> rfl

theorem callB_dom {ticks : Nat} {dest : Option Nat} {vs : List bvlSem.v} {s t : bviSem.state κ φ}
    {r : bviSem.bvi_result} (h : callB ticks dest vs s = (r, t)) : SUBSET (FDOM s.refs) (FDOM t.refs) := by
  unfold callB at h
  split at h
  · cases h; exact fun _ h => h
  · split at h
    · cases h; exact fun _ h => h
    · exact eval_dom (s := bviSem.dec_clock (ticks + 1) s) h

theorem callB_clock {ticks : Nat} {dest : Option Nat} {vs : List bvlSem.v} {s t : bviSem.state κ φ}
    {r : bviSem.bvi_result} (h : callB ticks dest vs s = (r, t)) : t.clock ≤ s.clock := by
  unfold callB at h
  split at h
  · cases h; exact Nat.le_refl _
  · split at h
    · cases h; exact Nat.zero_le _
    · have := bviSem.evaluate_clock _ _ _ _ _ h
      simp only [bviSem.dec_clock] at this
      omega

end

variable {X : Rels}

theorem code_cases {loc arity : Nat} {body : bvi.exp} {md : metadata} {c1 c2 : Cd}
    (hl : sptree.lookup loc c1 = some (arity, body, md)) (hc : CodeRel X c1 c2) :
    X.N body ∧ ∃ lo body', sptree.lookup loc c2 = some (arity, body', md) ∧
      (body ≠ body' → OptCode loc lo c1 c2 ∧ rewrite_wrapper loc lo arity body = some body') := by
  obtain ⟨hn, n, hnone, hsome⟩ := hc loc arity body md hl
  refine ⟨hn, ?_⟩
  cases he : rewrite_wrapper loc n arity body with
  | none => exact ⟨n, body, hnone (by simp [compile_exp, he]), fun hn => (hn rfl).elim⟩
  | some wrap =>
    obtain ⟨hw, hk⟩ := hsome wrap (rewrite_worker loc n arity (arity + 1) arity body) (by simp [compile_exp, he])
    exact ⟨n, wrap, hw, fun _ => ⟨⟨arity, body, wrap, _, md, hl, hw, hk, he, rfl⟩, he⟩⟩

theorem rel_front {R : bvlSem.v → bvlSem.v → Prop} : ∀ (l1 l2 : List bvlSem.v),
    LIST_REL R l1 l2 → LIST_REL R (FRONT l1) (FRONT l2) := by
  intro l1
  induction l1 with
  | nil => intro l2 h; cases l2 <;> simp_all [LIST_REL, FRONT]
  | cons x xs ih =>
    intro l2 h
    cases l2 with
    | nil => simp [LIST_REL] at h
    | cons y ys => cases xs <;> cases ys <;> simp_all [LIST_REL, FRONT]

theorem find_rel (F : Facts X) {f : Fm} {vs vs' : List bvlSem.v} {c1 c2 : Cd} {dest : Option Nat}
    {args : List bvlSem.v} {body : bvi.exp} (hc : bvlSem.find_code dest vs c1 = some (args, body))
    (hv : LIST_REL (X.V f) vs vs') (hcode : CodeRel X c1 c2) :
    X.N body ∧ ∃ args' body' loc, bvlSem.find_code dest vs' c2 = some (args', body') ∧ LIST_REL (X.V f) args args' ∧
      (body ≠ body' → ∃ lo, OptCode loc lo c1 c2 ∧ rewrite_wrapper loc lo args.length body = some body') := by
  have hlen := list_len hv
  cases dest with
  | some loc =>
    simp only [bvlSem.find_code] at hc
    split at hc
    · next arity e md hl =>
      split at hc
      · next ha =>
        cases hc
        obtain ⟨hp, lo, e', hl', hr⟩ := code_cases hl hcode
        refine ⟨hp, vs', e', loc, ?_, hv, ?_⟩
        · simp [bvlSem.find_code, hl', ← hlen, ha]
        · intro he
          obtain ⟨ho, hw⟩ := hr he
          exact ⟨lo, ho, by simpa only [ha] using hw⟩
      · contradiction
    · contradiction
  | none =>
    simp only [bvlSem.find_code] at hc
    split at hc
    · contradiction
    · next hne =>
      split at hc
      · next loc hlast =>
        have hvlast := misc.LIST_REL_IMP_LAST (X.V f) vs vs' ⟨hv, Or.inl hne⟩
        rw [hlast] at hvlast
        have hlast' : LAST vs' = .CodePtr loc := F.V_code _ _ _ hvlast
        have hne' : vs' ≠ [] := by intro he; subst vs'; cases vs <;> simp_all
        split at hc
        · next arity e md hl =>
          split at hc
          · next ha =>
            cases hc
            have hvfront := rel_front vs vs' hv
            have har : (FRONT vs).length = arity := by
              rw [Aux.FRONT_eq]
              simp only [List.length_dropLast]
              omega
            obtain ⟨hp, lo, e', hl', hr⟩ := code_cases hl hcode
            refine ⟨hp, FRONT vs', e', loc, ?_, hvfront, ?_⟩
            · simp [bvlSem.find_code, hne', hlast', hl', ← hlen, ha]
            · intro he
              obtain ⟨ho, hw⟩ := hr he
              exact ⟨lo, ho, by simpa only [har] using hw⟩
          · contradiction
        · contradiction
      · contradiction

section
variable {κ φ : Type}

/-- The simulation of all calls whose bodies run at a smaller clock. -/
abbrev Hyps (X : Rels) (κ φ : Type) (clock : Nat) : Prop :=
  ∀ (xs' : List bvi.exp) (s'' : bviSem.state (Nat × κ) φ), Hyp X xs' s'' clock

theorem state_code {f : Fm} {s : bviSem.state (Nat × κ) φ} {t : bviSem.state κ φ} (h : StateRel X f s t) :
    CodeRel X s.code t.code := h.2.2.2.2.2.2.2.1

theorem callB_sim (F : Facts X) {clock ticks : Nat} (hy : Hyps X κ φ clock) {dest : Option Nat} {f : Fm}
    {vs vs' : List bvlSem.v} {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ} {r : bviSem.bvi_result}
    (hc : callB ticks dest vs s = (r, t)) (hr : r ≠ TE) (hv : LIST_REL (X.V f) vs vs') (hs : StateRel X f s s')
    (hk : s.clock ≤ clock) :
    ∃ r' t' f', callB ticks dest vs' s' = (r', t') ∧ Plain X f s'.refs r t r' t' f' := by
  unfold callB at hc
  split at hc
  · cases hc; exact (hr rfl).elim
  · next args body hf =>
    obtain ⟨hn, args', body', loc, hf', ha, hw⟩ := find_rel F hf hv (state_code hs)
    have hclk : s'.clock = s.clock := hs.2.1
    unfold callB
    rw [hf']
    dsimp only
    rw [hclk]
    split at hc
    · next hlt =>
      cases hc
      rw [if_pos hlt]
      exact ⟨_, _, f, rfl, rfl, state_clock hs 0, ext_refl _ _⟩
    · next hlt =>
      rw [if_neg hlt]
      have hh := hy [body] (bviSem.dec_clock (ticks + 1) s) (by simp only [bviSem.dec_clock]; omega) args r t False f
        (bviSem.dec_clock (ticks + 1) s') args' loc ⟨hc, env_list ha, ⟨hn, trivial⟩, state_dec hs _, False.elim, hr⟩
      obtain ⟨t2, f2, r2, he, h1, h2, h3, h4, h5, h6, hopt⟩ := hh
      by_cases hb : body = body'
      · subst body'
        exact ⟨r2, t2, f2, he, h1, h2, h3, h4, h5, h6⟩
      · obtain ⟨lo, ho, hrw⟩ := hw hb
        obtain ⟨t3, f3, r3, he, h1, h2, h3, h4, h5, h6⟩ := (hopt lo ho).1 body' ⟨rfl, hrw⟩
        exact ⟨r3, t3, f3, he, h1, h2, h3, h4, h5, h6⟩

theorem plain_noret {f f' : Fm} {refs : Rf} {r r' : bviSem.bvi_result} {t : bviSem.state (Nat × κ) φ}
    {t' : bviSem.state κ φ} (h : Plain X f refs r t r' t' f') (hr : ∀ vs, r ≠ Rerr (Rraise (.Ret vs))) :
    ∀ vs, r' ≠ Rerr (Rraise (.Ret vs)) := by
  rintro vs rfl
  have h1 := h.1
  rcases r with v | (v | v) | a
  · exact h1
  · exact h1
  · exact hr _ rfl
  · exact h1

theorem fill_noret {f f' : Fm} {refs : Rf} {hp : Nat} {r r' : bviSem.bvi_result} {t : bviSem.state (Nat × κ) φ}
    {t' : bviSem.state κ φ} (h : Fill X f refs hp r t r' t' f') (hr : ∀ vs, r ≠ Rerr (Rraise (.Ret vs))) :
    ∀ vs, r' ≠ Rerr (Rraise (.Ret vs)) := by
  rintro vs rfl
  have h1 := h.1
  rcases r with v | (v | v) | a
  · exact h1
  · exact h1
  · exact hr _ rfl
  · exact h1

/-- The call of a worker fills the hole that it is given. -/
theorem worker_call {clock ticks loc lo : Nat} (hy : Hyps X κ φ clock) {f : Fm}
    {vs vs' : List bvlSem.v} {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ} {r : bviSem.bvi_result}
    (hc : callB ticks (some loc) vs s = (r, t)) (hr : r ≠ TE) (hv : LIST_REL (X.V f) vs vs')
    (hs : StateRel X f s s') (hk : s.clock ≤ clock) (ho : OptCode loc lo s.code s'.code)
    {hp tag : Nat} {l rr : List bvlSem.v} {c : bvlSem.v} (hrange : ¬ hp ∈ FRANGE f)
    (hl : FLOOKUP s'.refs hp = some (.MutBlock tag False l c rr)) (hsm : small_enough_int (Int.ofNat l.length)) :
    ∃ ra fa ta, callB ticks (some lo) (vs' ++ [.RefPtr False hp, .Number (Int.ofNat l.length)]) s' = (ra, ta) ∧
      Fill X f s'.refs hp r t ra ta fa := by
  have hlen := list_len hv
  obtain ⟨arity, body, wrap, work, md, h1, h2, h3, h4, h5⟩ := id ho
  unfold callB at hc
  simp only [bvlSem.find_code, h1] at hc
  by_cases ha : vs.length = arity
  · rw [if_pos ha] at hc
    dsimp only at hc
    have hclk : s'.clock = s.clock := hs.2.1
    unfold callB
    simp only [bvlSem.find_code, h3]
    rw [if_pos (by simp [← hlen, ha])]
    dsimp only
    rw [hclk]
    split at hc
    · next hlt =>
      cases hc
      rw [if_pos hlt]
      exact ⟨_, f, _, rfl, fill_err (r' := Rerr (Rabort Rtimeout_error)) ⟨rfl, state_clock hs 0, ext_refl _ _⟩⟩
    · next hlt =>
      rw [if_neg hlt]
      have e0 : EL vs.length (vs' ++ [bvlSem.v.RefPtr False hp, .Number (Int.ofNat l.length)]) = .RefPtr False hp := by
        rw [hlen]
        simpa [EL, HD] using el_append_right vs' [bvlSem.v.RefPtr False hp, .Number (Int.ofNat l.length)] 0
      have e1 : EL (vs.length + 1) (vs' ++ [bvlSem.v.RefPtr False hp, .Number (Int.ofNat l.length)]) =
          .Number (Int.ofNat l.length) := by
        rw [hlen, Nat.add_comm]
        simpa [EL, HD, TL] using el_append_right vs' [bvlSem.v.RefPtr False hp, .Number (Int.ofNat l.length)] 1
      have hh := hy [body] (bviSem.dec_clock (ticks + 1) s) (by simp only [bviSem.dec_clock]; omega) vs r t True f
        (bviSem.dec_clock (ticks + 1) s') (vs' ++ [.RefPtr False hp, .Number (Int.ofNat l.length)]) loc
        ⟨hc, ⟨vs', _, rfl, hv, fun _ => ⟨rfl, hp, _, rfl, rfl, hsm⟩⟩,
          ⟨(state_code hs loc arity body md h1).1, trivial⟩, state_dec hs _, fun _ => rfl, hr⟩
      obtain ⟨t2, f2, r2, _, _, _, _, _, _, _, hopt⟩ := hh
      obtain ⟨ra, fa, ta, he, g1, g2, g3, g4, g5, g6, g7⟩ := (hopt lo ho).2 trivial hp
        ⟨⟨c, by simp [hlen], hp, tag, False, l, rr, e0, e1, hsm, hrange, hl⟩, ⟨tag, l, c, rr, hl⟩, e0⟩
      have hb : rewrite_worker loc lo vs.length (vs.length + 1) vs.length (HD [body]) = work := by
        rw [ha]; exact h5
      rw [hb] at he
      refine ⟨ra, fa, ta, he, g1, g2, g3, g4, g5, g6, ?_⟩
      intro v hv
      obtain ⟨v', hm, _, hp', tag', fin', l', r', q1, _, _, _, q2⟩ := g7 v hv
      have hpe : hp' = hp := by
        have := q1.symm.trans e0
        simp only [bvlSem.v.RefPtr.injEq, true_and] at this
        exact this
      subst hp'
      refine ⟨v', hm, ?_⟩
      intro tg l0 c0 rr0 hk0
      obtain ⟨c1, hk1, _⟩ := hole_after g5 g6 hrange hk0
      rw [hk1] at q2
      simp only [Option.some.injEq, bvlSem.ref.MutBlock.injEq] at q2
      rw [hk1, q2.2.2.2.1]
  · rw [if_neg ha] at hc
    cases hc
    exact (hr rfl).elim

/-! Blocks -/

theorem vars_vals (ns : List Nat) (env : List bvlSem.v) (h : wf_vars env.length ns) (s : bviSem.state κ φ) :
    bviSem.evaluate (ns.map bvi.exp.Var, env, s) = (Rval (ns.map (fun n => EL n env)), s) := by
  rw [eval_vars, if_pos h]

theorem wf_env {opt : Prop} {f : Fm} {env env2 : List bvlSem.v} (h : EnvRel X opt f env env2) {ns : List Nat}
    (hw : wf_vars env.length ns) : wf_vars env2.length ns :=
  fun i hi => Nat.lt_of_lt_of_le (hw i hi) (env_len h)

theorem block_eval (loc tag : Nat) (lv rv : List Nat) (child : call_block) (env : List bvlSem.v)
    (s : bviSem.state κ φ) (hl : wf_vars env.length lv) (hr : wf_vars env.length rv) :
    bviSem.evaluate ([cb_to_bvi loc (.CallBlock tag lv child rv)], env, s) =
      bind_result (bviSem.evaluate ([cb_to_bvi loc child], env, s)) (fun vs u =>
        (Rval [.Block tag ((rv.map (fun n => EL n env)).reverse ++ [HD vs] ++ (lv.map (fun n => EL n env)).reverse)], u)) := by
  simp only [cb_to_bvi]
  rw [cons_eval, bviProps.evaluate_APPEND, bviProps.evaluate_APPEND, vars_vals lv env hl]
  dsimp only
  cases he : bviSem.evaluate ([cb_to_bvi loc child], env, s) with
  | mk r u =>
    cases r with
    | Rerr e => rfl
    | Rval vs =>
      obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ he
      dsimp only
      rw [vars_vals rv env hr]
      simp [bind_result, HD]

theorem call_eval (loc ticks : Nat) (args : List Nat) (env : List bvlSem.v)
    (s : bviSem.state κ φ) (hw : wf_vars env.length args) :
    bviSem.evaluate ([cb_to_bvi loc (.RCall ticks args)], env, s) =
      noRet (callB ticks (some loc) (args.map (fun n => EL n env)) s) := by
  simp only [cb_to_bvi]
  rw [call_none, vars_vals args env hw]
  rfl

/-- The plain call block. -/
theorem cb_plain (F : Facts X) {clock : Nat} (hy : Hyps X κ φ clock) (loc : Nat) (cb : call_block) :
    ∀ {f : Fm} {opt : Prop} {env env2 : List bvlSem.v} {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ}
      {r : bviSem.bvi_result}, bviSem.evaluate ([cb_to_bvi loc cb], env, s) = (r, t) → wf_cb env.length cb →
      EnvRel X opt f env env2 → StateRel X f s s' → s.clock ≤ clock → r ≠ TE →
      PlainEx X f [cb_to_bvi loc cb] env2 s' r t := by
  induction cb with
  | RCall ticks args =>
    intro f opt env env2 s t s' r he hw hen hs hk hr
    rw [call_eval loc ticks args env s hw] at he
    obtain ⟨hc, hn⟩ := noRet_inv he hr
    obtain ⟨r', t', f', hc', hp⟩ := callB_sim F hy hc hr (env_vars hen hw) hs hk
    refine ⟨t', f', r', ?_, hp⟩
    rw [call_eval loc ticks args env2 s' (wf_env hen hw), hc']
    exact noRet_id (plain_noret hp hn)
  | CallBlock tag lv child rv ih =>
    intro f opt env env2 s t s' r he hw hen hs hk hr
    obtain ⟨hwl, hwc, hwr, hsm⟩ := hw
    rw [block_eval loc tag lv rv child env s hwl hwr] at he
    cases hc : bviSem.evaluate ([cb_to_bvi loc child], env, s) with
    | mk rc tc =>
      rw [hc] at he
      have hrc : rc ≠ TE := by rintro rfl; cases he; exact hr rfl
      obtain ⟨t', f', r', hc', h1, h2, h3⟩ := ih hc hwc hen hs hk hrc
      unfold PlainEx
      rw [block_eval loc tag lv rv child env2 s' (wf_env hen hwl) (wf_env hen hwr), hc']
      cases rc with
      | Rerr e =>
        cases he
        obtain ⟨e', rfl, _⟩ := result_err h1
        exact ⟨t', f', _, rfl, h1, h2, h3⟩
      | Rval vs =>
        obtain ⟨vs', rfl, hv⟩ := result_val h1
        obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ hc
        obtain ⟨v', rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ hc'
        cases he
        refine ⟨t', f', _, rfl, ⟨?_, trivial⟩, h2, h3⟩
        apply F.V_block
        exact list_append (list_append (rel_reverse _ _ _ (list_sub F (env_vars hen hwr) h3.1)) ⟨hv.1, trivial⟩)
          (rel_reverse _ _ _ (list_sub F (env_vars hen hwl) h3.1))

/-- The two forms of the worker code of a call block. -/
def workG (cb : call_block) (lo : Nat) (ep ei ep' ei' : bvi.exp) : bvi.exp :=
  match cb with
  | .RCall ts args => optimise_call ts lo args ep ei
  | .CallBlock tag left child right =>
    .Let [mut_cons tag left right]
      (.Let [update_cons ep' ei' (.Var 0)] (cb_to_bvi_worker_aux (shift_cb 2 child) lo 1 right.length))

theorem aux_workG (cb : call_block) (lo ptr idx : Nat) :
    cb_to_bvi_worker_aux cb lo ptr idx =
      workG cb lo (.Var ptr) (.Op (.IntOp (.Const (Int.ofNat idx))) []) (.Var (ptr + 1))
        (.Op (.IntOp (.Const (Int.ofNat idx))) []) := by
  cases cb <;> rw [cb_to_bvi_worker_aux] <;> rfl

theorem worker_workG (cb : call_block) (lo ptr idx : Nat) :
    cb_to_bvi_worker cb lo ptr idx = workG cb lo (.Var ptr) (.Var idx) (.Var (ptr + 1)) (.Var (idx + 1)) := by
  cases cb <;> rfl

theorem shift_shift (cb : call_block) (n m : Nat) : shift_cb n (shift_cb m cb) = shift_cb (n + m) cb := by
  have hv : ∀ l : List Nat, shift_vars n (shift_vars m l) = shift_vars (n + m) l := by
    intro l
    simp only [shift_vars_map, List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    omega
  induction cb with
  | RCall ts args => simp only [shift_cb, hv]
  | CallBlock tag l c r ih => simp only [shift_cb, hv, ih]

theorem let_eval (xs : List bvi.exp) (x : bvi.exp) (env vs : List bvlSem.v) (s s1 : bviSem.state κ φ)
    (h : bviSem.evaluate (xs, env, s) = (Rval vs, s1)) :
    bviSem.evaluate ([bvi.exp.Let xs x], env, s) = bviSem.evaluate ([x], vs ++ env, s1) := by
  rw [bviSem.evaluate_def.2.2.2.2.1, h]

theorem optRes_val {f : Fm} {vs ws : List bvlSem.v} {ra : bviSem.bvi_result} (h : OptRes X f (Rval vs) ra) :
    OptRes X f (Rval ws) ra := by
  unfold OptRes at *
  split at h <;> simp_all

/-- The worker code of a call block fills the hole that its pointer and index name. -/
theorem cb_core (F : Facts X) {clock : Nat} (hy : Hyps X κ φ clock) (loc lo : Nat) (cb : call_block) :
    ∀ {f : Fm} {env env2 ex : List bvlSem.v} {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ}
      {r : bviSem.bvi_result} {ep ei ep' ei' : bvi.exp} {hp tag : Nat} {l rr : List bvlSem.v} {c : bvlSem.v},
      bviSem.evaluate ([cb_to_bvi loc cb], env, s) = (r, t) → wf_cb env.length cb →
      EnvRel X False f env env2 → StateRel X f s s' → s.clock ≤ clock → r ≠ TE →
      OptCode loc lo s.code s'.code → ¬ hp ∈ FRANGE f →
      FLOOKUP s'.refs hp = some (.MutBlock tag False l c rr) → small_enough_int (Int.ofNat l.length) →
      (∀ u : bviSem.state κ φ, bviSem.evaluate ([ep], ex ++ env2, u) = (Rval [.RefPtr False hp], u)) →
      (∀ u : bviSem.state κ φ, bviSem.evaluate ([ei], ex ++ env2, u) = (Rval [.Number (Int.ofNat l.length)], u)) →
      (∀ v (u : bviSem.state κ φ), bviSem.evaluate ([ep'], v :: (ex ++ env2), u) = (Rval [.RefPtr False hp], u)) →
      (∀ v (u : bviSem.state κ φ), bviSem.evaluate ([ei'], v :: (ex ++ env2), u) = (Rval [.Number (Int.ofNat l.length)], u)) →
      FillEx X f hp (workG (shift_cb ex.length cb) lo ep ei ep' ei') (ex ++ env2) s' r t := by
  induction cb with
  | RCall ticks args =>
    intro f env env2 ex s t s' r ep ei ep' ei' hp tag l rr c he hw hen hs hk hr ho hrange hl hsm h1 h2 _ _
    rw [call_eval loc ticks args env s hw] at he
    obtain ⟨hc, hn⟩ := noRet_inv he hr
    obtain ⟨ra, fa, ta, hc', hf⟩ := worker_call hy hc hr (env_vars hen hw) hs hk ho hrange hl hsm
    refine ⟨ra, fa, ta, ?_, hf⟩
    simp only [shift_cb, workG, optimise_call]
    rw [call_none, bviProps.evaluate_APPEND, vars_shift, vars_vals args env2 (wf_env hen hw)]
    dsimp only
    rw [bviProps.evaluate_CONS, h1]
    dsimp only
    rw [h2]
    simp only [bind_result, HD]
    rw [hc']
    exact noRet_id (fill_noret hf hn)
  | CallBlock tag' lv child rv ih =>
    intro f env env2 ex s t s' r ep ei ep' ei' hp tag l rr c he hw hen hs hk hr ho hrange hl hsm _ _ h1 h2
    obtain ⟨hwl, hwc, hwr, hsm'⟩ := hw
    rw [block_eval loc tag' lv rv child env s hwl hwr] at he
    cases hc : bviSem.evaluate ([cb_to_bvi loc child], env, s) with
    | mk rc tc =>
    rw [hc] at he
    have hrc : rc ≠ TE := by rintro rfl; cases he; exact hr rfl
    -- the fresh block
    have hpd := fresh_dom s'.refs
    have hpr := fresh_range hs.1
    have hmut := mut_eval (κ := κ) (φ := φ) tag' (shift_vars ex.length lv) (shift_vars ex.length rv) (ex ++ env2) s'
      (lv.map (fun n => EL n env2)) (rv.map (fun n => EL n env2))
      (fun u => (vars_shift lv env2 u ex).trans (vars_vals lv env2 (wf_env hen hwl) u))
      (fun u => (vars_shift rv env2 u ex).trans (vars_vals rv env2 (wf_env hen hwr) u))
      (by simp [shift_vars_map])
    generalize (LEAST fun p => ¬ FDOM s'.refs p) = p at hpd hpr hmut
    generalize hL : lv.map (fun n => EL n env2) = L at hmut
    generalize hR : rv.map (fun n => EL n env2) = R at hmut
    have hRl : R.reverse.length = rv.length := by rw [← hR]; simp
    have hne : hp ≠ p := by rintro rfl; exact hpd (lookup_dom _ _ _ hl)
    generalize hs1 : ({s' with refs := FUPDATE s'.refs (p, .MutBlock tag' False R.reverse (.Number 0) L.reverse)} :
      bviSem.state κ φ) = s1 at hmut
    have hl1 : FLOOKUP s1.refs hp = some (.MutBlock tag False l c rr) := by
      rw [← hs1]; exact (look_update_ne _ _ _ _ hne).trans hl
    have hv0 : bviSem.evaluate ([bvi.exp.Var 0], bvlSem.v.RefPtr False p :: (ex ++ env2), s1) =
        (Rval [.RefPtr False p], s1) := by
      rw [var_eval 0 _ (by simp)]; rfl
    have hupd := upd_eval ep' ei' (.Var 0) (bvlSem.v.RefPtr False p :: (ex ++ env2)) s1 hp tag l rr c
      (.RefPtr False p) hv0 (h2 _ s1) (h1 _ s1) hl1
    generalize hs2 : ({s1 with refs := FUPDATE s1.refs (hp, .MutBlock tag False l (.RefPtr False p) rr)} :
      bviSem.state κ φ) = s2 at hupd
    have hst2 : StateRel X f s s2 := by
      rw [← hs2, ← hs1]
      exact state_update (state_update hs hpr _) hrange _
    have hcode : s2.code = s'.code := by rw [← hs2, ← hs1]
    have hlk : ∀ q, FLOOKUP s2.refs q = if q = hp then some (.MutBlock tag False l (.RefPtr False p) rr)
        else if q = p then some (.MutBlock tag' False R.reverse (.Number 0) L.reverse) else FLOOKUP s'.refs q := by
      intro q
      rw [← hs2, ← hs1]
      simp only [look_update]
      by_cases h : q = hp
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
        by_cases h' : q = p
        · rw [if_pos h', if_pos h']
        · rw [if_neg h', if_neg h']
    have hp2 : FLOOKUP s2.refs p = some (.MutBlock tag' False R.reverse (.Number 0) L.reverse) := by
      rw [hlk, if_neg (Ne.symm hne), if_pos rfl]
    have hh2 : FLOOKUP s2.refs hp = some (.MutBlock tag False l (.RefPtr False p) rr) := by
      rw [hlk, if_pos rfl]
    have hdom : SUBSET (FDOM s'.refs) (FDOM s2.refs) := by
      intro q hq
      obtain ⟨w, hw⟩ := dom_look _ _ hq
      by_cases h : q = hp
      · subst q; exact lookup_dom _ _ _ hh2
      · refine lookup_dom _ q w ?_
        rw [hlk, if_neg h, if_neg]
        · exact hw
        · rintro rfl; exact hpd hq
    have hih := ih (ex := .Block 0 [] :: .RefPtr False p :: ex) (ep := .Var 1)
      (ei := .Op (.IntOp (.Const (Int.ofNat rv.length))) []) (ep' := .Var 2)
      (ei' := .Op (.IntOp (.Const (Int.ofNat rv.length))) []) hc hwc hen hst2 hk hrc (by rw [hcode]; exact ho) hpr hp2
      (by rw [hRl]; exact hsm')
      (fun u => by rw [var_eval 1 _ (by simp)]; rfl)
      (fun u => by rw [const_eval _ hsm', hRl])
      (fun v u => by rw [var_eval 2 _ (by simp)]; rfl)
      (fun v u => by rw [const_eval _ hsm', hRl])
    obtain ⟨ra, fa, ta, hev, g1, g2, g3, g4, g5, g6, g7⟩ := hih
    have hpa : ¬ p ∈ FRANGE fa := fresh_not_range g4 (lookup_dom _ _ _ hp2) hpr
    have hoff : ∀ q, ¬ q = p → ¬ q ∈ INSERT p EMPTY := fun q h h' => h'.elim h (fun h => h)
    obtain ⟨ch, hta, hch⟩ := hole_after g5 g6 hrange hh2
    have hch' : bvlSem.v.RefPtr False p = ch := hch (hoff hp hne)
    subst hch'
    refine ⟨ra, fa, ta, ?_, ?_, ?_, g3, ?_, ?_, ?_, ?_⟩
    · simp only [shift_cb, workG]
      rw [let_eval _ _ _ _ _ _ hmut]
      simp only [List.singleton_append]
      rw [let_eval _ _ _ _ _ _ hupd, shift_shift, aux_workG]
      have hlen : (shift_vars ex.length rv).length = rv.length := by simp [shift_vars_map]
      rw [hlen]
      have hn : 2 + ex.length = (bvlSem.v.Block 0 [] :: bvlSem.v.RefPtr False p :: ex).length := by simp; omega
      rw [hn]
      exact hev
    · cases rc with
      | Rerr e => cases he; exact g1
      | Rval vs => cases he; exact optRes_val g1
    · have : t = tc := by cases rc <;> (cases he; rfl)
      rw [this]; exact g2
    · intro n hn hf hd
      exact g4 n hn hf (hdom n hd)
    · intro q tg fin l0 c0 r0 hq hlq
      have hqp : q ≠ p := by rintro rfl; exact hpd (lookup_dom _ _ _ hlq)
      by_cases h : q = hp
      · subst q
        rw [hl] at hlq
        cases hlq
        exact ⟨_, _, hta, fun h => (h (Or.inl rfl)).elim⟩
      · obtain ⟨fin', c', hl', hcc⟩ := g5 q tg fin l0 c0 r0 hq (by rw [hlk, if_neg h, if_neg hqp]; exact hlq)
        exact ⟨fin', c', hl', fun _ => hcc (hoff q hqp)⟩
    · intro q hq hn
      apply g6 q hq
      obtain ⟨tg, l0, c0, r0, hlq⟩ := hn
      have hqp : q ≠ p := by rintro rfl; exact hpd (lookup_dom _ _ _ hlq)
      by_cases h : q = hp
      · subst q; exact ⟨_, _, _, _, hh2⟩
      · exact ⟨tg, l0, c0, r0, by rw [hlk, if_neg h, if_neg hqp]; exact hlq⟩
    · intro w hw
      cases rc with
      | Rerr e => cases he; cases hw
      | Rval vs =>
        obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ hc
        cases he
        cases hw
        obtain ⟨v', hm, hlv⟩ := g7 v rfl
        have htp := hlv _ _ _ _ hp2
        refine ⟨.RefPtr False p, ?_, ?_⟩
        · refine F.M_cons s'.refs (fdomsub ta.refs hp) p fa tag' _ R.reverse v v' _ L.reverse ⟨?_, ?_, ?_, ?_, hpa, hpd⟩
          · rw [delete_comm]
            refine F.M_del fa s'.refs (fdomsub ta.refs p) v v' hp tag l p rr
              ⟨F.M_old _ _ _ _ _ _ hm hdom, ?_, ?_, hpd, hpa⟩
            · rw [lookup_delete, if_neg hne]; exact hta
            · intro h
              obtain ⟨w, hw⟩ := dom_look _ _ h
              rw [lookup_delete, if_pos rfl] at hw
              cases hw
          · rw [← hR]; exact rel_reverse _ _ _ (list_sub F (env_vars hen hwr) g3)
          · rw [← hL]; exact rel_reverse _ _ _ (list_sub F (env_vars hen hwl) g3)
          · rw [lookup_delete, if_neg (Ne.symm hne)]; exact htp
        · intro tg l0 c0 r0 hlq
          rw [hl] at hlq
          cases hlq
          exact hta

end
end Aux.M11PartE
