import CakeML.Aux.M11PartE.Goal

/-! The simulation of all expressions, by induction on the clock and the size. -/

open Classical HOL bvi_tmc backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel exc_rel)
noncomputable section
namespace Aux.M11PartE

/-- The facts on source evaluation and on floated calls that the proof file provides. -/
structure EvalFacts (κ φ : Type) : Prop where
  cb : ∀ (cb : call_block) (n loc : Nat) (x : bvi.exp) (env : List bvlSem.v) (s t : bviSem.state (Nat × κ) φ)
    (r : bviSem.bvi_result) (bs : List bvi.exp), bviSem.evaluate ([x], env, s) = (r, t) →
      bvi_to_cb n loc x = some (bs, cb) → n ≤ env.length →
      bviSem.evaluate ([bvi.exp.Let bs (cb_to_bvi loc cb)], env, s) = (r, t)
  fl : ∀ (n loc : Nat) (x e : bvi.exp) (env : List bvlSem.v) (s : bviSem.state (Nat × κ) φ),
    float_call n loc x = some e → n ≤ env.length → bviSem.evaluate ([x], env, s) = bviSem.evaluate ([e], env, s)
  fs : ∀ (n loc : Nat) (x e : bvi.exp), float_call n loc x = some e → bvi.exp_size e < bvi.exp_size x
  frw : ∀ (n loc : Nat) (x e : bvi.exp) (lo p i : Nat), float_call n loc x = some e →
    rewrite_wrapper loc lo n x = rewrite_wrapper loc lo n e ∧ rewrite_worker loc lo p i n x = rewrite_worker loc lo p i n e

variable {X : Rels} {κ φ : Type}

theorem cb_N (F : Facts X) {n loc : Nat} {x : bvi.exp} {bs : List bvi.exp} {cb : call_block}
    (h : bvi_to_cb n loc x = some (bs, cb)) (hx : X.N x) : ∀ b ∈ bs, X.N b := by
  cases x <;> simp only [bvi_to_cb] at h
  all_goals try contradiction
  · simp only [call_to_cb] at h
    split at h
    · cases h; exact (F.N_call _ _ _ _ hx).1
    · contradiction
  · split at h
    · contradiction
    · next tag ht =>
      split at h
      · next bs' cb' hc =>
        cases h
        exact extracts_pred X.N (fun op es h => (F.N_op op es h).2) (fun ts d es hd h => (F.N_call ts d es hd h).1)
          n loc tag _ bs _ (F.N_op _ _ hx).2 hc
      · contradiction

/-! Compound goals -/

theorem if_goal (F : Facts X) (m : Option Nat) {a b c b' c' : bvi.exp} {env1 env2 : List bvlSem.v} {f : Fm}
    {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ} {r : bviSem.bvi_result}
    (hP : SimP X [a] s) (he : bviSem.evaluate ([bvi.exp.If a b c], env1, s) = (r, t)) (hr : r ≠ TE)
    (hen : EnvRel X False f env1 env2) (hN : X.N a) (hs : StateRel X f s s') (hm : ModeOk m f)
    (hb : ∀ s1 s1' f1 r1 r1', bviSem.evaluate ([a], env1, s) = (r1, s1) → bviSem.evaluate ([a], env2, s') = (r1', s1') →
      bviSem.evaluate ([b], env1, s1) = (r, t) → StateRel X f1 s1 s1' → Ext f f1 s'.refs s1'.refs →
      GoalR X m f1 s1'.refs r t (bviSem.evaluate ([b'], env2, s1')))
    (hc : ∀ s1 s1' f1 r1 r1', bviSem.evaluate ([a], env1, s) = (r1, s1) → bviSem.evaluate ([a], env2, s') = (r1', s1') →
      bviSem.evaluate ([c], env1, s1) = (r, t) → StateRel X f1 s1 s1' → Ext f f1 s'.refs s1'.refs →
      GoalR X m f1 s1'.refs r t (bviSem.evaluate ([c'], env2, s1'))) :
    GoalR X m f s'.refs r t (bviSem.evaluate ([bvi.exp.If a b' c'], env2, s')) := by
  rw [if_eq] at he ⊢
  refine goal_bind F m hP he hr hen (by simpa using hN) hs hm ?_
  intro vs s1 vs' s1' f1 h1 h2 hk hv hst hext
  obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ h1
  obtain ⟨v', rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ h2
  have hvv : X.V f1 v v' := hv.1
  simp only [HD] at hk ⊢
  by_cases ht : bvlSem.Boolv True = v
  · subst ht
    have hv' : v' = bvlSem.Boolv True := F.V_nil _ _ _ hvv
    subst hv'
    rw [if_pos rfl] at hk ⊢
    exact hb _ _ _ _ _ h1 h2 hk hst hext
  · rw [if_neg ht] at hk
    by_cases hf : bvlSem.Boolv False = v
    · subst hf
      have hv' : v' = bvlSem.Boolv False := F.V_nil _ _ _ hvv
      subst hv'
      rw [if_pos rfl] at hk
      rw [if_neg ht, if_pos rfl]
      exact hc _ _ _ _ _ h1 h2 hk hst hext
    · rw [if_neg hf] at hk
      cases hk
      exact (hr rfl).elim

theorem let_goal (F : Facts X) (m : Option Nat) {xs : List bvi.exp} {x y : bvi.exp} {env1 env2 : List bvlSem.v} {f : Fm}
    {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ} {r : bviSem.bvi_result}
    (hP : SimP X xs s) (he : bviSem.evaluate ([bvi.exp.Let xs x], env1, s) = (r, t)) (hr : r ≠ TE)
    (hen : EnvRel X False f env1 env2) (hN : ∀ x ∈ xs, X.N x) (hs : StateRel X f s s') (hm : ModeOk m f)
    (h : ∀ vs s1 vs' s1' f1, bviSem.evaluate (xs, env1, s) = (Rval vs, s1) →
      bviSem.evaluate (xs, env2, s') = (Rval vs', s1') → bviSem.evaluate ([x], vs ++ env1, s1) = (r, t) →
      LIST_REL (X.V f1) vs vs' → StateRel X f1 s1 s1' → Ext f f1 s'.refs s1'.refs →
      GoalR X m f1 s1'.refs r t (bviSem.evaluate ([y], vs' ++ env2, s1'))) :
    GoalR X m f s'.refs r t (bviSem.evaluate ([bvi.exp.Let xs y], env2, s')) := by
  rw [let_eq] at he ⊢
  exact goal_bind F m hP he hr hen hN hs hm h

theorem tick_goal (m : Option Nat) {x y : bvi.exp} {env1 env2 : List bvlSem.v} {f : Fm}
    {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ} {r : bviSem.bvi_result}
    (he : bviSem.evaluate ([bvi.exp.Tick x], env1, s) = (r, t)) (hs : StateRel X f s s')
    (h : s.clock ≠ 0 → bviSem.evaluate ([x], env1, bviSem.dec_clock 1 s) = (r, t) →
      GoalR X m f s'.refs r t (bviSem.evaluate ([y], env2, bviSem.dec_clock 1 s'))) :
    GoalR X m f s'.refs r t (bviSem.evaluate ([bvi.exp.Tick y], env2, s')) := by
  rw [tick_eq] at he ⊢
  rw [hs.2.1]
  by_cases hc : s.clock = 0
  · rw [if_pos hc] at he ⊢
    cases he
    exact goal_err (f' := f) ⟨rfl, hs, ext_refl _ _⟩
  · rw [if_neg hc] at he ⊢
    exact h hc he

theorem cb_W (F : Facts X) (E : EvalFacts κ φ) {x : bvi.exp} {bs : List bvi.exp} {tag : Nat} {lv rv : List Nat}
    {child : call_block} {env1 env2 : List bvlSem.v} {f : Fm} {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ}
    {r : bviSem.bvi_result} {loc lo : Nat} (hy : Hyps X κ φ s.clock) (hP : SimP X bs s)
    (he : bviSem.evaluate ([x], env1, s) = (r, t)) (hr : r ≠ TE) (hen : EnvRel X False f env1 env2) (hN : X.N x)
    (hs : StateRel X f s s') (ho : OptCode loc lo s.code s'.code)
    (hcb : bvi_to_cb env1.length loc x = some (bs, .CallBlock tag lv child rv)) :
    GoalR X none f s'.refs r t (bviSem.evaluate ([bvi.exp.Let bs (cb_to_bvi_wrapper tag lv child rv lo)], env2, s')) := by
  refine let_goal F none hP (E.cb _ _ _ _ _ _ _ _ _ he hcb (Nat.le_refl _)) hr hen (cb_N F hcb hN) hs (mode_none f) ?_
  intro vs s1 vs' s1' f1 h1 h2 hk hv hst hext
  have hlen := bviProps.evaluate_IMP_LENGTH _ _ _ _ _ h1
  exact cb_wrapper F hy loc lo tag lv rv child hk
    (wf_cb_expand bs.length _ _ ⟨bvi_to_cb_wf _ _ _ _ _ hcb, by rw [List.length_append]; omega⟩)
    (env_append (env_sub F hen hext.1) hv) hst (bviSem.evaluate_clock _ _ _ _ _ h1) hr (opt_mono ho h1 h2)

theorem cb_K (F : Facts X) (E : EvalFacts κ φ) {x : bvi.exp} {bs : List bvi.exp} {cb : call_block}
    {env1 env2 : List bvlSem.v} {f : Fm} {s t : bviSem.state (Nat × κ) φ} {s' : bviSem.state κ φ}
    {r : bviSem.bvi_result} {loc lo p hp : Nat} (hy : Hyps X κ φ s.clock) (hP : SimP X bs s)
    (he : bviSem.evaluate ([x], env1, s) = (r, t)) (hr : r ≠ TE) (hen : EnvRel X False f env1 env2) (hN : X.N x)
    (hs : StateRel X f s s') (ho : OptCode loc lo s.code s'.code) (hh : Hole f env2 s'.refs p hp)
    (hcb : bvi_to_cb env1.length loc x = some (bs, cb)) :
    GoalR X (some hp) f s'.refs r t
      (bviSem.evaluate ([bvi.exp.Let bs (cb_to_bvi_worker cb lo (bs.length + p) (bs.length + (p + 1)))], env2, s')) := by
  refine let_goal F (some hp) hP (E.cb _ _ _ _ _ _ _ _ _ he hcb (Nat.le_refl _)) hr hen (cb_N F hcb hN) hs
    (mode_some hh.1) ?_
  intro vs s1 vs' s1' f1 h1 h2 hk hv hst hext
  have hlen := bviProps.evaluate_IMP_LENGTH _ _ _ _ _ h1
  have hlen' := bviProps.evaluate_IMP_LENGTH _ _ _ _ _ h2
  obtain ⟨g1, g2, g3, tag, l, c, rr, g4, g5, g6⟩ := hole_ext (vs := vs') hh hext
  have hp1 : bs.length + p = p + vs'.length := by omega
  have hp2 : bs.length + (p + 1) = p + vs'.length + 1 := by omega
  have hv1 : ∀ (v : bvlSem.v) (n : Nat), EL (n + 1) (v :: (vs' ++ env2)) = EL n (vs' ++ env2) := fun _ _ => rfl
  have hcore := cb_core F hy loc lo cb (ex := []) (ep := .Var (p + vs'.length)) (ei := .Var (p + vs'.length + 1))
    (ep' := .Var (p + vs'.length + 1)) (ei' := .Var (p + vs'.length + 1 + 1)) hk
    (wf_cb_expand bs.length _ _ ⟨bvi_to_cb_wf _ _ _ _ _ hcb, by rw [List.length_append]; omega⟩)
    (env_append (env_sub F hen hext.1) hv) hst (bviSem.evaluate_clock _ _ _ _ _ h1) hr (opt_mono ho h1 h2) g1 g4 g6
    (fun u => by rw [List.nil_append, var_eval _ _ (by omega), g3])
    (fun u => by rw [List.nil_append, var_eval _ _ (by omega), g5])
    (fun v u => by rw [List.nil_append, var_eval _ _ (by simp only [List.length_cons]; omega), hv1, g3])
    (fun v u => by rw [List.nil_append, var_eval _ _ (by simp only [List.length_cons]; omega), hv1, g5])
  rw [List.length_nil, shift_cb_zero] at hcore
  rw [hp1, hp2, worker_workG]
  exact fill_goal hcore

/-! The cases -/

theorem sim_nil (s : bviSem.state (Nat × κ) φ) : SimP X [] s := by
  intro env1 env2 f s' r t he _ _ _ hs
  rw [bviSem.evaluate_def.1] at he ⊢
  cases he
  exact ⟨s', f, _, rfl, trivial, hs, ext_refl _ _⟩

theorem size_head (x y : bvi.exp) (xs : List bvi.exp) :
    HOL.list_size bvi.exp_size [x] < HOL.list_size bvi.exp_size (x :: y :: xs) := by
  simp only [HOL.list_size]; omega

theorem size_tail (x y : bvi.exp) (xs : List bvi.exp) :
    HOL.list_size bvi.exp_size (y :: xs) < HOL.list_size bvi.exp_size (x :: y :: xs) := by
  simp only [HOL.list_size]; omega

theorem sim_cons (F : Facts X) {x y : bvi.exp} {xs : List bvi.exp} {s : bviSem.state (Nat × κ) φ}
    (ih : IH X (x :: y :: xs) s) : SimP X (x :: y :: xs) s := by
  intro env1 env2 f s' r t he hr hen hN hs
  rw [cons_eq] at he ⊢
  refine goal_bind F none (ih [x] s (Or.inr ⟨Nat.le_refl _, size_head x y xs⟩)).1 he hr hen
    (fun z hz => hN z (by simp only [List.mem_singleton] at hz; simp [hz])) hs (mode_none f) ?_
  intro vs s1 vs' s1' f1 h1 h2 hk hv hst hext
  obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ h1
  obtain ⟨v', rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ h2
  refine goal_bind F none
    (ih (y :: xs) s1 (Or.inr ⟨bviSem.evaluate_clock _ _ _ _ _ h1, size_tail x y xs⟩)).1 hk hr (env_sub F hen hext.1)
    (fun z hz => hN z (List.mem_cons_of_mem _ hz)) hst (mode_none f1) ?_
  intro ws s2 ws' s2' f2 _ _ gk gv gst gext
  cases gk
  exact ⟨s2', f2, _, rfl, ⟨F.V_sub _ _ _ _ hv.1 gext.1, gv⟩, gst, ext_refl _ _⟩

theorem sim_var (F : Facts X) (n : Nat) (s : bviSem.state (Nat × κ) φ) : All X [bvi.exp.Var n] s := by
  have hP : SimP X [bvi.exp.Var n] s := by
    intro env1 env2 f s' r t he hr hen _ hs
    by_cases hn : n < env1.length
    · rw [var_eval n env1 hn] at he
      cases he
      rw [var_eval n env2 (Nat.lt_of_lt_of_le hn (env_len hen))]
      exact ⟨s', f, _, rfl, ⟨env_el hen hn, trivial⟩, hs, ext_refl _ _⟩
    · rw [bviSem.evaluate_def.2.2.1, if_neg hn] at he
      cases he
      exact (hr rfl).elim
  refine all_sing hP ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    simp only [rewrite_wrapper] at hw
    contradiction
  · intro env1 env2 f s' r t loc lo p hp he hr hen hN hs _ hh
    simp only [rewrite_worker]
    exact fill_default F hP he hr hen hN hs hh

theorem wrap_or {y y' : bvi.exp} {env1 env2 : List bvlSem.v} {f : Fm} {s t : bviSem.state (Nat × κ) φ}
    {s' : bviSem.state κ φ} {r : bviSem.bvi_result} {loc lo : Nat} (h : All X [y] s)
    (hy : rewrite_wrapper loc lo env1.length y = some y' ∨ y' = y)
    (he : bviSem.evaluate ([y], env1, s) = (r, t)) (hr : r ≠ TE) (hen : EnvRel X False f env1 env2) (hN : X.N y)
    (hs : StateRel X f s s') (ho : OptCode loc lo s.code s'.code) :
    GoalR X none f s'.refs r t (bviSem.evaluate ([y'], env2, s')) := by
  rcases hy with hy | rfl
  · exact (h.2 y rfl).1 env1 env2 f s' r t loc lo y' he hr hen hN hs ho hy
  · exact h.1 env1 env2 f s' r t he hr hen (by simpa using hN) hs

theorem sim_if (F : Facts X) {a b c : bvi.exp} {s : bviSem.state (Nat × κ) φ} (ih : IH X [bvi.exp.If a b c] s) :
    All X [bvi.exp.If a b c] s := by
  have ha : SimP X [a] s := (ih [a] s (Or.inr ⟨Nat.le_refl _, by rw [size_sing, size_sing, size_if]; omega⟩)).1
  have hb : ∀ u : bviSem.state (Nat × κ) φ, u.clock ≤ s.clock → All X [b] u := fun u hu =>
    ih [b] u (Or.inr ⟨hu, by rw [size_sing, size_sing, size_if]; omega⟩)
  have hc : ∀ u : bviSem.state (Nat × κ) φ, u.clock ≤ s.clock → All X [c] u := fun u hu =>
    ih [c] u (Or.inr ⟨hu, by rw [size_sing, size_sing, size_if]; omega⟩)
  refine all_sing ?_ ?_ ?_
  · intro env1 env2 f s' r t he hr hen hN hs
    obtain ⟨n1, n2, n3⟩ := F.N_if _ _ _ (hN _ List.mem_cons_self)
    refine if_goal F none ha he hr hen n1 hs (mode_none f) ?_ ?_
    · intro s1 s1' f1 r1 r1' h1 h2 h3 hst hext
      exact (hb s1 (bviSem.evaluate_clock _ _ _ _ _ h1)).1 env1 env2 f1 s1' r t h3 hr (env_sub F hen hext.1)
        (by simpa using n2) hst
    · intro s1 s1' f1 r1 r1' h1 h2 h3 hst hext
      exact (hc s1 (bviSem.evaluate_clock _ _ _ _ _ h1)).1 env1 env2 f1 s1' r t h3 hr (env_sub F hen hext.1)
        (by simpa using n3) hst
  · intro env1 env2 f s' r t loc lo w he hr hen hN hs ho hw
    obtain ⟨n1, n2, n3⟩ := F.N_if _ _ _ hN
    obtain ⟨b', c', rfl, hb', hc'⟩ : ∃ b' c', w = .If a b' c' ∧
        (rewrite_wrapper loc lo env1.length b = some b' ∨ b' = b) ∧
        (rewrite_wrapper loc lo env1.length c = some c' ∨ c' = c) := by
      simp only [rewrite_wrapper] at hw
      split at hw <;> first
        | contradiction
        | (injection hw with hw; subst w; exact ⟨_, _, rfl, by simp_all, by simp_all⟩)
    refine if_goal F none ha he hr hen n1 hs (mode_none f) ?_ ?_
    · intro s1 s1' f1 r1 r1' h1 h2 h3 hst hext
      exact wrap_or (hb s1 (bviSem.evaluate_clock _ _ _ _ _ h1)) hb' h3 hr (env_sub F hen hext.1) n2 hst
        (opt_mono ho h1 h2)
    · intro s1 s1' f1 r1 r1' h1 h2 h3 hst hext
      exact wrap_or (hc s1 (bviSem.evaluate_clock _ _ _ _ _ h1)) hc' h3 hr (env_sub F hen hext.1) n3 hst
        (opt_mono ho h1 h2)
  · intro env1 env2 f s' r t loc lo p hp he hr hen hN hs ho hh
    obtain ⟨n1, n2, n3⟩ := F.N_if _ _ _ hN
    simp only [rewrite_worker]
    refine if_goal F (some hp) ha he hr hen n1 hs (mode_some hh.1) ?_ ?_
    · intro s1 s1' f1 r1 r1' h1 h2 h3 hst hext
      exact ((hb s1 (bviSem.evaluate_clock _ _ _ _ _ h1)).2 b rfl).2 env1 env2 f1 s1' r t loc lo p hp h3 hr
        (env_sub F hen hext.1) n2 hst (opt_mono ho h1 h2) (hole_ext (vs := []) hh hext)
    · intro s1 s1' f1 r1 r1' h1 h2 h3 hst hext
      exact ((hc s1 (bviSem.evaluate_clock _ _ _ _ _ h1)).2 c rfl).2 env1 env2 f1 s1' r t loc lo p hp h3 hr
        (env_sub F hen hext.1) n3 hst (opt_mono ho h1 h2) (hole_ext (vs := []) hh hext)

theorem sim_let (F : Facts X) (E : EvalFacts κ φ) {xs : List bvi.exp} {x : bvi.exp} {s : bviSem.state (Nat × κ) φ}
    (ih : IH X [bvi.exp.Let xs x] s) : All X [bvi.exp.Let xs x] s := by
  have ha : SimP X xs s := (ih xs s (Or.inr ⟨Nat.le_refl _, by rw [size_sing, size_let]; omega⟩)).1
  have hb : ∀ u : bviSem.state (Nat × κ) φ, u.clock ≤ s.clock → All X [x] u := fun u hu =>
    ih [x] u (Or.inr ⟨hu, by rw [size_sing, size_sing, size_let]; omega⟩)
  have hf : ∀ n loc e, float_call n loc (.Let xs x) = some e → All X [e] s := fun n loc e h =>
    ih [e] s (Or.inr ⟨Nat.le_refl _, by rw [size_sing, size_sing]; have := E.fs n loc _ e h; omega⟩)
  refine all_sing ?_ ?_ ?_
  · intro env1 env2 f s' r t he hr hen hN hs
    obtain ⟨n1, n2⟩ := F.N_let _ _ (hN _ List.mem_cons_self)
    refine let_goal F none ha he hr hen n1 hs (mode_none f) ?_
    intro vs s1 vs' s1' f1 h1 h2 h3 hv hst hext
    exact (hb s1 (bviSem.evaluate_clock _ _ _ _ _ h1)).1 _ _ f1 s1' r t h3 hr (env_append (env_sub F hen hext.1) hv)
      (by simpa using n2) hst
  · intro env1 env2 f s' r t loc lo w he hr hen hN hs ho hw
    obtain ⟨n1, n2⟩ := F.N_let _ _ hN
    cases hfl : float_call env1.length loc (.Let xs x) with
    | some e =>
      rw [(E.frw _ _ _ _ lo 0 0 hfl).1] at hw
      rw [E.fl _ _ _ _ env1 s hfl (Nat.le_refl _)] at he
      exact ((hf _ _ _ hfl).2 e rfl).1 env1 env2 f s' r t loc lo w he hr hen (F.N_float _ _ _ _ hfl hN) hs ho hw
    | none =>
      simp only [rewrite_wrapper, hfl] at hw
      split at hw
      · contradiction
      · next y hy =>
        cases hw
        refine let_goal F none ha he hr hen n1 hs (mode_none f) ?_
        intro vs s1 vs' s1' f1 h1 h2 h3 hv hst hext
        have hl : (vs ++ env1).length = env1.length + xs.length := by
          rw [List.length_append, ← bviProps.evaluate_IMP_LENGTH _ _ _ _ _ h1]; omega
        exact ((hb s1 (bviSem.evaluate_clock _ _ _ _ _ h1)).2 x rfl).1 _ _ f1 s1' r t loc lo y h3 hr
          (env_append (env_sub F hen hext.1) hv) n2 hst (opt_mono ho h1 h2) (by rw [hl]; exact hy)
  · intro env1 env2 f s' r t loc lo p hp he hr hen hN hs ho hh
    obtain ⟨n1, n2⟩ := F.N_let _ _ hN
    cases hfl : float_call env1.length loc (.Let xs x) with
    | some e =>
      rw [(E.frw _ _ _ _ lo p (p + 1) hfl).2]
      rw [E.fl _ _ _ _ env1 s hfl (Nat.le_refl _)] at he
      exact ((hf _ _ _ hfl).2 e rfl).2 env1 env2 f s' r t loc lo p hp he hr hen (F.N_float _ _ _ _ hfl hN) hs ho hh
    | none =>
      simp only [rewrite_worker, hfl]
      refine let_goal F (some hp) ha he hr hen n1 hs (mode_some hh.1) ?_
      intro vs s1 vs' s1' f1 h1 h2 h3 hv hst hext
      have hl1 := bviProps.evaluate_IMP_LENGTH _ _ _ _ _ h1
      have hl2 := bviProps.evaluate_IMP_LENGTH _ _ _ _ _ h2
      have hl : (vs ++ env1).length = env1.length + xs.length := by rw [List.length_append]; omega
      have hk := ((hb s1 (bviSem.evaluate_clock _ _ _ _ _ h1)).2 x rfl).2 _ _ f1 s1' r t loc lo _ hp h3 hr
          (env_append (env_sub F hen hext.1) hv) n2 hst (opt_mono ho h1 h2) (hole_ext (vs := vs') hh hext)
      have hp1 : p + vs'.length + 1 = p + 1 + xs.length := by omega
      have hp2 : p + vs'.length = p + xs.length := by omega
      rw [hp1, hp2, hl] at hk
      exact hk

theorem sim_raise (F : Facts X) {x : bvi.exp} {s : bviSem.state (Nat × κ) φ} (ih : IH X [bvi.exp.Raise x] s) :
    All X [bvi.exp.Raise x] s := by
  have ha : SimP X [x] s := (ih [x] s (Or.inr ⟨Nat.le_refl _, by rw [size_sing, size_sing, size_raise]; omega⟩)).1
  have hP : SimP X [bvi.exp.Raise x] s := by
    intro env1 env2 f s' r t he hr hen hN hs
    rw [raise_eq] at he ⊢
    refine goal_bind F none ha he hr hen (by simpa using F.N_raise _ (hN _ List.mem_cons_self)) hs (mode_none f) ?_
    intro vs s1 vs' s1' f1 h1 h2 hk hv hst hext
    obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ h1
    obtain ⟨v', rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ h2
    cases hk
    exact ⟨s1', f1, _, rfl, hv.1, hst, ext_refl _ _⟩
  refine all_sing hP ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    simp only [rewrite_wrapper] at hw
    contradiction
  · intro env1 env2 f s' r t loc lo p hp he hr hen hN hs _ _
    obtain ⟨t', f', r', ho, h⟩ := hP env1 env2 f s' r t he hr hen (by simpa using hN) hs
    simp only [rewrite_worker]
    have hre : ∃ e, r = Rerr e := by
      rw [raise_eq] at he
      cases hx : bviSem.evaluate ([x], env1, s) with
      | mk r1 s1 =>
        rw [hx] at he
        cases r1 <;> (cases he; exact ⟨_, rfl⟩)
    obtain ⟨e, rfl⟩ := hre
    rw [ho]
    exact goal_err h

theorem sim_return (F : Facts X) {xs : List bvi.exp} {s : bviSem.state (Nat × κ) φ} (ih : IH X [bvi.exp.Return xs] s) :
    All X [bvi.exp.Return xs] s := by
  have ha : SimP X xs s := (ih xs s (Or.inr ⟨Nat.le_refl _, by rw [size_sing, size_return]; omega⟩)).1
  have hP : SimP X [bvi.exp.Return xs] s := by
    intro env1 env2 f s' r t he hr hen hN hs
    rw [return_eq] at he ⊢
    refine goal_bind F none ha he hr hen (F.N_return _ (hN _ List.mem_cons_self)) hs (mode_none f) ?_
    intro vs s1 vs' s1' f1 h1 h2 hk hv hst hext
    cases hk
    exact ⟨s1', f1, _, rfl, hv, hst, ext_refl _ _⟩
  refine all_sing hP ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    simp only [rewrite_wrapper] at hw
    contradiction
  · intro env1 env2 f s' r t loc lo p hp he hr hen hN hs _ hh
    simp only [rewrite_worker]
    exact fill_default F hP he hr hen hN hs hh

theorem sim_tick (F : Facts X) {x : bvi.exp} {s : bviSem.state (Nat × κ) φ} (ih : IH X [bvi.exp.Tick x] s) :
    All X [bvi.exp.Tick x] s := by
  have ha : s.clock ≠ 0 → All X [x] (bviSem.dec_clock 1 s) := fun h =>
    ih [x] _ (Or.inl (by simp only [bviSem.dec_clock]; omega))
  refine all_sing ?_ ?_ ?_
  · intro env1 env2 f s' r t he hr hen hN hs
    exact tick_goal none he hs fun hc h => (ha hc).1 env1 env2 f (bviSem.dec_clock 1 s') r t h hr hen
      (by simpa using F.N_tick _ (hN _ List.mem_cons_self)) (state_dec hs 1)
  · intro env1 env2 f s' r t loc lo w he hr hen hN hs ho hw
    obtain ⟨w', rfl, hw'⟩ : ∃ w', w = .Tick w' ∧ rewrite_wrapper loc lo env1.length x = some w' := by
      simp only [rewrite_wrapper] at hw
      cases he : rewrite_wrapper loc lo env1.length x <;> simp_all
    exact tick_goal none he hs fun hc h => ((ha hc).2 x rfl).1 env1 env2 f (bviSem.dec_clock 1 s') r t loc lo w' h hr hen
      (F.N_tick _ hN) (state_dec hs 1) ho hw'
  · intro env1 env2 f s' r t loc lo p hp he hr hen hN hs ho hh
    simp only [rewrite_worker]
    exact tick_goal (some hp) he hs fun hc h => ((ha hc).2 x rfl).2 env1 env2 f (bviSem.dec_clock 1 s') r t loc lo p hp h
      hr hen (F.N_tick _ hN) (state_dec hs 1) ho hh

theorem sim_op (F : Facts X) (A : AppFacts X κ φ) (E : EvalFacts κ φ) {op : closLang.op} {xs : List bvi.exp}
    {s : bviSem.state (Nat × κ) φ} (ih : IH X [bvi.exp.Op op xs] s) : All X [bvi.exp.Op op xs] s := by
  have ha : SimP X xs s := (ih xs s (Or.inr ⟨Nat.le_refl _, by rw [size_sing, size_op]; omega⟩)).1
  have hbs : ∀ n loc bs cb, bvi_to_cb n loc (.Op op xs) = some (bs, cb) → SimP X bs s := fun n loc bs cb h =>
    (ih bs s (Or.inr ⟨Nat.le_refl _, by rw [size_sing]; have := bvi_to_cb_size _ _ _ _ _ h; omega⟩)).1
  have hP : SimP X [bvi.exp.Op op xs] s := by
    intro env1 env2 f s' r t he hr hen hN hs
    obtain ⟨n1, n2⟩ := F.N_op _ _ (hN _ List.mem_cons_self)
    rw [op_eq] at he ⊢
    refine goal_bind F none ha he hr hen n2 hs (mode_none f) ?_
    intro vs s1 vs' s1' f1 h1 h2 hk hv hst hext
    have hvr : LIST_REL (X.V f1) (REVERSE vs) (REVERSE vs') := rel_reverse _ _ _ hv
    unfold appK at hk ⊢
    cases hd : bviSem.do_app op (REVERSE vs) s1 with
    | Rval q =>
      obtain ⟨v, w⟩ := q
      rw [hd] at hk
      cases hk
      obtain ⟨f2, v', t', g1, g2, g3, g4, g5, g6, g7⟩ := A.1 f1 op _ _ s1 s1' _ v hd n1 hvr hst
      rw [g1]
      exact ⟨t', f2, _, rfl, ⟨g2, trivial⟩, g3, g4, g5, g6, g7⟩
    | Rerr e =>
      rw [hd] at hk
      cases hk
      rcases bviProps.do_app_err _ _ _ _ hd with rfl | ⟨i, x, rfl, rfl⟩
      · exact (hr rfl).elim
      · rw [A.2 i _ _ _ s1' f1 x hd hst hvr]
        exact ⟨s1', f1, _, rfl, rfl, hst, ext_refl _ _⟩
  refine all_sing hP ?_ ?_
  · intro env1 env2 f s' r t loc lo w he hr hen hN hs ho hw
    simp only [rewrite_wrapper] at hw
    split at hw
    · next bs tag lv child rv hcb =>
      cases hw
      exact cb_W F E (ih_hyps ih) (hbs _ _ _ _ hcb) he hr hen hN hs ho hcb
    · contradiction
  · intro env1 env2 f s' r t loc lo p hp he hr hen hN hs ho hh
    cases hcb : bvi_to_cb env1.length loc (.Op op xs) with
    | none =>
      simp only [rewrite_worker, hcb]
      exact fill_default F hP he hr hen hN hs hh
    | some q =>
      obtain ⟨bs, cb⟩ := q
      simp only [rewrite_worker, hcb]
      exact cb_K F E (ih_hyps ih) (hbs _ _ _ _ hcb) he hr hen hN hs ho hh hcb

theorem thunk_rel (F : Facts X) {f : Fm} {v w a : bvlSem.v} {m : ast.thunk_mode} {r1 r2 : Rf}
    (hv : X.V f v w) (hs : StateRefRel X f r1 r2) (h : bviSem.dest_thunk v r1 = .IsThunk m a) :
    ∃ a', bviSem.dest_thunk w r2 = .IsThunk m a' ∧ X.V f a a' := by
  cases v with
  | RefPtr b n =>
    obtain ⟨q, rfl, hq⟩ := F.V_ref _ _ _ _ hv
    cases hl : FLOOKUP r1 n with
    | none => simp only [bviSem.dest_thunk, hl] at h; contradiction
    | some w0 =>
      cases w0 with
      | Thunk m0 v0 =>
        simp only [bviSem.dest_thunk, hl] at h
        by_cases hb : b
        · rw [if_pos hb] at h
          contradiction
        rw [if_neg hb] at h
        cases h
        obtain ⟨j, w', hj, hr, hl'⟩ := hs.2 _ _ hl
        rw [hq] at hj
        cases hj
        rcases F.R_cases _ _ _ hr with ⟨tm, x, y, he, rfl, hxy⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩
        · cases he
          refine ⟨y, ?_, hxy⟩
          simp only [bviSem.dest_thunk, hl']
          rw [if_neg hb]
        · cases he
        · cases he
      | _ => simp only [bviSem.dest_thunk, hl] at h; contradiction
  | _ => cases h

theorem sim_force (F : Facts X) {loc n : Nat} {s : bviSem.state (Nat × κ) φ} (ih : IH X [bvi.exp.Force loc n] s) :
    All X [bvi.exp.Force loc n] s := by
  have hP : SimP X [bvi.exp.Force loc n] s := by
    intro env1 env2 f s' r t he hr hen hN hs
    by_cases hn : n < env1.length
    · have hn' : n < env2.length := Nat.lt_of_lt_of_le hn (env_len hen)
      have hv := env_el hen hn
      cases ht : bviSem.dest_thunk (EL n env1) s.refs with
      | BadRef | NotThunk =>
        rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.1, if_neg (fun h => h hn)] at he
        dsimp only at he
        rw [ht] at he
        cases he
        exact (hr rfl).elim
      | IsThunk m a =>
        obtain ⟨a', ht', haa⟩ := thunk_rel F hv hs.1 ht
        cases m with
        | Evaluated =>
          rw [force_done loc n env1 s hn a ht] at he
          cases he
          rw [force_done loc n env2 s' hn' a' ht']
          exact ⟨s', f, _, rfl, ⟨haa, trivial⟩, hs, ext_refl _ _⟩
        | NotEvaluated =>
          rw [force_eq loc n env1 s hn a ht] at he
          rw [force_eq loc n env2 s' hn' a' ht']
          obtain ⟨hc, hnr⟩ := noRet_inv he hr
          obtain ⟨r', t', f', hc', hp⟩ := callB_sim F (ih_hyps ih) hc hr (vs' := [EL n env2, a']) ⟨hv, haa, trivial⟩ hs
            (Nat.le_refl _)
          rw [hc', noRet_id (plain_noret hp hnr)]
          exact ⟨t', f', r', rfl, hp⟩
    · rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.1, if_pos hn] at he
      cases he
      exact (hr rfl).elim
  refine all_sing hP ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    simp only [rewrite_wrapper] at hw
    contradiction
  · intro env1 env2 f s' r t l lo p hp he hr hen hN hs _ hh
    simp only [rewrite_worker]
    exact fill_default F hP he hr hen hN hs hh

theorem sim_call (F : Facts X) (E : EvalFacts κ φ) {ticks : Nat} {dest : Option Nat} {xs : List bvi.exp}
    {h : Option bvi.exp} {s : bviSem.state (Nat × κ) φ} (ih : IH X [bvi.exp.Call ticks dest xs h] s) :
    All X [bvi.exp.Call ticks dest xs h] s := by
  have ha : SimP X xs s := (ih xs s (Or.inr ⟨Nat.le_refl _, by
    rw [size_sing]; have := size_call_args ticks dest xs h; omega⟩)).1
  have hh : ∀ e, h = some e → ∀ u : bviSem.state (Nat × κ) φ, u.clock ≤ s.clock → SimP X [e] u := by
    rintro e rfl u hu
    exact (ih [e] u (Or.inr ⟨hu, by rw [size_sing, size_sing]; have := size_call_handler ticks dest xs e; omega⟩)).1
  have hbs : ∀ n loc bs cb, bvi_to_cb n loc (.Call ticks dest xs h) = some (bs, cb) → SimP X bs s :=
    fun n loc bs cb h =>
      (ih bs s (Or.inr ⟨Nat.le_refl _, by rw [size_sing]; have := bvi_to_cb_size _ _ _ _ _ h; omega⟩)).1
  have hP : SimP X [bvi.exp.Call ticks dest xs h] s := by
    intro env1 env2 f s' r t he hr hen hN hs
    obtain ⟨n1, n2⟩ := F.N_call _ _ _ _ (hN _ List.mem_cons_self)
    by_cases hd : dest = none ∧ h.isSome
    · rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1, if_pos hd] at he
      cases he
      exact (hr rfl).elim
    rw [call_eq _ _ _ _ _ _ hd] at he ⊢
    refine goal_bind F none ha he hr hen n1 hs (mode_none f) ?_
    intro vs s1 vs' s1' f1 h1 h2 hk hv hst hext
    dsimp only at hk ⊢
    have hclk := bviSem.evaluate_clock _ _ _ _ _ h1
    cases hcb : callB ticks dest vs s1 with
    | mk rb sb =>
    rw [hcb] at hk
    have hrb : rb ≠ TE := by
      rintro rfl
      have : (TE, sb) = (r, t) := by cases h <;> exact hk
      cases this
      exact hr rfl
    obtain ⟨rb', sb', fb, hcb', hpb⟩ := callB_sim F (ih_hyps ih) hcb hrb hv hst hclk
    rw [hcb']
    rcases rb with v | (v | v) | a
    · have : (Rval v, sb) = (r, t) := by cases h <;> exact hk
      cases this
      obtain ⟨v', rfl, _⟩ := result_val hpb.1
      exact ⟨sb', fb, Rval v', by cases h <;> rfl, hpb⟩
    · obtain ⟨e', rfl, hee⟩ := result_err hpb.1
      rcases e' with (v' | v') | a'
      · cases h with
        | none =>
          have : ((Rerr (Rraise (.Exn v)) : bviSem.bvi_result), sb) = (r, t) := hk
          cases this
          exact ⟨sb', fb, _, rfl, hpb⟩
        | some e =>
          have hk' : noRet (bviSem.evaluate ([e], v :: env1, sb)) = (r, t) := hk
          obtain ⟨hk1, hk2⟩ := noRet_inv hk' hr
          obtain ⟨t2, f2, r2, g1, g2⟩ := hh e rfl sb (Nat.le_trans (callB_clock hcb) hclk) (v :: env1) (v' :: env2) fb sb'
            r t hk1 hr (env_append (a := [v]) (b := [v']) (env_sub F (env_sub F hen hext.1) hpb.2.2.1) ⟨hee, trivial⟩)
            (by simpa using n2 e rfl) hpb.2.1
          refine goal_lift F (m := none) (f1 := fb) (r1 := sb'.refs) ⟨t2, f2, r2, ?_, g2⟩ hpb.2.2 (callB_dom hcb')
            (mode_none _)
          change noRet (bviSem.evaluate ([e], v' :: env2, sb')) = _
          rw [g1]
          exact noRet_id (plain_noret g2 hk2)
      · exact hee.elim
      · exact hee.elim
    · have : (TE, sb) = (r, t) := by cases h <;> exact hk
      cases this
      exact (hr rfl).elim
    · have : ((Rerr (Rabort a) : bviSem.bvi_result), sb) = (r, t) := by cases h <;> exact hk
      cases this
      obtain ⟨e', rfl, hee⟩ := result_err hpb.1
      rcases e' with (v' | v') | a'
      · exact hee.elim
      · exact hee.elim
      · exact ⟨sb', fb, _, by cases h <;> rfl, hpb⟩
  refine all_sing hP ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    simp only [rewrite_wrapper] at hw
    contradiction
  · intro env1 env2 f s' r t loc lo p hp he hr hen hN hs ho hho
    cases hcb : bvi_to_cb env1.length loc (.Call ticks dest xs h) with
    | none =>
      simp only [rewrite_worker, hcb]
      exact fill_default F hP he hr hen hN hs hho
    | some q =>
      obtain ⟨bs, cb⟩ := q
      simp only [rewrite_worker, hcb]
      exact cb_K F E (ih_hyps ih) (hbs _ _ _ _ hcb) he hr hen hN hs ho hho hcb

theorem sim_letcall (F : Facts X) {rets ticks dest : Nat} {xs : List bvi.exp} {y : bvi.exp}
    {s : bviSem.state (Nat × κ) φ} (ih : IH X [bvi.exp.LetCall rets ticks dest xs y] s) :
    All X [bvi.exp.LetCall rets ticks dest xs y] s := by
  have ha : SimP X xs s := (ih xs s (Or.inr ⟨Nat.le_refl _, by rw [size_sing, size_letcall]; omega⟩)).1
  have hy : ∀ u : bviSem.state (Nat × κ) φ, u.clock ≤ s.clock → SimP X [y] u := fun u hu =>
    (ih [y] u (Or.inr ⟨hu, by rw [size_sing, size_sing, size_letcall]; omega⟩)).1
  have hP : SimP X [bvi.exp.LetCall rets ticks dest xs y] s := by
    intro env1 env2 f s' r t he hr hen hN hs
    obtain ⟨n1, n2⟩ := F.N_letcall _ _ _ _ _ (hN _ List.mem_cons_self)
    rw [letcall_eq] at he ⊢
    refine goal_bind F none ha he hr hen n1 hs (mode_none f) ?_
    intro vs s1 vs' s1' f1 h1 h2 hk hv hst hext
    dsimp only at hk ⊢
    have hclk := bviSem.evaluate_clock _ _ _ _ _ h1
    cases hcb : callB ticks (some dest) vs s1 with
    | mk rb sb =>
    rw [hcb] at hk
    have hrb : rb ≠ TE := by
      rintro rfl
      have : (TE, sb) = (r, t) := hk
      cases this
      exact hr rfl
    obtain ⟨rb', sb', fb, hcb', hpb⟩ := callB_sim F (ih_hyps ih) hcb hrb hv hst hclk
    rw [hcb']
    rcases rb with v | (v | v) | a
    · have : (TE, sb) = (r, t) := hk
      cases this
      exact (hr rfl).elim
    · have : ((Rerr (Rraise (.Exn v)) : bviSem.bvi_result), sb) = (r, t) := hk
      cases this
      obtain ⟨e', rfl, hee⟩ := result_err hpb.1
      rcases e' with (v' | v') | a'
      · exact ⟨sb', fb, _, rfl, hpb⟩
      · exact hee.elim
      · exact hee.elim
    · obtain ⟨e', rfl, hee⟩ := result_err hpb.1
      rcases e' with (v' | v') | a'
      · exact hee.elim
      · have hvl : LIST_REL (X.V fb) v v' := hee
        have hlen := list_len hvl
        unfold letK at hk ⊢
        dsimp only at hk ⊢
        by_cases hl : v.length = rets
        · rw [if_pos hl] at hk
          rw [if_pos (hlen ▸ hl)]
          refine goal_lift F (m := none) (f1 := fb) (r1 := sb'.refs) ?_ hpb.2.2 (callB_dom hcb') (mode_none _)
          exact hy sb (Nat.le_trans (callB_clock hcb) hclk) (v ++ env1) (v' ++ env2) fb sb' r t hk hr
            (env_append (env_sub F (env_sub F hen hext.1) hpb.2.2.1) hvl) (by simpa using n2) hpb.2.1
        · rw [if_neg hl] at hk
          cases hk
          exact (hr rfl).elim
      · exact hee.elim
    · have : ((Rerr (Rabort a) : bviSem.bvi_result), sb) = (r, t) := hk
      cases this
      obtain ⟨e', rfl, hee⟩ := result_err hpb.1
      rcases e' with (v' | v') | a'
      · exact hee.elim
      · exact hee.elim
      · exact ⟨sb', fb, _, rfl, hpb⟩
  refine all_sing hP ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    simp only [rewrite_wrapper] at hw
    contradiction
  · intro env1 env2 f s' r t loc lo p hp he hr hen hN hs _ hh
    simp only [rewrite_worker]
    exact fill_default F hP he hr hen hN hs hh

/-- The simulation of all expression lists from all states. -/
theorem all_sim (F : Facts X) (A : AppFacts X κ φ) (E : EvalFacts κ φ) :
    ∀ (xs : List bvi.exp) (s : bviSem.state (Nat × κ) φ), All X xs s := by
  have key : ∀ (c n : Nat) (xs : List bvi.exp) (s : bviSem.state (Nat × κ) φ), s.clock = c →
      HOL.list_size bvi.exp_size xs = n → All X xs s := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ihc =>
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihn =>
        intro xs s hc hn
        have ih : IH X xs s := by
          rintro ys u (h | ⟨h1, h2⟩)
          · exact ihc u.clock (by omega) _ ys u rfl rfl
          · rcases Nat.lt_or_ge u.clock s.clock with h | h
            · exact ihc u.clock (by omega) _ ys u rfl rfl
            · exact ihn _ (by omega) ys u (by omega) rfl
        clear ihc ihn
        cases xs with
        | nil => exact ⟨sim_nil s, by intro x h; cases h⟩
        | cons x xs =>
          cases xs with
          | cons y xs => exact ⟨sim_cons F ih, by intro x h; cases h⟩
          | nil =>
            cases x with
            | Var n => exact sim_var F n s
            | If a b c => exact sim_if F ih
            | Let xs x => exact sim_let F E ih
            | Raise x => exact sim_raise F ih
            | Tick x => exact sim_tick F ih
            | Call ticks dest xs h => exact sim_call F E ih
            | Force loc n => exact sim_force F ih
            | Op op xs => exact sim_op F A E ih
            | LetCall r t d xs y => exact sim_letcall F ih
            | Return xs => exact sim_return F ih
  exact fun xs s => key _ _ xs s rfl rfl

theorem hyp_sim (F : Facts X) (A : AppFacts X κ φ) (E : EvalFacts κ φ) (xs : List bvi.exp)
    (s : bviSem.state (Nat × κ) φ) (clock : Nat) : Hyp X xs s clock := all_hyp (all_sim F A E xs s) clock

end Aux.M11PartE
