import CakeML.Aux.M11PartE.Cb

/-! Finalisation of mutable blocks and the simulation of wrapper code. -/

open Classical HOL bvi_tmc backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel exc_rel)
noncomputable section
namespace Aux.M11PartE

variable {X : Rels}

theorem finalise_base (F : Facts X) {f' : Fm} {u t : Rf} {v1 v2 : bvlSem.v} (hs : StateRefRel X f' u t)
    (hv : X.V f' v1 v2) (fuel : Nat) : bviSem.Aux.finaliseFuel (fuel + 1) v2 t = some (v2, t) := by
  cases v2 with
  | RefPtr b m =>
    obtain ⟨n, rfl⟩ := F.V_ref' _ _ _ _ hv
    obtain ⟨m', he, hl⟩ := F.V_ref _ _ _ _ hv
    cases he
    have hd : n ∈ FDOM u := by rw [← hs.1]; exact lookup_dom f' n _ hl
    obtain ⟨w, hw⟩ := dom_look u n hd
    obtain ⟨j, w', hj, hr, ht⟩ := hs.2 n w hw
    rw [hl] at hj
    cases hj
    rcases F.R_cases _ _ _ hr with ⟨tm, x, y, _, rfl, _⟩ | ⟨p, l, _, rfl⟩ | ⟨l, l', _, rfl⟩ <;>
      simp [bviSem.Aux.finaliseFuel, ht]
  | _ => rfl

theorem finalise_sim (F : Facts X) {f f' : Fm} {u ro : Rf} : ∀ (fuel : Nat) (t : Rf) (v1 v2 : bvlSem.v),
    FCARD t < fuel → StateRefRel X f' u t → X.M f' ro t v1 v2 → Still f ro t →
    ∃ v3 t', bviSem.Aux.finaliseFuel fuel v2 t = some (v3, t') ∧ X.V f' v1 v3 ∧ StateRefRel X f' u t' ∧
      Unch f' t t' EMPTY ∧ Still f ro t' := by
  intro fuel
  induction fuel with
  | zero => intro t v1 v2 h; omega
  | succ fuel ih =>
    intro t v1 v2 hb hs hm hh
    rcases F.M_cases _ _ _ _ _ hm with hv | ⟨tag, ptr, left', child', right', left, right, child, rfl, hpr, hpo, hl, rfl,
      hleft, hc, hright⟩
    · exact ⟨v2, t, finalise_base F hs hv fuel, hv, hs, fun _ _ _ _ _ _ _ hl => ⟨_, _, hl, fun _ => rfl⟩, hh⟩
    · have hdel := card_delete_lt t ptr _ hl
      have hh1 : Still f ro (fdomsub t ptr) := by
        intro q hq hn
        have hqp : q ≠ ptr := by
          rintro rfl
          obtain ⟨_, _, _, _, hlq⟩ := hn
          exact hpo (lookup_dom _ _ _ hlq)
        obtain ⟨a, b, c, d, hlq⟩ := hh q hq hn
        exact ⟨a, b, c, d, by rw [lookup_delete, if_neg hqp]; exact hlq⟩
      obtain ⟨v3, t', hfin, hv, hs', hu, hh'⟩ := ih (fdomsub t ptr) child child' (by omega) (refs_delete hs hpr) hc hh1
      refine ⟨.Block tag (left' ++ [v3] ++ right'), FUPDATE t' (ptr, .MutBlock tag True left' child' right'),
        ?_, ?_, refs_update hs' hpr _, ?_, ?_⟩
      · simp [bviSem.Aux.finaliseFuel, hl, hfin]
      · exact F.V_block _ _ _ _ (list_append (list_append hleft ⟨hv, trivial⟩) hright)
      · intro q tg fin l c r hq hlq
        by_cases he : q = ptr
        · subst q
          rw [hl] at hlq
          cases hlq
          exact ⟨True, _, look_update_eq _ _ _, fun _ => rfl⟩
        · obtain ⟨fin', c', hl', hcc⟩ := hu q tg fin l c r hq (by rw [lookup_delete, if_neg he]; exact hlq)
          exact ⟨fin', c', (look_update_ne _ _ _ _ he).trans hl', hcc⟩
      · intro q hq hn
        have hqp : q ≠ ptr := by
          rintro rfl
          obtain ⟨_, _, _, _, hlq⟩ := hn
          exact hpo (lookup_dom _ _ _ hlq)
        obtain ⟨a, b, c, d, hlq⟩ := hh' q hq hn
        exact ⟨a, b, c, d, (look_update_ne _ _ _ _ hqp).trans hlq⟩

variable {κ φ : Type}

/-- The wrapper code of a call block computes the block itself. -/
theorem cb_wrapper (F : Facts X) {clock : Nat} (hy : Hyps X κ φ clock) (loc lo tag : Nat) (lv rv : List Nat)
    (child : call_block) {f : Fm} {opt : Prop} {env env2 : List bvlSem.v} {s t : bviSem.state (Nat × κ) φ}
    {s' : bviSem.state κ φ} {r : bviSem.bvi_result}
    (he : bviSem.evaluate ([cb_to_bvi loc (.CallBlock tag lv child rv)], env, s) = (r, t))
    (hw : wf_cb env.length (.CallBlock tag lv child rv)) (hen : EnvRel X opt f env env2) (hs : StateRel X f s s')
    (hk : s.clock ≤ clock) (hr : r ≠ TE) (ho : OptCode loc lo s.code s'.code) :
    PlainEx X f [cb_to_bvi_wrapper tag lv child rv lo] env2 s' r t := by
  obtain ⟨hwl, hwc, hwr, hsm⟩ := hw
  rw [block_eval loc tag lv rv child env s hwl hwr] at he
  cases hc : bviSem.evaluate ([cb_to_bvi loc child], env, s) with
  | mk rc tc =>
  rw [hc] at he
  have hrc : rc ≠ TE := by rintro rfl; cases he; exact hr rfl
  have hpd := fresh_dom s'.refs
  have hpr := fresh_range hs.1
  have hmut := mut_eval (κ := κ) (φ := φ) tag lv rv env2 s' (lv.map (fun n => EL n env2)) (rv.map (fun n => EL n env2))
    (fun u => vars_vals lv env2 (wf_env hen hwl) u) (fun u => vars_vals rv env2 (wf_env hen hwr) u) (by simp)
  generalize (LEAST fun p => ¬ FDOM s'.refs p) = p at hpd hpr hmut
  generalize hL : lv.map (fun n => EL n env2) = L at hmut
  generalize hR : rv.map (fun n => EL n env2) = R at hmut
  have hRl : R.reverse.length = rv.length := by rw [← hR]; simp
  generalize hs1 : ({s' with refs := FUPDATE s'.refs (p, .MutBlock tag False R.reverse (.Number 0) L.reverse)} :
    bviSem.state κ φ) = s1 at hmut
  have hst1 : StateRel X f s s1 := by rw [← hs1]; exact state_update hs hpr _
  have hcode : s1.code = s'.code := by rw [← hs1]
  have hp1 : FLOOKUP s1.refs p = some (.MutBlock tag False R.reverse (.Number 0) L.reverse) := by
    rw [← hs1]; exact look_update_eq _ _ _
  have hlk : ∀ q, q ≠ p → FLOOKUP s1.refs q = FLOOKUP s'.refs q := by
    intro q hq
    rw [← hs1]; exact look_update_ne _ _ _ _ hq
  have hdom : SUBSET (FDOM s'.refs) (FDOM s1.refs) := by
    intro q hq
    obtain ⟨w, hw⟩ := dom_look _ _ hq
    refine lookup_dom _ q w ?_
    rw [hlk]
    · exact hw
    · rintro rfl; exact hpd hq
  have hcore := cb_core F hy loc lo child (ex := [.RefPtr False p]) (ep := .Var 0)
    (ei := .Op (.IntOp (.Const (Int.ofNat rv.length))) []) (ep' := .Var 1)
    (ei' := .Op (.IntOp (.Const (Int.ofNat rv.length))) []) hc hwc (env_relax hen) hst1 hk hrc (by rw [hcode]; exact ho)
    hpr hp1 (by rw [hRl]; exact hsm)
    (fun u => by rw [var_eval 0 _ (by simp)]; rfl)
    (fun u => by rw [const_eval _ hsm, hRl])
    (fun v u => by rw [var_eval 1 _ (by simp)]; rfl)
    (fun v u => by rw [const_eval _ hsm, hRl])
  obtain ⟨ra, fa, ta, hev, g1, g2, g3, g4, g5, g6, g7⟩ := hcore
  have hoff : ∀ q, ¬ q = p → ¬ q ∈ INSERT p EMPTY := fun q h h' => h'.elim h (fun h => h)
  have hfr : OnlyFresh f fa s'.refs := fun n hn hf hd => g4 n hn hf (hdom n hd)
  have hun : Unch f s'.refs ta.refs EMPTY := by
    intro q tg fin l0 c0 r0 hq hlq
    have hqp : q ≠ p := by rintro rfl; exact hpd (lookup_dom _ _ _ hlq)
    obtain ⟨fin', c', hl', hcc⟩ := g5 q tg fin l0 c0 r0 hq (by rw [hlk q hqp]; exact hlq)
    exact ⟨fin', c', hl', fun _ => hcc (hoff q hqp)⟩
  have hst : Still f s'.refs ta.refs := by
    intro q hq hn
    apply g6 q hq
    obtain ⟨tg, l0, c0, r0, hlq⟩ := hn
    have hqp : q ≠ p := by rintro rfl; exact hpd (lookup_dom _ _ _ hlq)
    exact ⟨tg, l0, c0, r0, by rw [hlk q hqp]; exact hlq⟩
  have hev1 : bviSem.evaluate ([cb_to_bvi_worker_aux (shift_cb 1 child) lo 0 rv.length], bvlSem.v.RefPtr False p :: env2, s1) =
      (ra, ta) := by
    rw [aux_workG]
    exact hev
  unfold PlainEx
  rw [cb_to_bvi_wrapper, let_eval _ _ _ _ _ _ hmut, List.singleton_append, bviSem.evaluate_def.2.2.2.2.1, hev1]
  cases rc with
  | Rerr e =>
    cases he
    cases ra with
    | Rval _ => exact g1.elim
    | Rerr e' => exact ⟨ta, fa, _, rfl, g1, g2, g3, hfr, hun, hst⟩
  | Rval vs =>
    obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ hc
    cases he
    obtain ⟨v', hm, hlv⟩ := g7 v rfl
    have hpa : ¬ p ∈ FRANGE fa := fresh_not_range g4 (lookup_dom _ _ _ hp1) hpr
    have hm' : X.M fa s'.refs ta.refs
        (.Block tag ((rv.map (fun n => EL n env)).reverse ++ [v] ++ (lv.map (fun n => EL n env)).reverse)) (.RefPtr False p) := by
      refine F.M_cons s'.refs ta.refs p fa tag _ R.reverse v v' _ L.reverse
        ⟨F.M_old _ _ _ _ _ _ hm hdom, ?_, ?_, hlv _ _ _ _ hp1, hpa, hpd⟩
      · rw [← hR]; exact rel_reverse _ _ _ (list_sub F (env_vars hen hwr) g3)
      · rw [← hL]; exact rel_reverse _ _ _ (list_sub F (env_vars hen hwl) g3)
    obtain ⟨v3, t', hfin, hv3, hs3, hu3, hh3⟩ := finalise_sim F (f := f) (FCARD ta.refs + 1) ta.refs _ _
      (Nat.lt_succ_self _) g2.1 hm' hst
    have hra : ∃ vs, ra = Rval vs ∧ vs.length = 1 := by
      cases ra with
      | Rerr _ => exact g1.elim
      | Rval vs =>
        obtain ⟨w, rfl⟩ := bviProps.evaluate_SING_IMP _ _ _ _ _ hev1
        exact ⟨_, rfl, rfl⟩
    obtain ⟨ws, rfl, hwl1⟩ := hra
    obtain ⟨w, rfl⟩ : ∃ w, ws = [w] := by
      cases ws with
      | nil => cases hwl1
      | cons w ws => cases ws with
        | nil => exact ⟨w, rfl⟩
        | cons _ _ => simp at hwl1
    have hfe : bviSem.finalise_cons (.RefPtr False p) ta.refs = some (v3, t') := hfin
    refine ⟨{ta with refs := t'}, fa, Rval [v3], ?_, ⟨hv3, trivial⟩, ⟨hs3, g2.2⟩, g3, hfr, ?_, hh3⟩
    · dsimp only
      rw [bvi_tmc.finalise_cons, bviSem.evaluate_def.2.2.2.2.2.2.2.1, var_eval 1 _ (by simp)]
      have : EL 1 ([w] ++ bvlSem.v.RefPtr False p :: env2) = .RefPtr False p := rfl
      rw [this]
      simp [bviSem.do_app, bviSem.do_app_aux, HOL.REVERSE, hfe]
    · exact unch_trans hfr hun hu3 (fun _ h => h) (fun _ h => h)

end Aux.M11PartE
