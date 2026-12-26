import CakeML.Aux.M11PartG.InlineLabels
import CakeML.Compiler.Backend.Proofs.BvlHandleProof

open Classical
noncomputable section
namespace Aux.M11PartG
open HOL bvl bvlSem bvl_inline backend_common misc bvlProps

/-! ## looking up rewritten code -/

theorem find_code_map (h : Nat → bvl.exp → bvl.exp) (d : Option Nat) (vs : List v) (code : bvlSem.Code) :
    find_code d vs (sptree.map (fun p => (p.1, h p.1 p.2.1, p.2.2)) code) =
      (find_code d vs code).map (fun q => (q.1, h q.1.length q.2)) := by
  cases d with
  | some l =>
    simp only [find_code, _root_.Aux.lookup_map]
    rcases sptree.lookup l code with _ | ⟨n, x, md⟩
    · rfl
    · simp only [Option.map_some]
      by_cases hn : vs.length = n
      · subst hn; simp
      · simp [hn]
  | none =>
    simp only [find_code]
    by_cases h0 : vs = []
    · simp [h0]
    · simp only [h0, if_false]
      cases LAST vs with
      | CodePtr l =>
        simp only [_root_.Aux.lookup_map]
        rcases sptree.lookup l code with _ | ⟨n, x, md⟩
        · rfl
        · simp only [Option.map_some]
          by_cases hn : vs.length = n + 1
          · simp only [hn, if_true, Option.map_some, _root_.Aux.FRONT_eq, List.length_dropLast,
              Nat.add_sub_cancel]
          · simp [hn]
      | _ => rfl

/-! ## removing ticks -/

/-- Rewriting of a code entry by `remove_ticks`. -/
def gTicks (p : Nat × bvl.exp × metadata) : Nat × bvl.exp × metadata :=
  (p.1, remove_ticks_sing p.2.1, p.2.2)

theorem inc_inc {κ φ : Type} (a b : Nat) (t : bvlSem.state κ φ) :
    inc_clock b (inc_clock a t) = inc_clock (a+b) t := by
  simp [inc_clock, Nat.add_assoc]

theorem add_more {κ φ : Type} {xs : List bvl.exp} {env : List v} {t t1 : bvlSem.state κ φ} {r}
    {c1 : Nat} (h : evaluate (xs,env,inc_clock c1 t) = (r,t1))
    (hr : r ≠ .Rerr (.Rabort .Rtimeout_error)) (c2 : Nat) :
    evaluate (xs,env,inc_clock (c1+c2) t) = (r,inc_clock c2 t1) := by
  rw [← inc_inc]; exact evaluate_add_clock _ _ _ _ _ ⟨h, hr⟩ c2

/-- With enough extra clock `xs` gives the result `res` and a state related to `s'`. -/
def Runs {κ φ : Type} (xs : List bvl.exp) (env : List v) (t : bvlSem.state κ φ)
    (res : semanticPrimitives.result (List v) v) (s': bvlSem.state κ φ) : Prop :=
  ∃ ck t', evaluate (xs,env,inc_clock ck t) = (res,t') ∧ MapRel gTicks t' s'

theorem ticks_sim {κ φ : Type} (k : Nat) : ∀ (n : Nat) (xs : List bvl.exp) (env : List v)
    (s t : bvlSem.state κ φ) (res) (s' : bvlSem.state κ φ), s.clock ≤ k → sizeOf xs ≤ n →
    MapRel gTicks t s → evaluate (remove_ticks xs,env,s) = (res,s') → Runs xs env t res s' := by
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro n
  induction n with
  | zero =>
    intro xs env s t res s' _ hn
    cases xs <;> simp at hn
  | succ n ihn =>
  intro xs env s t res s' hk hn hr he
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ := @evaluate_def κ φ
  have call (d : Option Nat) (vs args : List v) (e : bvl.exp) (s1 t1 : bvlSem.state κ φ) (r1)
      (s2 : bvlSem.state κ φ) (h1 : s1.clock ≤ k) (h2 : s1.clock ≠ 0) (h3 : MapRel gTicks t1 s1)
      (h4 : evaluate ([remove_ticks_sing e],args,dec_clock 1 s1) = (r1,s2)) :
      Runs [e] args (dec_clock 1 t1) r1 s2 := by
    refine ihk (k-1) (by omega) _ [e] args (dec_clock 1 s1) (dec_clock 1 t1) r1 s2 ?_
      (Nat.le_refl _) ?_ h4
    · simp only [dec_clock]; omega
    · have := h3.clock (t1.clock - 1)
      have hc : s1.clock = t1.clock := h3.2.2.1
      simp only [dec_clock, hc]; exact this
  match xs, hn, he with
  | [], _, he =>
    simp only [remove_ticks, List.map_nil, e1] at he
    cases he
    exact ⟨0, t, by rw [e1]; rfl, hr⟩
  | x :: y :: xs, hn, he =>
    simp only [List.cons.sizeOf_spec] at hn
    have pos := bvlSem.Aux.positive xs
    have he : evaluate (remove_ticks_sing x :: remove_ticks_sing y :: remove_ticks xs, env, s) =
      (res,s') := he
    rw [e2] at he
    cases h1 : evaluate ([remove_ticks_sing x],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    obtain ⟨c1, t1, g1, m1⟩ := ihn [x] env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr h1
    have hk1 := evaluate_clock _ _ _ _ _ h1
    cases r1 with
    | Rerr e => cases he; exact ⟨c1, t1, by rw [e2, g1], m1⟩
    | Rval v1 =>
      simp only at he
      cases h2 : evaluate (remove_ticks_sing y :: remove_ticks xs,env,s1) with
      | mk r2 s2 =>
      rw [h2] at he
      obtain ⟨c2, t2, g2, m2⟩ := ihn (y::xs) env s1 t1 r2 s2 (by omega)
        (by simp only [List.cons.sizeOf_spec]; omega) m1 h2
      refine ⟨c1+c2, t2, ?_, ?_⟩
      · rw [e2, add_more g1 (by simp)]
        simp only [g2]
        cases r2 <;> (cases he; rfl)
      · cases r2 <;> (cases he; exact m2)
  | [.Var v], _, he =>
    simp only [remove_ticks, List.map_cons, List.map_nil, remove_ticks_sing] at he
    rw [e3] at he
    refine ⟨0, t, ?_, ?_⟩
    · rw [e3]
      split <;> rename_i h <;> simp only [h, if_true, if_false] at he <;> cases he <;> rfl
    · split at he <;> cases he <;> exact hr
  | [.If a b c], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.If.sizeOf_spec] at hn
    simp only [remove_ticks, List.map_cons, List.map_nil, remove_ticks_sing] at he
    rw [e4] at he
    cases h1 : evaluate ([remove_ticks_sing a],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    obtain ⟨c1, t1, g1, m1⟩ := ihn [a] env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr h1
    have hk1 := evaluate_clock _ _ _ _ _ h1
    cases r1 with
    | Rerr e => cases he; exact ⟨c1, t1, by rw [e4, g1], m1⟩
    | Rval v1 =>
      simp only at he
      split at he
      · rename_i hb
        obtain ⟨c2, t2, g2, m2⟩ := ihn [b] env s1 t1 res s' (by omega)
          (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 he
        exact ⟨c1+c2, t2, by rw [e4, add_more g1 (by simp)]; simp only [if_pos hb, g2], m2⟩
      · rename_i hb
        split at he
        · rename_i hb'
          obtain ⟨c2, t2, g2, m2⟩ := ihn [c] env s1 t1 res s' (by omega)
            (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 he
          exact ⟨c1+c2, t2, by
            rw [e4, add_more g1 (by simp)]; simp only [if_neg hb, if_pos hb', g2], m2⟩
        · rename_i hb'
          cases he
          exact ⟨c1, t1, by rw [e4, g1]; simp only [if_neg hb, if_neg hb'], m1⟩
  | [.Let xs e], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Let.sizeOf_spec] at hn
    simp only [remove_ticks, List.map_cons, List.map_nil, remove_ticks_sing,
      remove_ticks_list_eq] at he
    rw [e5] at he
    cases h1 : evaluate (xs.map remove_ticks_sing,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    obtain ⟨c1, t1, g1, m1⟩ := ihn xs env s t r1 s1 hk (by omega) hr h1
    have hk1 := evaluate_clock _ _ _ _ _ h1
    cases r1 with
    | Rerr e => cases he; exact ⟨c1, t1, by rw [e5, g1], m1⟩
    | Rval v1 =>
      simp only at he
      obtain ⟨c2, t2, g2, m2⟩ := ihn [e] (v1++env) s1 t1 res s' (by omega)
        (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 he
      exact ⟨c1+c2, t2, by rw [e5, add_more g1 (by simp)]; simp only [g2], m2⟩
  | [.Raise e], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Raise.sizeOf_spec] at hn
    simp only [remove_ticks, List.map_cons, List.map_nil, remove_ticks_sing] at he
    rw [e6] at he
    cases h1 : evaluate ([remove_ticks_sing e],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    obtain ⟨c1, t1, g1, m1⟩ := ihn [e] env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr h1
    refine ⟨c1, t1, ?_, ?_⟩
    · rw [e6, g1]; cases r1 <;> (cases he; rfl)
    · cases r1 <;> (cases he; exact m1)
  | [.Handle a b], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Handle.sizeOf_spec] at hn
    simp only [remove_ticks, List.map_cons, List.map_nil, remove_ticks_sing] at he
    rw [e7] at he
    cases h1 : evaluate ([remove_ticks_sing a],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    obtain ⟨c1, t1, g1, m1⟩ := ihn [a] env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr h1
    have hk1 := evaluate_clock _ _ _ _ _ h1
    cases r1 with
    | Rval v1 => cases he; exact ⟨c1, t1, by rw [e7, g1], m1⟩
    | Rerr e =>
      cases e with
      | Rabort x => cases he; exact ⟨c1, t1, by rw [e7, g1], m1⟩
      | Rraise v1 =>
        simp only at he
        obtain ⟨c2, t2, g2, m2⟩ := ihn [b] (v1::env) s1 t1 res s' (by omega)
          (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 he
        exact ⟨c1+c2, t2, by rw [e7, add_more g1 (by simp)]; simp only [g2], m2⟩
  | [.Op op xs], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Op.sizeOf_spec] at hn
    simp only [remove_ticks, List.map_cons, List.map_nil, remove_ticks_sing,
      remove_ticks_list_eq] at he
    rw [e8] at he
    cases h1 : evaluate (xs.map remove_ticks_sing,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    obtain ⟨c1, t1, g1, m1⟩ := ihn xs env s t r1 s1 hk (by omega) hr h1
    cases r1 with
    | Rerr e => cases he; exact ⟨c1, t1, by rw [e8, g1], m1⟩
    | Rval v1 =>
      simp only at he
      cases h2 : bvlSem.do_app op (REVERSE v1) t1 with
      | Rerr e =>
        rw [mapRel_app_err m1 op _ e h2] at he
        cases he
        exact ⟨c1, t1, by rw [e8, g1]; simp only [h2], m1⟩
      | Rval p =>
        obtain ⟨s2, m2, h3⟩ := mapRel_app m1 op _ p.1 p.2 h2
        rw [h3] at he
        cases he
        exact ⟨c1, p.2, by rw [e8, g1]; simp only [h2], m2⟩
  | [.Tick e], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Tick.sizeOf_spec] at hn
    simp only [remove_ticks, List.map_cons, List.map_nil, remove_ticks_sing] at he
    obtain ⟨c1, t1, g1, m1⟩ := ihn [e] env s t res s' hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr he
    refine ⟨c1+1, t1, ?_, m1⟩
    rw [e9, if_neg (by simp [inc_clock]), ← g1]
    simp [inc_clock, dec_clock, ← Nat.add_assoc]
  | [.Force loc v], hn, he =>
    simp only [remove_ticks, List.map_cons, List.map_nil, remove_ticks_sing] at he
    rw [e10] at he
    have hrefs : s.refs = t.refs := hr.2.1
    have hcode : s.code = sptree.map gTicks t.code := hr.2.2.2.2.2.1
    have hclock : s.clock = t.clock := hr.2.2.1
    split at he
    · rename_i h; cases he; exact ⟨0, t, by rw [e10, if_pos h]; rfl, hr⟩
    rename_i hlen
    simp only [hrefs] at he
    have fin (r1) (h : evaluate ([.Force loc v],env,t) = (r1,t)) (h' : (r1,s) = (res,s')) :
        Runs [.Force loc v] env t res s' := by
      cases h'; exact ⟨0, t, h, hr⟩
    split at he
    · rename_i x hd
      exact fin _ (by rw [e10, if_neg hlen]; simp only [hd]) he
    · rename_i f hd
      rw [hcode] at he
      have fm := find_code_map (fun _ e => remove_ticks_sing e) (some loc) [EL v env, f] t.code
      have fm : find_code (some loc) [EL v env, f] (sptree.map gTicks t.code) = _ := fm
      rw [fm] at he
      cases h2 : find_code (some loc) [EL v env, f] t.code with
      | none =>
        rw [h2] at he
        exact fin _ (by rw [e10, if_neg hlen]; simp only [hd, h2]) he
      | some q =>
        obtain ⟨args, e⟩ := q
        rw [h2] at he
        simp only [Option.map_some] at he
        split at he
        · rename_i h0
          cases he
          refine ⟨0, {t with clock := 0}, ?_, by
            have := hr.clock 0
            simp only [hrefs, hcode] at this; exact this⟩
          show evaluate ([.Force loc v],env,t) = _
          rw [e10, if_neg hlen]; simp only [hd, h2, if_pos (hclock ▸ h0)]
        · rename_i h0
          obtain ⟨c2, t2, g2, m2⟩ := call none [] args e s t res s' hk h0 hr he
          refine ⟨c2, t2, ?_, m2⟩
          rw [e10, if_neg hlen]
          have e0 : (inc_clock c2 t).refs = t.refs := rfl
          have e0' : (inc_clock c2 t).code = t.code := rfl
          simp only [e0, e0', hd, h2]
          rw [if_neg (by simp only [inc_clock]; omega), ← g2]
          have : dec_clock 1 (inc_clock c2 t) = inc_clock c2 (dec_clock 1 t) := by
            simp only [inc_clock, dec_clock, bvlSem.state.mk.injEq, true_and, and_true]; omega
          rw [this]
    · rename_i h1 h2
      refine fin _ ?_ he
      rw [e10, if_neg hlen]
      simp only
  | [.Call ticks d xs], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Call.sizeOf_spec] at hn
    simp only [remove_ticks, List.map_cons, List.map_nil, remove_ticks_sing,
      remove_ticks_list_eq] at he
    rw [e11] at he
    cases h1 : evaluate (xs.map remove_ticks_sing,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    obtain ⟨c1, t1, g1, m1⟩ := ihn xs env s t r1 s1 hk (by omega) hr h1
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hcode : s1.code = sptree.map gTicks t1.code := m1.2.2.2.2.2.1
    have hclock : s1.clock = t1.clock := m1.2.2.1
    cases r1 with
    | Rerr e => cases he; exact ⟨c1, t1, by rw [e11, g1], m1⟩
    | Rval vs =>
      simp only at he
      rw [hcode] at he
      have fm := find_code_map (fun _ e => remove_ticks_sing e) d vs t1.code
      have fm : find_code d vs (sptree.map gTicks t1.code) = _ := fm
      rw [fm] at he
      cases h2 : find_code d vs t1.code with
      | none =>
        rw [h2] at he
        cases he
        exact ⟨c1, t1, by rw [e11, g1]; simp only [h2], m1⟩
      | some q =>
        obtain ⟨args, e⟩ := q
        rw [h2] at he
        simp only [Option.map_some] at he
        split at he
        · rename_i h0
          cases he
          refine ⟨c1, {t1 with clock := 0}, ?_, by
            have := m1.clock 0
            simp only [hcode] at this; exact this⟩
          rw [e11, g1]; simp only [h2]; rw [if_pos (by omega)]
        · rename_i h0
          obtain ⟨c2, t2, g2, m2⟩ := call none [] args e s1 t1 res s' (by omega) (by omega) m1 he
          refine ⟨c1+(c2+ticks), t2, ?_, m2⟩
          rw [e11, add_more g1 (by simp)]
          have e0' : (inc_clock (c2+ticks) t1).code = t1.code := rfl
          simp only [e0', h2]
          rw [if_neg (by simp only [inc_clock]; omega), ← g2]
          have : dec_clock (ticks+1) (inc_clock (c2+ticks) t1) = inc_clock c2 (dec_clock 1 t1) := by
            simp only [inc_clock, dec_clock, bvlSem.state.mk.injEq, true_and, and_true]; omega
          rw [this]

/-! ## the let/op pass -/

/-- Rewriting of a code entry by the last pass. -/
def gLet (q : Prop) (l : Nat) (p : Nat × bvl.exp × metadata) : Nat × bvl.exp × metadata :=
  (p.1, bvl_handle.compile_any q l p.1 (let_op_sing p.2.1), p.2.2)

theorem var_list_eval {κ φ : Type} {α : Type} (zs : List bvl.exp) : ∀ (n : Nat) (ys : List α)
    (pre vs env : List v) (s : bvlSem.state κ φ), var_list n zs ys → pre.length = n →
    vs.length = ys.length → evaluate (zs, pre ++ vs ++ env, s) = (.Rval vs, s) := by
  induction zs with
  | nil =>
    intro n ys pre vs env s h _ hl
    cases ys with
    | nil => cases vs with
      | nil => rw [evaluate_def.1]
      | cons => simp at hl
    | cons => simp [var_list] at h
  | cons z zs ih =>
    intro n ys pre vs env s h hp hl
    cases z <;> cases ys <;> simp only [var_list] at h
    rename_i m y ys
    cases vs with
    | nil => simp at hl
    | cons w vs =>
      obtain ⟨rfl, h⟩ := h
      have h1 := ih (m+1) ys (pre ++ [w]) vs env s h (by simp [hp]) (by simpa using hl)
      have h1 : evaluate (zs, pre ++ w :: vs ++ env, s) = (.Rval vs, s) := by simpa using h1
      have h2 : evaluate ([.Var m], pre ++ w :: vs ++ env, s) = (.Rval [w], s) := by
        rw [evaluate_def.2.2.1, if_pos (by simp [LENGTH, ← hp])]
        rw [_root_.Aux.EL_eq m _ (by simp [← hp])]
        simp [← hp]
      rw [evaluate_CONS, h2]
      simp only [h1, HD]

theorem let_sim {κ φ : Type} (q : Prop) (l : Nat) (k : Nat) :
    ∀ (n : Nat) (xs : List bvl.exp) (env : List v)
    (s t : bvlSem.state κ φ) (res) (s' : bvlSem.state κ φ), s.clock ≤ k → sizeOf xs ≤ n →
    MapRel (gLet q l) s t → evaluate (xs,env,s) = (res,s') → res ≠ .Rerr (.Rabort .Rtype_error) →
    ∃ t', evaluate (xs.map let_op_one,env,t) = (res,t') ∧ MapRel (gLet q l) s' t' := by
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro n
  induction n with
  | zero =>
    intro xs env s t res s' _ hn
    cases xs <;> simp at hn
  | succ n ihn =>
  intro xs env s t res s' hk hn hr he hres
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ := @evaluate_def κ φ
  have call (args : List v) (e : bvl.exp) (s1 t1 : bvlSem.state κ φ) (m : Nat)
      (h1 : s1.clock ≤ k) (h2 : ¬ s1.clock < m + 1) (h3 : MapRel (gLet q l) s1 t1)
      (h4 : evaluate ([e],args,dec_clock (m+1) s1) = (res,s')) :
      ∃ t', evaluate ([bvl_handle.compile_any q l args.length (let_op_sing e)],args,
        dec_clock (m+1) t1) = (res,t') ∧ MapRel (gLet q l) s' t' := by
    obtain ⟨t', g, m'⟩ := ihk (k-1) (by omega) _ [e] args (dec_clock (m+1) s1) (dec_clock (m+1) t1)
      res s' (by simp only [dec_clock]; omega) (Nat.le_refl _) (by
        have := h3.clock (s1.clock - (m+1))
        have hc : t1.clock = s1.clock := h3.2.2.1
        simp only [dec_clock, hc]; exact this) h4 hres
    exact ⟨t', bvl_handleProof.compile_any_correct (κ := κ) (φ := φ) ⟨g, hres, rfl⟩, m'⟩
  match xs, hn, he with
  | [], _, he =>
    rw [e1] at he
    cases he
    exact ⟨t, by rw [List.map_nil, e1], hr⟩
  | x :: y :: xs, hn, he =>
    simp only [List.cons.sizeOf_spec] at hn
    have pos := bvlSem.Aux.positive xs
    rw [e2] at he
    show ∃ t', evaluate (let_op_one x :: let_op_one y :: xs.map let_op_one,env,t) = _ ∧ _
    cases h1 : evaluate ([x],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn [x] env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr h1 hr1
    simp only [List.map_cons, List.map_nil] at g1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [e2, g1], m1⟩
    | Rval v1 =>
      simp only at he
      cases h2 : evaluate (y::xs,env,s1) with
      | mk r2 s2 =>
      rw [h2] at he
      have hr2 : r2 ≠ .Rerr (.Rabort .Rtype_error) := by
        rintro rfl; cases he; exact hres rfl
      obtain ⟨t2, g2, m2⟩ := ihn (y::xs) env s1 t1 r2 s2 (by omega)
        (by simp only [List.cons.sizeOf_spec]; omega) m1 h2 hr2
      simp only [List.map_cons] at g2
      refine ⟨t2, ?_, ?_⟩
      · rw [e2, g1]
        simp only [g2]
        cases r2 <;> (cases he; rfl)
      · cases r2 <;> (cases he; exact m2)
  | [.Var v], _, he =>
    simp only [List.map_cons, List.map_nil, let_op_one]
    rw [e3] at he ⊢
    split at he
    · rename_i h; cases he; exact ⟨t, by rw [if_pos h], hr⟩
    · cases he; exact absurd rfl hres
  | [.If a b c], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.If.sizeOf_spec] at hn
    simp only [List.map_cons, List.map_nil, let_op_one]
    rw [e4] at he
    cases h1 : evaluate ([a],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn [a] env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr h1 hr1
    simp only [List.map_cons, List.map_nil] at g1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [e4, g1], m1⟩
    | Rval v1 =>
      simp only at he
      split at he
      · rename_i hb
        obtain ⟨t2, g2, m2⟩ := ihn [b] env s1 t1 res s' (by omega)
          (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 he hres
        exact ⟨t2, by rw [e4, g1]; simp only [if_pos hb]; exact g2, m2⟩
      · rename_i hb
        split at he
        · rename_i hb'
          obtain ⟨t2, g2, m2⟩ := ihn [c] env s1 t1 res s' (by omega)
            (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 he hres
          exact ⟨t2, by rw [e4, g1]; simp only [if_neg hb, if_pos hb']; exact g2, m2⟩
        · cases he; exact absurd rfl hres
  | [.Let xs e], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Let.sizeOf_spec] at hn
    simp only [List.map_cons, List.map_nil, let_op_one, let_op_list_eq]
    rw [e5] at he
    cases h1 : evaluate (xs,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn xs env s t r1 s1 hk (by omega) hr h1 hr1
    cases r1 with
    | Rerr e =>
      cases he
      refine ⟨t1, ?_, m1⟩
      split
      · rw [e8, g1]
      · rw [e5, g1]
    | Rval v1 =>
      simp only at he
      obtain ⟨t2, g2, m2⟩ := ihn [e] (v1++env) s1 t1 res s' (by omega)
        (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 he hres
      simp only [List.map_cons, List.map_nil] at g2
      refine ⟨t2, ?_, m2⟩
      split
      · rename_i op h
        obtain ⟨zs, h, hv⟩ := dest_op_some h
        have hl := evaluate_IMP_LENGTH _ _ _ _ _ g1
        have hz := var_list_eval zs 0 _ [] v1 env t1 hv rfl hl.symm
        rw [h, e8] at g2
        simp only [List.nil_append] at hz
        rw [hz] at g2
        rw [e8, g1]; exact g2
      · rw [e5, g1]; exact g2
  | [.Raise e], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Raise.sizeOf_spec] at hn
    simp only [List.map_cons, List.map_nil, let_op_one]
    rw [e6] at he
    cases h1 : evaluate ([e],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn [e] env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr h1 hr1
    simp only [List.map_cons, List.map_nil] at g1
    refine ⟨t1, ?_, ?_⟩
    · rw [e6, g1]; cases r1 <;> (cases he; rfl)
    · cases r1 <;> (cases he; exact m1)
  | [.Handle a b], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Handle.sizeOf_spec] at hn
    simp only [List.map_cons, List.map_nil, let_op_one]
    rw [e7] at he
    cases h1 : evaluate ([a],env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn [a] env s t r1 s1 hk
      (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) hr h1 hr1
    simp only [List.map_cons, List.map_nil] at g1
    cases r1 with
    | Rval v1 => cases he; exact ⟨t1, by rw [e7, g1], m1⟩
    | Rerr e =>
      cases e with
      | Rabort x => cases he; exact ⟨t1, by rw [e7, g1], m1⟩
      | Rraise v1 =>
        simp only at he
        obtain ⟨t2, g2, m2⟩ := ihn [b] (v1::env) s1 t1 res s' (by omega)
          (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) m1 he hres
        exact ⟨t2, by rw [e7, g1]; exact g2, m2⟩
  | [.Op op xs], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Op.sizeOf_spec] at hn
    simp only [List.map_cons, List.map_nil, let_op_one, let_op_list_eq]
    rw [e8] at he
    cases h1 : evaluate (xs,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn xs env s t r1 s1 hk (by omega) hr h1 hr1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [e8, g1], m1⟩
    | Rval v1 =>
      simp only at he
      cases h2 : bvlSem.do_app op (REVERSE v1) s1 with
      | Rerr e =>
        have h3 := mapRel_app_err m1 op _ e h2
        rw [h2] at he
        cases he
        exact ⟨t1, by rw [e8, g1]; simp only [h3], m1⟩
      | Rval p =>
        obtain ⟨t2, m2, h3⟩ := mapRel_app m1 op _ p.1 p.2 h2
        rw [h2] at he
        cases he
        exact ⟨t2, by rw [e8, g1]; simp only [h3], m2⟩
  | [.Tick e], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Tick.sizeOf_spec] at hn
    simp only [List.map_cons, List.map_nil, let_op_one]
    have hclock : t.clock = s.clock := hr.2.2.1
    rw [e9] at he ⊢
    rw [hclock]
    split at he
    · rename_i h; cases he; exact ⟨t, by rw [if_pos h], hr⟩
    · rename_i h
      obtain ⟨t1, g1, m1⟩ := ihn [e] env (dec_clock 1 s) (dec_clock 1 t) res s'
        (by simp only [dec_clock]; omega)
        (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega) (by
          have := hr.clock (s.clock - 1)
          simp only [dec_clock, hclock]; exact this) he hres
      exact ⟨t1, by rw [if_neg h]; exact g1, m1⟩
  | [.Force loc v], hn, he =>
    simp only [List.map_cons, List.map_nil, let_op_one]
    rw [e10] at he ⊢
    have hrefs : t.refs = s.refs := hr.2.1
    have hcode : t.code = sptree.map (gLet q l) s.code := hr.2.2.2.2.2.1
    have hclock : t.clock = s.clock := hr.2.2.1
    split at he
    · cases he; exact absurd rfl hres
    rename_i hlen
    rw [if_neg hlen]
    simp only at he ⊢
    rw [hrefs, hclock]
    have fm := find_code_map (fun a e => bvl_handle.compile_any q l a (let_op_sing e))
    split at he
    · rename_i x hd
      cases he
      exact ⟨t, rfl, hr⟩
    · rename_i f hd
      have fm : find_code (some loc) [EL v env, f] (sptree.map (gLet q l) s.code) = _ := fm _ _ _
      simp only [hcode, fm]
      cases h2 : find_code (some loc) [EL v env, f] s.code with
      | none => rw [h2] at he; cases he; exact absurd rfl hres
      | some p =>
        obtain ⟨args, e⟩ := p
        rw [h2] at he
        simp only [Option.map_some] at he ⊢
        split at he
        · rename_i h0
          cases he
          refine ⟨{t with clock := 0}, by rw [if_pos h0]; simp only [hcode, hrefs], hr.clock 0⟩
        · rename_i h0
          rw [if_neg h0]
          exact call args e s t 0 hk (by omega) hr he
    · cases he; exact absurd rfl hres
  | [.Call ticks d xs], hn, he =>
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.Call.sizeOf_spec] at hn
    simp only [List.map_cons, List.map_nil, let_op_one, let_op_list_eq]
    rw [e11] at he
    cases h1 : evaluate (xs,env,s) with
    | mk r1 s1 =>
    rw [h1] at he
    have hr1 : r1 ≠ .Rerr (.Rabort .Rtype_error) := by
      rintro rfl; cases he; exact hres rfl
    obtain ⟨t1, g1, m1⟩ := ihn xs env s t r1 s1 hk (by omega) hr h1 hr1
    have hk1 := evaluate_clock _ _ _ _ _ h1
    have hcode : t1.code = sptree.map (gLet q l) s1.code := m1.2.2.2.2.2.1
    have hclock : t1.clock = s1.clock := m1.2.2.1
    cases r1 with
    | Rerr e => cases he; exact ⟨t1, by rw [e11, g1], m1⟩
    | Rval vs =>
      simp only at he
      have fm := find_code_map (fun a e => bvl_handle.compile_any q l a (let_op_sing e)) d vs s1.code
      have fm : find_code d vs t1.code = (find_code d vs s1.code).map
          (fun p => (p.1, bvl_handle.compile_any q l p.1.length (let_op_sing p.2))) := by
        rw [hcode]; exact fm
      rw [e11, g1]
      simp only [fm]
      cases h2 : find_code d vs s1.code with
      | none => rw [h2] at he; cases he; exact absurd rfl hres
      | some p =>
        obtain ⟨args, e⟩ := p
        rw [h2] at he
        simp only [Option.map_some, hclock] at he ⊢
        split at he
        · rename_i h0
          cases he
          exact ⟨{t1 with clock := 0}, by rw [if_pos h0], m1.clock 0⟩
        · rename_i h0
          rw [if_neg h0]
          exact call args e s1 t1 ticks (by omega) h0 m1 he

end Aux.M11PartG
