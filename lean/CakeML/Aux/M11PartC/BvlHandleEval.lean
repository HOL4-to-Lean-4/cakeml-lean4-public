import CakeML.Aux.M11PartC.BvlEval

open Classical
noncomputable section
namespace Aux.M11PartC
open HOL bvl bvlSem bvlProps bvl_handle db_vars
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
local notation "evaluate" => bvlSem.evaluate

variable {κ φ : Type}

/-- agreement of environments on the live variables -/
def VR {α : Type} (l : db_var_set) (env env1 : List α) : Prop :=
  env1.length = env.length ∧ ∀ i, has_var i l → env1[i]? = env[i]?

theorem VR_refl {α : Type} (l : db_var_set) (env : List α) : VR l env env := ⟨rfl, fun _ _ => rfl⟩

theorem VR_union {α : Type} (l1 l2 : db_var_set) (env env1 : List α) :
    VR (mk_Union l1 l2) env env1 ↔ VR l1 env env1 ∧ VR l2 env env1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun i hi => h2 i ((has_var_mk_Union _ _ _).2 (Or.inl hi))⟩,
      ⟨h1, fun i hi => h2 i ((has_var_mk_Union _ _ _).2 (Or.inr hi))⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩
    refine ⟨h1, fun i hi => ?_⟩
    rcases (has_var_mk_Union _ _ _).1 hi with hi | hi
    · exact h2 i hi
    · exact h3 i hi

theorem VR_shift {α : Type} {l : db_var_set} {env env1 vs : List α} {k : Nat} (hk : vs.length = k)
    (h : VR (Shift k l) env env1) : VR l (vs ++ env) (vs ++ env1) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [h1], fun i hi => ?_⟩
  by_cases hik : i < vs.length
  · rw [List.getElem?_append_left hik, List.getElem?_append_left hik]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    apply h2
    simp only [has_var]
    have : i - vs.length + k = i := by omega
    rw [this]; exact hi

theorem VR_lookup {α : Type} {l : db_var_set} {env env1 extra : List α} {i : Nat} (h : VR l env env1)
    (hi : has_var i l) (hlt : i < env.length) : (env1 ++ extra)[i]? = env[i]? := by
  rw [List.getElem?_append_left (by rw [h.1]; exact hlt), h.2 i hi]

theorem isSome_db (l : db_var_set) (n : Nat) :
    (sptree.lookup n (db_to_set l : HOL.num_set)).isSome ↔ has_var n l := by
  rw [lookup_db_to_set]
  cases sptree.lookup n (db_to_set l : HOL.num_set) with
  | none => simp
  | some u => cases u; simp

theorem ALOOKUP_MAPi_off {α : Type} (zs : List α) (n : α) : ∀ off,
    (n ∉ zs → ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x, i + off)) zs) n = none) ∧
    (∀ k, ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x, i + off)) zs) n = some k →
      ∃ j, k = j + off ∧ zs[j]? = some n) ∧
    (n ∈ zs → ∃ k, ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x, i + off)) zs) n = some k) := by
  induction zs with
  | nil => intro off; refine ⟨fun _ => rfl, ?_, ?_⟩ <;> simp [MAPi, ALOOKUP]
  | cons a zs ih =>
    intro off
    have e : (fun (i : Nat) (x : α) => (x, i + 1 + off)) = (fun (i : Nat) (x : α) => (x, i + (off + 1))) := by
      funext i x; congr 1; omega
    obtain ⟨h1, h2, h3⟩ := ih (off + 1)
    simp only [MAPi, ALOOKUP, e]
    refine ⟨?_, ?_, ?_⟩
    · intro hn
      simp only [List.mem_cons, not_or] at hn
      rw [if_neg (fun h => hn.1 h.symm)]
      exact h1 hn.2
    · intro k hk
      split at hk
      · rename_i ha
        cases hk; subst ha
        exact ⟨0, rfl, rfl⟩
      · obtain ⟨j, hj, hz⟩ := h2 k hk
        exact ⟨j + 1, by omega, by simpa using hz⟩
    · intro hn
      split
      · exact ⟨_, rfl⟩
      · rename_i ha
        rcases List.mem_cons.1 hn with h | h
        · exact absurd h.symm ha
        · exact h3 h

theorem ALOOKUP_MAPi_zero {α : Type} (zs : List α) (n : α) :
    (n ∉ zs → ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x, i)) zs) n = none) ∧
    (∀ k, ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x, i)) zs) n = some k → zs[k]? = some n) ∧
    (n ∈ zs → ∃ k, ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x, i)) zs) n = some k) := by
  obtain ⟨h1, h2, h3⟩ := ALOOKUP_MAPi_off zs n 0
  refine ⟨h1, fun k hk => ?_, h3⟩
  obtain ⟨j, rfl, h⟩ := h2 k hk
  exact h

theorem smartlet_eval (xs : List bvl.exp) (x : bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([SmartLet xs x], env, s) = evaluate ([.Let xs x], env, s) := by
  unfold SmartLet
  cases xs with
  | nil => simp only [List.isEmpty_nil, if_true, ev_LetNil]
  | cons a xs => simp

theorem mem_live {α : Type} (fvs : HOL.num_map α) (n i : Nat) :
    i ∈ FILTER (fun n => (sptree.lookup n fvs).isSome) (GENLIST (fun n => n) n) ↔
      i < n ∧ (sptree.lookup i fvs).isSome := by
  rw [_root_.Aux.FILTER_eq, _root_.Aux.GENLIST_eq]
  simp

theorem letlet_eval (l : db_var_set) (y : bvl.exp) (env1 extra : List bvlSem.v) (s : bvlSem.state κ φ) (n : Nat)
    (hn : env1.length = n) :
    ∃ env2 extra', VR l env1 env2 ∧
      evaluate ([LetLet n (db_to_set l) y], env1 ++ extra, s) = evaluate ([y], env2 ++ extra', s) := by
  subst hn
  let zs := FILTER (fun n => (sptree.lookup n (db_to_set l : HOL.num_set)).isSome) (GENLIST (fun n => n) env1.length)
  have hz : ∀ i, i ∈ zs ↔ i < env1.length ∧ has_var i l := by
    intro i; rw [← isSome_db]; exact mem_live _ _ _
  let g : Nat → bvlSem.v := fun i => if has_var i l then EL i env1 else .Number 0
  refine ⟨(List.range env1.length).map g, zs.map (fun i => EL i env1) ++ (env1 ++ extra), ?_, ?_⟩
  · refine ⟨by simp, fun i hi => ?_⟩
    by_cases h : i < env1.length
    · rw [List.getElem?_eq_getElem h]
      simp [h, g, hi, _root_.Aux.EL_eq i env1 h]
    · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by omega)]
  · unfold LetLet
    show evaluate ([.Let (zs.map bvl.Var) (SmartLet (GENLIST (fun n =>
      match ALOOKUP (MAPi (fun i x => (x, i)) zs) n with
      | none => .Op (.IntOp (.Const 0)) []
      | some k => .Var k) env1.length) y)], env1 ++ extra, s) = _
    rw [ev_Let, ev_map bvl.Var (fun i => EL i env1)]
    · simp only
      rw [smartlet_eval, ev_Let, _root_.Aux.GENLIST_eq, ev_map _ g]
      intro i hi
      rw [List.mem_range] at hi
      obtain ⟨h1, h2, h3⟩ := ALOOKUP_MAPi_zero zs i
      by_cases hv : has_var i l
      · obtain ⟨k, hk⟩ := h3 ((hz i).2 ⟨hi, hv⟩)
        have hk2 := h2 k hk
        have hlt : k < zs.length := by
          rcases Nat.lt_or_ge k zs.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hk2; cases hk2
        simp only [hk, ev_Var]
        rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hk2]
        simp [g, hv]
      · rw [h1 (fun h => hv ((hz i).1 h).2)]
        simp only [ev_Const, g, hv, if_false]
    · intro i hi
      obtain ⟨hi, -⟩ := (hz i).1 hi
      rw [ev_Var, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, _root_.Aux.EL_eq i env1 hi]

theorem VR_trans {α : Type} {l : db_var_set} {a b c : List α} (h1 : VR l a b) (h2 : VR l b c) : VR l a c :=
  ⟨h2.1.trans h1.1, fun i hi => (h2.2 i hi).trans (h1.2 i hi)⟩

theorem letlet_eval_R {l : db_var_set} {y : bvl.exp} {env : List bvlSem.v} {s : bvlSem.state κ φ} {R}
    (h : ∀ env2 extra, VR l env env2 → evaluate ([y], env2 ++ extra, s) = R)
    {env1 : List bvlSem.v} (extra : List bvlSem.v) (h1 : VR l env env1) :
    evaluate ([LetLet env.length (db_to_set l) y], env1 ++ extra, s) = R := by
  obtain ⟨env2, extra', hv, he⟩ := letlet_eval l y env1 extra s env.length h1.1
  rw [he]; exact h _ _ (VR_trans h1 hv)

theorem has_var_flat (i : Nat) (live : db_var_set) :
    has_var i (vars_from_list ((sptree.toAList (db_to_set live)).map Prod.fst)) ↔ has_var i live :=
  has_var_vars_flatten i live

theorem olls_VR {α : Type} {e e' : bvl.exp} {n s s' limit : Nat} {live live' : db_var_set} {nr nr' : Prop}
    {env env1 : List α}
    (ho : OptionalLetLet_sing e n live s limit nr = (e',live',s',nr')) :
    (VR live' env env1 ↔ VR live env env1) ∧ nr' = nr := by
  unfold OptionalLetLet_sing at ho
  split at ho
  · cases ho; exact ⟨Iff.rfl, rfl⟩
  · cases ho
    refine ⟨?_, rfl⟩
    simp only [VR, has_var_flat]

theorem olls_eval {e e' : bvl.exp} {env : List bvlSem.v} {s s' limit : Nat} {live live' : db_var_set}
    {nr nr' : Prop} {st : bvlSem.state κ φ} {R}
    (ho : OptionalLetLet_sing e env.length live s limit nr = (e',live',s',nr'))
    (h : ∀ env2 extra, VR live env env2 → evaluate ([e], env2 ++ extra, st) = R) :
    ∀ env1 extra, VR live' env env1 → evaluate ([e'], env1 ++ extra, st) = R := by
  intro env1 extra hv
  rw [(olls_VR ho).1] at hv
  unfold OptionalLetLet_sing at ho
  split at ho
  · cases ho; exact h _ _ hv
  · cases ho
    rw [ev_LetNil]
    exact letlet_eval_R h _ hv

def NoTy (r : result (List bvlSem.v) bvlSem.v) : Prop := r ≠ Rerr (Rabort Rtype_error)
def NoRaise (r : result (List bvlSem.v) bvlSem.v) : Prop := ∀ e, r ≠ Rerr (Rraise e)

theorem noRaise_val (vs : List bvlSem.v) : NoRaise (Rval vs) := by intro e h; cases h
theorem noRaise_abort (a) : NoRaise (Rerr (Rabort a)) := by intro e h; cases h

def OK1 (κ φ : Type) (limit : Nat) (x : bvl.exp) : Prop :=
  ∀ (env : List bvlSem.v) (s1 s2 : bvlSem.state κ φ) res x' l sz nr,
    compile_sing limit env.length x = (x',l,sz,nr) → evaluate ([x],env,s1) = (res,s2) → NoTy res →
    (∀ env1 extra, VR l env env1 → evaluate ([x'], env1 ++ extra, s1) = (res,s2)) ∧ (nr → NoRaise res)

def OKs (κ φ : Type) (limit : Nat) (xs : List bvl.exp) : Prop :=
  ∀ (env : List bvlSem.v) (s1 s2 : bvlSem.state κ φ) res xs' l sz nr,
    compile_list limit env.length xs = (xs',l,sz,nr) → evaluate (xs,env,s1) = (res,s2) → NoTy res →
    (∀ env1 extra, VR l env env1 → evaluate (xs', env1 ++ extra, s1) = (res,s2)) ∧ (nr → NoRaise res)

theorem compile_ok (limit : Nat) : (∀ x, OK1 κ φ limit x) ∧ (∀ xs, OKs κ φ limit xs) := by
  apply bvl_ind
  · intro n env s1 s2 res x' l sz nr hc he hne
    rw [compile_sing] at hc
    rw [ev_Var] at he
    split at hc
    · rename_i hn
      cases hc
      rw [List.getElem?_eq_getElem hn] at he
      cases he
      refine ⟨fun env1 extra hv => ?_, fun _ => noRaise_val _⟩
      rw [ev_Var, VR_lookup hv (by simp [has_var]) hn, List.getElem?_eq_getElem hn]
    · rename_i hn
      rw [List.getElem?_eq_none (by omega)] at he
      cases he; exact absurd rfl hne
  · intro a b c iha ihb ihc env s1 s2 res x' l sz nr hc he hne
    rw [compile_sing] at hc
    rcases ha : compile_sing limit env.length a with ⟨a',la,sa,ra⟩
    rcases hb : compile_sing limit env.length b with ⟨b',lb,sb,rb⟩
    rcases hcc : compile_sing limit env.length c with ⟨c',lc,sc,rc⟩
    simp only [ha, hb, hcc] at hc
    rw [ev_If] at he
    rcases ea : evaluate ([a],env,s1) with ⟨r1,t1⟩
    rw [ea] at he
    have hne1 : NoTy r1 := by rintro rfl; cases he; exact hne rfl
    obtain ⟨ga, na⟩ := iha _ _ _ _ _ _ _ _ ha ea hne1
    rw [(olls_VR (env := env) (env1 := env) hc).2]
    suffices hh : (∀ env2 extra, VR (mk_Union la (mk_Union lb lc)) env env2 →
        evaluate ([.If a' b' c'], env2 ++ extra, s1) = (res,s2)) ∧ (ra ∧ rb ∧ rc → NoRaise res) from
      ⟨olls_eval hc hh.1, hh.2⟩
    cases r1 with
    | Rerr e =>
      cases he
      refine ⟨fun env2 extra hv => ?_, fun h => na h.1⟩
      rw [VR_union] at hv
      rw [ev_If, ga _ _ hv.1]
    | Rval vs =>
      simp only at he
      split at he
      · rename_i ht
        obtain ⟨gb, nb⟩ := ihb _ _ _ _ _ _ _ _ hb he hne
        refine ⟨fun env2 extra hv => ?_, fun h => nb h.2.1⟩
        rw [VR_union, VR_union] at hv
        rw [ev_If, ga _ _ hv.1]
        simp only [ht, if_true]
        exact gb _ _ hv.2.1
      · rename_i ht
        split at he
        · rename_i hf
          obtain ⟨gc, nc⟩ := ihc _ _ _ _ _ _ _ _ hcc he hne
          refine ⟨fun env2 extra hv => ?_, fun h => nc h.2.2⟩
          rw [VR_union, VR_union] at hv
          rw [ev_If, ga _ _ hv.1]
          simp only [ht, hf, if_true, if_false]
          exact gc _ _ hv.2.2
        · cases he; exact absurd rfl hne
  · intro xs e ihxs ihe env s1 s2 res x' l sz nr hc he hne
    rw [compile_sing] at hc
    cases xs with
    | nil =>
      rw [ev_LetNil] at he
      exact ihe _ _ _ _ _ _ _ _ (by simpa using hc) he hne
    | cons y ys =>
      generalize hxs : y :: ys = xs at *
      have hemp : xs.isEmpty = false := by subst hxs; rfl
      simp only [hemp, Bool.false_eq_true, if_false] at hc
      rcases ha : compile_list limit env.length xs with ⟨xs',la,sa,ra⟩
      rcases hb : compile_sing limit (env.length + xs.length) e with ⟨e',lb,sb,rb⟩
      simp only [ha, hb] at hc
      rw [ev_Let] at he
      rcases ea : evaluate (xs,env,s1) with ⟨r1,t1⟩
      rw [ea] at he
      have hne1 : NoTy r1 := by rintro rfl; cases he; exact hne rfl
      obtain ⟨ga, na⟩ := ihxs _ _ _ _ _ _ _ _ ha ea hne1
      rw [(olls_VR (env := env) (env1 := env) hc).2]
      suffices hh : (∀ env2 extra, VR (mk_Union la (Shift xs.length lb)) env env2 →
          evaluate ([.Let xs' e'], env2 ++ extra, s1) = (res,s2)) ∧ (ra ∧ rb → NoRaise res) from
        ⟨olls_eval hc hh.1, hh.2⟩
      cases r1 with
      | Rerr e =>
        cases he
        refine ⟨fun env2 extra hv => ?_, fun h => na h.1⟩
        rw [VR_union] at hv
        rw [ev_Let, ga _ _ hv.1]
      | Rval vs =>
        simp only at he
        have hl := ev_len ea
        have hb' : compile_sing limit (vs ++ env).length e = (e',lb,sb,rb) := by
          rw [List.length_append, hl, Nat.add_comm]; exact hb
        obtain ⟨gb, nb⟩ := ihe _ _ _ _ _ _ _ _ hb' he hne
        refine ⟨fun env2 extra hv => ?_, fun h => nb h.2⟩
        rw [VR_union] at hv
        rw [ev_Let, ga _ _ hv.1]
        simp only
        rw [← List.append_assoc]
        exact gb _ _ (VR_shift hl hv.2)
  · intro e ihe env s1 s2 res x' l sz nr hc he hne
    rw [compile_sing] at hc
    rcases ha : compile_sing limit env.length e with ⟨a',la,sa,ra⟩
    simp only [ha] at hc
    rw [ev_Raise] at he
    rcases ea : evaluate ([e],env,s1) with ⟨r1,t1⟩
    rw [ea] at he
    have hne1 : NoTy r1 := by rintro rfl; cases he; exact hne rfl
    obtain ⟨ga, na⟩ := ihe _ _ _ _ _ _ _ _ ha ea hne1
    rw [(olls_VR (env := env) (env1 := env) hc).2]
    refine ⟨olls_eval hc (fun env2 extra hv => ?_), fun h => h.elim⟩
    rw [ev_Raise, ga _ _ hv]; exact he
  · intro a b iha ihb env s1 s2 res x' l sz nr hc he hne
    rw [compile_sing] at hc
    rcases ha : compile_sing limit env.length a with ⟨a',la,sa,ra⟩
    rcases hb : compile_sing limit (env.length + 1) b with ⟨b',lb,sb,rb⟩
    simp only [ha, hb] at hc
    rw [ev_Handle] at he
    rcases ea : evaluate ([a],env,s1) with ⟨r1,t1⟩
    rw [ea] at he
    have hne1 : NoTy r1 := by rintro rfl; cases he; exact hne rfl
    obtain ⟨ga, na⟩ := iha _ _ _ _ _ _ _ _ ha ea hne1
    split at hc
    · rename_i hra
      cases hc
      have hnr := na hra
      rcases r1 with vs | ⟨v | ab⟩
      · cases he; exact ⟨ga, fun _ => hnr⟩
      · exact absurd rfl (hnr v)
      · cases he; exact ⟨ga, fun _ => hnr⟩
    · cases hc
      rcases r1 with vs | ⟨v | ab⟩
      · cases he
        refine ⟨fun env1 extra hv => ?_, fun _ => noRaise_val _⟩
        rw [VR_union] at hv
        rw [ev_Handle, letlet_eval_R ga _ hv.1]
      · simp only at he
        obtain ⟨gb, nb⟩ := ihb (v :: env) _ _ _ _ _ _ _ (by simpa using hb) he hne
        refine ⟨fun env1 extra hv => ?_, nb⟩
        rw [VR_union] at hv
        rw [ev_Handle, letlet_eval_R ga _ hv.1]
        exact gb (v :: env1) extra (VR_shift (vs := [v]) rfl hv.2)
      · cases he
        refine ⟨fun env1 extra hv => ?_, fun _ => noRaise_abort _⟩
        rw [VR_union] at hv
        rw [ev_Handle, letlet_eval_R ga _ hv.1]
  · intro e ihe env s1 s2 res x' l sz nr hc he hne
    rw [compile_sing] at hc
    rcases ha : compile_sing limit env.length e with ⟨a',la,sa,ra⟩
    simp only [ha] at hc
    cases hc
    rw [ev_Tick] at he
    split at he
    · rename_i h0
      cases he
      refine ⟨fun env1 extra hv => ?_, fun _ => noRaise_abort _⟩
      rw [ev_Tick, if_pos h0]
    · rename_i h0
      obtain ⟨ga, na⟩ := ihe _ _ _ _ _ _ _ _ ha he hne
      refine ⟨fun env1 extra hv => ?_, na⟩
      rw [ev_Tick, if_neg h0]
      exact ga _ _ hv
  · intro t d xs ihxs env s1 s2 res x' l sz nr hc he hne
    rw [compile_sing] at hc
    rcases ha : compile_list limit env.length xs with ⟨a',la,sa,ra⟩
    simp only [ha] at hc
    rw [ev_Call] at he
    rcases ea : evaluate (xs,env,s1) with ⟨r1,t1⟩
    rw [ea] at he
    have hne1 : NoTy r1 := by rintro rfl; cases he; exact hne rfl
    obtain ⟨ga, na⟩ := ihxs _ _ _ _ _ _ _ _ ha ea hne1
    rw [(olls_VR (env := env) (env1 := env) hc).2]
    refine ⟨olls_eval hc (fun env2 extra hv => ?_), fun h => h.elim⟩
    rw [ev_Call, ga _ _ hv]; exact he
  · intro m n env s1 s2 res x' l sz nr hc he hne
    rw [compile_sing] at hc
    rw [ev_Force] at he
    split at hc
    · rename_i hn
      cases hc
      refine ⟨fun env1 extra hv => ?_, fun h => h.elim⟩
      rw [ev_Force, VR_lookup hv (by simp [has_var]) hn]; exact he
    · rename_i hn
      rw [List.getElem?_eq_none (by omega)] at he
      cases he; exact absurd rfl hne
  · intro o xs ihxs env s1 s2 res x' l sz nr hc he hne
    rw [compile_sing] at hc
    rcases ha : compile_list limit env.length xs with ⟨a',la,sa,ra⟩
    simp only [ha] at hc
    rw [ev_Op] at he
    rcases ea : evaluate (xs,env,s1) with ⟨r1,t1⟩
    rw [ea] at he
    have hne1 : NoTy r1 := by rintro rfl; cases he; exact hne rfl
    obtain ⟨ga, na⟩ := ihxs _ _ _ _ _ _ _ _ ha ea hne1
    have hnr : ra → NoRaise res := by
      intro hra
      cases r1 with
      | Rerr e => cases he; exact na hra
      | Rval vs =>
        simp only at he
        split at he
        · rename_i hd
          cases he
          intro e h; cases h
          exact do_app_no_raise hd
        · cases he; exact noRaise_val _
    have hev : ∀ env2 extra, VR la env env2 → evaluate ([.Op o a'], env2 ++ extra, s1) = (res,s2) := by
      intro env2 extra hv
      rw [ev_Op, ga _ _ hv]; exact he
    split at hc
    · cases hc
      exact ⟨hev, fun h => h.elim⟩
    · rw [(olls_VR (env := env) (env1 := env) hc).2]
      exact ⟨olls_eval hc hev, hnr⟩
  · intro env s1 s2 res x' l sz nr hc he hne
    rw [compile_list] at hc
    cases hc
    rw [ev_nil] at he
    cases he
    exact ⟨fun _ _ _ => ev_nil _ _, fun _ => noRaise_val _⟩
  · intro x xs ihx ihxs env s1 s2 res x' l sz nr hc he hne
    rw [compile_list] at hc
    rcases ha : compile_sing limit env.length x with ⟨a',la,sa,ra⟩
    rcases hb : compile_list limit env.length xs with ⟨b',lb,sb,rb⟩
    simp only [ha, hb] at hc
    cases hc
    rw [ev_cons] at he
    rcases ea : evaluate ([x],env,s1) with ⟨r1,t1⟩
    rw [ea] at he
    have hne1 : NoTy r1 := by rintro rfl; cases he; exact hne rfl
    obtain ⟨ga, na⟩ := ihx _ _ _ _ _ _ _ _ ha ea hne1
    cases r1 with
    | Rerr e =>
      cases he
      refine ⟨fun env2 extra hv => ?_, fun h => na h.1⟩
      rw [VR_union] at hv
      rw [ev_cons, ga _ _ hv.1]
    | Rval vs =>
      simp only at he
      rcases eb : evaluate (xs,env,t1) with ⟨r2,t2⟩
      rw [eb] at he
      have hne2 : NoTy r2 := by rintro rfl; cases he; exact hne rfl
      obtain ⟨gb, nb⟩ := ihxs _ _ _ _ _ _ _ _ hb eb hne2
      refine ⟨fun env2 extra hv => ?_, fun h => ?_⟩
      · rw [VR_union] at hv
        rw [ev_cons, ga _ _ hv.1]
        simp only [gb _ _ hv.2]
        exact he
      · cases r2 with
        | Rerr e => cases he; exact nb h.2
        | Rval vs => cases he; exact noRaise_val _

end Aux.M11PartC
