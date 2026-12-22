import CakeML.Aux.M3PartA.BagTermination

noncomputable section
namespace Aux.M3PartA
open HOL Classical

def evalTerm (f : Nat → term.term α) : term.term α → term.term α
  | .Var v => f v
  | .Pair a b => .Pair (evalTerm f a) (evalTerm f b)
  | .Const c => .Const c

def models (f : Nat → term.term α) (m : subst.subst α) :=
  ∀ k t, m.look k = some t → f k = evalTerm f t

theorem eval_walk {m : subst.subst α} (hw : subst.wfs m) {f} (hm : models f m) (t) :
    evalTerm f (walk.walk m t) = evalTerm f t := by
  cases t with
  | Pair | Const => rfl
  | Var v =>
    apply wf_ind hw (fun v => evalTerm f (walk.vwalk m v) = f v) _ v
    intro x ih
    rw [vwalk_eq hw]
    cases hl : FLOOKUP m x with
    | none => rfl
    | some w =>
      have e := hm _ _ hl
      cases w with
      | Var y => exact (ih y (by simp [subst.vR,hl,term.vars])).trans e.symm
      | Pair | Const => exact e.symm

theorem eval_star {m : subst.subst α} (hw : subst.wfs m) {f} (hm : models f m) (t) :
    evalTerm f (walkstar.walkstar m t) = evalTerm f t := by
  induction t using (walk_child_wf hw).induction with
  | h t ih =>
    rw [← eval_walk hw hm t,walkstar_eq hw]
    cases h : walk.walk m t with
    | Var | Const => rfl
    | Pair a b => simp [evalTerm,ih a ⟨a,b,h,Or.inl rfl⟩,ih b ⟨a,b,h,Or.inr rfl⟩]

theorem eval_norm {m : subst.subst α} (hw : subst.wfs m) (t : term.term α) :
    evalTerm (fun x => walkstar.walkstar m (.Var x)) t = walkstar.walkstar m t := by
  induction t with
  | Var => rfl
  | Const => exact (walkstar_const hw _).symm
  | Pair a b ia ib => simp [evalTerm,ia,ib,walkstar_pair hw]

theorem norm_models {m : subst.subst α} (hw : subst.wfs m) :
    models (fun x => walkstar.walkstar m (.Var x)) m := by
  intro x t hx
  dsimp only
  rw [eval_norm hw,walkstar_eq hw (.Var x),walkstar_eq hw t]
  change (match walk.vwalk m x with | .Pair a b => _ | w => w) = _
  rw [vwalk_eq hw]
  change FLOOKUP m x = _ at hx
  rw [hx]
  cases t <;> rfl

theorem eval_comp (f g : Nat → term.term α) (t) :
    evalTerm (fun x => evalTerm g (f x)) t = evalTerm g (evalTerm f t) := by
  induction t <;> simp_all [evalTerm]

theorem norm_comp {m n : subst.subst α} (hm : subst.wfs m) (hn : subst.wfs n) (t) :
    evalTerm (fun x => walkstar.walkstar n (walkstar.walkstar m (.Var x))) t =
      walkstar.walkstar n (walkstar.walkstar m t) := by
  simpa only [eval_norm hm,eval_norm hn] using
    eval_comp (fun x => walkstar.walkstar m (.Var x)) (fun x => walkstar.walkstar n (.Var x)) t

theorem norm_comp_models {m n : subst.subst α} (hm : subst.wfs m) (hn : subst.wfs n) :
    models (fun x => walkstar.walkstar n (walkstar.walkstar m (.Var x))) m := by
  intro k t h
  rw [norm_comp hm hn]
  exact congrArg (walkstar.walkstar n) ((norm_models hm k t h).trans (eval_norm hm _))

theorem star_free {m : subst.subst α} (hm : subst.wfs m) (t : term.term α) :
    ∀ k, term.vars (walkstar.walkstar m t) k → ¬FDOM m k := by
  induction t using (walk_child_wf hm).induction with
  | h t ih =>
    rw [walkstar_eq hm]
    cases he : walk.walk m t with
    | Var v => rintro k (rfl : k = v); exact walk_var_free hm he
    | Const => intro k h; exact False.elim h
    | Pair a b =>
      rintro k (h | h)
      · exact ih a ⟨_,_,he,Or.inl rfl⟩ _ h
      · exact ih b ⟨_,_,he,Or.inr rfl⟩ _ h

theorem star_no_vars {m : subst.subst α} (hm : subst.wfs m) (t : term.term α)
    (h : ∀ k, term.vars t k → ¬FDOM m k) : walkstar.walkstar m t = t := by
  induction t with
  | Const c => exact walkstar_const hm _
  | Var v => rw [walkstar_eq hm]; simp [walk.walk,vwalk_free hm (h v rfl)]
  | Pair a b ia ib => rw [walkstar_pair hm,ia (fun x hx => h x (Or.inl hx)),ib (fun x hx => h x (Or.inr hx))]

theorem models_update {m : subst.subst α} {f : Nat → term.term α} {v t}
    (hv : ¬FDOM m v) : models f (FUPDATE m (v,t)) ↔ models f m ∧ f v = evalTerm f t := by
  constructor
  · intro h
    refine ⟨?_,h v t (by simp [FUPDATE])⟩
    intro k u hu
    have hn : k ≠ v := fun eq => hv (by subst k; simp [FDOM,hu])
    exact h k u (by simpa [FUPDATE,hn] using hu)
  · rintro ⟨h,he⟩ k u hu
    by_cases e : k = v
    · subst k; simp [FUPDATE] at hu; exact hu ▸ he
    · exact h k u (by simpa [FUPDATE,e] using hu)

theorem eval_var_le (f : Nat → term.term α) {v t} (h : term.vars t v) :
    term.pair_count (f v) ≤ term.pair_count (evalTerm f t) := by
  induction t with
  | Var w => cases h; exact Nat.le_refl _
  | Const => exact False.elim h
  | Pair a b ia ib =>
    change _ ≤ 1 + _ + _
    rcases h with h | h
    · have := ia h; omega
    · have := ib h; omega

theorem eval_oc_le {m : subst.subst α} (hw : subst.wfs m) {f} (hm : models f m) {t v}
    (ho : walkstar.oc m t v) : term.pair_count (f v) ≤ term.pair_count (evalTerm f t) := by
  induction ho with
  | free h _ => exact eval_var_le _ h
  | via h he _ ih =>
    rename_i t u w v hoc
    have hv := eval_walk hw hm (term.Var u)
    change evalTerm f (walk.vwalk m _) = f _ at hv
    rw [he] at hv
    rw [hv] at ih
    exact Nat.le_trans ih (eval_var_le _ h)

theorem ext_models {m : subst.subst α} (hw : subst.wfs m) {f} (hm : models f m) {v t}
    (hv : ¬FDOM m v) (nw : ∀ x, t ≠ .Var x) :
    (∃ n, unifDef.ext_s_check m v t = some n ∧ models f n) ↔ f v = evalTerm f t := by
  unfold unifDef.ext_s_check
  split
  · rename_i ho
    simp only [reduceCtorEq,false_and,exists_false, false_iff]
    intro eq
    cases t with
    | Var x => exact nw x rfl
    | Const c => exact oc_const _ _ _ ho
    | Pair a b =>
      have he := congrArg term.pair_count eq
      change _ = 1 + _ + _ at he
      rcases (oc_pair _ _ _ _).1 ho with h | h <;> have := eval_oc_le hw hm h <;> omega
  · simp [models_update hv,hm]

theorem models_submap {m n : subst.subst α} {f} (hs : SUBMAP m n) (hm : models f n) : models f m :=
  fun k t h => hm k t ((Aux.SUBMAP_iff _ _).1 hs k t h)

theorem unify_models (m : subst.subst α) (t u : term.term α) (hw : subst.wfs m) (f : Nat → term.term α) :
    (∃ n, unifDef.unify m t u = some n ∧ models f n) ↔ models f m ∧ evalTerm f t = evalTerm f u := by
  let P := fun (p : subst.subst α × term.term α × term.term α) => subst.wfs p.1 →
    ((∃ n, unifDef.unify p.1 p.2.1 p.2.2 = some n ∧ models f n) ↔
      models f p.1 ∧ evalTerm f p.2.1 = evalTerm f p.2.2)
  apply wf_ind unify_order_wf P _ (m,t,u) hw
  rintro ⟨m,t,u⟩ ih hw
  change (∃ n, unifDef.unify m t u = some n ∧ models f n) ↔ models f m ∧ evalTerm f t = evalTerm f u
  by_cases hm : models f m
  · simp only [hm,true_and]
    rw [← eval_walk hw hm t,← eval_walk hw hm u,unify_eq hw]
    cases ht : walk.walk m t <;> cases hu : walk.walk m u
    next x y =>
      by_cases eq : x = y
      · simp [eq,hm]
      · simp [eq,models_update (walk_var_free hw ht),hm,evalTerm]
    next => exact ext_models hw hm (walk_var_free hw ht) (by intro x h; cases h)
    next => exact ext_models hw hm (walk_var_free hw ht) (by intro x h; cases h)
    next => exact (ext_models hw hm (walk_var_free hw hu) (by intro x h; cases h)).trans eq_comm
    next a b c d =>
      change (∃ n, ((unifDef.unify m a c).bind fun z => unifDef.unify z b d) = some n ∧ models f n) ↔ _
      have h1 := (pair_order hw hw (result_self hw t u).2.1 ht hu (fun _ h => Or.inr h)).1
      have left := ih (m,a,c) h1 hw
      change (∃ n, unifDef.unify m a c = some n ∧ models f n) ↔ _ at left
      cases h : unifDef.unify m a c with
      | none =>
        simp [h,hm] at left
        simp [evalTerm,left]
      | some n =>
        obtain ⟨hn,hs,hv⟩ := unify_properties _ _ _ _ hw h
        have h2 := (pair_order hw hn hs ht hu (fun k hk => h1.2.2.1 k (hv k hk))).2
        have right := ih (n,b,d) h2 hn
        change (∃ z, unifDef.unify n b d = some z ∧ models f z) ↔ models f n ∧ evalTerm f b = evalTerm f d at right
        change (∃ z, unifDef.unify n b d = some z ∧ models f z) ↔ _
        rw [right]
        simp only [h,Option.some.injEq,exists_eq_left',hm,true_and] at left
        rw [left]
        simp [evalTerm]
    next => simp [evalTerm]
    next => exact (ext_models hw hm (walk_var_free hw hu) (by intro x h; cases h)).trans eq_comm
    next => simp [evalTerm]
    next c d => by_cases h : c = d <;> simp [h,hm,evalTerm]
  · simp only [hm,false_and,iff_false]
    rintro ⟨n,he,hf⟩
    exact hm (models_submap (unify_properties _ _ _ _ hw he).2.1 hf)

theorem unifies_norm {m n : subst.subst α} (hm : subst.wfs m) {t u} (h : unifDef.unify m t u = some n) :
    walkstar.walkstar n t = walkstar.walkstar n u := by
  have hn := (unify_properties _ _ _ _ hm h).1
  have he := ((unify_models m t u hm _).1 ⟨n,h,norm_models hn⟩).2
  simpa only [eval_norm hn] using he

theorem norm_factors {m n k : subst.subst α} (hm : subst.wfs m) (hk : subst.wfs k) {t u}
    (h : unifDef.unify m t u = some n)
    (he : walkstar.walkstar k (walkstar.walkstar m t) = walkstar.walkstar k (walkstar.walkstar m u)) (a) :
    walkstar.walkstar k (walkstar.walkstar n a) = walkstar.walkstar k (walkstar.walkstar m a) := by
  let f := fun x => walkstar.walkstar k (walkstar.walkstar m (.Var x))
  obtain ⟨z,hz,hf⟩ := (unify_models m t u hm f).2
    ⟨norm_comp_models hm hk,by simpa only [f,norm_comp hm hk] using he⟩
  rw [h] at hz
  cases hz
  obtain ⟨hn,hs,_⟩ := unify_properties _ _ _ _ hm h
  have e := eval_star hn hf a
  simp only [f,norm_comp hm hk] at e
  rwa [star_no_vars hm _ (fun x hx hmem => star_free hn a x hx ((hs x hmem).1))] at e

theorem subspt_of_lookup (s t : spt α) (h : ∀ k v, sptree.lookup k s = some v → sptree.lookup k t = some v) :
    sptree.subspt s t := by
  have cen (u : spt α) : sptree.lookup 0 u = sptree.spt_center u := by cases u <;> simp [sptree.lookup,sptree.spt_center]
  have child (u : spt α) (k : Nat) :
      sptree.lookup k (sptree.spt_left u) = sptree.lookup (2*k+2) u ∧
      sptree.lookup k (sptree.spt_right u) = sptree.lookup (2*k+1) u := by
    cases u <;> simp [sptree.spt_left,sptree.spt_right,Aux.lookup_LN,Aux.lookup_LS_even,Aux.lookup_LS_odd,
      Aux.lookup_BN_even,Aux.lookup_BN_odd,Aux.lookup_BS_even,Aux.lookup_BS_odd]
  induction s generalizing t with
  | LN => trivial
  | LS a => exact (cen t).symm.trans (h 0 a (Aux.lookup_LS_zero _))
  | BN l r il ir =>
    exact ⟨il _ (fun k v he => (child t k).1.trans (h _ v ((Aux.lookup_BN_even ..).trans he))),
      ir _ (fun k v he => (child t k).2.trans (h _ v ((Aux.lookup_BN_odd ..).trans he)))⟩
  | BS l a r il ir =>
    exact ⟨(cen t).symm.trans (h 0 a (Aux.lookup_BS_zero ..)),
      il _ (fun k v he => (child t k).1.trans (h _ v ((Aux.lookup_BS_even ..).trans he))),
      ir _ (fun k v he => (child t k).2.trans (h _ v ((Aux.lookup_BS_odd ..).trans he)))⟩

end Aux.M3PartA
end
