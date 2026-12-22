import CakeML.Aux.PartA.Spt
import CakeML.Prelude.Unification

noncomputable section
namespace Aux.M3PartA
open HOL Classical

theorem finite_domain (t : spt α) : FINITE (sptree.domain t) := by
  obtain ⟨l, hl⟩ := Aux.keys_list t
  exact Aux.FINITE_of_list l _ (fun k => (Aux.domain_iff t k).trans (hl k).symm)

theorem sp2fm_look [Nonempty α] (t : spt α) (k : Nat) :
    (fmsp.sp2fm t).look k = sptree.lookup k t := by
  simp only [fmsp.sp2fm, FUN_FMAP, finite_domain, dite_true]
  cases h : sptree.lookup k t <;> simp [Aux.domain_iff, h, THE]

theorem wf_map (f : α → β) (t : spt α) : sptree.wf (sptree.map f t) ↔ sptree.wf t := by
  have hempty (u : spt α) : sptree.map f u = .LN ↔ u = .LN := by cases u <;> simp [sptree.map]
  induction t <;> simp_all [sptree.map, sptree.wf, sptree.isEmpty]

theorem wf_ind {R : α → α → Prop} (w : WF R) (P : α → Prop)
    (step : ∀ x, (∀ y, R y x → P y) → P x) (x : α) : P x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨m, hm, hmin⟩ := w (fun z => ¬ P z) ⟨x, h⟩
  exact hm (step m fun y hy => Classical.byContradiction (hmin y hy))

theorem tailrec_correct [Nonempty β] {f : α → Sum α β} {g : α → β} {P : α → Prop}
    {R : α → α → Prop} (w : ∀ x, P x → WF R)
    (pres : ∀ x y, P x ∧ f x = .inl y → P y)
    (dec : ∀ x y, P x ∧ f x = .inl y → R y x)
    (eqn : ∀ x, P x → g x = TAILCALL f g x) (x : α) (hx : P x) :
    g x = TAILREC f x := by
  apply wf_ind (w x hx) (fun z => P z → g z = TAILREC f z) _ x hx
  intro z ih hz
  rw [eqn z hz, show TAILREC f z = TAILCALL f (TAILREC f) z from (TAILREC_pick f).property z]
  cases h : f z with
  | inl y => exact (by simpa [TAILCALL, h] using ih y (dec z y ⟨hz,h⟩) (pres z y ⟨hz,h⟩))
  | inr v => simp [TAILCALL, h]

theorem bag_fold (xs : List α) (b : bag α) :
    xs.foldr BAG_INSERT b = BAG_UNION b (BAG_OF_LIST xs) := by
  induction xs with
  | nil => funext x; simp [BAG_OF_LIST, BAG_UNION, EMPTY_BAG]
  | cons a xs ih =>
    funext x
    simp only [List.foldr_cons, ih, BAG_OF_LIST, BAG_INSERT, BAG_UNION]
    split <;> rename_i h <;> simp_all <;> omega

theorem finite_bag_nil : FINITE_BAG (EMPTY_BAG : bag α) := fun _ h => h.1

theorem finite_bag_insert {b : bag α} (hb : FINITE_BAG b) (a : α) : FINITE_BAG (BAG_INSERT a b) :=
  fun P h => h.2 b (hb P h) a

theorem finite_bag_fold (xs : List α) (b : bag α) (hb : FINITE_BAG b) :
    FINITE_BAG (xs.foldr BAG_INSERT b) := by
  induction xs with
  | nil => exact hb
  | cons a xs ih => exact finite_bag_insert ih a

theorem finite_bag_add_list (xs : List α) (b : bag α) (hb : FINITE_BAG b) :
    FINITE_BAG (BAG_UNION (BAG_OF_LIST xs) b) := by
  have h : BAG_UNION (BAG_OF_LIST xs) b = BAG_UNION b (BAG_OF_LIST xs) :=
    funext fun _ => Nat.add_comm _ _
  rw [h, ← bag_fold]
  exact finite_bag_fold xs b hb

theorem wf_insert (a : α) (k : Nat) (t : spt α) (hw : sptree.wf t) : sptree.wf (sptree.insert k a t) := by
  have ne (j : Nat) (u : spt α) : sptree.insert j a u ≠ .LN := by
    intro h
    have he := Aux.lookup_insert_same a j u
    simp [h, Aux.lookup_LN] at he
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
    · cases t <;> simpa [Aux.insert_zero, sptree.wf] using hw
    all_goals
      have step := ih m (by omega)
      cases t <;> simp_all [Aux.insert_even, Aux.insert_odd, sptree.wf, sptree.isEmpty, ne]

theorem fm2sp_spec (m : fmap Nat α) :
    sptree.wf (fmsp.fm2sp m) ∧ ∀ k, sptree.lookup k (fmsp.fm2sp m) = m.look k := by
  apply Classical.epsilon_spec (p := fun t => sptree.wf t ∧ ∀ k, sptree.lookup k t = m.look k)
  obtain ⟨l, hl⟩ := m.finite
  have mk (xs : List Nat) : ∃ t : spt α, sptree.wf t ∧
      ∀ k, sptree.lookup k t = if k ∈ xs then m.look k else none := by
    induction xs with
    | nil => exact ⟨.LN, trivial, fun k => by simp [Aux.lookup_LN]⟩
    | cons a xs ih =>
      obtain ⟨t, hw, ht⟩ := ih
      cases h : m.look a with
      | none =>
        exact ⟨t, hw, fun k => by by_cases e : k = a <;> simp_all⟩
      | some v =>
        exact ⟨sptree.insert a v t, wf_insert _ _ _ hw, fun k => by
          by_cases e : k = a <;> simp_all [Aux.lookup_insert]⟩
  obtain ⟨t, hw, ht⟩ := mk l
  refine ⟨t, hw, fun k => ?_⟩
  rw [ht]
  split
  · rfl
  · cases he : m.look k with
    | none => rfl
    | some a => exact False.elim (‹k ∉ l› (hl _ (by simp [he])))

theorem sp2fm_fm2sp [Nonempty α] (m : fmap Nat α) : fmsp.sp2fm (fmsp.fm2sp m) = m := by
  exact Aux.fmap_ext fun k => (sp2fm_look _ _).trans ((fm2sp_spec m).2 k)

theorem finite_union {a b : set α} (ha : FINITE a) (hb : FINITE b) : FINITE (UNION a b) := by
  obtain ⟨l,hl⟩ := (Aux.FINITE_iff _).1 ha
  obtain ⟨r,hr⟩ := (Aux.FINITE_iff _).1 hb
  exact Aux.FINITE_of_list (l ++ r) _ fun x => by simp [UNION, hl, hr]

theorem finite_vars (t : term.term α) : FINITE (term.vars t) := by
  induction t with
  | Var n => exact Aux.FINITE_of_list [n] _ fun x => by simp [term.vars]
  | Const => exact FINITE.empty
  | Pair _ _ h₁ h₂ => exact finite_union h₁ h₂

theorem oc_pair (s : subst.subst α) (a b : term.term α) (n : Nat) :
    walkstar.oc s (.Pair a b) n ↔ walkstar.oc s a n ∨ walkstar.oc s b n := by
  constructor
  · intro h
    cases h with
    | free hv hn =>
      rcases hv with ha | hb
      · exact Or.inl (.free ha hn)
      · exact Or.inr (.free hb hn)
    | via hv he ht =>
      rcases hv with ha | hb
      · exact Or.inl (.via ha he ht)
      · exact Or.inr (.via hb he ht)
  · rintro (h | h)
    · cases h with
      | free hv hn => exact .free (Or.inl hv) hn
      | via hv he ht => exact .via (Or.inl hv) he ht
    · cases h with
      | free hv hn => exact .free (Or.inr hv) hn
      | via hv he ht => exact .via (Or.inr hv) he ht

theorem oc_const (s : subst.subst α) (c : α) (n : Nat) : ¬ walkstar.oc s (.Const c) n := by
  intro h
  cases h with
  | free hv _ => exact hv
  | via hv _ _ => exact hv


theorem wellFounded_of_WF {R : α → α → Prop} (h : WF R) : WellFounded R :=
  ⟨wf_ind h (Acc R) (fun x ih => Acc.intro x ih)⟩

theorem wfrec_eq [Nonempty β] {R : α → α → Prop} (hw : WF R) (M : (α → β) → α → β) (x : α) :
    WFREC R M x = M (RESTRICT (WFREC R M) R x) x := by
  let w := wellFounded_of_WF hw
  let F := w.fix (C := fun _ => β) (fun z rec => M (fun y => if h : R y z then rec y h else ARB) z)
  have eqF (z) : F z = M (RESTRICT F R z) z := by
    unfold F
    rw [WellFounded.fix_eq]
    rfl
  let N := fun (f : α → β) (v : α) => M (RESTRICT f R v) v
  have exists_approx (z) : ∃ f, approx (TC R) N z f := by
    refine ⟨RESTRICT F (TC R) z, funext fun y => ?_⟩
    by_cases hy : TC R y z
    · simp only [RESTRICT, hy, if_true]
      rw [eqF y]
      apply congrArg (fun k => M k y)
      funext u
      by_cases hu : R u y
      · have h₁ := TC.base _ _ hu
        have h₂ := TC.step _ _ _ h₁ hy
        simp [RESTRICT, hu, h₁, h₂]
      · simp [RESTRICT, hu]
    · simp [RESTRICT, hy]
  have E (z) : WFREC R M z = F z := by
    let f := the_fun (TC R) N z
    have hf : approx (TC R) N z f := Classical.epsilon_spec (exists_approx z)
    have agree (y) : TC R y z → f y = F y := by
      apply wf_ind hw (fun t => TC R t z → f t = F t) _ y
      intro t ih ht
      have hft := congrFun hf t
      simp only [RESTRICT, ht, if_true] at hft
      rw [hft, eqF t]
      apply congrArg (fun k => M k t)
      funext u
      by_cases hu : R u t
      · have h₁ := TC.base _ _ hu
        simp [RESTRICT, hu, h₁, ih u hu (TC.step _ _ _ h₁ ht)]
      · simp [RESTRICT, hu]
    change M (RESTRICT f R z) z = F z
    rw [eqF z]
    apply congrArg (fun k => M k z)
    funext y
    by_cases hy : R y z <;> simp [RESTRICT, hy, agree, TC.base _ _]
  rw [show WFREC R M = F from funext E, eqF]

theorem vwalk_eq {s : subst.subst α} (hw : subst.wfs s) (x : Nat) :
    walk.vwalk s x = match FLOOKUP s x with
      | some (.Var y) => walk.vwalk s y
      | some t => t
      | none => .Var x := by
  let P := fun (r : Nat → Nat → Prop) => WF r ∧ ∀ v u, FLOOKUP s v = some (.Var u) → r u v
  have hp : P (SELECT P) := by
    apply Classical.epsilon_spec
    exact ⟨subst.vR s, hw, fun v u h => by simp [subst.vR, h, term.vars]⟩
  unfold walk.vwalk
  rw [wfrec_eq hp.1]
  cases h : FLOOKUP s x with
  | none => rfl
  | some t =>
    cases t with
    | Var y => simp [RESTRICT, hp.2 x y h, P]
    | Pair => rfl
    | Const => rfl


theorem hol_wf {R : α → α → Prop} (w : WellFounded R) : WF R := by
  rintro P ⟨x,hx⟩
  induction x using w.induction with
  | h x ih =>
    by_cases h : ∃ y, R y x ∧ P y
    · obtain ⟨y,hr,hy⟩ := h
      exact ih y hr hy
    · exact ⟨x, hx, fun y hr hy => h ⟨y,hr,hy⟩⟩

def walk_child (s : subst.subst α) (y x : term.term α) :=
  ∃ l r, walk.walk s x = .Pair l r ∧ (y = l ∨ y = r)

theorem acc_term (s : subst.subst α) (t : term.term α)
    (h : ∀ v, term.vars t v → Acc (walk_child s) (.Var v)) : Acc (walk_child s) t := by
  induction t with
  | Var n => exact h n rfl
  | Const c =>
    constructor
    rintro _ ⟨_,_,he,_⟩
    cases he
  | Pair l r il ir =>
    constructor
    rintro _ ⟨a,b,he,hy⟩
    change term.Pair l r = .Pair a b at he
    cases he
    rcases hy with rfl | rfl
    · exact il (fun v hv => h v (Or.inl hv))
    · exact ir (fun v hv => h v (Or.inr hv))

theorem walk_child_wf {s : subst.subst α} (hw : subst.wfs s) : WellFounded (walk_child s) := by
  have vars (v : Nat) : Acc (walk_child s) (.Var v) := by
    apply wf_ind hw (fun n => Acc (walk_child s) (.Var n)) _ v
    intro n ih
    constructor
    rintro y ⟨l,r,he,hy⟩
    change walk.vwalk s n = .Pair l r at he
    rw [vwalk_eq hw] at he
    cases hl : FLOOKUP s n with
    | none => simp [hl] at he
    | some t =>
      cases t with
      | Const => simp [hl] at he
      | Var u =>
        simp only [hl] at he
        exact (ih u (by simp [subst.vR, hl, term.vars])).inv ⟨l,r,he,hy⟩
      | Pair a b =>
        simp only [hl, term.term.Pair.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        rcases hy with rfl | rfl
        · exact acc_term _ _ (fun v hv => ih v (by change subst.vR s v n; rw [subst.vR, hl]; exact Or.inl hv))
        · exact acc_term _ _ (fun v hv => ih v (by change subst.vR s v n; rw [subst.vR, hl]; exact Or.inr hv))
  exact ⟨fun t => acc_term _ _ (fun v _ => vars v)⟩

theorem walkstar_eq {s : subst.subst α} (hw : subst.wfs s) (t : term.term α) :
    walkstar.walkstar s t = match walk.walk s t with
      | .Pair l r => .Pair (walkstar.walkstar s l) (walkstar.walkstar s r)
      | u => u := by
  let P := fun (R : term.term α → term.term α → Prop) =>
    WF R ∧ ∀ t l r, walk.walk s t = .Pair l r → R l t ∧ R r t
  have hp : P (SELECT P) := Classical.epsilon_spec
    ⟨walk_child s, hol_wf (walk_child_wf hw), fun t l r h => ⟨⟨l,r,h,Or.inl rfl⟩,⟨l,r,h,Or.inr rfl⟩⟩⟩
  unfold walkstar.walkstar
  rw [wfrec_eq hp.1]
  cases h : walk.walk s t with
  | Var => rfl
  | Const => rfl
  | Pair l r => simp [RESTRICT, (hp.2 _ _ _ h).1, (hp.2 _ _ _ h).2, P]


theorem vwalk_free {s : subst.subst α} (hw : subst.wfs s) {v : Nat} (h : ¬ FDOM s v) :
    walk.vwalk s v = .Var v := by
  rw [vwalk_eq hw]
  change ¬ (s.look v).isSome = true at h
  cases e : s.look v <;> simp_all [FLOOKUP]

theorem vwalk_var_free {s : subst.subst α} (hw : subst.wfs s) (v : Nat) :
    ∀ n, walk.vwalk s v = .Var n → ¬ FDOM s n := by
  apply wf_ind hw (fun v => ∀ n, walk.vwalk s v = .Var n → ¬FDOM s n) _ v
  intro u ih n he
  rw [vwalk_eq hw] at he
  cases h : s.look u with
  | none => simp [FLOOKUP,h] at he; subst n; simp [FDOM,h]
  | some t =>
    cases t with
    | Var w => exact ih w (by simp [subst.vR,FLOOKUP,h,term.vars]) n (by simpa [FLOOKUP,h] using he)
    | Pair => simp [FLOOKUP,h] at he
    | Const => simp [FLOOKUP,h] at he

theorem oc_walk {s : subst.subst α} (hw : subst.wfs s) (t : term.term α) (n : Nat) :
    walkstar.oc s t n ↔ walkstar.oc s (walk.walk s t) n := by
  cases t with
  | Pair => rfl
  | Const => rfl
  | Var u =>
    constructor
    · intro h
      cases h with
      | free hv hf =>
        change n = u at hv
        subst n
        simpa only [walk.walk, vwalk_free hw hf] using (walkstar.oc.free (t := term.Var u) rfl hf)
      | via hv he h =>
        change _ = u at hv
        subst_vars
        exact h
    · exact fun h => .via rfl rfl h

theorem oc_free_var {s : subst.subst α} (hw : subst.wfs s) {v n : Nat} (hv : ¬ FDOM s v) :
    walkstar.oc s (.Var v) n ↔ n = v := by
  constructor
  · intro h
    generalize ht : term.Var v = t at h
    induction h with
    | free h _ => cases ht; exact h
    | via h he _ ih =>
      cases ht
      change _ = v at h
      cases h
      exact ih ((vwalk_free hw hv).symm.trans he)
  · rintro rfl
    exact .free rfl hv


theorem wf_tc {R : α → α → Prop} (wf : WellFounded R) : WellFounded (TC R) := by
  have lower {x y} (h : TC R x y) : (∀ z, R z y → Acc (TC R) z) → Acc (TC R) x := by
    induction h with
    | base _ _ hr => exact fun ih => ih _ hr
    | step _ _ _ ha _ _ ih => exact fun f => (ih f).inv ha
  exact ⟨fun x => wf.induction x (fun _ ih => Acc.intro _ (fun _ h => lower h ih))⟩

theorem walkstar_pair {s : subst.subst α} (hw : subst.wfs s) (a b) :
    walkstar.walkstar s (.Pair a b) = .Pair (walkstar.walkstar s a) (walkstar.walkstar s b) :=
  walkstar_eq hw _

theorem walkstar_const {s : subst.subst α} (hw : subst.wfs s) (c) :
    walkstar.walkstar s (.Const c) = .Const c := walkstar_eq hw _

theorem fdom_finite (m : fmap α β) : FINITE (FDOM m) := by
  classical
  obtain ⟨l, hl⟩ := m.finite
  exact Aux.FINITE_of_list (l.filter fun x => decide (FDOM m x)) _ fun x => by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨hl x h,h⟩, And.right⟩

theorem fdom_map (m : fmap α β) (f : β → γ) : FDOM (o_f f m) = FDOM m := by
  funext x
  cases h : m.look x <;> simp [FDOM, o_f, h]


theorem tree_eq_of_lookup {a b : spt α} (ha : sptree.wf a) (hb : sptree.wf b)
    (h : ∀ k, sptree.lookup k a = sptree.lookup k b) : a = b := by
  have child (t : spt α) (k : Nat) :
      sptree.lookup k (sptree.spt_left t) = sptree.lookup (2*k+2) t ∧
      sptree.lookup k (sptree.spt_right t) = sptree.lookup (2*k+1) t := by
    cases t <;> simp [sptree.spt_left, sptree.spt_right, Aux.lookup_LN, Aux.lookup_LS_even,
      Aux.lookup_LS_odd, Aux.lookup_BN_even, Aux.lookup_BN_odd, Aux.lookup_BS_even, Aux.lookup_BS_odd]
  have cen (t : spt α) : sptree.lookup 0 t = sptree.spt_center t := by cases t <;> simp [sptree.lookup,sptree.spt_center]
  have empty (t : spt α) (hw : sptree.wf t) (h : ∀ k, sptree.lookup k t = none) : t = .LN := by
    induction t with
    | LN => rfl
    | LS a => have := h 0; simp [Aux.lookup_LS_zero] at this
    | BS a v b _ _ => have := h 0; simp [Aux.lookup_BS_zero] at this
    | BN a b ia ib =>
      exact False.elim (hw.2.2 ⟨ia hw.1 (fun k => (Aux.lookup_BN_even k a b).symm.trans (h _)),
        ib hw.2.1 (fun k => (Aux.lookup_BN_odd k a b).symm.trans (h _))⟩)
  induction a generalizing b with
  | LN => exact (empty b hb (fun k => (h k).symm.trans (Aux.lookup_LN k))).symm
  | LS a =>
    have hz := h 0
    cases b with
    | LN => simp [sptree.lookup] at hz
    | BN => simp [sptree.lookup] at hz
    | LS v => simpa [Aux.lookup_LS_zero] using hz
    | BS l v r =>
      exact False.elim (hb.2.2 ⟨empty l hb.1 (fun k => (Aux.lookup_BS_even k l v r).symm.trans ((h _).symm.trans (Aux.lookup_LS_even k a))),
        empty r hb.2.1 (fun k => (Aux.lookup_BS_odd k l v r).symm.trans ((h _).symm.trans (Aux.lookup_LS_odd k a)))⟩)
  | BN l r il ir | BS l v r il ir =>
    have hl := fun k => ((child _ k).1.trans (h _)).trans (child b k).1.symm
    have hr := fun k => ((child _ k).2.trans (h _)).trans (child b k).2.symm
    have hc := (cen _).symm.trans ((h 0).trans (cen b))
    have el : l = sptree.spt_left b := il ha.1 (by cases b <;> first | trivial | exact hb.1 | exact hb.2.1) hl
    have er : r = sptree.spt_right b := ir ha.2.1 (by cases b <;> first | trivial | exact hb.1 | exact hb.2.1) hr
    clear child cen empty il ir h hl hr
    cases b <;> simp_all [sptree.wf, sptree.spt_center, sptree.spt_left, sptree.spt_right, sptree.isEmpty]

theorem fm2sp_sp2fm [Nonempty α] {t : spt α} (hw : sptree.wf t) : fmsp.fm2sp (fmsp.sp2fm t) = t := by
  apply tree_eq_of_lookup (fm2sp_spec _).1 hw
  intro k
  rw [(fm2sp_spec _).2, sp2fm_look]

theorem finite_fmap_vars (m : fmap κ (term.term α)) : FINITE (subst.rangevars m) := by
  obtain ⟨ks,hks⟩ := (Aux.FINITE_iff _).1 (fdom_finite m)
  have h (l : List κ) : FINITE (fun x => ∃ k ∈ l, term.vars (FAPPLY m k) x) := by
    induction l with
    | nil => simpa [EMPTY] using (FINITE.empty : FINITE (EMPTY : set Nat))
    | cons k ks ih =>
      simpa [UNION] using finite_union (finite_vars (FAPPLY m k)) ih
  have he : subst.rangevars m = fun x => ∃ k ∈ ks, term.vars (FAPPLY m k) x := by
    funext x
    apply propext
    constructor
    · rintro ⟨_,⟨_,rfl,k,hk,rfl⟩,hx⟩
      exact ⟨k,(hks k).1 hk,hx⟩
    · rintro ⟨k,hk,hx⟩
      exact ⟨_,⟨_,rfl,k,(hks k).2 hk,rfl⟩,hx⟩
  rw [he]
  exact h ks

theorem finite_bag_tail {b : bag α} (a : α) (hb : FINITE_BAG (BAG_INSERT a b)) : FINITE_BAG b := by
  classical
  let del := fun (c : bag α) (x : α) => if x = a then c x - 1 else c x
  have hd : del (BAG_INSERT a b) = b := by
    funext x
    by_cases eq : x = a <;> simp [del, BAG_INSERT, eq]
  rw [← hd]
  apply hb (fun c => FINITE_BAG c ∧ FINITE_BAG (del c)) _ |>.2
  constructor
  · exact ⟨finite_bag_nil, by simpa [del, EMPTY_BAG] using (finite_bag_nil : FINITE_BAG (EMPTY_BAG : bag α))⟩
  · rintro c ⟨hc,hdc⟩ e
    refine ⟨finite_bag_insert hc e, ?_⟩
    by_cases he : e = a
    · subst e
      have hx : del (BAG_INSERT a c) = c := by funext x; by_cases h : x = a <;> simp [del,BAG_INSERT,h]
      rwa [hx]
    · have hx : del (BAG_INSERT e c) = BAG_INSERT e (del c) := by
        funext x
        by_cases h₁ : x = a <;> by_cases h₂ : x = e <;> simp_all [del,BAG_INSERT]
      rw [hx]
      exact finite_bag_insert hdc e


theorem mlt_insert {R : α → α → Prop} (b : bag α) (hb : FINITE_BAG b) (x : α) :
    mlt R b (BAG_INSERT x b) := by
  apply TC.base
  refine ⟨hb,finite_bag_insert hb x,x,EMPTY_BAG,b,?_,?_,?_⟩
  · funext y
    simp [BAG_UNION,EMPTY_BAG]
  · funext y
    by_cases h : y = x <;> simp [BAG_INSERT,BAG_UNION,EMPTY_BAG,h]
  · simp [BAG_IN,EMPTY_BAG]

theorem mlt_add {R : α → α → Prop} (b c : bag α) (hb : FINITE_BAG b) (hc : FINITE_BAG c) :
    b = BAG_UNION b c ∨ mlt R b (BAG_UNION b c) := by
  apply hc (fun q => FINITE_BAG (BAG_UNION b q) ∧
    (b = BAG_UNION b q ∨ mlt R b (BAG_UNION b q))) _ |>.2
  constructor
  · have h : BAG_UNION b EMPTY_BAG = b := funext fun _ => Nat.add_zero _
    exact ⟨h ▸ hb, Or.inl h.symm⟩
  · rintro q ⟨hf,he⟩ x
    have hx : BAG_UNION b (BAG_INSERT x q) = BAG_INSERT x (BAG_UNION b q) := by
      funext y
      by_cases h : y = x <;> simp [BAG_UNION,BAG_INSERT,h,Nat.add_assoc]
    rw [hx]
    refine ⟨finite_bag_insert hf x,Or.inr ?_⟩
    rcases he with he | he
    · rw [← he]
      exact mlt_insert _ hb x
    · exact TC.step _ _ _ he (mlt_insert _ hf x)

theorem finite_varb (t : term.term α) : FINITE_BAG (term.varb t) := by
  induction t with
  | Var => exact finite_bag_insert finite_bag_nil _
  | Const => exact finite_bag_nil
  | Pair a b ia ib =>
    change FINITE_BAG (BAG_UNION (term.varb a) (term.varb b))
    apply ib (fun q => FINITE_BAG (BAG_UNION (term.varb a) q))
    constructor
    · simpa [BAG_UNION,EMPTY_BAG] using ia
    · intro q h x
      have eq : BAG_UNION (term.varb a) (BAG_INSERT x q) = BAG_INSERT x (BAG_UNION (term.varb a) q) := by
        funext y
        by_cases e : y = x <;> simp [BAG_UNION,BAG_INSERT,e,Nat.add_assoc]
      rw [eq]
      exact finite_bag_insert h x

theorem vwalk_range {s : subst.subst α} (hw : subst.wfs s) (v : Nat) :
    walk.vwalk s v = .Var v ∧ ¬FDOM s v ∨ FRANGE s (walk.vwalk s v) := by
  apply wf_ind hw (fun n => walk.vwalk s n = .Var n ∧ ¬FDOM s n ∨ FRANGE s (walk.vwalk s n)) _ v
  intro n ih
  rw [vwalk_eq hw]
  cases h : s.look n with
  | none => simp [FLOOKUP,FDOM,h]
  | some t =>
    have hr : FRANGE s t := ⟨n, by simp [FDOM,h], by simp [FAPPLY,h]⟩
    cases t with
    | Var u =>
      simp only [FLOOKUP,h]
      rcases ih u (by simp [subst.vR,FLOOKUP,h,term.vars]) with he | he
      · exact Or.inr (he.1.symm ▸ hr)
      · exact Or.inr he
    | Pair => exact Or.inr (by simpa [FLOOKUP,h] using hr)
    | Const => exact Or.inr (by simpa [FLOOKUP,h] using hr)

theorem wfs_update_sink {s : subst.subst α} (hw : subst.wfs s) (v : Nat) (t : term.term α)
    (fresh : ∀ k, term.vars t k → k ≠ v ∧ ¬FDOM s k) : subst.wfs (FUPDATE s (v,t)) := by
  intro P hex
  obtain ⟨m,hm,hmin⟩ := hw P hex
  by_cases he : m = v
  · subst m
    by_cases hp : ∃ k, term.vars t k ∧ P k
    · obtain ⟨k,hk,hp⟩ := hp
      obtain ⟨hne,hdom⟩ := fresh k hk
      refine ⟨k,hp,fun y hy => False.elim ?_⟩
      cases h : s.look k <;> simp_all [subst.vR,FLOOKUP,FUPDATE,FDOM]
    · refine ⟨v,hm,fun k hk hpk => hp ⟨k,?_,hpk⟩⟩
      simpa [subst.vR,FLOOKUP,FUPDATE] using hk
  · exact ⟨m,hm,fun k hk => hmin k (by simpa [subst.vR,FLOOKUP,FUPDATE,he] using hk)⟩

theorem sp2fm_insert [Nonempty α] (t : spt α) (v : Nat) (x : α) :
    fmsp.sp2fm (sptree.insert v x t) = FUPDATE (fmsp.sp2fm t) (v,x) := by
  apply Aux.fmap_ext
  intro k
  simp [sp2fm_look,Aux.lookup_insert,FUPDATE]

theorem of_update (m : fmap α β) (k : α) (x : β) (f : β → γ) :
    o_f f (FUPDATE m (k,x)) = FUPDATE (o_f f m) (k,f x) := by
  apply Aux.fmap_ext
  intro a
  by_cases h : a = k <;> simp [o_f,FUPDATE,h]


theorem wf_delete (t : spt α) (k : Nat) (hw : sptree.wf t) : sptree.wf (sptree.delete k t) := by
  have bn (a b : spt α) (ha : sptree.wf a) (hb : sptree.wf b) : sptree.wf (sptree.mk_BN a b) := by
    cases a <;> cases b <;> simp_all [sptree.mk_BN,sptree.wf,sptree.isEmpty]
  have bs (a b : spt α) (v : α) (ha : sptree.wf a) (hb : sptree.wf b) :
      sptree.wf (sptree.mk_BS a v b) := by
    cases a <;> cases b <;> simp_all [sptree.mk_BS,sptree.wf,sptree.isEmpty]
  induction t generalizing k with
  | LN => simp [sptree.delete,sptree.wf]
  | LS a => simp only [sptree.delete]; split <;> trivial
  | BN l r il ir | BS l a r il ir =>
    simp only [sptree.delete]
    split
    · exact hw
    · split <;> first
      | exact bn _ _ (il _ hw.1) hw.2.1
      | exact bn _ _ hw.1 (ir _ hw.2.1)
      | exact bs _ _ _ (il _ hw.1) hw.2.1
      | exact bs _ _ _ hw.1 (ir _ hw.2.1)

theorem update_list_extends [Nonempty β] {s : fmap α β} {xs : List (α × β)}
    (hd : DISJOINT (FDOM s) (FDOM (FUPDATE_LIST FEMPTY xs))) : SUBMAP s (FUPDATE_LIST s xs) := by
  apply (Aux.SUBMAP_iff _ _).2
  intro k v h
  have hn := (Aux.DISJOINT_iff _ _).1 hd k
  rw [Aux.look_FUPDATE_LIST]
  cases eq : ALOOKUP xs.reverse k with
  | none => exact h
  | some a => exact False.elim (hn ⟨by simp [FDOM,h], by simp [FDOM, Aux.look_FUPDATE_LIST, eq]⟩)


theorem lookup_subspt (s t : spt α) (hs : sptree.subspt s t) (k : Nat) (v : α)
    (he : sptree.lookup k s = some v) : sptree.lookup k t = some v := by
  have cen (t : spt α) : sptree.lookup 0 t = sptree.spt_center t := by cases t <;> simp [sptree.lookup,sptree.spt_center]
  have child (t : spt α) (j : Nat) :
      sptree.lookup (2*j+2) t = sptree.lookup j (sptree.spt_left t) ∧
      sptree.lookup (2*j+1) t = sptree.lookup j (sptree.spt_right t) := by
    cases t <;> simp [sptree.spt_left,sptree.spt_right,Aux.lookup_LN,Aux.lookup_LS_even,Aux.lookup_LS_odd,
      Aux.lookup_BN_even,Aux.lookup_BN_odd,Aux.lookup_BS_even,Aux.lookup_BS_odd]
  induction s generalizing t k with
  | LN => simp [Aux.lookup_LN] at he
  | LS a =>
    rcases Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [Aux.lookup_LS_zero] at he
      exact (cen t).trans (he ▸ hs)
    · simp [Aux.lookup_LS_odd] at he
    · simp [Aux.lookup_LS_even] at he
  | BN l r il ir =>
    rcases Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [Aux.lookup_BN_zero] at he
    · exact (child t j).2.trans (ir _ hs.2 _ ((Aux.lookup_BN_odd _ _ _).symm.trans he))
    · exact (child t j).1.trans (il _ hs.1 _ ((Aux.lookup_BN_even _ _ _).symm.trans he))
  | BS l a r il ir =>
    rcases Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [Aux.lookup_BS_zero] at he
      exact (cen t).trans (he ▸ hs.1)
    · exact (child t j).2.trans (ir _ hs.2.2 _ ((Aux.lookup_BS_odd _ _ _ _).symm.trans he))
    · exact (child t j).1.trans (il _ hs.2.1 _ ((Aux.lookup_BS_even _ _ _ _).symm.trans he))


end Aux.M3PartA
end
