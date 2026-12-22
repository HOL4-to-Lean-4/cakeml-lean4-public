import CakeML.Aux.M3PartA.Unification

noncomputable section
namespace Aux.M3PartA
open HOL Classical

theorem bag_single_add (b : bag α) (a : α) :
    BAG_UNION b (BAG_INSERT a EMPTY_BAG) = BAG_INSERT a b := by
  funext x
  by_cases h : x = a <;> simp [BAG_UNION,BAG_INSERT,EMPTY_BAG,h]

theorem bag_remove {b : bag α} {a : α} (h : 0 < b a) :
    ∃ c, b = BAG_INSERT a c := by
  refine ⟨fun x => if x = a then b x - 1 else b x, funext fun x => ?_⟩
  by_cases e : x = a <;> simp [BAG_INSERT,e] <;> omega

theorem bag_insert_cancel {a : α} {b c : bag α} (h : BAG_INSERT a b = BAG_INSERT a c) : b = c := by
  funext x
  have he := congrFun h x
  by_cases e : x = a <;> simpa [BAG_INSERT,e] using he

theorem bag_insert_comm (a e : α) (b : bag α) :
    BAG_INSERT a (BAG_INSERT e b) = BAG_INSERT e (BAG_INSERT a b) := by
  funext x
  by_cases hx : x = a <;> by_cases he : x = e <;> simp_all [BAG_INSERT]

theorem bag_add_insert (a : α) (b c : bag α) :
    BAG_UNION b (BAG_INSERT a c) = BAG_INSERT a (BAG_UNION b c) := by
  funext x
  by_cases e : x = a <;> simp [BAG_UNION,BAG_INSERT,e,Nat.add_assoc]

theorem bag_insert_add (a : α) (b c : bag α) :
    BAG_UNION (BAG_INSERT a b) c = BAG_INSERT a (BAG_UNION b c) := by
  funext x
  by_cases e : x = a <;> simp [BAG_UNION,BAG_INSERT,e,Nat.add_right_comm]

theorem finite_subbag {b : bag α} (hf : FINITE_BAG b) :
    ∀ c : bag α, (∀ x, c x ≤ b x) → FINITE_BAG c := by
  apply hf
  constructor
  · intro c hc
    have h : c = EMPTY_BAG := funext fun x => Nat.eq_zero_of_le_zero (hc x)
    exact h ▸ finite_bag_nil
  · intro d ih a c hc
    by_cases ha : 0 < c a
    · obtain ⟨e,rfl⟩ := bag_remove ha
      apply finite_bag_insert (ih e _)
      intro x
      have hx := hc x
      by_cases he : x = a <;> simpa [BAG_INSERT,he] using hx
    · apply ih c
      intro x
      by_cases hx : x = a
      · subst x; omega
      · simpa [BAG_INSERT,hx] using hc x

theorem wf_mlt1 {R : α → α → Prop} (hw : WellFounded R) : WellFounded (mlt1 R) := by
  let A := Acc (mlt1 R)
  have ins (a : α) : ∀ b : bag α, A b → A (BAG_INSERT a b) := by
    induction a using hw.induction with
    | h a ia =>
      intro b hb
      induction hb with
      | intro b hb ib =>
        constructor
        rintro y ⟨hy,hf,e,rep,res,rfl,he,hr⟩
        rw [bag_single_add] at he
        by_cases eq : a = e
        · subst e
          have hbr := bag_insert_cancel he
          subst res
          have hrep := finite_subbag hy rep (fun x => Nat.le_add_right _ _)
          apply hrep (fun d => (∀ x, BAG_IN x d → R x a) → A (BAG_UNION d b)) _ hr
          constructor
          · intro _
            rw [show BAG_UNION EMPTY_BAG b = b from funext fun _ => Nat.zero_add _]
            exact Acc.intro b hb
          · intro d ih x hx
            rw [bag_insert_add]
            apply ia x (hx x (by simp [BAG_IN,BAG_INSERT]))
            apply ih
            intro z hz
            apply hx
            by_cases h : z = x <;> simp_all [BAG_IN,BAG_INSERT]
        · have ha := congrFun he a
          obtain ⟨d,rfl⟩ := bag_remove (b := res) (a := a) (by simpa [BAG_INSERT,eq] using (show 0 < BAG_INSERT e res a by rw [← he]; simp [BAG_INSERT]))
          rw [bag_add_insert]
          apply ib
          rw [bag_insert_comm e a] at he
          have hbr := bag_insert_cancel he
          refine ⟨finite_bag_tail a (bag_add_insert a rep d ▸ hy), finite_bag_tail a hf, e, rep, d, rfl, ?_, hr⟩
          rwa [bag_single_add]
  have empty : A (EMPTY_BAG : bag α) := by
    constructor
    rintro y ⟨_,_,e,_,res,_,he,_⟩
    have hx := congrFun he e
    simp [BAG_UNION,BAG_INSERT,EMPTY_BAG] at hx
  constructor
  intro b
  by_cases hf : FINITE_BAG b
  · exact hf A ⟨empty,fun c hc a => ins a c hc⟩
  · exact Acc.intro _ fun _ h => False.elim (hf h.2.1)

theorem wf_lex {R : α → α → Prop} {S : β → β → Prop}
    (hr : WellFounded R) (hs : WellFounded S) : WellFounded (LEX R S) := by
  constructor
  rintro ⟨a,b⟩
  induction a using hr.induction generalizing b with
  | h a ia =>
    induction b using hs.induction with
    | h b ib =>
      constructor
      rintro ⟨x,y⟩ (h | ⟨rfl,h⟩)
      · exact ia x h y
      · exact ib y h

theorem wf_walkstar_order {s : subst.subst α} (hw : subst.wfs s) :
    WellFounded (walkstar.walkstarR (β := β) s) :=
  InvImage.wf (fun t : term.term β => (term.varb t,t)) (wf_lex (wf_tc (wf_mlt1 (wf_tc (wellFounded_of_WF hw))))
    (InvImage.wf term.pair_count Nat.lt_wfRel.wf))

theorem replace_bag {R : α → α → Prop} (a : α) (b : bag α) (hb : FINITE_BAG b)
    (xs : List α) (h : ∀ x ∈ xs, R x a) :
    mlt1 R (BAG_UNION (BAG_OF_LIST xs) b) (BAG_INSERT a b) := by
  refine ⟨finite_bag_add_list _ _ hb, finite_bag_insert hb _, a, BAG_OF_LIST xs, b, rfl,
    (bag_single_add _ _).symm, ?_⟩
  intro x hx
  apply h
  induction xs with
  | nil => exact False.elim (by simpa [BAG_OF_LIST,BAG_IN,EMPTY_BAG] using hx)
  | cons y ys ih =>
    by_cases e : x = y
    · simp [e]
    · exact List.mem_cons_of_mem y (ih (fun z hz => h z (List.mem_cons_of_mem y hz))
        (by simpa [BAG_OF_LIST,BAG_IN,BAG_INSERT,e] using hx))

theorem bag_append (xs ys : List α) :
    BAG_OF_LIST (xs ++ ys) = BAG_UNION (BAG_OF_LIST xs) (BAG_OF_LIST ys) := by
  induction xs with
  | nil => exact funext fun _ => (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg (BAG_INSERT x) ih).trans (bag_insert_add _ _ _).symm

theorem varb_mem (t : term.term α) (x : Nat) : BAG_IN x (term.varb t) ↔ term.vars t x := by
  induction t with
  | Const => simp [term.varb,term.vars,BAG_IN,EMPTY_BAG,EMPTY]
  | Var v => by_cases e : x = v <;> simp [BAG_IN,term.varb,term.vars,BAG_INSERT,EMPTY_BAG,e]
  | Pair a b ia ib =>
    change _ ↔ term.vars a x ∨ term.vars b x
    rw [← ia,← ib]
    change _ + _ ≥ 1 ↔ _ ≥ 1 ∨ _ ≥ 1
    omega

theorem vwalk_pair_rel {m : subst.subst α} (hw : subst.wfs m) (v : Nat) :
    ∀ a b, walk.vwalk m v = term.Pair a b → walkstar.walkstarR m (term.Pair a b) (term.Var v) := by
  have path (v : Nat) : ∀ a b, walk.vwalk m v = term.Pair a b →
      ∀ x, term.vars (term.Pair a b) x → TC (subst.vR m) x v := by
    apply wf_ind hw (fun u => ∀ a b, walk.vwalk m u = term.Pair a b →
      ∀ x, term.vars (term.Pair a b) x → TC (subst.vR m) x u) _ v
    intro u ih a b he x hx
    rw [vwalk_eq hw] at he
    cases hl : FLOOKUP m u with
    | none => simp [hl] at he
    | some t =>
      cases t with
      | Const => simp [hl] at he
      | Pair c d =>
        simp [hl] at he
        obtain ⟨rfl,rfl⟩ := he
        exact .base _ _ (by simpa [subst.vR,hl] using hx)
      | Var w =>
        have hr : subst.vR m w u := by simp [subst.vR,hl,term.vars]
        exact .step _ _ _ (ih w hr _ _ (by simpa [hl] using he) _ hx) (.base _ _ hr)
  intro a b he
  apply Or.inl
  apply TC.base
  refine ⟨finite_varb _,finite_varb _,v,term.varb (.Pair a b),EMPTY_BAG,?_,?_,?_⟩
  · exact funext fun _ => (Nat.add_zero _).symm
  · exact (bag_single_add _ _).symm
  · exact fun x hx => path v a b he x ((varb_mem _ _).1 hx)

theorem proper_key {m n : fmap κ β} [Nonempty β] (hs : SUBMAP m n) (hn : m ≠ n) :
    ∃ k, FDOM n k ∧ ¬ FDOM m k := by
  apply Classical.byContradiction
  intro h
  apply hn
  apply Aux.fmap_ext
  intro k
  cases hm : m.look k with
  | none =>
    cases he : n.look k with
    | none => rfl
    | some v => exact False.elim (h ⟨k,by simp [FDOM,he],by simp [FDOM,hm]⟩)
  | some v =>
    obtain ⟨hd,hv⟩ := hs k (by simp [FDOM,hm])
    cases he : n.look k <;> simp_all [FDOM,FAPPLY,THE]

theorem count_missing (xs : List κ) (p q : κ → Prop) (h : ∀ x, p x → q x) :
    (xs.filter (fun x => decide (¬ q x))).length ≤ (xs.filter (fun x => decide (¬ p x))).length ∧
    ((∃ x ∈ xs, q x ∧ ¬ p x) →
      (xs.filter (fun x => decide (¬ q x))).length < (xs.filter (fun x => decide (¬ p x))).length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases ih with ⟨hle,hlt⟩
    by_cases hp : p x <;> by_cases hq : q x <;> simp_all [List.filter_cons]
    all_goals first | omega | (intro a ha hqa hpa; exact hlt ⟨a,ha,hqa,hpa⟩)

theorem wf_growing_map {R : σ → σ → Prop} [Nonempty β]
    (key : σ → fmap κ β) (vars : σ → set κ) (ord : fmap κ β → σ → σ → Prop)
    (wo : ∀ m, WellFounded (ord m)) (hf : ∀ x, FINITE (vars x))
    (hd : ∀ x, SUBSET (FDOM (key x)) (vars x))
    (step : ∀ y x, R y x → SUBMAP (key x) (key y) ∧ SUBSET (vars y) (vars x) ∧ ord (key y) y x) :
    WellFounded R := by
  constructor
  intro root
  obtain ⟨xs,hxs⟩ := (Aux.FINITE_iff _).1 (hf root)
  let cnt := fun (m : fmap κ β) => (xs.filter fun x => decide (¬ FDOM m x)).length
  have acc (n : Nat) : ∀ m, cnt m = n → ∀ x, key x = m → SUBSET (vars x) (vars root) → Acc R x := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro m hm x
      induction x using (wo m).induction with
      | h x ix =>
        intro hx hs
        constructor
        intro y hy
        obtain ⟨hmap,hvars,ho⟩ := step _ _ hy
        have hsub : SUBSET (vars y) (vars root) := fun z hz => hs z (hvars z hz)
        by_cases e : key y = m
        · exact ix y (e ▸ ho) e hsub
        · obtain ⟨z,hz,hn⟩ := proper_key hmap (fun h => e (h.symm.trans hx))
          have hc := (count_missing xs (FDOM (key x)) (FDOM (key y)) (fun i hi => (hmap i hi).1)).2
            ⟨z,(hxs z).1 (hsub z (hd _ z hz)),hz,hn⟩
          change cnt (key y) < cnt (key x) at hc
          rw [hx,hm] at hc
          exact ih _ hc _ rfl _ rfl hsub
  exact acc _ _ rfl _ rfl (fun _ => id)

theorem unify_order_wf : WF (@unifDef.uR α) := by
  apply hol_wf
  apply wf_growing_map Prod.fst (fun (m,l,r) => unifDef.allvars m l r)
    (fun m => InvImage (· < ·) (fun p => term.pair_count (walkstar.walkstar m p.2.1)))
  · intro m; apply InvImage.wf _ Nat.lt_wfRel.wf
  · rintro ⟨m,l,r⟩
    exact finite_union (finite_union (finite_vars _) (finite_vars _)) (finite_union (fdom_finite _) (finite_fmap_vars _))
  · exact fun _ _ hz => Or.inr (Or.inl hz)
  · rintro ⟨m,l,r⟩ ⟨n,t,u⟩ ⟨_,hs,hv,ho⟩
    exact ⟨hs,hv,ho⟩

theorem unify_guarded (m : subst.subst α) (t u : term.term α) (hw : subst.wfs m) :
    unifDef.unify m t u =
    match walk.walk m t, walk.walk m u with
    | .Var x, .Var y => some (if x = y then m else FUPDATE m (x,.Var y))
    | .Var x, w | w, .Var x => unifDef.ext_s_check m x w
    | .Pair a b, .Pair c d =>
      (if unifDef.uR (m,a,c) (m,t,u) then unifDef.unify m a c else ARB).bind
        (fun n => if unifDef.uR (n,b,d) (m,t,u) then unifDef.unify n b d else ARB)
    | .Const c, .Const d => if c = d then some m else none
    | _,_ => none := by
  conv => lhs; unfold unifDef.unify; rw [wfrec_eq unify_order_wf]
  simp only [hw,if_true,RESTRICT]
  cases walk.walk m t <;> cases walk.walk m u <;> rfl

theorem walk_var_free {s : subst.subst α} (hw : subst.wfs s) {t : term.term α} {v}
    (h : walk.walk s t = .Var v) : ¬FDOM s v := by
  cases t with
  | Var u => exact vwalk_var_free hw u _ h
  | Const => cases h
  | Pair => cases h

theorem walk_vars_bound {s : subst.subst α} (hw : subst.wfs s) (t : term.term α) (x : Nat)
    (hx : term.vars (walk.walk s t) x) : term.vars t x ∨ subst.rangevars s x := by
  cases t with
  | Var v =>
    rcases vwalk_range hw v with ⟨he,_⟩ | hr
    · exact Or.inl (by simpa [walk.walk,he] using hx)
    · exact Or.inr ⟨_,⟨_,rfl,hr⟩,hx⟩
  | Pair | Const => exact Or.inl hx

theorem oc_lookup {s : subst.subst α} (hw : subst.wfs s) {u v t}
    (hl : FLOOKUP s u = some t) (ho : walkstar.oc s t v) : walkstar.oc s (.Var u) v := by
  apply (oc_walk hw _ _).2
  change walkstar.oc s (walk.vwalk s u) v
  rw [vwalk_eq hw,hl]
  cases t with
  | Var w => exact (oc_walk hw _ _).1 ho
  | Const | Pair => exact ho

theorem wfs_extend {s : subst.subst α} (hw : subst.wfs s) {v t}
    (hv : ¬FDOM s v) (hn : ¬walkstar.oc s t v) : subst.wfs (FUPDATE s (v,t)) := by
  let R := subst.vR (FUPDATE s (v,t))
  have orig {x y} (h : x ≠ v) (hr : R y x) : subst.vR s y x := by
    simpa [R,subst.vR,FLOOKUP,FUPDATE,h] using hr
  have lift {x y} (h : subst.vR s y x) (ho : walkstar.oc s (.Var y) v) : walkstar.oc s (.Var x) v := by
    cases hl : FLOOKUP s x with
    | none => simp [subst.vR,hl] at h
    | some u =>
      apply oc_lookup hw hl
      exact .via (by simpa [subst.vR,hl] using h) rfl ((oc_walk hw _ _).1 ho)
  have free : walkstar.oc s (.Var v) v := .free rfl hv
  have good (x) : ¬walkstar.oc s (.Var x) v → Acc R x := by
    apply wf_ind hw (fun x => ¬walkstar.oc s (.Var x) v → Acc R x) _ x
    intro x ih h
    have ne : x ≠ v := fun e => h (e ▸ free)
    exact Acc.intro _ fun y hy => ih y (orig ne hy) (fun ho => h (lift (orig ne hy) ho))
  have av : Acc R v := by
    constructor
    intro x hx
    apply good
    intro ho
    apply hn
    exact .via (by simpa [R,subst.vR,FLOOKUP,FUPDATE] using hx) rfl ((oc_walk hw _ _).1 ho)
  apply hol_wf
  constructor
  intro x
  apply wf_ind hw (Acc R) _ x
  intro x ih
  by_cases e : x = v
  · exact e ▸ av
  · exact Acc.intro _ fun y hy => ih y (orig e hy)

theorem walk_pair_extend {m n : subst.subst α} (hm : subst.wfs m) (hn : subst.wfs n)
    (hs : SUBMAP m n) (t : term.term α) {a b} (he : walk.walk m t = .Pair a b) :
    walk.walk n t = .Pair a b := by
  cases t with
  | Const => cases he
  | Pair => exact he
  | Var v =>
    change walk.vwalk m v = _ at he
    change walk.vwalk n v = _
    revert he
    apply wf_ind hm (fun v => walk.vwalk m v = .Pair a b → walk.vwalk n v = .Pair a b) _ v
    intro x ih h
    rw [vwalk_eq hm] at h
    cases hl : FLOOKUP m x with
    | none => simp [hl] at h
    | some w =>
      have hu : FLOOKUP n x = some w := (Aux.SUBMAP_iff _ _).1 hs x w hl
      rw [vwalk_eq hn,hu]
      cases w with
      | Pair | Const => simpa [hl] using h
      | Var y => exact ih y (by simp [subst.vR,hl,term.vars]) (by simpa [hl] using h)

theorem pair_order {m n : subst.subst α} (hm : subst.wfs m) (hn : subst.wfs n) (hs : SUBMAP m n)
    {t u a b c d : term.term α} (ht : walk.walk m t = .Pair a b) (hu : walk.walk m u = .Pair c d)
    (hv : SUBSET (subst.substvars n) (unifDef.allvars m t u)) :
    unifDef.uR (n,a,c) (m,t,u) ∧ unifDef.uR (n,b,d) (m,t,u) := by
  have bound {x} (h : term.vars a x ∨ term.vars b x ∨ term.vars c x ∨ term.vars d x) :
      unifDef.allvars m t u x := by
    have f : term.vars (walk.walk m t) x ∨ term.vars (walk.walk m u) x := by
      rw [ht,hu]
      rcases h with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases f with h | h
    · rcases walk_vars_bound hm _ _ h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases walk_vars_bound hm _ _ h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  have he := walkstar_eq hn t
  rw [walk_pair_extend hm hn hs _ ht] at he
  constructor <;> refine ⟨hn,hs,?_,?_⟩
  · rintro x ((h | h) | h)
    · exact bound (Or.inl h)
    · exact bound (Or.inr (Or.inr (Or.inl h)))
    · exact hv x h
  · rw [he]; simp [term.pair_count]; omega
  · rintro x ((h | h) | h)
    · exact bound (Or.inr (Or.inl h))
    · exact bound (Or.inr (Or.inr (Or.inr h)))
    · exact hv x h
  · rw [he]; simp [term.pair_count]; omega

def unify_result (m : subst.subst α) (t u : term.term α) (n : subst.subst α) :=
  subst.wfs n ∧ SUBMAP m n ∧ SUBSET (subst.substvars n) (unifDef.allvars m t u)

theorem result_self {m : subst.subst α} (hw : subst.wfs m) (t u) : unify_result m t u m :=
  ⟨hw,fun _ h => ⟨h,rfl⟩,fun _ h => Or.inr h⟩

theorem update_result {m : subst.subst α} (hw : subst.wfs m) {t u v w}
    (hv : ¬FDOM m v) (hocc : ¬walkstar.oc m w v)
    (hkey : unifDef.allvars m t u v) (hval : SUBSET (term.vars w) (unifDef.allvars m t u)) :
    unify_result m t u (FUPDATE m (v,w)) := by
  refine ⟨wfs_extend hw hv hocc,?_,?_⟩
  · apply (Aux.SUBMAP_iff _ _).2
    intro k x hx
    have hn : k ≠ v := fun e => hv (by subst k; simp [FDOM,hx])
    simpa [FUPDATE,hn] using hx
  · rintro x (hx | ⟨_,⟨_,rfl,k,hk,rfl⟩,hx⟩)
    · by_cases e : x = v
      · exact e ▸ hkey
      · exact Or.inr (Or.inl (by simpa [FDOM,FUPDATE,e] using hx))
    · by_cases e : k = v
      · subst k; exact hval _ (by simpa [FAPPLY,FUPDATE] using hx)
      · exact Or.inr (Or.inr ⟨_,⟨_,rfl,k,by simpa [FDOM,FUPDATE,e] using hk,rfl⟩,
          by simpa [FAPPLY,FUPDATE,e] using hx⟩)

theorem unify_properties (m : subst.subst α) (t u : term.term α) (n : subst.subst α)
    (hw : subst.wfs m) (he : unifDef.unify m t u = some n) : unify_result m t u n := by
  have H (p : subst.subst α × term.term α × term.term α) :
      ∀ n, subst.wfs p.1 → unifDef.unify p.1 p.2.1 p.2.2 = some n → unify_result p.1 p.2.1 p.2.2 n := by
    apply wf_ind unify_order_wf _ _ p
    rintro ⟨m,t,u⟩ ih n hw he
    change unifDef.unify m t u = some n at he
    change unify_result m t u n
    rw [unify_guarded _ _ _ hw] at he
    have l (x) (hx : term.vars (walk.walk m t) x) : unifDef.allvars m t u x := by
      rcases walk_vars_bound hw t x hx with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
    have r (x) (hx : term.vars (walk.walk m u) x) : unifDef.allvars m t u x := by
      rcases walk_vars_bound hw u x hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    cases hl : walk.walk m t <;> cases hr : walk.walk m u <;> simp only [hl,hr] at he l r
    case Var.Var x y =>
      by_cases h : x = y
      · simp [h] at he; subst n; exact result_self hw _ _
      · simp [h] at he; subst n
        apply update_result hw (walk_var_free hw hl) _ (l x rfl) r
        exact fun ho => h ((oc_free_var hw (walk_var_free hw hr)).1 ho)
    case Const.Const =>
      split at he <;> cases he
      exact result_self hw _ _
    case Pair.Pair a b c d =>
      have h1 := (pair_order hw hw (result_self hw t u).2.1 hl hr (fun _ h => Or.inr h)).1
      simp only [h1,if_true] at he
      cases h : unifDef.unify m a c with
      | none => simp [h] at he
      | some z =>
        obtain ⟨hz,hs,hv⟩ := ih (m,a,c) h1 z hw h
        have h2 := (pair_order hw hz hs hl hr (fun k hk => h1.2.2.1 k (hv k hk))).2
        simp only [h,Option.bind_some,h2,if_true] at he
        obtain ⟨hn,hs',hv'⟩ := ih (z,b,d) h2 n hz he
        refine ⟨hn,?_,fun k hk => h2.2.2.1 k (hv' k hk)⟩
        apply (Aux.SUBMAP_iff _ _).2
        exact fun k v hv => (Aux.SUBMAP_iff _ _).1 hs' _ _ ((Aux.SUBMAP_iff _ _).1 hs _ _ hv)
    all_goals first | contradiction | (
      unfold unifDef.ext_s_check at he
      split at he <;> cases he
      first | exact update_result hw (walk_var_free hw hl) (by assumption) (l _ rfl) r
            | exact update_result hw (walk_var_free hw hr) (by assumption) (r _ rfl) l)
  exact H (m,t,u) n hw he

theorem unify_pairs {m : subst.subst α} (hw : subst.wfs m) {t u a b c d : term.term α}
    (ht : walk.walk m t = .Pair a b) (hu : walk.walk m u = .Pair c d) :
    unifDef.unify m t u = (unifDef.unify m a c).bind (fun n => unifDef.unify n b d) := by
  have h1 := (pair_order hw hw (result_self hw t u).2.1 ht hu (fun _ h => Or.inr h)).1
  rw [unify_guarded _ _ _ hw,ht,hu]
  simp only [h1,if_true]
  cases h : unifDef.unify m a c with
  | none => rfl
  | some n =>
    obtain ⟨hn,hs,hv⟩ := unify_properties _ _ _ _ hw h
    have h2 := (pair_order hw hn hs ht hu (fun k hk => h1.2.2.1 k (hv k hk))).2
    simp [h2]

theorem unify_eq {m : subst.subst α} (hw : subst.wfs m) (t u : term.term α) :
    unifDef.unify m t u =
    match walk.walk m t, walk.walk m u with
    | .Var x, .Var y => some (if x = y then m else FUPDATE m (x,.Var y))
    | .Var x, w | w, .Var x => unifDef.ext_s_check m x w
    | .Pair a b, .Pair c d => (unifDef.unify m a c).bind (fun n => unifDef.unify n b d)
    | .Const c, .Const d => if c = d then some m else none
    | _,_ => none := by
  cases ht : walk.walk m t <;> cases hu : walk.walk m u
  all_goals first | exact unify_pairs hw ht hu | simpa only [unify_guarded m t u hw,ht,hu]

theorem unify_same {m : subst.subst α} (hw : subst.wfs m) (t : term.term α) :
    unifDef.unify m t t = some m := by
  induction t using (walk_child_wf hw).induction with
  | h t ih =>
    rw [unify_eq hw]
    cases ht : walk.walk m t with
    | Var | Const => simp
    | Pair a b => simp [ih a ⟨a,b,ht,Or.inl rfl⟩,ih b ⟨a,b,ht,Or.inr rfl⟩]

theorem tagged_pair {m : subst.subst α} (hw : subst.wfs m) (c d : α) (a b : term.term α) :
    unifDef.unify m (.Pair (.Const c) a) (.Pair (.Const d) b) =
    if c = d then unifDef.unify m a b else none := by
  rw [unify_pairs hw rfl rfl,unify_eq hw (.Const c) (.Const d)]
  by_cases h : c = d <;> simp [walk.walk,h]

end Aux.M3PartA
end
