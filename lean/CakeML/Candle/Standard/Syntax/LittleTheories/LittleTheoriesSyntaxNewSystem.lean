import CakeML.Candle.Standard.Syntax.LittleTheories.LittleTheoriesSyntaxOldSystem

noncomputable section
open Classical
namespace littleTheoriesSyntaxNewSystem
open HOL mlstring holSyntax littleTheoriesSyntax

/- HOL4: Definition lift_upd_def:
  lift_upd ((NewAxiom p):update) = (NewAxiom p:update') ∧
  lift_upd (NewConst n ty) = NewConst n ty ∧
  lift_upd (ConstSpec eqs p) = ConstSpec eqs p ∧
  lift_upd (NewType n a) = NewType n a ∧
  lift_upd (TypeDefn n p a r) = TypeDefn n p a r -/
def lift_upd : update → update'
  | .NewAxiom p => .NewAxiom p
  | .NewConst n t => .NewConst n t
  | .ConstSpec l p => .ConstSpec l p
  | .NewType n a => .NewType n a
  | .TypeDefn n p a r => .TypeDefn n p a r



/- HOL4: Overload lift_ctxt = “MAP lift_upd” -/
abbrev lift_ctxt := MAP lift_upd



/- HOL4: Definition drop_upd_def:
  drop_upd ((NewAxiom p):update') = SOME (NewAxiom p:update) ∧
  drop_upd (NewConst n ty) = SOME (NewConst n ty) ∧
  drop_upd (ConstSpec eqs p) = SOME (ConstSpec eqs p) ∧
  drop_upd (NewType n a) = SOME (NewType n a) ∧
  drop_upd (TypeDefn n p a r) = SOME (TypeDefn n p a r) ∧
  drop_upd (NewEliminableType n a) = SOME (NewType n a) ∧
  drop_upd (NewEliminableConst n ty) = SOME (NewConst n ty) ∧
  drop_upd (NewEliminableAxiom n) = NONE -/
def drop_upd : update' → Option update
  | .NewAxiom p => some (.NewAxiom p)
  | .NewConst n t | .NewEliminableConst n t => some (.NewConst n t)
  | .ConstSpec l p => some (.ConstSpec l p)
  | .NewType n a | .NewEliminableType n a => some (.NewType n a)
  | .TypeDefn n p a r => some (.TypeDefn n p a r)
  | .NewEliminableAxiom _ => none



/- HOL4: Overload drop_ctxt = “list$mapPartial drop_upd” -/
abbrev drop_ctxt := HOL.mapPartial drop_upd



/- HOL4: Definition no_dup_vars_def:
  no_dup_vars p ⇔
    ∀x ty1 ty2.
      VFREE_IN (Var x ty1) p ∧ VFREE_IN (Var x ty2) p ⇒ ty1 = ty2 -/
def no_dup_vars (p : term) := ∀ x a b, VFREE_IN (Var x a) p ∧ VFREE_IN (Var x b) p → a = b

/- HOL4: ∀tm. term_ok' thy tm ⇒ term_ok (thy.ctys,thy.ctms) tm -/
end littleTheoriesSyntaxNewSystem

namespace Aux.M24PartD
open HOL mlstring holSyntax littleTheoriesSyntax littleTheoriesSyntaxNewSystem

theorem bridge (s : ethy) (t : term) : term_ok' s t ↔ term_ok (ctys s, ctms s) t := by
  induction t <;> simp_all [term_ok', term_ok, tysof, tmsof]

variable {α β γ : Type}

theorem mapExt {f g : fmap α β} (h : ∀ x, f.look x = g.look x) : f = g := by
  cases f; cases g
  congr
  exact funext h

theorem apart {s t : set α} (h : DISJOINT s t) (x : α) (a : s x) (b : t x) : False := by
  have k : INTER s t x := ⟨a,b⟩
  rw [show INTER s t = EMPTY from h] at k
  exact k

theorem domOf {f : fmap α β} {x v} (h : FLOOKUP f x = some v) : FDOM f x := by
  change (FLOOKUP f x).isSome = true
  rw [h]; rfl

theorem rangeOf [Nonempty β] {f : fmap α β} {x v} (h : FLOOKUP f x = some v) : FRANGE f v := by
  exact ⟨x,domOf h,by unfold FLOOKUP at h; simp [FAPPLY,h]⟩

theorem leftLook (f g : fmap α β) {x v} (h : FLOOKUP f x = some v) :
    FLOOKUP (FUNION f g) x = some v := by
  unfold FLOOKUP at h
  simp [FLOOKUP,FUNION,h]

theorem leftSub [Nonempty β] (f g : fmap α β) : SUBMAP f (FUNION f g) := by
  intro x h
  cases e : f.look x <;> simp_all [FDOM,FAPPLY,FUNION]

theorem baseApart {s : ethy} {σ : ESub} (h : theory_ok' s) (k : esubsts_ok' s σ) :
    DISJOINT (FDOM σ.1) (FDOM s.tys) := by
  funext n
  exact propext ⟨fun ⟨a,b⟩ => apart h.2.2.1 n b (k.2.2.2.1 n a),fun h => False.elim h⟩

theorem dropOk (s : ethy) (es : set term) (h : theory_ok' s) (hs : is_std_sig (ctys s,ctms s))
    (k : ∀ p, p ∈ es → term_ok (ctys s,ctms s) p ∧ has_type p holSyntax.Bool) :
    theory_ok (drop_thy es s) := by
  refine ⟨?_,?_,hs⟩
  · rintro t ⟨n,hn,rfl⟩
    change FDOM (FUNION s.tms s.etms) n at hn
    change type_ok (ctys s) (FAPPLY (FUNION s.tms s.etms) n)
    cases e : s.tms.look n with
    | some t =>
      simp only [FAPPLY,FUNION,e]
      exact holSyntaxExtra.type_ok_extend _ _ _ ⟨leftSub _ _,h.1 t (rangeOf (show FLOOKUP s.tms n = some t from e))⟩
    | none =>
      simp only [FDOM,FUNION,e] at hn
      apply h.2.1
      exact ⟨n,hn,by simp [FAPPLY,FUNION,e]⟩
  · rintro p (hp|hp)
    · exact ⟨(bridge s p).mp (h.2.2.2.2.1 p hp).1,(h.2.2.2.2.1 p hp).2⟩
    · exact k p hp

end Aux.M24PartD

namespace littleTheoriesSyntaxNewSystem
open HOL mlstring holSyntax littleTheoriesSyntax Aux.M24PartD

theorem term_ok'_imp_term_ok (thy : ethy) :
    ∀ tm, term_ok' thy tm → term_ok (ctys thy, ctms thy) tm := by
  intro tm
  exact (bridge thy tm).mp

/- HOL4: ∀thy. theory_ok' thy ⇒ is_std_sig (thy.ctys, thy.ctms) -/
theorem theory_ok'_is_std_sig_ext : ∀ thy, theory_ok' thy → is_std_sig (ctys thy, ctms thy) := by
  intro s h
  obtain ⟨a,b,c⟩ := h.2.2.2.2.2.2
  exact ⟨leftLook _ _ a,leftLook _ _ b,leftLook _ _ c⟩

/- HOL4: ∀es. theory_ok' thy ∧ (∀a. a ∈ es ⇒ term_ok thy.sig a ∧ a has_type Bool) ⇒
       theory_ok (drop_thy es thy) -/
theorem theory_ok_drop_thy (thy : ethy) :
    ∀ es : set term, theory_ok' thy ∧
      (∀ a, a ∈ es → term_ok (sigof' thy) a ∧ has_type a holSyntax.Bool) →
      theory_ok (drop_thy es thy) := by
  rintro es ⟨h,k⟩
  apply dropOk thy es h (theory_ok'_is_std_sig_ext thy h)
  intro p hp
  exact ⟨holSyntaxExtra.term_ok_extend _ _ _ _ _ ⟨leftSub _ _,leftSub _ _,(k p hp).1⟩,(k p hp).2⟩

/- HOL4: term_ok (thy.ctys, thy.ctms) c ⇒ term_ok' thy c -/
theorem term_ok_imp_term_ok' (thy : ethy) (c : term) :
    term_ok (ctys thy, ctms thy) c → term_ok' thy c := by
  exact (bridge thy c).mpr

/- HOL4: ∀es. theory_ok' thy ∧ (∀a. a ∈ es ⇒ term_ok' thy a ∧ a has_type Bool) ⇒
       theory_ok (drop_thy es thy) -/
theorem theory_ok_drop_thy_alt (thy : ethy) :
    ∀ es : set term, theory_ok' thy ∧
      (∀ a, a ∈ es → term_ok' thy a ∧ has_type a holSyntax.Bool) →
      theory_ok (drop_thy es thy) := by
  rintro es ⟨h,k⟩
  exact dropOk thy es h (theory_ok'_is_std_sig_ext thy h)
    (fun p hp => ⟨term_ok'_imp_term_ok thy _ (k p hp).1,(k p hp).2⟩)

/- HOL4: ∀tm.
    esubsts_ok (thy.ctys, thy.ctms) σ ∧
    term_ok' thy tm ∧
    theory_ok' thy ∧
    tm has_type Bool ⇒
    esubst σ avds tm has_type Bool -/
theorem esubst_has_type_bool_alt (thy : ethy) (σ : ESub) (avds : List mlstring) :
    ∀ tm, esubsts_ok (ctys thy, ctms thy) σ ∧ term_ok' thy tm ∧
      theory_ok' thy ∧ has_type tm holSyntax.Bool →
      has_type (esubst σ avds tm) holSyntax.Bool := by
  rintro tm ⟨a,b,c,d⟩
  exact littleTheoriesSyntaxOldSystem.esubst_has_type_bool _ σ _ avds tm
    ⟨d,a,theory_ok_drop_thy thy EMPTY ⟨c,fun _ h => False.elim h⟩,term_ok'_imp_term_ok thy _ b⟩

/- HOL4: ∀ty σ. type_ok tys ty ∧ DISJOINT (FDOM (FST σ)) (FDOM tys) ⇒ ty_esubst σ ty = ty -/
theorem ty_esubst_type_ok_id {α : Type} (tys : tysig) :
    ∀ ty (σ : fmap mlstring (List mlstring × type) × α),
      type_ok tys ty ∧ DISJOINT (FDOM σ.1) (FDOM tys) → ty_esubst σ ty = ty := by
  intro ty
  induction ty using type_ok.induct with
  | case1 => intros; rw [ty_esubst]
  | case2 n ts ih =>
    rintro σ ⟨ht,hd⟩
    rw [type_ok] at ht
    have hn : FLOOKUP σ.1 n = none := by
      cases e : FLOOKUP σ.1 n with
      | none => rfl
      | some v => exact False.elim (apart hd n (domOf e) (domOf ht.1))
    rw [ty_esubst]
    have he : ts.map (ty_esubst σ) = ts :=
      List.map_congr_left (g := id) (fun t h => ih t h σ ⟨Aux.PartA.everyMem.mp ht.2 _ h,hd⟩) |>.trans (List.map_id _)
    simp only [hn, he]

/- HOL4: ∀thy. theory_ok' thy ∧ esubsts_ok' thy σ ⇒ ty_esubst σ o_f thy.tms = thy.tms -/
theorem ty_esubst_o_f_thy_tms (σ : ESub) :
    ∀ thy, theory_ok' thy ∧ esubsts_ok' thy σ → o_f (ty_esubst σ) thy.tms = thy.tms := by
  rintro s ⟨h,k⟩
  apply mapExt
  intro n
  change (s.tms.look n).map _ = _
  cases e : s.tms.look n with
  | none => rfl
  | some t =>
    have ht := h.1 t (rangeOf (show FLOOKUP s.tms n = some t from e))
    simp only [Option.map_some, ty_esubst_type_ok_id s.tys t σ ⟨ht,baseApart h k⟩]

/- HOL4: DISJOINT (FDOM f1) (FDOM f2) ∧ FLOOKUP f1 k = SOME v ⇒ FLOOKUP f2 k = NONE -/
theorem DISJOINT_FLOOKUP {α β γ : Type} (f1 : fmap α β) (f2 : fmap α γ) (k : α) (v : β) :
    DISJOINT (FDOM f1) (FDOM f2) ∧ FLOOKUP f1 k = some v → FLOOKUP f2 k = none := by
  rintro ⟨h,hk⟩
  cases e : FLOOKUP f2 k with
  | none => rfl
  | some w => exact False.elim (apart h k (domOf hk) (domOf e))

/- HOL4: esubsts_ok' thy σ ∧ theory_ok' thy ⇒ esubsts_ok (thy.ctys, thy.ctms) σ -/
end littleTheoriesSyntaxNewSystem

namespace Aux.M24PartD
open HOL mlstring holSyntax littleTheoriesSyntax littleTheoriesSyntaxNewSystem

theorem rightLook {α β : Type} [Nonempty β] {f g : fmap α β}
    (h : DISJOINT (FDOM f) (FDOM g)) (n) (hn : FDOM g n) :
    FLOOKUP (FUNION f g) n = some (FAPPLY g n) := by
  cases e : f.look n with
  | some v => exact False.elim (apart h n (domOf (show FLOOKUP f n = some v from e)) hn)
  | none => cases d : g.look n <;> simp_all [FDOM,FAPPLY,FUNION,FLOOKUP]

theorem substSig {s : ethy} {σ : ESub} (h : theory_ok' s) (k : esubsts_ok' s σ) :
    (ctys (esubst_thy σ s),ctms (esubst_thy σ s)) = esubst_sig σ (ctys s,ctms s) := by
  have e : o_f (ty_esubst σ) (ctms s) =
      FUNION (o_f (ty_esubst σ) s.tms) (o_f (ty_esubst σ) s.etms) := by
    apply mapExt
    intro x
    cases d : s.tms.look x <;> simp [ctms,FUNION,o_f,d]
  rw [ty_esubst_o_f_thy_tms σ s ⟨h,k⟩] at e
  exact congrArg (fun t => (ctys s,t)) e.symm

theorem emptyApart {α β : Type} (s : set α) : DISJOINT s (FDOM (FEMPTY : fmap α β)) := by
  funext x
  simp [INTER,FDOM,FEMPTY,EMPTY]

end Aux.M24PartD

namespace littleTheoriesSyntaxNewSystem
open HOL mlstring holSyntax littleTheoriesSyntax Aux.M24PartD

theorem esubsts_ok'_esubsts_ok (thy : ethy) (σ : ESub) :
    esubsts_ok' thy σ ∧ theory_ok' thy → esubsts_ok (ctys thy, ctms thy) σ := by
  rintro ⟨k,h⟩
  refine ⟨k.1,k.2.1,k.2.2.1,?_,?_⟩
  · intro n hn
    obtain ⟨ps,b,e,r⟩ := k.2.2.2.2.1 n hn
    exact ⟨_,ps,b,rightLook h.2.2.1 n (k.2.2.2.1 n hn),e,r⟩
  · intro n hn
    obtain ⟨r,d,e,hd,hc,hs,ht,he⟩ := k.2.2.2.2.2.2 n hn
    refine ⟨_,r,d,rightLook h.2.2.2.1 n (k.2.2.2.2.2.1 n hn),e,hd,hc,hs,?_,hd ▸ he⟩
    rw [← substSig h k]
    exact term_ok'_imp_term_ok _ _ ht

/- HOL4: (esubst_thy σ thy).ctys = thy.ctys -/
theorem esubst_thy_ctys (σ : ESub) (thy : ethy) : ctys (esubst_thy σ thy) = ctys thy := by
  rfl

/- HOL4: ∀ty.
    type_ok thy.ctys ty ∧
    esubsts_ok' thy σ ⇒
    type_ok thy.ctys (ty_esubst σ ty) -/
theorem type_ok_ctys_ty_esubst (thy : ethy) (σ : ESub) :
    ∀ ty, type_ok (ctys thy) ty ∧ esubsts_ok' thy σ → type_ok (ctys thy) (ty_esubst σ ty) := by
  intro ty
  induction ty using type_ok.induct with
  | case1 => intro h; rw [ty_esubst]; exact h.1
  | case2 n ts ih =>
    rintro ⟨ht,k⟩
    rw [type_ok] at ht
    have hu : EVERY (type_ok (ctys thy)) (ts.map (ty_esubst σ)) := by
      apply Aux.PartA.everyMem.mpr
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ih y hy ⟨Aux.PartA.everyMem.mp ht.2 _ hy,k⟩
    rw [ty_esubst]
    cases e : FLOOKUP σ.1 n with
    | none =>
      change type_ok (ctys thy) (Tyapp n (ts.map (ty_esubst σ)))
      rw [type_ok]
      exact ⟨by simpa [LENGTH] using ht.1,hu⟩
    | some v =>
      obtain ⟨ps,b,he,_,_,hb,_⟩ := k.2.2.2.2.1 n (domOf e)
      unfold FLOOKUP at e
      simp only [FAPPLY,e] at he
      subst v
      refine holSyntaxExtra.type_ok_TYPE_SUBST _ _ b ⟨hb,Aux.PartA.everyMem.mpr ?_⟩
      intro x hx
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp hx
      rw [Aux.ZIP_eq] at hm
      exact Aux.PartA.everyMem.mp hu x (List.of_mem_zip hm).1

/- HOL4: theory_ok' thy ∧ esubsts_ok' thy σ ∧ type_ok thy.ctys ty ⇒
  type_ok thy.ctys (ty_esubst σ ty) -/
theorem ty_esubst_type_ok' (thy : ethy) (σ : ESub) (ty : type) :
    theory_ok' thy ∧ esubsts_ok' thy σ ∧ type_ok (ctys thy) ty →
    type_ok (ctys thy) (ty_esubst σ ty) := by
  exact fun h => type_ok_ctys_ty_esubst thy σ ty ⟨h.2.2,h.2.1⟩

/- HOL4: theory_ok' thy ∧ esubsts_ok' thy (σty, σtm) ∧
  FLOOKUP thy.ctms n = SOME ty0 ∧ n ∉ FDOM σtm ⇒
  FLOOKUP (esubst_thy (σty, σtm) thy).ctms n = SOME (ty_esubst (σty, σtm) ty0) -/
theorem esubst_thy_ctms_preserved (thy : ethy)
    (σty : fmap mlstring (List mlstring × type)) (σtm : fmap mlstring (term × type))
    (n : mlstring) (ty0 : type) :
    theory_ok' thy ∧ esubsts_ok' thy (σty, σtm) ∧
    FLOOKUP (ctms thy) n = some ty0 ∧ n ∉ FDOM σtm →
    FLOOKUP (ctms (esubst_thy (σty, σtm) thy)) n = some (ty_esubst (σty, σtm) ty0) := by
  rintro ⟨h,k,e,_⟩
  have he := congrArg Prod.snd (substSig h k)
  change ctms (esubst_thy _ _) = o_f _ _ at he
  rw [he]
  change (FLOOKUP (ctms thy) n).map _ = _
  rw [e]; rfl

/- HOL4: term_ok' thy tm ∧ type_ok thy.ctys ty ⇒
  term_ok' thy (VSUBST [(Var x1 ty, Var x2 ty)] tm) -/
theorem term_ok'_vsubst_variant (thy : ethy) (tm : term) (ty : type) (x1 x2 : mlstring) :
    term_ok' thy tm ∧ type_ok (ctys thy) ty →
    term_ok' thy (VSUBST [(Var x1 ty, Var x2 ty)] tm) := by
  rintro ⟨h,k⟩
  apply term_ok_imp_term_ok'
  refine holSyntaxExtra.term_ok_VSUBST _ _ _ ⟨term_ok'_imp_term_ok thy _ h, ?_⟩
  simp only [MEM, List.mem_singleton, Prod.mk.injEq]
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨_,_,rfl,.var,k⟩

/- HOL4: ∀env σ avds tm subst_tm.
    esubst_ty0 env σ avds tm = return subst_tm ∧
    term_ok' thy tm ∧ theory_ok' thy ∧ esubsts_ok' thy σ ∧ esubsts_ok (thy.ctys, thy.ctms) σ ∧
    (∀v1 v2. MEM (v1, v2) env ⇒ ∃n ty. v1 = Var n ty ∧ v2 = Var n (ty_esubst σ ty)) ⇒
    term_ok' (esubst_thy σ thy) (esubst_tm σ subst_tm) -/
theorem esubst_ty0_tm_ok' (thy : ethy) :
    ∀ env σ avds tm subst_tm,
      esubst_ty0 env σ avds tm = .return subst_tm ∧
      term_ok' thy tm ∧ theory_ok' thy ∧ esubsts_ok' thy σ ∧ esubsts_ok (ctys thy, ctms thy) σ ∧
      (∀ v1 v2, MEM (v1, v2) env → ∃ n ty, v1 = Var n ty ∧ v2 = Var n (ty_esubst σ ty)) →
      term_ok' (esubst_thy σ thy) (esubst_tm σ subst_tm) := by
  rintro env σ avds tm u ⟨e,a,h,k,b,c⟩
  apply term_ok_imp_term_ok'
  rw [substSig h k]
  exact littleTheoriesSyntaxOldSystem.esubst_tm_preserves_term_ok _ _ σ u
    ⟨theory_ok_drop_thy thy EMPTY ⟨h,fun _ z => False.elim z⟩,b,
      littleTheoriesSyntaxOldSystem.esubst_ty0_term_ok _ _ _ _ _ _
        ⟨e,term_ok'_imp_term_ok thy _ a,b,c⟩⟩

/- HOL4: theory_ok' thy ∧ esubsts_ok' thy σ ∧ term_ok' thy tm ⇒
  term_ok' (esubst_thy σ thy) (esubst σ avds tm) -/
theorem esubst_term_ok' (thy : ethy) (σ : ESub) (tm : term) (avds : List mlstring) :
    theory_ok' thy ∧ esubsts_ok' thy σ ∧ term_ok' thy tm →
    term_ok' (esubst_thy σ thy) (esubst σ avds tm) := by
  rintro ⟨h,k,t⟩
  apply term_ok_imp_term_ok'
  rw [substSig h k]
  exact littleTheoriesSyntaxOldSystem.esubst_term_ok _ _ tm σ avds
    ⟨theory_ok_drop_thy thy EMPTY ⟨h,fun _ z => False.elim z⟩,
      term_ok'_imp_term_ok thy _ t,esubsts_ok'_esubsts_ok thy σ ⟨k,h⟩⟩

/- HOL4: theory_ok' thy ∧ esubsts_ok' thy σ ⇒ theory_ok' (esubst_thy σ thy) -/
theorem theory_ok'_esubst (thy : ethy) (σ : ESub) :
    theory_ok' thy ∧ esubsts_ok' thy σ → theory_ok' (esubst_thy σ thy) := by
  rintro ⟨h,k⟩
  have lift (a) (ha : term_ok' thy a ∧ has_type a holSyntax.Bool) :=
    And.intro (esubst_term_ok' thy σ a [] ⟨h,k,ha.1⟩)
      (esubst_has_type_bool_alt thy σ [] a ⟨esubsts_ok'_esubsts_ok thy σ ⟨k,h⟩,ha.1,h,ha.2⟩)
  refine ⟨h.1,?_,h.2.2.1,?_,?_,?_,h.2.2.2.2.2.2⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := littleTheoriesSyntaxOldSystem.in_frange_o_f t (ty_esubst σ) thy.etms ht
    exact type_ok_ctys_ty_esubst thy σ u ⟨h.2.1 u hu,k⟩
  · have e : FDOM (o_f (ty_esubst σ) thy.etms) = FDOM thy.etms := by
      funext n
      cases d : thy.etms.look n <;> simp [FDOM,o_f,d]
    change DISJOINT (FDOM thy.tms) (FDOM (o_f (ty_esubst σ) thy.etms))
    rw [e]
    exact h.2.2.2.1
  · rintro _ ⟨a,rfl,ha⟩
    exact lift a (h.2.2.2.2.1 a ha)
  · rintro _ ⟨a,rfl,ha⟩
    exact lift a (h.2.2.2.2.2.1 a ha)

/- HOL4: ∀thy h es c. (thy, es, h) |-' c ⇒ theory_ok' thy -/
theorem proves'_imp_theory_ok' : ∀ thy h es c, proves' (thy, es, h) c → theory_ok' thy := by
  intro s l es c h
  suffices ∀ (u : ethy × set term × List term) t, proves' u t → theory_ok' u.1 from this _ _ h
  intro u t p
  induction p <;> first | assumption | exact theory_ok'_esubst _ _ ⟨by assumption,by assumption⟩

/- HOL4: term_ok thy.sig p ⇒ term_ok' thy p -/
theorem term_ok_term_ok'_weakening (thy : ethy) (p : term) :
    term_ok (sigof' thy) p → term_ok' thy p := by
  intro h
  exact term_ok_imp_term_ok' thy p (holSyntaxExtra.term_ok_extend _ _ _ _ _ ⟨leftSub _ _,leftSub _ _,h⟩)

/- HOL4: (drop_thy B thy', h) |- c ∧ B ⊆ A
  ∧ (∀ax. ax ∈ A ⇒ term_ok (thy'.ctys, thy'.ctms) ax ∧ ax has_type Bool)
  ⇒ (drop_thy A thy', h) |- c -/
theorem drop_thy_weakening (B : set term) (thy' : ethy) (h : List term) (c : term) (A : set term) :
    proves (drop_thy B thy', h) c ∧ SUBSET B A ∧
    (∀ ax, ax ∈ A → term_ok (ctys thy', ctms thy') ax ∧ has_type ax holSyntax.Bool) →
    proves (drop_thy A thy', h) c := by
  rintro ⟨p,s,k⟩
  have ht := holSyntaxExtra.proves_theory_ok _ _ p
  refine littleTheoriesSyntaxOldSystem.axiom_weakening _ _ _ _ _ ⟨p,?_,?_⟩
  · rintro t (h|h)
    · exact ht.2.1 t (Or.inl h)
    · exact k t h
  · rintro t (h|h)
    · exact Or.inl h
    · exact Or.inr (s t h)

/- HOL4: axioms_ok thy axs ∧ esubsts_ok' thy σ ⇒ ∀ax. ax ∈ axs ⇒ no_var_collapse σ ax -/
theorem axioms_ok_no_var_collapse (thy : ethy) (axs : set term) (σ : ESub) :
    axioms_ok thy axs ∧ esubsts_ok' thy σ → ∀ ax, ax ∈ axs → no_var_collapse σ ax := by
  exact fun ⟨h,k⟩ a ha => h σ a ⟨k,ha⟩

/- HOL4: (drop_thy es thy, h) |- c ∧
  theory_ok' thy ∧
  esubsts_ok' thy σ ∧
  axioms_ok thy thy.axs ∧
  (∀ax. ax ∈ es ⇒ no_var_collapse σ ax) ⇒
  (drop_thy (IMAGE (esubst σ []) es) (esubst_thy σ thy),
   term_image (esubst σ []) h) |- esubst σ (FLAT (MAP tm_names h)) c -/
theorem proves_esubst_drop_thy (es : set term) (thy : ethy) (h : List term) (c : term) (σ : ESub) :
    proves (drop_thy es thy, h) c ∧ theory_ok' thy ∧ esubsts_ok' thy σ ∧
    axioms_ok thy thy.axs ∧ (∀ ax, ax ∈ es → no_var_collapse σ ax) →
    proves (drop_thy (IMAGE (esubst σ []) es) (esubst_thy σ thy),
      term_image (esubst σ []) h) (esubst σ (FLAT (MAP tm_names h)) c) := by
  rintro ⟨p,h,k,a,b⟩
  have q := littleTheoriesSyntaxOldSystem.proves_substitutable σ (ctys thy,ctms thy) (UNION thy.axs es) _ _
    ⟨holSyntaxExtra.proves_theory_ok _ _ p,p,esubsts_ok'_esubsts_ok thy σ ⟨k,h⟩,
      fun x hx => Or.elim hx (fun ha => a σ x ⟨k,ha⟩) (b x)⟩
  unfold drop_thy
  rw [substSig h k]
  have e : IMAGE (esubst σ []) (UNION thy.axs es) =
      UNION (IMAGE (esubst σ []) thy.axs) (IMAGE (esubst σ []) es) := by
    funext x
    simp only [IMAGE,UNION, and_or_left, exists_or]
  rw [e] at q
  exact q

/- HOL4: theory_ok thy ⇒
  theory_ok' (lift_thy thy) -/
theorem theory_ok'_lift_thy (thy : holSyntax.thy) : theory_ok thy → theory_ok' (lift_thy thy) := by
  intro h
  refine ⟨h.1,?_,emptyApart _,emptyApart _,?_,fun _ z => False.elim z,h.2.2⟩
  · rintro _ ⟨x,hx,_⟩
    contradiction
  · intro p hp
    exact ⟨term_ok_term_ok'_weakening _ _ (h.2.1 p hp).1,(h.2.1 p hp).2⟩

/- HOL4: ∀thy h c.
    (thy, h) |- c ⇒
    ∀thy'.
      tysof thy = thy'.ctys ∧
      tmsof thy = thy'.ctms ∧
      axsof thy ⊆ thy'.axs ∧
      theory_ok' thy' ⇒
      (thy', ∅, h) |-' c -/
end littleTheoriesSyntaxNewSystem

namespace Aux.M24PartD
open HOL mlstring holSyntax littleTheoriesSyntax littleTheoriesSyntaxNewSystem

theorem convertOk {s : thy} {r : ethy} (a : thy_tysof s = ctys r) (b : thy_tmsof s = ctms r)
    (t) (h : term_ok (sigof s) t) : term_ok' r t := by
  rw [bridge,← a,← b]; exact h

theorem emptyUnion : UNION (EMPTY : set term) EMPTY = EMPTY := by
  funext x; simp [UNION,EMPTY]

theorem unionEmpty {α β : Type} (f : fmap α β) : FUNION f FEMPTY = f := by
  apply mapExt
  intro n
  cases e : f.look n <;> simp [FUNION,FEMPTY,e]

theorem dropEmpty {s : ethy} (h : theory_ok' s) : theory_ok (drop_thy EMPTY s) :=
  theory_ok_drop_thy s EMPTY ⟨h,fun _ z => False.elim z⟩

theorem joinOk {s : ethy} {a b : set term} {h k : List term} {u v}
    (p : proves (drop_thy a s,h) u) (q : proves (drop_thy b s,k) v) :
    ∀ t, t ∈ UNION a b → term_ok (ctys s,ctms s) t ∧ has_type t holSyntax.Bool := by
  rintro t (m|m)
  · exact (holSyntaxExtra.proves_theory_ok _ _ p).2.1 t (Or.inr m)
  · exact (holSyntaxExtra.proves_theory_ok _ _ q).2.1 t (Or.inr m)

theorem joinL {s : ethy} {a b : set term} {h k : List term} {u v}
    (p : proves (drop_thy a s,h) u) (q : proves (drop_thy b s,k) v) :
    proves (drop_thy (UNION a b) s,h) u :=
  drop_thy_weakening _ _ _ _ _ ⟨p,fun _ => Or.inl,joinOk p q⟩

theorem joinR {s : ethy} {a b : set term} {h k : List term} {u v}
    (p : proves (drop_thy a s,h) u) (q : proves (drop_thy b s,k) v) :
    proves (drop_thy (UNION a b) s,k) v :=
  drop_thy_weakening _ _ _ _ _ ⟨q,fun _ => Or.inr,joinOk p q⟩

theorem subOf {α β : Type} [Nonempty β] {f g : fmap α β}
    (h : ∀ x v, FLOOKUP f x = some v → FLOOKUP g x = some v) : SUBMAP f g := by
  intro x hx
  cases e : f.look x with
  | none => simp [FDOM,e] at hx
  | some v =>
    have a := h x v e
    unfold FLOOKUP at a
    simp [FDOM,FAPPLY,e,a]

end Aux.M24PartD

namespace littleTheoriesSyntaxNewSystem
open HOL mlstring holSyntax littleTheoriesSyntax Aux.M24PartD

theorem proves_imp_proves'_subset_axs :
    ∀ thy h c, proves (thy, h) c →
      ∀ thy' : ethy, thy_tysof thy = ctys thy' ∧ thy_tmsof thy = ctms thy' ∧
        SUBSET (axsof thy) thy'.axs ∧ theory_ok' thy' → proves' (thy', EMPTY, h) c := by
  intro s l t p
  suffices ∀ u t, proves u t → ∀ r : ethy,
      thy_tysof u.1 = ctys r ∧ thy_tmsof u.1 = ctms r ∧ SUBSET (axsof u.1) r.axs ∧ theory_ok' r →
      proves' (r, EMPTY, u.2) t from this _ _ p
  intro u c d
  induction d <;> intro r h <;> have conv := convertOk h.1 h.2.1
  case ABS a b _ ih => exact .ABS a (h.1 ▸ b) (ih _ h)
  case ASSUME a b c => exact .ASSUME h.2.2.2 b (conv _ c)
  case BETA a b c => exact .BETA h.2.2.2 (h.1 ▸ b) (conv _ c)
  case DEDUCT_ANTISYM i j =>
    rw [← emptyUnion]
    exact .DEDUCT_ANTISYM (i _ h) (j _ h)
  case EQ_MP a i j =>
    rw [← emptyUnion]
    exact .EQ_MP (i _ h) (j _ h) a
  case INST a _ ih =>
    refine .INST ?_ (ih _ h)
    intro x y m
    obtain ⟨n,t,e,b,k⟩ := a x y m
    exact ⟨n,t,e,b,conv _ k⟩
  case INST_TYPE a _ ih => exact .INST_TYPE (h.1 ▸ a) (ih _ h)
  case MK_COMB a i j =>
    rw [← emptyUnion]
    exact .MK_COMB (i _ h) (j _ h) a
  case REFL a b => exact .REFL h.2.2.2 (conv _ b)
  case axioms a b => exact .axioms h.2.2.2 (h.2.2.1 _ b)

/- HOL4: ∀thy' h c.
    (thy', h) |- c ⇒
    (lift_thy thy', {}, h) |-' c -/
theorem proves_imp_proves' :
    ∀ thy' h c, proves (thy', h) c → proves' (lift_thy thy', EMPTY, h) c := by
  intro s h c p
  exact proves_imp_proves'_subset_axs s h c p _
    ⟨(unionEmpty _).symm,(unionEmpty _).symm,fun _ x => x,
      theory_ok'_lift_thy _ (holSyntaxExtra.proves_theory_ok _ _ p)⟩

/- HOL4: ∀thy' c h used_eaxs.
    (thy', used_eaxs, h) |-' c ⇒ (drop_thy used_eaxs thy', h) |- c -/
theorem proves'_imp_proves :
    ∀ thy' c h used_eaxs, proves' (thy', used_eaxs, h) c → proves (drop_thy used_eaxs thy', h) c := by
  intro s c l es p
  suffices ∀ u t, proves' u t → proves (drop_thy u.2.1 u.1,u.2.2) t from this _ _ p
  intro u t d
  induction d with
  | ABS a b _ i => exact .ABS a b i
  | ASSUME a b c => exact .ASSUME (dropEmpty a) b (term_ok'_imp_term_ok _ _ c)
  | BETA a b c => exact .BETA (dropEmpty a) b (term_ok'_imp_term_ok _ _ c)
  | DEDUCT_ANTISYM _ _ i j => exact .DEDUCT_ANTISYM (joinL i j) (joinR i j)
  | EQ_MP _ _ a i j => exact .EQ_MP (joinL i j) (joinR i j) a
  | INST a _ ih =>
    refine .INST ?_ ih
    intro x y m
    obtain ⟨n,t,e,b,k⟩ := a x y m
    exact ⟨n,t,e,b,term_ok'_imp_term_ok _ _ k⟩
  | INST_TYPE a _ ih => exact .INST_TYPE a ih
  | MK_COMB _ _ a i j => exact .MK_COMB (joinL i j) (joinR i j) a
  | REFL a b => exact .REFL (dropEmpty a) (term_ok'_imp_term_ok _ _ b)
  | axioms a b => exact .axioms (dropEmpty a) (Or.inl b)
  | @elim_discharge s e c f h t _ _ i j =>
    have q := littleTheoriesSyntaxOldSystem.axioms_eliminable _ _ _ _ _ ⟨j,i,rfl⟩
    have eq : UNION (DIFF (UNION s.axs f) (INSERT c EMPTY)) (UNION s.axs e) =
        UNION s.axs (UNION (DIFF f (INSERT c EMPTY)) e) := by
      funext x
      simp only [UNION,DIFF]
      by_cases a : s.axs x <;> by_cases b : f x <;> by_cases c : INSERT c EMPTY x <;> simp [a,b,c]
    unfold drop_thy axsof sigof at q
    simp only [eq] at q
    exact q
  | elim_inst _ a b k _ z ih => exact proves_esubst_drop_thy _ _ _ _ _ ⟨ih,a,b,k,z⟩
  | elim_axioms a b =>
    refine .axioms (theory_ok_drop_thy_alt _ _ ⟨a,?_⟩) (Or.inr (Or.inl rfl))
    rintro x (rfl|z)
    · exact a.2.2.2.2.2.1 _ b
    · exact False.elim z

/- HOL4: ∀P. (∀upd ctxt. upd updates' ctxt ∧ P ctxt ⇒ P (upd::ctxt)) ⇒
    ∀ctxt1 ctxt2. ctxt2 extends' ctxt1 ⇒ P ctxt1 ⇒ P ctxt2 -/
theorem extends'_ind :
    ∀ P : List update' → Prop, (∀ upd ctxt, updates' upd ctxt ∧ P ctxt → P (upd :: ctxt)) →
      ∀ ctxt1 ctxt2, extends' ctxt2 ctxt1 → P ctxt1 → P ctxt2 := by
  intro P step a b h
  induction h with
  | refl => exact id
  | step x y z e _ ih =>
    obtain ⟨u,rfl,h⟩ := e
    exact fun k => step u y ⟨h,ih k⟩

/- HOL4: f1 ⊑ f2 ∧ DISJOINT (FDOM f2) (FDOM g) ⇒ f1 ⊌ g ⊑ f2 ⊌ g -/
theorem SUBMAP_FUNION_mono {α β : Type} [Nonempty β] (f1 f2 g : fmap α β) :
    SUBMAP f1 f2 ∧ DISJOINT (FDOM f2) (FDOM g) → SUBMAP (FUNION f1 g) (FUNION f2 g) := by
  rintro ⟨s,d⟩
  apply subOf
  intro x v h
  unfold FLOOKUP FUNION at h ⊢
  cases e : f1.look x with
  | some w =>
    have k := Aux.PartA.submapLookup s (show FLOOKUP f1 x = some w from e)
    unfold FLOOKUP at k
    simpa [e,k] using h
  | none =>
    cases a : f2.look x with
    | none => simpa [e,a] using h
    | some w =>
      simp only [e] at h
      exact False.elim (apart d x (domOf (show FLOOKUP f2 x = some w from a)) (domOf (show FLOOKUP g x = some v from h)))

/- HOL4: g1 ⊑ g2 ⇒ f ⊌ g1 ⊑ f ⊌ g2 -/
theorem SUBMAP_FUNION_mono_r {α β : Type} [Nonempty β] (g1 g2 f : fmap α β) :
    SUBMAP g1 g2 → SUBMAP (FUNION f g1) (FUNION f g2) := by
  intro s
  apply subOf
  intro x v h
  cases e : f.look x <;> simp only [FLOOKUP,FUNION,e] at h ⊢
  · exact Aux.PartA.submapLookup s h
  · exact h

/- HOL4: ∀tm.
    thy1.ctys = thy2.ctys ∧ thy1.ctms = thy2.ctms ⇒
    (term_ok' thy1 tm ⇔ term_ok' thy2 tm) -/
theorem term_ok'_eq (thy1 thy2 : ethy) :
    ∀ tm, ctys thy1 = ctys thy2 ∧ ctms thy1 = ctms thy2 →
      (term_ok' thy1 tm ↔ term_ok' thy2 tm) := by
  rintro t ⟨a,b⟩
  rw [bridge,bridge,a,b]

/- HOL4: ∀ty.
    thy1.ctys ⊑ thy2.ctys ∧
    type_ok thy1.ctys ty ⇒
    type_ok thy2.ctys ty -/
theorem type_ok_ctys_subset (thy1 thy2 : ethy) :
    ∀ ty, SUBMAP (ctys thy1) (ctys thy2) ∧ type_ok (ctys thy1) ty → type_ok (ctys thy2) ty := by
  exact fun t => holSyntaxExtra.type_ok_extend t _ _

/- HOL4: ∀tm.
    thy1.ctys ⊑ thy2.ctys ∧
    thy1.ctms ⊑ thy2.ctms ⇒
    term_ok' thy1 tm ⇒
    term_ok' thy2 tm -/
theorem term_ok'_ctms_ctys_subset (thy1 thy2 : ethy) :
    ∀ tm, SUBMAP (ctys thy1) (ctys thy2) ∧ SUBMAP (ctms thy1) (ctms thy2) →
      term_ok' thy1 tm → term_ok' thy2 tm := by
  rintro t ⟨a,b⟩ h
  exact term_ok_imp_term_ok' _ _ (holSyntaxExtra.term_ok_extend _ _ _ _ _ ⟨a,b,term_ok'_imp_term_ok thy1 _ h⟩)

/- HOL4: ∀tys name a ty.
    type_ok tys ty ∧ name ∉ FDOM tys ⇒
    type_ok (tys |+ (name, a)) ty -/
theorem type_ok_FUPDATE_fresh :
    ∀ tys name a ty, type_ok tys ty ∧ name ∉ FDOM tys → type_ok (FUPDATE tys (name,a)) ty := by
  rintro f n a t ⟨h,k⟩
  apply holSyntaxExtra.type_ok_extend _ _ _ ⟨?_,h⟩
  apply subOf
  intro x v e
  have ne : x ≠ n := fun eq => k (eq ▸ domOf e)
  simp [FLOOKUP,FUPDATE,ne,show f.look x = some v from e]

/- HOL4: ∀thy alist p.
    term_ok' thy p ∧
    (∀s. MEM s (MAP FST alist) ⇒ s ∉ FDOM thy.tms) ∧
    (∀s. MEM s (MAP FST alist) ⇒ s ∉ FDOM thy.etms) ⇒
    term_ok' (thy with tms := alist_to_fmap alist ⊌ thy.tms) p -/
theorem term_ok'_tms_FUNION_fresh :
    ∀ thy alist p, term_ok' thy p ∧
      (∀ s, MEM s (MAP Prod.fst alist) → s ∉ FDOM thy.tms) ∧
      (∀ s, MEM s (MAP Prod.fst alist) → s ∉ FDOM thy.etms) →
      term_ok' { thy with tms := FUNION (alist_to_fmap alist) thy.tms } p := by
  rintro s l p ⟨h,k,j⟩
  apply term_ok'_ctms_ctys_subset s _ p _ h
  refine ⟨fun x hx => ⟨hx,rfl⟩,?_⟩
  apply subOf
  intro x v e
  have d : (alist_to_fmap l).look x = none := by
    cases a : (alist_to_fmap l).look x with
    | none => rfl
    | some w =>
      have m := (Aux.PartA.fmapDomList l x).mp (domOf (show FLOOKUP (alist_to_fmap l) x = some w from a))
      exact False.elim (by
        have z := domOf e
        cases b : s.tms.look x with
        | some _ => exact k x m (by change (s.tms.look x).isSome = true; simp [b])
        | none =>
          apply j x m
          simpa [FDOM,ctms,FUNION,b] using z)
  simpa [FLOOKUP,ctms,FUNION,d] using e

/- HOL4: ∀thy es h c. (thy,es,h) |-' c ⇒ theory_ok' thy -/
theorem proves'_theory_ok' : ∀ thy es h c, proves' (thy,es,h) c → theory_ok' thy := by
  exact fun s e h => proves'_imp_theory_ok' s h e

/- HOL4: ∀thy t. term_ok' thy t ⇒ welltyped t -/
theorem term_ok'_welltyped : ∀ thy t, term_ok' thy t → welltyped t := by
  exact fun s t h => holSyntaxExtra.term_ok_welltyped _ _ (term_ok'_imp_term_ok s t h)

/- HOL4: ∀sig t. theory_ok' thy ∧ term_ok' thy t ⇒ type_ok thy.ctys (typeof t) -/
theorem term_ok'_type_ok {α : Type} (thy : ethy) :
    ∀ (_sig : α) t, theory_ok' thy ∧ term_ok' thy t → type_ok (ctys thy) (typeof t) := by
  exact fun _ t ⟨h,k⟩ => holSyntaxExtra.term_ok_type_ok _ _ ⟨theory_ok'_is_std_sig_ext _ h,term_ok'_imp_term_ok thy _ k⟩

/- HOL4: theory_ok' thy ⇒
  (term_ok' thy (s === t) ⇔
     term_ok' thy s ∧ term_ok' thy t ∧ typeof t = typeof s) -/
theorem term_ok'_equation (thy : ethy) (s t : term) :
    theory_ok' thy →
      (term_ok' thy (equation s t) ↔ term_ok' thy s ∧ term_ok' thy t ∧ typeof t = typeof s) := by
  intro h
  simp only [bridge]
  exact holSyntaxExtra.term_ok_equation _ _ _ (theory_ok'_is_std_sig_ext thy h)

/- HOL4: ∀sig tm ilist.
    term_ok' thy tm ∧
    (∀s s'.
       MEM (s',s) ilist ⇒
       ∃x ty. s = Var x ty ∧ s' has_type ty ∧ term_ok' thy s') ⇒
    term_ok' thy (VSUBST ilist tm) -/
theorem term_ok'_VSUBST {α : Type} (thy : ethy) :
    ∀ (_sig : α) tm ilist, term_ok' thy tm ∧
      (∀ s s', MEM (s',s) ilist →
        ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok' thy s') →
      term_ok' thy (VSUBST ilist tm) := by
  simp only [bridge]
  exact fun _ => holSyntaxExtra.term_ok_VSUBST _

/- HOL4: ∀thy tyin tm.
    term_ok' thy tm ∧ EVERY (type_ok thy.ctys) (MAP FST tyin) ⇒
    term_ok' thy (INST tyin tm) -/
theorem term_ok'_INST :
    ∀ thy tyin tm, term_ok' thy tm ∧ EVERY (type_ok (ctys thy)) (MAP Prod.fst tyin) →
      term_ok' thy (INST tyin tm) := by
  simp only [bridge]
  exact fun s => holSyntaxExtra.term_ok_INST _

/- HOL4: ∀thy h tm. (thy,h) |-' tm ⇒ term_ok' thy tm ∧ tm has_type Bool -/
theorem proves'_term_ok' :
    ∀ thy h tm, proves' (thy,h) tm → term_ok' thy tm ∧ has_type tm holSyntax.Bool := by
  rintro s ⟨e,h⟩ t p
  have q := holSyntaxExtra.proves_term_ok _ _ (proves'_imp_proves s t h e p)
  exact ⟨term_ok_imp_term_ok' _ _ q.2.1.1,q.2.1.2⟩

/- HOL4: ∀l P. MAP FST (MAP (λ(s,t). (s,P t)) l) = MAP FST l -/
theorem MAP_FST_MAP {α β γ : Type} :
    ∀ (l : List (α × β)) (P : β → γ),
      MAP Prod.fst (MAP (fun (s,t) => (s,P t)) l) = MAP Prod.fst l := by
  intro l P
  simp [MAP, List.map_map, Function.comp_def]

/- HOL4: ∀thy eqs prop.
    theory_ok' thy ∧
    (thy, ∅, MAP (λ(s,t). Var s (typeof t) === t) eqs) |-' prop ∧
    EVERY (λt. CLOSED t ∧ ∀v. MEM v (tvars t) ⇒ MEM v (tyvars (typeof t)))
          (MAP SND eqs) ∧
    ALL_DISTINCT (MAP FST eqs) ∧
    (∀x ty. VFREE_IN (Var x ty) prop ⇒
            MEM (x, ty) (MAP (λ(s,t). (s, typeof t)) eqs)) ∧
    (∀s. MEM s (MAP FST eqs) ⇒ s ∉ FDOM thy.tms) ∧
    (∀s. MEM s (MAP FST eqs) ⇒ s ∉ FDOM thy.etms) ∧
    (∀s t. MEM (s,t) eqs ⇒ type_ok thy.tys (typeof t)) ⇒
    let cprop = VSUBST (MAP (λ(s,t). (Const s (typeof t), Var s (typeof t))) eqs)
                       prop in
      let thy'  = thy with tms := alist_to_fmap (MAP (λ(s,t). (s, typeof t)) eqs)
                                                ⊌ thy.tms in
        term_ok' thy' cprop ∧ cprop has_type Bool -/
theorem constspec_conext_well_formed :
    ∀ (thy : ethy) (eqs : List (mlstring × term)) prop,
      theory_ok' thy ∧
      proves' (thy, EMPTY, MAP (fun (s,t) => equation (Var s (typeof t)) t) eqs) prop ∧
      EVERY (fun t => CLOSED t ∧ ∀ v, MEM v (tvars t) → MEM v (tyvars (typeof t)))
        (MAP Prod.snd eqs) ∧
      ALL_DISTINCT (MAP Prod.fst eqs) ∧
      (∀ x ty, VFREE_IN (Var x ty) prop →
        MEM (x, ty) (MAP (fun (s,t) => (s, typeof t)) eqs)) ∧
      (∀ s, MEM s (MAP Prod.fst eqs) → s ∉ FDOM thy.tms) ∧
      (∀ s, MEM s (MAP Prod.fst eqs) → s ∉ FDOM thy.etms) ∧
      (∀ s t, MEM (s,t) eqs → type_ok thy.tys (typeof t)) →
      let cprop := VSUBST (MAP (fun (s,t) => (Const s (typeof t), Var s (typeof t))) eqs) prop
      let thy' := { thy with
        tms := FUNION (alist_to_fmap (MAP (fun (s,t) => (s, typeof t)) eqs)) thy.tms }
      term_ok' thy' cprop ∧ has_type cprop holSyntax.Bool := by
  rintro s l p ⟨h,d,_,nd,_,a,b,k⟩
  let m := MAP (fun z : mlstring × term => (z.1,typeof z.2)) l
  let r := {s with tms := FUNION (alist_to_fmap m) s.tms}
  let i := MAP (fun z : mlstring × term => (Const z.1 (typeof z.2),Var z.1 (typeof z.2))) l
  have e : MAP Prod.fst m = MAP Prod.fst l := MAP_FST_MAP _ _
  have sub : ∀ u v, MEM (v,u) i → ∃ x t, u = Var x t ∧ has_type v t ∧ term_ok (ctys r,ctms r) v := by
    intro u v z
    obtain ⟨⟨x,t⟩,ht,eq⟩ := List.mem_map.mp z
    cases eq
    have mem : (x,typeof t) ∈ m := List.mem_map_of_mem (f := fun z => (z.1,typeof z.2)) ht
    have lu := Aux.PartA.headLookup m [] (e ▸ nd) mem
    rw [List.append_nil] at lu
    refine ⟨x,_,rfl,.const,typeof t,leftLook _ _ (leftLook _ _ lu),?_,holSyntaxExtra.is_instance_refl _⟩
    exact holSyntaxExtra.type_ok_extend _ _ _ ⟨leftSub _ _,k x t ht⟩
  have q := proves'_term_ok' _ _ _ d
  have ok : term_ok' r p := term_ok'_tms_FUNION_fresh s m p ⟨q.1,e ▸ a,e ▸ b⟩
  exact ⟨term_ok_imp_term_ok' _ _ (holSyntaxExtra.term_ok_VSUBST _ _ _ ⟨term_ok'_imp_term_ok r _ ok,sub⟩),
    holSyntaxExtra.VSUBST_HAS_TYPE _ _ _ ⟨q.2,Aux.PartA.congrVarSub sub⟩⟩

/- HOL4: ∀thy name pred abs rep witness.
    theory_ok' thy ∧
    (thy, ∅, []) |-' Comb pred witness ∧
    CLOSED pred ∧
    name ∉ FDOM thy.tys ∧ name ∉ FDOM thy.etys ∧
    abs  ∉ FDOM thy.tms ∧ abs  ∉ FDOM thy.etms ∧
    rep  ∉ FDOM thy.tms ∧ rep  ∉ FDOM thy.etms ∧
    abs ≠ rep ∧
    type_ok thy.tys (typeof witness) ⇒
    let abs_type =
        Tyapp name (MAP Tyvar
                        (MAP implode (STRING_SORT (MAP explode (tvars pred))))) in
      let rep_type = domain (typeof pred) in
        let thy' = thy with
                       <| tys := thy.tys |+ (name, LENGTH (tvars pred));
                          tms := thy.tms |+ (abs, Fun rep_type abs_type)
                                    |+ (rep, Fun abs_type rep_type) |> in
          let eq1 = Comb (Const abs (Fun rep_type abs_type))
                         (Comb (Const rep (Fun abs_type rep_type))
                               (Var (strlit "a") abs_type))
                         === Var (strlit "a") abs_type in
            term_ok' thy' eq1 ∧ eq1 has_type Bool -/
end littleTheoriesSyntaxNewSystem

namespace Aux.M24PartD
open HOL mlstring holSyntax holSyntaxLib littleTheoriesSyntax littleTheoriesSyntaxNewSystem

theorem freshSub {α β : Type} [Nonempty β] {f : fmap α β} {n} (h : n ∉ FDOM f) (t : β) :
    SUBMAP f (FUPDATE f (n,t)) := by
  apply subOf
  intro x v e
  have ne : x ≠ n := fun eq => h (eq ▸ domOf e)
  simp [FLOOKUP,FUPDATE,ne,show f.look x = some v from e]

theorem freshApart {α β : Type} {f g : fmap α β} {n}
    (h : DISJOINT (FDOM f) (FDOM g)) (a : n ∉ FDOM g) (t : β) :
    DISJOINT (FDOM (FUPDATE f (n,t))) (FDOM g) := by
  funext x
  apply propext
  refine ⟨fun ⟨b,c⟩ => ?_,fun z => False.elim z⟩
  have ne : x ≠ n := fun e => a (e ▸ c)
  exact apart h x (by simpa [FDOM,FUPDATE,ne] using b) c

def absTy (n : mlstring) (p : term) :=
  Tyapp n (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars p)))))

theorem defTypes {s : ethy} {n : mlstring} {p w : term}
    (h : theory_ok' s) (pr : proves' (s, EMPTY, []) (Comb p w))
    (hn : n ∉ FDOM s.tys) (hw : type_ok s.tys (typeof w)) :
    let f := FUPDATE s.tys (n,LENGTH (tvars p))
    let a := absTy n p
    let d := domain (typeof p)
    type_ok f a ∧ type_ok f d ∧ type_ok f (Fun d a) ∧ type_ok f (Fun a d) ∧
      has_type p (Fun d holSyntax.Bool) := by
  intro f a d
  have hs := Aux.PartA.submapLookup (freshSub hn (LENGTH (tvars p))) h.2.2.2.2.2.2.1
  have ha : type_ok f a := by
    have hlen := LENGTH_STRING_SORT _ ((Aux.PD_ALL_DISTINCT_MAP_inj explode
      (fun x y => (explode_11 x y).mp) _).mpr (holSyntaxExtra.tvars_ALL_DISTINCT p))
    unfold a absTy
    rw [type_ok]
    constructor
    · simp [f,FLOOKUP,FUPDATE,MAP,LENGTH] at *
      exact hlen.symm
    · apply Aux.PartA.everyMem.mpr
      intro t ht
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
      simp [type_ok]
  cases (proves'_term_ok' _ _ _ pr).2 with
  | comb hp ht =>
    have ed : d = typeof w := by
      simp [d,holSyntaxExtra.WELLTYPED_LEMMA _ _ hp,holSyntaxExtra.WELLTYPED_LEMMA _ _ ht,domain,Fun]
    have hd : type_ok f d := ed.symm ▸ type_ok_FUPDATE_fresh _ _ _ _ ⟨hw,hn⟩
    exact ⟨ha,hd,(Aux.PartA.okFun hs ..).mpr ⟨hd,ha⟩,(Aux.PartA.okFun hs ..).mpr ⟨ha,hd⟩,
      by rw [ed,holSyntaxExtra.WELLTYPED_LEMMA _ _ ht]; exact hp⟩

theorem defEquations (s : ethy) (n : mlstring) (p : term) (b r : mlstring) (w : term)
    (h : theory_ok' s) (pr : proves' (s, EMPTY, []) (Comb p w))
    (hn : n ∉ FDOM s.tys) (hen : n ∉ FDOM s.etys)
    (hb : b ∉ FDOM s.tms) (heb : b ∉ FDOM s.etms)
    (hr : r ∉ FDOM s.tms) (her : r ∉ FDOM s.etms)
    (ne : b ≠ r) (hw : type_ok s.tys (typeof w)) :
    let a := absTy n p
    let d := domain (typeof p)
    let t := {s with tys := FUPDATE s.tys (n,LENGTH (tvars p))
                     tms := FUPDATE (FUPDATE s.tms (b,Fun d a)) (r,Fun a d)}
    let x := Var (mlit "a") a
    let y := Var (mlit "r") d
    let B := Const b (Fun d a)
    let R := Const r (Fun a d)
    let e := equation (Comb B (Comb R x)) x
    let i := equation (Comb p y) (equation (Comb R (Comb B y)) y)
    (term_ok' t e ∧ has_type e holSyntax.Bool) ∧ (term_ok' t i ∧ has_type i holSyntax.Bool) := by
  intro a d t x y B R e i
  obtain ⟨ha,hd,hbty,hrty,hp⟩ := defTypes h pr hn hw
  have ts : SUBMAP (ctys s) (ctys t) :=
    SUBMAP_FUNION_mono _ _ _ ⟨freshSub hn _,freshApart h.2.2.1 hen _⟩
  have ms : SUBMAP (ctms s) (ctms t) := by
    have hr' : r ∉ FDOM (FUPDATE s.tms (b,Fun d a)) := by
      intro z
      change ((FUPDATE s.tms (b,Fun d a)).look r).isSome = true at z
      exact hr (by simpa [FUPDATE,Ne.symm ne] using z : (s.tms.look r).isSome = true)
    apply SUBMAP_FUNION_mono
    refine ⟨subOf ?_,freshApart (freshApart h.2.2.2.1 heb _) her _⟩
    intro u v m
    exact Aux.PartA.submapLookup (freshSub hr' _) (Aux.PartA.submapLookup (freshSub hb _) m)
  let sig := (ctys t,ctms t)
  have hs : is_std_sig sig := holSyntaxExtra.is_std_sig_extend _ _ _ _ ⟨theory_ok'_is_std_sig_ext s h,ts,ms⟩
  have lift (z) (hz : type_ok t.tys z) : type_ok sig.1 z :=
    holSyntaxExtra.type_ok_extend _ _ _ ⟨leftSub _ _,hz⟩
  have okp := (proves'_term_ok' _ _ _ pr).1
  have op : term_ok sig p := holSyntaxExtra.term_ok_extend _ _ _ _ _ ⟨ts,ms,((bridge s _).mp okp).1⟩
  have ob : term_ok sig B :=
    ⟨Fun d a,leftLook _ _ (by simp [t,FLOOKUP,FUPDATE,ne]),lift _ hbty,holSyntaxExtra.is_instance_refl _⟩
  have orp : term_ok sig R :=
    ⟨Fun a d,leftLook _ _ (by simp [t,FLOOKUP,FUPDATE]),lift _ hrty,holSyntaxExtra.is_instance_refl _⟩
  have app {f u j k} (hf : term_ok sig f ∧ has_type f (Fun j k)) (hu : term_ok sig u ∧ has_type u j) :
      term_ok sig (Comb f u) ∧ has_type (Comb f u) k :=
    ⟨⟨hf.1,hu.1,_,.comb hf.2 hu.2⟩,.comb hf.2 hu.2⟩
  have eqn {u v j} (hu : term_ok sig u ∧ has_type u j) (hv : term_ok sig v ∧ has_type v j) :
      term_ok sig (equation u v) ∧ has_type (equation u v) holSyntax.Bool := by
    have he := (holSyntaxExtra.WELLTYPED_LEMMA _ _ hu.2).trans (holSyntaxExtra.WELLTYPED_LEMMA _ _ hv.2).symm
    exact ⟨(holSyntaxExtra.term_ok_equation _ _ _ hs).mpr ⟨hu.1,hv.1,he.symm⟩,
      (holSyntaxExtra.EQUATION_HAS_TYPE_BOOL ..).mpr ⟨⟨_,hu.2⟩,⟨_,hv.2⟩,he⟩⟩
  have ox : term_ok sig x ∧ has_type x a := ⟨lift _ ha,.var⟩
  have oy : term_ok sig y ∧ has_type y d := ⟨lift _ hd,.var⟩
  rw [bridge,bridge]
  exact ⟨eqn (app ⟨ob,.const⟩ (app ⟨orp,.const⟩ ox)) ox,
    eqn (app ⟨op,hp⟩ oy) (eqn (app ⟨orp,.const⟩ (app ⟨ob,.const⟩ oy)) oy)⟩

end Aux.M24PartD

namespace littleTheoriesSyntaxNewSystem
open HOL mlstring holSyntax littleTheoriesSyntax Aux.M24PartD

theorem typedefn_eq1_well_formed :
    ∀ (thy : ethy) name pred abs rep witness,
      theory_ok' thy ∧ proves' (thy, EMPTY, []) (Comb pred witness) ∧ CLOSED pred ∧
      name ∉ FDOM thy.tys ∧ name ∉ FDOM thy.etys ∧
      abs ∉ FDOM thy.tms ∧ abs ∉ FDOM thy.etms ∧
      rep ∉ FDOM thy.tms ∧ rep ∉ FDOM thy.etms ∧
      abs ≠ rep ∧ type_ok thy.tys (typeof witness) →
      let abs_type := Tyapp name (MAP Tyvar
        (MAP implode (holSyntaxLib.STRING_SORT (MAP explode (tvars pred)))))
      let rep_type := domain (typeof pred)
      let thy' := { thy with
        tys := FUPDATE thy.tys (name, LENGTH (tvars pred))
        tms := FUPDATE (FUPDATE thy.tms (abs, Fun rep_type abs_type)) (rep, Fun abs_type rep_type) }
      let eq1 := equation
        (Comb (Const abs (Fun rep_type abs_type))
          (Comb (Const rep (Fun abs_type rep_type)) (Var (mlit "a") abs_type)))
        (Var (mlit "a") abs_type)
      term_ok' thy' eq1 ∧ has_type eq1 holSyntax.Bool := by
  rintro s n p b r w ⟨h,pr,_,hn,hen,hb,heb,hr,her,ne,hw⟩
  exact (defEquations s n p b r w h pr hn hen hb heb hr her ne hw).1

/- HOL4: ∀thy name pred abs rep witness.
    theory_ok' thy ∧
    (thy, ∅, []) |-' Comb pred witness ∧
    CLOSED pred ∧
    name ∉ FDOM thy.tys ∧ name ∉ FDOM thy.etys ∧
    abs  ∉ FDOM thy.tms ∧ abs  ∉ FDOM thy.etms ∧
    rep  ∉ FDOM thy.tms ∧ rep  ∉ FDOM thy.etms ∧
    abs ≠ rep ∧
    type_ok thy.tys (typeof witness) ⇒
    let abs_type =
        Tyapp name (MAP Tyvar
                        (MAP implode (STRING_SORT (MAP explode (tvars pred))))) in
      let rep_type = domain (typeof pred) in
        let thy' = thy with
                       <| tys := thy.tys |+ (name, LENGTH (tvars pred));
                          tms := thy.tms |+ (abs, Fun rep_type abs_type)
                                    |+ (rep, Fun abs_type rep_type) |> in
          let eq2 = Comb pred (Var (strlit "r") rep_type)
                         === (Comb (Const rep (Fun abs_type rep_type))
                                   (Comb (Const abs (Fun rep_type abs_type))
                                         (Var (strlit "r") rep_type))
                                   === Var (strlit "r") rep_type) in
            term_ok' thy' eq2 ∧ eq2 has_type Bool -/
theorem typedefn_eq2_well_formed :
    ∀ (thy : ethy) name pred abs rep witness,
      theory_ok' thy ∧ proves' (thy, EMPTY, []) (Comb pred witness) ∧ CLOSED pred ∧
      name ∉ FDOM thy.tys ∧ name ∉ FDOM thy.etys ∧
      abs ∉ FDOM thy.tms ∧ abs ∉ FDOM thy.etms ∧
      rep ∉ FDOM thy.tms ∧ rep ∉ FDOM thy.etms ∧
      abs ≠ rep ∧ type_ok thy.tys (typeof witness) →
      let abs_type := Tyapp name (MAP Tyvar
        (MAP implode (holSyntaxLib.STRING_SORT (MAP explode (tvars pred)))))
      let rep_type := domain (typeof pred)
      let thy' := { thy with
        tys := FUPDATE thy.tys (name, LENGTH (tvars pred))
        tms := FUPDATE (FUPDATE thy.tms (abs, Fun rep_type abs_type)) (rep, Fun abs_type rep_type) }
      let eq2 := equation (Comb pred (Var (mlit "r") rep_type))
        (equation
          (Comb (Const rep (Fun abs_type rep_type))
            (Comb (Const abs (Fun rep_type abs_type)) (Var (mlit "r") rep_type)))
          (Var (mlit "r") rep_type))
      term_ok' thy' eq2 ∧ has_type eq2 holSyntax.Bool := by
  rintro s n p b r w ⟨h,pr,_,hn,hen,hb,heb,hr,her,ne,hw⟩
  exact (defEquations s n p b r w h pr hn hen hb heb hr her ne hw).2

/- HOL4: ∀upd ctxt. upd updates' ctxt ⇒ theory_ok' (ethyof ctxt) ⇒ theory_ok' (ethyof (upd::ctxt)) -/
end littleTheoriesSyntaxNewSystem

namespace Aux.M24PartD
open HOL mlstring holSyntax littleTheoriesSyntax littleTheoriesSyntaxNewSystem

def pairExtension {α : Type} [Nonempty α] (f g u v : fmap mlstring α) :=
  SUBMAP f u ∧ SUBMAP g v ∧ DISJOINT (FDOM u) (FDOM v) ∧ SUBMAP (FUNION f g) (FUNION u v)

theorem extendLists {α : Type} [Nonempty α] (f g a b : List (mlstring × α))
    (h : DISJOINT (FDOM (alist_to_fmap f)) (FDOM (alist_to_fmap g)))
    (ha : ∀ x, x ∈ a.map Prod.fst → x ∉ FDOM (alist_to_fmap f) ∧ x ∉ FDOM (alist_to_fmap g))
    (hb : ∀ x, x ∈ b.map Prod.fst → x ∉ FDOM (alist_to_fmap f) ∧ x ∉ FDOM (alist_to_fmap g))
    (ab : a = [] ∨ b = []) :
    pairExtension (alist_to_fmap f) (alist_to_fmap g)
      (alist_to_fmap (a ++ f)) (alist_to_fmap (b ++ g)) := by
  have sf := Aux.PartA.alistSub a f ((Aux.PartA.disjointForall ..).mpr fun x m =>
    (ha _ ((Aux.PartA.fmapDomList a x).mp m)).1)
  have sg := Aux.PartA.alistSub b g ((Aux.PartA.disjointForall ..).mpr fun x m =>
    (hb _ ((Aux.PartA.fmapDomList b x).mp m)).2)
  have d : DISJOINT (FDOM (alist_to_fmap (a ++ f))) (FDOM (alist_to_fmap (b ++ g))) := by
    apply (Aux.PartA.disjointForall ..).mpr
    intro x u v
    have i := (Aux.PartA.fmapDomList _ x).mp u
    have j := (Aux.PartA.fmapDomList _ x).mp v
    rw [List.map_append,List.mem_append] at i j
    rcases i with i|i <;> rcases j with j|j
    · rcases ab with rfl|rfl <;> simp_all
    · exact (ha x i).2 ((Aux.PartA.fmapDomList _ x).mpr j)
    · exact (hb x j).1 ((Aux.PartA.fmapDomList _ x).mpr i)
    · exact apart h x ((Aux.PartA.fmapDomList _ x).mpr i) ((Aux.PartA.fmapDomList _ x).mpr j)
  exact ⟨sf,sg,d,Aux.PartA.submapTrans (SUBMAP_FUNION_mono_r _ _ _ sg)
    (SUBMAP_FUNION_mono _ _ _ ⟨sf,d⟩)⟩

theorem updateMaps {u c} (hu : updates' u c) (h : theory_ok' (ethyof c)) :
    pairExtension (tysof' c) (etysof c) (tysof' (u::c)) (etysof (u::c)) ∧
    pairExtension (tmsof' c) (etmsof c) (tmsof' (u::c)) (etmsof (u::c)) := by
  constructor
  · apply extendLists (type_list' c) (etype_list c) (types_of_upd' u) (etypes_of_upd' u) h.2.2.1
    all_goals cases hu <;> simp [types_of_upd',etypes_of_upd'] <;> exact ⟨by assumption,by assumption⟩
  · apply extendLists (const_list' c) (econst_list c) (consts_of_upd' u) (econsts_of_upd' u) h.2.2.2.1
    all_goals
      cases hu <;> simp [consts_of_upd',econsts_of_upd',consts_of_upd,MAP,List.map_map,Function.comp_def]
      all_goals
        first
        | exact ⟨by assumption,by assumption⟩
        | exact ⟨⟨by assumption,by assumption⟩,⟨by assumption,by assumption⟩⟩
        | (intro x y hx
           rename_i l p _ _ _ _ f g _
           have m : MEM x (MAP Prod.fst l) := List.mem_map_of_mem (f := Prod.fst) hx
           exact ⟨f x m,g x m⟩)

theorem joinMaps {α β : Type} (l m : List (α × β)) :
    alist_to_fmap (l ++ m) = FUNION (alist_to_fmap l) (alist_to_fmap m) := by
  apply mapExt
  intro x
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.cons_append,alist_to_fmap,List.foldr_cons,FUPDATE,FUNION] at *
    split <;> simp_all

theorem swapUpdates {α β : Type} (f : fmap α β) {a b : α} (ne : a ≠ b) (x y : β) :
    FUPDATE (FUPDATE f (a,x)) (b,y) = FUPDATE (FUPDATE f (b,y)) (a,x) := by
  apply mapExt
  intro k
  by_cases e : k = a
  · simp [FUPDATE,e,ne]
  · simp [FUPDATE,e]

end Aux.M24PartD

namespace littleTheoriesSyntaxNewSystem
open HOL mlstring holSyntax littleTheoriesSyntax Aux.M24PartD

theorem updates'_theory_ok' :
    ∀ upd ctxt, updates' upd ctxt → theory_ok' (ethyof ctxt) → theory_ok' (ethyof (upd :: ctxt)) := by
  intro u c hu h
  obtain ⟨ty,tm⟩ := updateMaps hu h
  have lift (p) (hp : term_ok' (ethyof c) p) : term_ok' (ethyof (u::c)) p :=
    term_ok'_ctms_ctys_subset (ethyof c) _ _ ⟨ty.2.2.2,tm.2.2.2⟩ hp
  have fresh : (∀ n t, (n,t) ∈ consts_of_upd' u → type_ok (tysof' (u::c)) t) ∧
      (∀ n t, (n,t) ∈ econsts_of_upd' u → type_ok (ctys (ethyof (u::c))) t) ∧
      (∀ p, p ∈ axioms_of_upd' u → term_ok' (ethyof (u::c)) p ∧ has_type p holSyntax.Bool) ∧
      (∀ p, p ∈ eaxexts_of_upd' u → term_ok' (ethyof (u::c)) p ∧ has_type p holSyntax.Bool) := by
    cases hu with
    | new_axiom ht ho =>
      refine ⟨by simp [consts_of_upd'],by simp [econsts_of_upd'],?_,by simp [eaxexts_of_upd']⟩
      intro p m
      cases List.mem_singleton.mp m
      exact ⟨lift _ (term_ok_term_ok'_weakening _ _ ho),ht⟩
    | new_eliminable_axiom ht ho _ =>
      refine ⟨by simp [consts_of_upd'],by simp [econsts_of_upd'],
        by simp [axioms_of_upd',axexts_of_upd',conexts_of_upd'],?_⟩
      intro p m
      cases List.mem_singleton.mp m
      exact ⟨lift _ ho,ht⟩
    | new_type | new_eliminable_type =>
      simp [consts_of_upd',econsts_of_upd',axioms_of_upd',axexts_of_upd',conexts_of_upd',eaxexts_of_upd']
    | new_constant _ _ ht =>
      simp [consts_of_upd',econsts_of_upd',axioms_of_upd',axexts_of_upd',conexts_of_upd',eaxexts_of_upd']
      exact ht
    | new_eliminable_constant _ _ ht =>
      simp [consts_of_upd',econsts_of_upd',axioms_of_upd',axexts_of_upd',conexts_of_upd',eaxexts_of_upd']
      exact ht
    | @new_specification _ l p pr cl fv a b nd tok =>
      refine ⟨?_,by simp [econsts_of_upd'],?_,by simp [eaxexts_of_upd']⟩
      · intro n t m
        obtain ⟨⟨x,y⟩,hy,he⟩ := List.mem_map.mp m
        cases he
        exact tok x y hy
      · intro q m
        cases List.mem_singleton.mp m
        have ok := constspec_conext_well_formed (ethyof c) l p ⟨h,pr,cl,nd,fv,a,b,tok⟩
        refine ⟨?_,ok.2⟩
        rw [bridge]
        change term_ok (ctys (ethyof c), FUNION
          (alist_to_fmap (MAP (fun (x,y) => (x,typeof y)) l ++ const_list' c)) (etmsof c)) _
        rw [joinMaps]
        exact (bridge _ _).mp ok.1
    | @new_type_definition _ p w n a r pr cl hn en ha ea hr er ne hw =>
      obtain ⟨_,_,ta,tr,_⟩ := defTypes h pr hn hw
      refine ⟨?_,by simp [econsts_of_upd'],?_,by simp [eaxexts_of_upd']⟩
      · intro x t m
        rcases List.mem_cons.mp m with e|e
        · cases e; exact ta
        · cases List.mem_singleton.mp e; exact tr
      · have ok := defEquations (ethyof c) n p a r w h pr hn en ha ea hr er ne hw
        intro q m
        rw [bridge]
        change term_ok (ctys (ethyof (.TypeDefn n p a r::c)),
          FUNION (FUPDATE (FUPDATE (tmsof' c) (r,Fun (absTy n p) (domain (typeof p))))
            (a,Fun (domain (typeof p)) (absTy n p))) (etmsof c)) q ∧ _
        rw [← swapUpdates _ ne]
        rcases List.mem_cons.mp m with e|e
        · subst q; exact ⟨(bridge _ _).mp ok.1.1,ok.1.2⟩
        · cases List.mem_singleton.mp e; exact ⟨(bridge _ _).mp ok.2.1,ok.2.2⟩
  refine ⟨?_,?_,ty.2.2.1,tm.2.2.1,?_,?_,
    holSyntaxExtra.is_std_sig_extend _ _ _ _ ⟨h.2.2.2.2.2.2,ty.1,tm.1⟩⟩
  · intro t ht
    rcases Aux.PartA.rangeHead (consts_of_upd' u) (const_list' c) t ht with ⟨n,m⟩|m
    · exact fresh.1 n t m
    · exact holSyntaxExtra.type_ok_extend _ _ _ ⟨ty.1,h.1 _ m⟩
  · intro t ht
    rcases Aux.PartA.rangeHead (econsts_of_upd' u) (econst_list c) t ht with ⟨n,m⟩|m
    · exact fresh.2.1 n t m
    · exact holSyntaxExtra.type_ok_extend _ _ _ ⟨ty.2.2.2,h.2.1 _ m⟩
  · intro p hp
    rcases List.mem_append.mp (show p ∈ axioms_of_upd' u ++ axiom_list' c from hp) with m|m
    · exact fresh.2.2.1 _ m
    · have ok := h.2.2.2.2.1 _ m
      exact ⟨lift p ok.1,ok.2⟩
  · intro p hp
    rcases List.mem_append.mp (show p ∈ eaxexts_of_upd' u ++ eaxexts' c from hp) with m|m
    · exact fresh.2.2.2 _ m
    · have ok := h.2.2.2.2.2.1 _ m
      exact ⟨lift p ok.1,ok.2⟩

/- HOL4: ∀ctxt1 ctxt2. ctxt2 extends' ctxt1 ⇒ theory_ok' (ethyof ctxt1) ⇒ theory_ok' (ethyof ctxt2) -/
theorem extends'_theory_ok' :
    ∀ ctxt1 ctxt2, extends' ctxt2 ctxt1 → theory_ok' (ethyof ctxt1) → theory_ok' (ethyof ctxt2) := by
  exact extends'_ind (fun c => theory_ok' (ethyof c)) (fun u c h => updates'_theory_ok' u c h.1 h.2)

/- HOL4: theory_ok' (ethyof init_ectxt) -/
theorem init_theory_ok' : theory_ok' (ethyof init_ectxt) := by
  have e : eaxsof init_ectxt = EMPTY := by
    funext x
    change (x ∈ ([] : List term)) = False
    simp
  have k := theory_ok'_lift_thy _ holSyntaxExtra.init_theory_ok
  unfold ethyof
  rw [e]
  exact k

/- HOL4: tysof' (lift_ctxt ctxt) = tysof ctxt -/
end littleTheoriesSyntaxNewSystem

namespace Aux.M24PartD
open HOL mlstring holSyntax littleTheoriesSyntax littleTheoriesSyntaxNewSystem

theorem liftconst (l : List update) : const_list' (lift_ctxt l) = const_list l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change consts_of_upd' (lift_upd u) ++ const_list' (lift_ctxt l) = consts_of_upd u ++ const_list l
    rw [ih]
    cases u <;> rfl

theorem liftEconst (l : List update) : econst_list (lift_ctxt l) = [] := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change econsts_of_upd' (lift_upd u) ++ econst_list (lift_ctxt l) = []
    rw [ih]
    cases u <;> rfl

theorem lifttype (l : List update) : type_list' (lift_ctxt l) = type_list l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change types_of_upd' (lift_upd u) ++ type_list' (lift_ctxt l) = types_of_upd u ++ type_list l
    rw [ih]
    cases u <;> rfl

theorem liftEtype (l : List update) : etype_list (lift_ctxt l) = [] := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change etypes_of_upd' (lift_upd u) ++ etype_list (lift_ctxt l) = []
    rw [ih]
    cases u <;> rfl

theorem liftax (l : List update) : axiom_list' (lift_ctxt l) = axiom_list l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change axioms_of_upd' (lift_upd u) ++ axiom_list' (lift_ctxt l) = axioms_of_upd u ++ axiom_list l
    rw [ih]
    cases u <;> rfl

theorem liftEax (l : List update) : eaxexts' (lift_ctxt l) = [] := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change eaxexts_of_upd' (lift_upd u) ++ eaxexts' (lift_ctxt l) = []
    rw [ih]
    cases u <;> rfl

end Aux.M24PartD

namespace littleTheoriesSyntaxNewSystem
open HOL mlstring holSyntax littleTheoriesSyntax Aux.M24PartD

theorem tysof'_lift_ctxt (ctxt : List update) : tysof' (lift_ctxt ctxt) = ctxt_tysof ctxt := by
  exact congrArg alist_to_fmap (lifttype ctxt)

/- HOL4: tmsof' (lift_ctxt ctxt) = tmsof ctxt -/
theorem tmsof'_lift_ctxt (ctxt : List update) : tmsof' (lift_ctxt ctxt) = ctxt_tmsof ctxt := by
  exact congrArg alist_to_fmap (liftconst ctxt)

/- HOL4: etysof (lift_ctxt ctxt) = FEMPTY -/
theorem etysof_lift_ctxt (ctxt : List update) : etysof (lift_ctxt ctxt) = FEMPTY := by
  rw [etysof, liftEtype]
  rfl

/- HOL4: etmsof (lift_ctxt ctxt) = FEMPTY -/
theorem etmsof_lift_ctxt (ctxt : List update) : etmsof (lift_ctxt ctxt) = FEMPTY := by
  rw [etmsof, liftEconst]
  rfl

/- HOL4: eaxsof (lift_ctxt ctxt) = ∅ -/
theorem eaxsof_lift_ctxt (ctxt : List update) : eaxsof (lift_ctxt ctxt) = EMPTY := by
  rw [eaxsof, liftEax]
  funext x
  change (x ∈ ([] : List term)) = False
  simp

/- HOL4: axsof' (lift_ctxt ctxt) = axsof ctxt -/
theorem axsof_lift_ctxt (ctxt : List update) : axsof' (lift_ctxt ctxt) = ctxt_axsof ctxt := by
  exact congrArg LIST_TO_SET (liftax ctxt)

/- HOL4: ethyof (lift_ctxt ctxt) = lift_thy (thyof ctxt) -/
theorem ethyof_lift_ctxt (ctxt : List update) : ethyof (lift_ctxt ctxt) = lift_thy (thyof ctxt) := by
  unfold ethyof lift_thy
  rw [tmsof'_lift_ctxt,tysof'_lift_ctxt,axsof_lift_ctxt,etmsof_lift_ctxt,etysof_lift_ctxt,eaxsof_lift_ctxt]

/- HOL4: theory_ok' (ethyof ctxt) ⇒
  tysof (drop_ctxt ctxt) = (ethyof ctxt).ctys -/
end littleTheoriesSyntaxNewSystem

namespace Aux.M24PartD
open HOL mlstring holSyntax littleTheoriesSyntax littleTheoriesSyntaxNewSystem

variable {α β : Type}

theorem unionAppend (l m : List (α × β)) :
    alist_to_fmap (l ++ m) = FUNION (alist_to_fmap l) (alist_to_fmap m) := by
  apply mapExt
  intro x
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.cons_append,alist_to_fmap,List.foldr_cons,FUPDATE,FUNION] at *
    split <;> simp_all

def splitLookup (l a b : List (α × β)) (x : α) : Prop :=
  (x ∉ a.map Prod.fst → (alist_to_fmap l).look x = (alist_to_fmap b).look x) ∧
  (x ∉ b.map Prod.fst → (alist_to_fmap l).look x = (alist_to_fmap a).look x)

theorem splitFront {l a b : List (α × β)} {x : α}
    (h : splitLookup l a b x) (k : List (α × β)) :
    splitLookup (k ++ l) (k ++ a) b x := by
  constructor
  · intro m
    simp only [List.map_append,List.mem_append,not_or] at m
    have e : (alist_to_fmap k).look x = none := by
      cases d : (alist_to_fmap k).look x with
      | none => rfl
      | some v => exact False.elim (m.1 ((Aux.PartA.fmapDomList k x).mp
          (domOf (show FLOOKUP (alist_to_fmap k) x = some v from d))))
    rw [unionAppend]
    simp [FUNION,e,h.1 m.2]
  · intro m
    rw [unionAppend,unionAppend]
    simp [FUNION,h.2 m]

theorem splitBack {l a b : List (α × β)} {x : α}
    (h : splitLookup l a b x) (k : List (α × β)) :
    splitLookup (k ++ l) a (k ++ b) x := by
  have z := splitFront (show splitLookup l b a x from ⟨h.2,h.1⟩) k
  exact ⟨z.2,z.1⟩

theorem splitEq {l a b : List (α × β)}
    (h : ∀ x, splitLookup l a b x)
    (d : DISJOINT (FDOM (alist_to_fmap a)) (FDOM (alist_to_fmap b))) :
    alist_to_fmap l = FUNION (alist_to_fmap a) (alist_to_fmap b) := by
  apply mapExt
  intro x
  cases e : (alist_to_fmap a).look x with
  | none =>
    have m : x ∉ a.map Prod.fst := fun z => by
      have y := (Aux.PartA.fmapDomList a x).mpr z
      change ((alist_to_fmap a).look x).isSome = true at y
      simp [e] at y
    simp [FUNION,e,(h x).1 m]
  | some v =>
    have m : x ∉ b.map Prod.fst := fun z =>
      apart d x (domOf (show FLOOKUP (alist_to_fmap a) x = some v from e)) ((Aux.PartA.fmapDomList b x).mpr z)
    simp [FUNION,(h x).2 m,e]

end Aux.M24PartD

namespace littleTheoriesSyntaxNewSystem
open HOL mlstring holSyntax littleTheoriesSyntax Aux.M24PartD

theorem tysof_drop_ctxt (ctxt : List update') :
    theory_ok' (ethyof ctxt) → ctxt_tysof (drop_ctxt ctxt) = ctys (ethyof ctxt) := by
  intro h
  refine splitEq (l := type_list (drop_ctxt ctxt)) (a := type_list' ctxt) (b := etype_list ctxt) ?_ h.2.2.1
  intro x
  clear h
  induction ctxt with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons u c ih =>
    cases u with
    | TypeDefn n p a r => exact splitFront ih [(n,LENGTH (tvars p))]
    | NewType n k => exact splitFront ih [(n,k)]
    | NewEliminableType n k => exact splitBack ih [(n,k)]
    | _ => exact ih

/- HOL4: theory_ok' (ethyof ctxt) ⇒
  tmsof (drop_ctxt ctxt) = (ethyof ctxt).ctms -/
theorem tmsof_drop_ctxt (ctxt : List update') :
    theory_ok' (ethyof ctxt) → ctxt_tmsof (drop_ctxt ctxt) = ctms (ethyof ctxt) := by
  intro h
  refine splitEq (l := const_list (drop_ctxt ctxt)) (a := const_list' ctxt) (b := econst_list ctxt) ?_ h.2.2.2.1
  intro x
  clear h
  induction ctxt with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons u c ih =>
    cases u with
    | TypeDefn n p a r => exact splitFront ih (consts_of_upd (.TypeDefn n p a r))
    | ConstSpec l p => exact splitFront ih (consts_of_upd (.ConstSpec l p))
    | NewConst n t => exact splitFront ih [(n,t)]
    | NewEliminableConst n t => exact splitBack ih [(n,t)]
    | _ => exact ih

/- HOL4: axsof (drop_ctxt ctxt) = axsof' ctxt -/
theorem axsof_drop_ctxt (ctxt : List update') : ctxt_axsof (drop_ctxt ctxt) = axsof' ctxt := by
  apply congrArg LIST_TO_SET
  induction ctxt with
  | nil => rfl
  | cons u c ih =>
    cases u with
    | ConstSpec l p => exact congrArg (axioms_of_upd (.ConstSpec l p) ++ ·) ih
    | TypeDefn n p a r => exact congrArg (axioms_of_upd (.TypeDefn n p a r) ++ ·) ih
    | NewAxiom p => exact congrArg ([p] ++ ·) ih
    | _ => exact ih

/- HOL4: theory_ok' (ethyof ctxt) ⇒ thyof (drop_ctxt ctxt) = drop_thy ∅ (ethyof ctxt) -/
theorem thyof_drop_ctxt (ctxt : List update') :
    theory_ok' (ethyof ctxt) → thyof (drop_ctxt ctxt) = drop_thy EMPTY (ethyof ctxt) := by
  intro h
  unfold thyof ctxt_sigof drop_thy
  rw [tysof_drop_ctxt ctxt h,tmsof_drop_ctxt ctxt h,axsof_drop_ctxt]
  congr 1
  change axsof' ctxt = UNION (axsof' ctxt) EMPTY
  funext x; simp [UNION,EMPTY]

/- HOL4: drop_thy ∅ (lift_thy thy) = thy -/
theorem drop_thy_lift_thy (thy : holSyntax.thy) : drop_thy EMPTY (lift_thy thy) = thy := by
  unfold drop_thy ctys ctms lift_thy
  simp only [unionEmpty]
  have e : UNION (axsof thy) EMPTY = axsof thy := by funext x; simp [UNION,EMPTY]
  rw [e]

/- HOL4: theory_ok' (ethyof ctxt) ⇒ sigof (drop_ctxt ctxt) = ((ethyof ctxt).ctys, (ethyof ctxt).ctms) -/
theorem sigof_drop_ctxt (ctxt : List update') :
    theory_ok' (ethyof ctxt) → ctxt_sigof (drop_ctxt ctxt) = (ctys (ethyof ctxt), ctms (ethyof ctxt)) := by
  exact fun h => Prod.ext (tysof_drop_ctxt ctxt h) (tmsof_drop_ctxt ctxt h)

/- HOL4: const_list' (lift_ctxt ctxt) = const_list ctxt -/
theorem const_list_lift_ctxt (ctxt : List update) : const_list' (lift_ctxt ctxt) = const_list ctxt := by
  exact liftconst ctxt

/- HOL4: econst_list (lift_ctxt ctxt) = [] -/
theorem econst_list_lift_ctxt (ctxt : List update) : econst_list (lift_ctxt ctxt) = [] := by
  exact liftEconst ctxt

/- HOL4: type_list' (lift_ctxt ctxt) = type_list ctxt -/
theorem type_list_lift_ctxt (ctxt : List update) : type_list' (lift_ctxt ctxt) = type_list ctxt := by
  exact lifttype ctxt

/- HOL4: etype_list (lift_ctxt ctxt) = [] -/
theorem etype_list_lift_ctxt (ctxt : List update) : etype_list (lift_ctxt ctxt) = [] := by
  exact liftEtype ctxt

/- HOL4: ∀upd ctxt.
    upd updates ctxt ⇔ lift_upd upd updates' lift_ctxt ctxt -/
theorem lift_update_updates :
    ∀ upd ctxt, updates upd ctxt ↔ updates' (lift_upd upd) (lift_ctxt ctxt) := by
  intro u l
  have empty : ∀ n, n ∉ FDOM (FEMPTY : fmap mlstring type) := by
    intro n; change ¬ (none : Option type).isSome = true; simp
  have emptyT : ∀ n, n ∉ FDOM (FEMPTY : fmap mlstring Nat) := by
    intro n; change ¬ (none : Option Nat).isSome = true; simp
  constructor
  · intro h
    cases h with
    | new_axiom a b =>
      refine .new_axiom a ?_
      rwa [tmsof'_lift_ctxt,tysof'_lift_ctxt]
    | new_constant a b =>
      apply updates'.new_constant
      · rwa [tmsof'_lift_ctxt]
      · rw [etmsof_lift_ctxt]; exact empty _
      · rwa [tysof'_lift_ctxt]
    | new_type a =>
      apply updates'.new_type
      · rwa [tysof'_lift_ctxt]
      · rw [etysof_lift_ctxt]; exact emptyT _
    | @new_specification c eqs t p a b d e =>
      have k := holSyntaxExtra.proves_term_ok _ _ p
      have s := (holSyntaxExtra.proves_theory_ok _ _ p).2.2
      refine updates'.new_specification ?_ a b ?_ ?_ e ?_
      · rw [ethyof_lift_ctxt]; exact proves_imp_proves' _ _ _ p
      · rw [tmsof'_lift_ctxt]; exact d
      · rw [etmsof_lift_ctxt]; exact fun n _ => empty n
      · rw [tysof'_lift_ctxt]
        intro x y m
        have q := Aux.PartA.everyMem.mp k.2.2 _ (List.mem_map_of_mem (a := (x,y)) (f := fun z => equation (Var z.1 (typeof z.2)) z.2) m)
        exact holSyntaxExtra.term_ok_type_ok _ _ ⟨s,((holSyntaxExtra.term_ok_equation _ _ _ s).mp q.1).2.1⟩
    | new_type_definition p a b d e f =>
      have pr := proves_imp_proves' _ _ _ p
      rw [← ethyof_lift_ctxt] at pr
      refine updates'.new_type_definition pr a ?_ ?_ ?_ ?_ ?_ ?_ f ?_
      · rwa [tysof'_lift_ctxt]
      · rw [etysof_lift_ctxt]; exact emptyT _
      · rwa [tmsof'_lift_ctxt]
      · rw [etmsof_lift_ctxt]; exact empty _
      · rwa [tmsof'_lift_ctxt]
      · rw [etmsof_lift_ctxt]; exact empty _
      · rw [tysof'_lift_ctxt]
        have q := (holSyntaxExtra.proves_term_ok _ _ p).2.1.1
        rw [term_ok] at q
        exact holSyntaxExtra.term_ok_type_ok _ _ ⟨(holSyntaxExtra.proves_theory_ok _ _ p).2.2,q.2.1⟩
  · intro h
    have back (k c) (p : proves' (ethyof (lift_ctxt l),EMPTY,k) c) : proves (thyof l,k) c := by
      rw [ethyof_lift_ctxt] at p
      have q := proves'_imp_proves _ _ _ _ p
      rwa [drop_thy_lift_thy] at q
    have ty := tysof'_lift_ctxt l
    have tm := tmsof'_lift_ctxt l
    cases u with
    | NewAxiom q =>
      change updates' (.NewAxiom q) _ at h
      cases h with
      | new_axiom a b =>
        rw [ty,tm] at b
        exact .new_axiom a b
    | NewConst n t =>
      change updates' (.NewConst n t) _ at h
      cases h with
      | new_constant a _ b =>
        rw [tm] at a
        rw [ty] at b
        exact .new_constant a b
    | NewType n k =>
      change updates' (.NewType n k) _ at h
      cases h with
      | new_type a _ =>
        rw [ty] at a
        exact .new_type a
    | ConstSpec e q =>
      change updates' (.ConstSpec e q) _ at h
      cases h with
      | new_specification p a b d _ e _ =>
        rw [tm] at d
        exact .new_specification (back _ _ p) a b d e
    | TypeDefn n q a r =>
      change updates' (.TypeDefn n q a r) _ at h
      cases h with
      | new_type_definition p a b _ d _ e _ f _ =>
        rw [ty] at b
        rw [tm] at d e
        exact .new_type_definition (back _ _ p) a b d e f

/- HOL4: ∀ctxt. ctxt extends init_ctxt ⇒ lift_ctxt ctxt extends' init_ectxt -/
theorem lift_ctxt_extends_init_ectxt :
    ∀ ctxt, holSyntax.extends ctxt init_ctxt → extends' (lift_ctxt ctxt) init_ectxt := by
  intro c h
  refine holSyntaxExtra.extends_ind (fun l => extends' (lift_ctxt l) init_ectxt) ?_ _ _ h (.refl _)
  exact fun u l ⟨a,b⟩ => .step _ _ _ ⟨_,rfl,(lift_update_updates u l).mp a⟩ b

/- HOL4: MEM x (MAP FST (const_list (drop_ctxt ctxt))) ⇔
  MEM x (MAP FST (const_list' ctxt)) ∨ MEM x (MAP FST (econst_list ctxt)) -/
theorem MEM_const_list_drop_ctxt (x : mlstring) (ctxt : List update') :
    MEM x (MAP Prod.fst (const_list (drop_ctxt ctxt))) ↔
    MEM x (MAP Prod.fst (const_list' ctxt)) ∨ MEM x (MAP Prod.fst (econst_list ctxt)) := by
  induction ctxt with
  | nil => simp [drop_ctxt,const_list,const_list',econst_list,MAP,MEM,mapPartial,FLAT]
  | cons u c ih =>
    unfold const_list const_list' econst_list drop_ctxt at *
    cases u <;> simp only [mapPartial,drop_upd,MAP,List.map_cons,FLAT,consts_of_upd,consts_of_upd',econsts_of_upd',
      List.map_append,List.mem_append,MEM,List.nil_append,List.map_nil] at * <;> grind

/- HOL4: MEM x (MAP FST (type_list (drop_ctxt ctxt))) ⇔
  MEM x (MAP FST (type_list' ctxt)) ∨ MEM x (MAP FST (etype_list ctxt)) -/
theorem MEM_type_list_drop_ctxt (x : mlstring) (ctxt : List update') :
    MEM x (MAP Prod.fst (type_list (drop_ctxt ctxt))) ↔
    MEM x (MAP Prod.fst (type_list' ctxt)) ∨ MEM x (MAP Prod.fst (etype_list ctxt)) := by
  induction ctxt with
  | nil => simp [drop_ctxt,type_list,type_list',etype_list,MAP,MEM,mapPartial,FLAT]
  | cons u c ih =>
    unfold type_list type_list' etype_list drop_ctxt at *
    cases u <;> simp only [mapPartial,drop_upd,MAP,List.map_cons,FLAT,types_of_upd,types_of_upd',etypes_of_upd',
      List.map_append,List.mem_append,MEM,List.nil_append,List.map_nil] at * <;> grind

/- HOL4: upd updates' ctxt ∧
    theory_ok' (ethyof ctxt) ∧
    drop_upd upd = SOME x ⇒
    x updates (drop_ctxt ctxt) -/
theorem drop_upd_updates (upd : update') (ctxt : List update') (x : update) :
    updates' upd ctxt ∧ theory_ok' (ethyof ctxt) ∧ drop_upd upd = some x →
    updates x (drop_ctxt ctxt) := by
  rintro ⟨hu,h,e⟩
  have fr {α : Type} {f g : fmap mlstring α} {n} (a : n ∉ FDOM f) (b : n ∉ FDOM g) :
      n ∉ FDOM (FUNION f g) := by
    intro z
    cases d : f.look n with
    | some v => exact a (domOf (show FLOOKUP f n = some v from d))
    | none =>
      apply b
      change ((FUNION f g).look n).isSome = true at z
      change (g.look n).isSome = true
      simpa [FUNION,d] using z
  have ty (t) (a : type_ok (tysof' ctxt) t) : type_ok (ctxt_tysof (drop_ctxt ctxt)) t := by
    rw [tysof_drop_ctxt _ h]
    exact holSyntaxExtra.type_ok_extend _ _ _ ⟨leftSub _ _,a⟩
  have cp (l t) (a : proves' (ethyof ctxt,EMPTY,l) t) : proves (thyof (drop_ctxt ctxt),l) t := by
    rw [thyof_drop_ctxt _ h]
    exact proves'_imp_proves _ _ _ _ a
  cases hu with
  | new_eliminable_axiom => exact nomatch (show (none : Option update) = some x from e)
  | new_axiom a b =>
    obtain rfl := Option.some.inj e
    refine .new_axiom a ?_
    rw [sigof_drop_ctxt _ h]
    exact holSyntaxExtra.term_ok_extend _ _ _ _ _ ⟨leftSub _ _,leftSub _ _,b⟩
  | new_constant a b c =>
    obtain rfl := Option.some.inj e
    refine .new_constant ?_ (ty _ c)
    rw [tmsof_drop_ctxt _ h]; exact fr a b
  | new_eliminable_constant a b c =>
    obtain rfl := Option.some.inj e
    apply updates.new_constant
    · rw [tmsof_drop_ctxt _ h]; exact fr a b
    · rw [tysof_drop_ctxt _ h]; exact c
  | new_type a b =>
    obtain rfl := Option.some.inj e
    apply updates.new_type
    rw [tysof_drop_ctxt _ h]; exact fr a b
  | new_eliminable_type a b =>
    obtain rfl := Option.some.inj e
    apply updates.new_type
    rw [tysof_drop_ctxt _ h]; exact fr a b
  | new_specification p a b d f g _ =>
    obtain rfl := Option.some.inj e
    refine .new_specification (cp _ _ p) a b ?_ g
    rw [tmsof_drop_ctxt _ h]
    exact fun s m => fr (d s m) (f s m)
  | new_type_definition p a b c d f g i j _ =>
    obtain rfl := Option.some.inj e
    refine .new_type_definition (cp _ _ p) a ?_ ?_ ?_ j
    · rw [tysof_drop_ctxt _ h]; exact fr b c
    · rw [tmsof_drop_ctxt _ h]; exact fr d f
    · rw [tmsof_drop_ctxt _ h]; exact fr g i

/- HOL4: ∀ctxt'. ctxt' extends' init_ectxt ⇒ drop_ctxt ctxt' extends init_ctxt -/
theorem drop_thy_extends_init_ctxt :
    ∀ ctxt', extends' ctxt' init_ectxt → holSyntax.extends (drop_ctxt ctxt') init_ctxt := by
  intro c h
  suffices theory_ok' (ethyof c) ∧ holSyntax.extends (drop_ctxt c) init_ctxt from this.2
  refine extends'_ind (fun l => theory_ok' (ethyof l) ∧ holSyntax.extends (drop_ctxt l) init_ctxt)
    ?_ _ _ h ⟨init_theory_ok',.refl _⟩
  rintro u l ⟨a,k,b⟩
  refine ⟨updates'_theory_ok' _ _ a k,?_⟩
  unfold drop_ctxt
  rw [mapPartial]
  cases d : drop_upd u with
  | none => exact b
  | some x => exact .step _ _ _ ⟨x,rfl,drop_upd_updates _ _ _ ⟨a,k,d⟩⟩ b

/- HOL4: ∀h c.
    ctxt extends init_ctxt ⇒
    ((thyof ctxt, h) |- c ⇔ (ethyof (lift_ctxt ctxt), ∅, h) |-' c) -/
theorem lift_ctxt_extends_extends' (ctxt : List update) :
    ∀ h c, holSyntax.extends ctxt init_ctxt →
      (proves (thyof ctxt, h) c ↔ proves' (ethyof (lift_ctxt ctxt), EMPTY, h) c) := by
  intro h c _
  rw [ethyof_lift_ctxt]
  exact ⟨proves_imp_proves' _ _ _,fun p => by
    simpa only [drop_thy_lift_thy] using proves'_imp_proves _ _ _ _ p⟩

/- HOL4: ∀h c.
    ctxt extends' init_ectxt ⇒
    ((ethyof ctxt, ∅, h) |-' c ⇔ (thyof (drop_ctxt ctxt), h) |- c) -/
theorem drop_ctxt_extends_extends' (ctxt : List update') :
    ∀ h c, extends' ctxt init_ectxt →
      (proves' (ethyof ctxt, EMPTY, h) c ↔ proves (thyof (drop_ctxt ctxt), h) c) := by
  intro h c e
  have k := extends'_theory_ok' _ _ e init_theory_ok'
  rw [thyof_drop_ctxt ctxt k]
  refine ⟨proves'_imp_proves _ _ _ _,fun p => proves_imp_proves'_subset_axs _ _ _ p _ ⟨rfl,rfl,?_,k⟩⟩
  rintro t (m|m)
  · exact m
  · exact False.elim m

/- HOL4: axioms_ok (ethyof init_ectxt) (axsof' init_ectxt) ∧
  axioms_ok (ethyof init_ectxt) (eaxsof init_ectxt) -/
theorem init_axioms_ok :
    axioms_ok (ethyof init_ectxt) (axsof' init_ectxt) ∧
    axioms_ok (ethyof init_ectxt) (eaxsof init_ectxt) := by
  constructor <;> intro σ p h <;> have z := h.2 <;> change p ∈ ([] : List term) at z <;> simp at z

/- HOL4: ∀ty.
    type_ok thy.tys ty ∧ esubsts_ok' thy σ ∧ theory_ok' thy ⇒
    ty_esubst σ ty = ty -/
theorem type_ok_basic_types (thy : ethy) (σ : ESub) :
    ∀ ty, type_ok thy.tys ty ∧ esubsts_ok' thy σ ∧ theory_ok' thy →
      ty_esubst σ ty = ty := by
  exact fun t ⟨a,b,c⟩ => ty_esubst_type_ok_id _ t σ ⟨a,baseApart c b⟩

/- HOL4: ∀thy σ p.
    term_ok (thy.tys, thy.tms) p ∧
    theory_ok' thy ∧
    esubsts_ok' thy σ ⇒
    no_var_collapse σ p -/
theorem term_ok_no_var_collapse :
    ∀ (thy : ethy) σ p, term_ok (thy.tys, thy.tms) p ∧ theory_ok' thy ∧ esubsts_ok' thy σ →
      no_var_collapse σ p := by
  rintro s σ p ⟨a,b,c⟩ x u v ⟨h,k,d⟩
  have f (t) (e : VFREE_IN (Var x t) p) :=
    type_ok_basic_types s σ t ⟨holSyntaxExtra.term_ok_VFREE_IN _ _ _ ⟨e,a⟩,c,b⟩
  rwa [f _ h,f _ k]

/- HOL4: no_dup_vars p ⇒ no_var_collapse σ p -/
theorem no_dup_vars_no_var_collapse (p : term) (σ : ESub) :
    no_dup_vars p → no_var_collapse σ p := by
  exact fun h x a b ⟨u,v,d⟩ => False.elim (d (h x a b ⟨u,v⟩))

/- HOL4: ∀l y ty u uty.
    MEM (y,ty) (MAP (λ(s,t). (s,typeof t)) l) ⇒
    ¬VFREE_IN (Var u uty)
      (REV_ASSOCD (Var y ty)
        (MAP (λ(s,t). (Const s (typeof t),Var s (typeof t))) l)
        (Var y ty)) -/
theorem REV_ASSOCD_VSUBST_const_no_free_vars :
    ∀ (l : List (mlstring × term)) y ty u uty,
      MEM (y,ty) (MAP (fun (s,t) => (s,typeof t)) l) →
      ¬ VFREE_IN (Var u uty)
        (holSyntaxLib.REV_ASSOCD (Var y ty)
          (MAP (fun (s,t) => (Const s (typeof t),Var s (typeof t))) l)
          (Var y ty)) := by
  intro l y t u v h
  induction l with
  | nil => simp [MEM,MAP] at h
  | cons a l ih =>
    obtain ⟨s,b⟩ := a
    simp only [MAP,List.map_cons,MEM,List.mem_cons,Prod.mk.injEq] at h
    simp only [MAP,List.map_cons,holSyntaxLib.REV_ASSOCD]
    split
    · simp [VFREE_IN]
    · exact ih (h.resolve_left (by rintro ⟨rfl,rfl⟩; contradiction))

/- HOL4: ∀upd ctxt.
    upd updates' ctxt ⇒
    theory_ok' (ethyof ctxt) ∧
    (∀p. p ∈ (ethyof ctxt).axs ⇒
         no_dup_vars p ∨ term_ok ((ethyof ctxt).tys, (ethyof ctxt).tms) p) ∧
    (∀p. p ∈ (ethyof ctxt).eaxs ⇒ no_dup_vars p) ⇒
    (∀p. p ∈ (ethyof (upd::ctxt)).axs ⇒
         no_dup_vars p ∨ term_ok ((ethyof (upd::ctxt)).tys, (ethyof (upd::ctxt)).tms) p) ∧
    (∀p. p ∈ (ethyof (upd::ctxt)).eaxs ⇒ no_dup_vars p) -/
theorem updates'_axioms_wf :
    ∀ upd ctxt, updates' upd ctxt →
      theory_ok' (ethyof ctxt) ∧
      (∀ p, p ∈ (ethyof ctxt).axs →
        no_dup_vars p ∨ term_ok ((ethyof ctxt).tys, (ethyof ctxt).tms) p) ∧
      (∀ p, p ∈ (ethyof ctxt).eaxs → no_dup_vars p) →
      (∀ p, p ∈ (ethyof (upd :: ctxt)).axs →
        no_dup_vars p ∨ term_ok ((ethyof (upd :: ctxt)).tys, (ethyof (upd :: ctxt)).tms) p) ∧
      (∀ p, p ∈ (ethyof (upd :: ctxt)).eaxs → no_dup_vars p) := by
  rintro u c hu ⟨h,ax,eax⟩
  have maps := updateMaps hu h
  have lift (p) (hp : term_ok (tysof' c,tmsof' c) p) : term_ok (tysof' (u::c),tmsof' (u::c)) p :=
    holSyntaxExtra.term_ok_extend _ _ _ _ _ ⟨maps.1.1,maps.2.1,hp⟩
  constructor
  · intro q hq
    rcases List.mem_append.mp (show q ∈ axioms_of_upd' u ++ axiom_list' c from hq) with m|m
    · cases hu with
      | new_axiom _ ok =>
        cases List.mem_singleton.mp m
        exact Or.inr (lift _ ok)
      | @new_specification _ l p pr _ fv _ _ _ _ =>
        cases List.mem_singleton.mp m
        left
        rintro x a b ⟨ha,_⟩
        have wt := term_ok'_welltyped _ _ (proves'_term_ok' _ _ _ pr).1
        obtain ⟨y,t,hy,free⟩ := (holSyntaxExtra.VFREE_IN_VSUBST _ _ _ _ wt).mp ha
        exact False.elim (REV_ASSOCD_VSUBST_const_no_free_vars l y t x a (fv _ _ hy) free)
      | @new_type_definition _ p w n a r _ cl _ _ _ _ _ _ _ _ =>
        left
        rcases List.mem_cons.mp m with e|e
        · subst q
          rintro x i j ⟨hi,hj⟩
          simp [equation,holSyntax.Equal,VFREE_IN] at hi hj
          exact hi.2.symm.trans hj.2
        · cases List.mem_singleton.mp e
          rintro x i j ⟨hi,hj⟩
          simp [equation,holSyntax.Equal,VFREE_IN,cl x i,cl x j] at hi hj
          exact hi.2.symm.trans hj.2
      | _ => simp [axioms_of_upd',axexts_of_upd',conexts_of_upd'] at m
    · exact (ax q m).imp_right (lift q)
  · intro q hq
    rcases List.mem_append.mp (show q ∈ eaxexts_of_upd' u ++ eaxexts' c from hq) with m|m
    · cases hu <;> simp [eaxexts_of_upd'] at m
      subst q
      assumption
    · exact eax q m

/- HOL4: ∀ctxt1 ctxt2.
    ctxt2 extends' ctxt1 ⇒
    theory_ok' (ethyof ctxt1) ∧
    (∀p. p ∈ (ethyof ctxt1).axs ⇒
       no_dup_vars p ∨ term_ok ((ethyof ctxt1).tys, (ethyof ctxt1).tms) p) ∧
    (∀p. p ∈ (ethyof ctxt1).eaxs ⇒ no_dup_vars p) ⇒
    theory_ok' (ethyof ctxt2) ∧
    (∀p. p ∈ (ethyof ctxt2).axs ⇒
       no_dup_vars p ∨ term_ok ((ethyof ctxt2).tys, (ethyof ctxt2).tms) p) ∧
    (∀p. p ∈ (ethyof ctxt2).eaxs ⇒ no_dup_vars p) -/
theorem extends'_axioms_wf :
    ∀ ctxt1 ctxt2, extends' ctxt2 ctxt1 →
      theory_ok' (ethyof ctxt1) ∧
      (∀ p, p ∈ (ethyof ctxt1).axs →
        no_dup_vars p ∨ term_ok ((ethyof ctxt1).tys, (ethyof ctxt1).tms) p) ∧
      (∀ p, p ∈ (ethyof ctxt1).eaxs → no_dup_vars p) →
      theory_ok' (ethyof ctxt2) ∧
      (∀ p, p ∈ (ethyof ctxt2).axs →
        no_dup_vars p ∨ term_ok ((ethyof ctxt2).tys, (ethyof ctxt2).tms) p) ∧
      (∀ p, p ∈ (ethyof ctxt2).eaxs → no_dup_vars p) := by
  intro a b h
  refine extends'_ind (fun c => theory_ok' (ethyof c) ∧
      (∀ p, p ∈ (ethyof c).axs → no_dup_vars p ∨ term_ok ((ethyof c).tys,(ethyof c).tms) p) ∧
      (∀ p, p ∈ (ethyof c).eaxs → no_dup_vars p)) ?_ a b h
  exact fun u c ⟨k,z⟩ => ⟨updates'_theory_ok' u c k z.1,updates'_axioms_wf u c k z⟩

/- HOL4: eaxsof init_ectxt = ∅ -/
theorem eaxsof_init_ectxt : eaxsof init_ectxt = EMPTY := by
  funext x
  change (x ∈ ([] : List term)) = False
  simp

/- HOL4: axsof' init_ectxt = ∅ -/
theorem axsof_init_ectxt : axsof' init_ectxt = EMPTY := by
  funext x
  change (x ∈ ([] : List term)) = False
  simp

/- HOL4: axioms_ok thy ∅ -/
theorem axioms_ok_nil (thy : ethy) : axioms_ok thy EMPTY := by
  exact fun _ _ h => False.elim h.2

/- HOL4: ∀ctxt. ctxt extends' init_ectxt ⇒
    axioms_ok (ethyof ctxt) (ethyof ctxt).axs ∧
    axioms_ok (ethyof ctxt) (ethyof ctxt).eaxs -/
theorem extends'_init_axioms_ok :
    ∀ ctxt, extends' ctxt init_ectxt →
      axioms_ok (ethyof ctxt) (ethyof ctxt).axs ∧
      axioms_ok (ethyof ctxt) (ethyof ctxt).eaxs := by
  intro c h
  have k := extends'_axioms_wf _ _ h ⟨init_theory_ok',by
    change (∀ p, p ∈ axsof' init_ectxt → _) ∧ (∀ p, p ∈ eaxsof init_ectxt → _)
    rw [axsof_init_ectxt,eaxsof_init_ectxt]
    exact ⟨fun _ z => False.elim z,fun _ z => False.elim z⟩⟩
  constructor
  · rintro σ p ⟨a,b⟩
    rcases k.2.1 p b with e|e
    · exact no_dup_vars_no_var_collapse p σ e
    · exact term_ok_no_var_collapse _ _ _ ⟨e,k.1,a⟩
  · exact fun σ p h => no_dup_vars_no_var_collapse p σ (k.2.2 p h.2)

end littleTheoriesSyntaxNewSystem
