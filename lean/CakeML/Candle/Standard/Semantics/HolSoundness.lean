/-
  Translation of CakeML `candle/standard/semantics/holSoundnessScript.sml` (milestone 2).
  Everything of HOL4 theory `holSoundness` is in namespace `holSoundness`.
  Ancestors: setSpec holSyntaxLib holSyntax holSyntaxExtra holSemantics holSemanticsExtra.
  The script defines no datatypes, type abbreviations, constants, inductive relations or overloads
  (it only proves theorems).
-/
import CakeML.Candle.Standard.Semantics.HolSemanticsExtra
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace Aux.PartD
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra holSemantics holSemanticsExtra setSpec

theorem every_mem {α : Type} {P : α → Prop} {xs : List α} :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp [EVERY]
  | cons x xs ih => simp [EVERY, ih]

theorem union_hyps {U : Type} [Nonempty U] {mem : U → U → Prop}
    {thy : holSyntax.thy} {h k : List term} {i : interpretation U} {v : valuation U}
    (hh : hypset_ok h) (hk : hypset_ok k)
    (bh : EVERY (fun t => has_type t holSyntax.Bool) h)
    (bk : EVERY (fun t => has_type t holSyntax.Bool) k)
    (htrue : EVERY (fun t => termsem0 mem (thy_tmsof thy) i v t = setSpec.true mem) (term_union h k)) :
    EVERY (fun t => termsem0 mem (thy_tmsof thy) i v t = setSpec.true mem) h ∧
    EVERY (fun t => termsem0 mem (thy_tmsof thy) i v t = setSpec.true mem) k := by
  have hb := every_mem.mp (EVERY_term_union _ _ _ ⟨bh,bk⟩)
  have get (t : term) (ht : t ∈ h ∨ t ∈ k) (bt : has_type t holSyntax.Bool) :
      termsem0 mem (thy_tmsof thy) i v t = setSpec.true mem := by
    obtain ⟨y, hy, e⟩ := MEM_term_union _ _ _ ⟨hh,hk,ht⟩
    exact (termsem_aconv mem _ i v t y ⟨e,⟨_,bt⟩,⟨_,hb _ hy⟩⟩).trans (every_mem.mp htrue _ hy)
  exact ⟨every_mem.mpr fun t ht => get t (.inl ht) (every_mem.mp bh t ht),
    every_mem.mpr fun t ht => get t (.inr ht) (every_mem.mp bk t ht)⟩

theorem equation_true {U : Type} [Nonempty U] {mem : U → U → Prop}
    (hm : is_set_theory mem) {sg : sig} {i : interpretation U} {v : valuation U}
    (hs : is_structure0 mem sg i v) {p q : term} (hok : term_ok sg (p === q)) :
    termsem0 mem (tmsof sg) i v (p === q) = setSpec.true mem ↔
    termsem0 mem (tmsof sg) i v p = termsem0 mem (tmsof sg) i v q := by
  rw [termsem_equation mem hm sg i v p q _ ⟨hs,hok,rfl⟩, boolean_eq_true mem hm]

theorem eq_bool {sg : sig} {p q : term} (ok : term_ok sg (p === q)) :
    has_type (p === q) holSyntax.Bool :=
  (welltyped_equation p q).1 (term_ok_welltyped sg _ ok)

theorem restore_hyps {U : Type} [Nonempty U] {mem : U → U → Prop}
    {h : List term} {c : term} {i : interpretation U} {v : valuation U} {Γ : tmsig}
    (hh : hypset_ok h) (hb : EVERY (fun t => has_type t holSyntax.Bool) h)
    (cb : has_type c holSyntax.Bool) (ct : termsem0 mem Γ i v c = setSpec.true mem)
    (hr : EVERY (fun t => termsem0 mem Γ i v t = setSpec.true mem) (term_remove c h)) :
    EVERY (fun t => termsem0 mem Γ i v t = setSpec.true mem) h := by
  apply every_mem.mpr
  intro t ht
  by_cases e : ACONV c t
  · exact (termsem_aconv mem Γ i v c t ⟨e,⟨_,cb⟩,⟨_,every_mem.mp hb _ ht⟩⟩).symm.trans ct
  · exact every_mem.mp hr t (MEM_term_remove _ _ _ ⟨ht,e,hh⟩)

theorem image_entails {U : Type} [Nonempty U] {mem : U → U → Prop}
    {thy : holSyntax.thy} {h : List term} {c : term} (f : term → term)
    (e : entails0 mem (thy,h) c)
    (ok : ∀ t, term_ok (sigof thy) t → term_ok (sigof thy) (f t))
    (bt : ∀ t, has_type t holSyntax.Bool → has_type (f t) holSyntax.Bool)
    (sem : ∀ i v, is_structure0 mem (sigof thy) i v →
      ∃ w : valuation U, is_valuation0 mem (thy_tysof thy) (tyaof i) w ∧
      ∀ t, term_ok (sigof thy) t →
        termsem0 mem (thy_tmsof thy) i v (f t) = termsem0 mem (thy_tmsof thy) i w t) :
    entails0 mem (thy,term_image f h) (f c) := by
  have liftP (P : term → Prop) (pres : ∀ t, P t → P (f t)) (hp : EVERY P h) :
      EVERY P (term_image f h) := by
    apply every_mem.mpr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := MEM_term_image_imp h f y hy
    exact pres _ (every_mem.mp hp _ hx)
  have b := liftP _ bt e.2.2.1.2
  refine ⟨e.1,⟨ok c e.2.1.1,liftP _ ok e.2.1.2⟩,⟨bt c e.2.2.1.1,b⟩,
    hypset_ok_term_image h f e.2.2.2.1,?_⟩
  rintro i im v ⟨hv,truth⟩
  obtain ⟨w,hw,eq⟩ := sem i v ⟨e.1.2.2,im.2.1,im.1,hv⟩
  rw [eq c e.2.1.1]
  apply e.2.2.2.2 i im w
  refine ⟨hw,every_mem.mpr ?_⟩
  intro t ht
  obtain ⟨y,hy,ac⟩ := MEM_term_image h f t ⟨ht,e.2.2.2.1⟩
  rw [← eq t (every_mem.mp e.2.1.2 _ ht)]
  exact (termsem_aconv mem _ i v _ _ ⟨ac,⟨_,bt _ (every_mem.mp e.2.2.1.2 _ ht)⟩,
    ⟨_,every_mem.mp b y hy⟩⟩).trans (every_mem.mp truth y hy)

end Aux.PartD

namespace holSoundness
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra holSemantics holSemanticsExtra setSpec

/- HOL4: Theorem binary_inference_rule:
   is_set_theory ^mem ⇒
    ∀thy h1 h2 p1 p2 q.
    q has_type Bool ∧ term_ok (sigof thy) q ∧
    (∀i v. is_structure (sigof thy) i v ∧
           termsem (tmsof thy) i v p1 = True ∧
           termsem (tmsof thy) i v p2 = True ⇒
           termsem (tmsof thy) i v q = True) ∧
    (thy,h1) |= p1 ∧ (thy,h2) |= p2
    ⇒ (thy, term_union h1 h2) |= q -/
theorem binary_inference_rule {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (thy : holSyntax.thy) (h1 h2 : List term) (p1 p2 q : term),
      has_type q holSyntax.Bool ∧ term_ok (sigof thy) q ∧
      (∀ (i : interpretation U) (v : valuation U),
        is_structure0 mem (sigof thy) i v ∧
        termsem0 mem (thy_tmsof thy) i v p1 = setSpec.true mem ∧
        termsem0 mem (thy_tmsof thy) i v p2 = setSpec.true mem →
        termsem0 mem (thy_tmsof thy) i v q = setSpec.true mem) ∧
      entails0 mem (thy, h1) p1 ∧ entails0 mem (thy, h2) p2 →
      entails0 mem (thy, term_union h1 h2) q := by
  rintro hm thy h k p r q ⟨bt,ok,step,e,f⟩
  rcases e with ⟨th,⟨_,oh⟩,⟨_,bh⟩,hh,ep⟩
  rcases f with ⟨_,⟨_,ok'⟩,⟨_,bk⟩,hk,er⟩
  refine ⟨th,⟨ok,EVERY_term_union _ _ _ ⟨oh,ok'⟩⟩,⟨bt,EVERY_term_union _ _ _ ⟨bh,bk⟩⟩,
    hypset_ok_term_union _ _ ⟨hh,hk⟩,?_⟩
  rintro i im v ⟨hv,hu⟩
  obtain ⟨vh,vk⟩ := Aux.PartD.union_hyps (thy := thy) hh hk bh bk hu
  exact step i v ⟨⟨th.2.2,im.2.1,im.1,hv⟩,ep i im v ⟨hv,vh⟩,er i im v ⟨hv,vk⟩⟩

/- HOL4: Theorem ABS_correct:
   is_set_theory ^mem ⇒
    ∀thy x ty h l r.
    ¬EXISTS (VFREE_IN (Var x ty)) h ∧ type_ok (tysof thy) ty ∧
    (thy,h) |= l === r
    ⇒ (thy,h) |= Abs (Var x ty) l === Abs (Var x ty) r -/
theorem ABS_correct {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (thy : holSyntax.thy) (x : mlstring) (ty : type) (h : List term) (l r : term),
      ¬ EXISTS (VFREE_IN (Var x ty)) h ∧ type_ok (thy_tysof thy) ty ∧
      entails0 mem (thy, h) (l === r) →
      entails0 mem (thy, h) (Abs (Var x ty) l === Abs (Var x ty) r) := by
  rintro hm thy x ty h l r ⟨nf,oty,e⟩
  obtain ⟨ol,orr,tl⟩ := (term_ok_equation _ l r e.1.2.2).1 e.2.1.1
  have ok := (term_ok_equation _ (Abs (Var x ty) l) (Abs (Var x ty) r) e.1.2.2).2
    ⟨⟨x,ty,rfl,oty,ol⟩,⟨x,ty,rfl,oty,orr⟩,congrArg (Fun ty) tl⟩
  refine ⟨e.1,⟨ok,e.2.1.2⟩,⟨Aux.PartD.eq_bool ok,e.2.2.1.2⟩,e.2.2.2.1,?_⟩
  rintro i im v ⟨hv,vh⟩
  apply (Aux.PartD.equation_true hm ⟨e.1.2.2,im.2.1,im.1,hv⟩ ok).2
  simp only [termsem0]
  apply abstract_eq mem hm
  intro m hm'
  let w : valuation U := (tyvof v, UPDATE (x,ty) m (tmvof v))
  have hw : is_valuation0 mem (thy_tysof thy) (tyaof i) w := by
    refine ⟨hv.1,?_⟩
    intro y τ ot
    by_cases eq : (x,ty) = (y,τ)
    · cases eq
      simpa [w,tmvof,tyvof,UPDATE] using hm'
    · simpa [w,tmvof,tyvof,UPDATE,eq] using hv.2 y τ ot
  have occurs {P : term → Prop} {ls : List term} {t : term} (ht : t ∈ ls) (hp : P t) : EXISTS P ls := by
    induction ht with
    | head => exact Or.inl hp
    | tail _ _ ih => exact Or.inr ih
  have nofree (t : term) (ht : t ∈ h) : ¬ VFREE_IN (Var x ty) t := fun hf => nf (occurs ht hf)
  have wh : EVERY (fun t => termsem0 mem (thy_tmsof thy) i w t = setSpec.true mem) h := by
    apply Aux.PartD.every_mem.mpr
    intro t ht
    have eq := termsem_frees mem (thy_tmsof thy) i t w v
    apply Eq.trans (eq ⟨⟨_,Aux.PartD.every_mem.mp e.2.2.1.2 t ht⟩,rfl,?_⟩)
      (Aux.PartD.every_mem.mp vh t ht)
    intro y τ free
    have ne : (x,ty) ≠ (y,τ) := by rintro eq; cases eq; exact nofree _ ht free
    simp [w,UPDATE,tmvof,ne]
  have hs : is_structure0 mem (sigof thy) i w := ⟨e.1.2.2,im.2.1,im.1,hw⟩
  exact ⟨termsem_typesem mem hm _ i l w _ _ _ ⟨rfl,rfl,hw,im.1,im.2.1.1,ol,rfl⟩,
    termsem_typesem mem hm _ i r w _ _ _ ⟨rfl,rfl,hw,im.1,im.2.1.1,orr,rfl⟩,
    (Aux.PartD.equation_true hm hs e.2.1.1).1 (e.2.2.2.2 i im w ⟨hw,wh⟩)⟩

/- HOL4: Theorem ASSUME_correct:
   ∀thy p.
      theory_ok thy ∧ p has_type Bool ∧ term_ok (sigof thy) p
      ⇒ (thy,[p]) |= p
   (`mem` is free, hence universally quantified.) -/
theorem ASSUME_correct {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (thy : holSyntax.thy) (p : term),
      theory_ok thy ∧ has_type p holSyntax.Bool ∧ term_ok (sigof thy) p →
      entails0 mem (thy, [p]) p := by
  rintro thy p ⟨ht,hp,ok⟩
  exact ⟨ht, ⟨ok,ok,trivial⟩, ⟨hp,hp,trivial⟩, trivial, fun _ _ _ hv => hv.2.1⟩

/- HOL4: Theorem BETA_correct:
   is_set_theory ^mem ⇒
    ∀thy x ty t.
      theory_ok thy ∧ type_ok (tysof thy) ty ∧ term_ok (sigof thy) t ⇒
      (thy,[]) |= Comb (Abs (Var x ty) t) (Var x ty) === t -/
theorem BETA_correct {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (thy : holSyntax.thy) (x : mlstring) (ty : type) (t : term),
      theory_ok thy ∧ type_ok (thy_tysof thy) ty ∧ term_ok (sigof thy) t →
      entails0 mem (thy, []) (Comb (Abs (Var x ty) t) (Var x ty) === t) := by
  rintro hm thy x ty t ⟨th,hty,ht⟩
  let s := Comb (Abs (Var x ty) t) (Var x ty)
  have tt := (WELLTYPED t).1 (term_ok_welltyped _ _ ht)
  have ts : has_type s (typeof t) := .comb (.abs tt) .var
  have os : term_ok (sigof thy) s := ⟨⟨x,ty,rfl,hty,ht⟩,hty,⟨_,ts⟩⟩
  have ok := (term_ok_equation _ s t th.2.2).2 ⟨os,ht,(WELLTYPED_LEMMA _ _ ts).symm⟩
  refine ⟨th,⟨ok,trivial⟩,⟨Aux.PartD.eq_bool ok,trivial⟩,trivial,?_⟩
  intro i im v hv
  apply (Aux.PartD.equation_true hm ⟨th.2.2,im.2.1,im.1,hv.1⟩ ok).2
  have upd : UPDATE (x,ty) (tmvof v (x,ty)) (tmvof v) = tmvof v := by
    funext z
    by_cases e : (x,ty) = z <;> simp [UPDATE,e] <;> subst z <;> rfl
  simp only [s,termsem0]
  apply apply_abstract_matchable
  have ev : (tyvof v, UPDATE (x,ty) (tmvof v (x,ty)) (tmvof v)) = v := by rw [upd]
  refine ⟨hv.1.2 x ty hty, ?_, hm, ?_⟩
  · rw [ev]
    exact termsem_typesem mem hm (sigof thy) i t v _ _ _ ⟨rfl,rfl,hv.1,im.1,im.2.1.1,ht,rfl⟩
  · rw [ev]

/- HOL4: Theorem DEDUCT_ANTISYM_correct:
   is_set_theory ^mem ⇒
    ∀thy h1 p1 h2 p2.
      (thy,h1) |= p1 ∧ (thy,h2) |= p2 ⇒
      (thy,
       term_union (term_remove p2 h1)
                  (term_remove p1 h2))
      |= p1 === p2 -/
theorem DEDUCT_ANTISYM_correct {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (thy : holSyntax.thy) (h1 : List term) (p1 : term) (h2 : List term) (p2 : term),
      entails0 mem (thy, h1) p1 ∧ entails0 mem (thy, h2) p2 →
      entails0 mem (thy, term_union (term_remove p2 h1) (term_remove p1 h2)) (p1 === p2) := by
  rintro hm thy h p k q ⟨e,f⟩
  have ok := (term_ok_equation _ p q e.1.2.2).2 ⟨e.2.1.1,f.2.1.1,
    (WELLTYPED_LEMMA _ _ f.2.2.1.1).trans (WELLTYPED_LEMMA _ _ e.2.2.1.1).symm⟩
  have hh := hypset_ok_term_remove h e.2.2.2.1 q
  have hk := hypset_ok_term_remove k f.2.2.2.1 p
  have oh := EVERY_term_remove _ h q e.2.1.2
  have ok' := EVERY_term_remove _ k p f.2.1.2
  have bh := EVERY_term_remove _ h q e.2.2.1.2
  have bk := EVERY_term_remove _ k p f.2.2.1.2
  refine ⟨e.1,⟨ok,EVERY_term_union _ _ _ ⟨oh,ok'⟩⟩,
    ⟨Aux.PartD.eq_bool ok,EVERY_term_union _ _ _ ⟨bh,bk⟩⟩,hypset_ok_term_union _ _ ⟨hh,hk⟩,?_⟩
  rintro i im v ⟨hv,ht⟩
  apply (Aux.PartD.equation_true hm ⟨e.1.2.2,im.2.1,im.1,hv⟩ ok).2
  obtain ⟨vh,vk⟩ := Aux.PartD.union_hyps (thy := thy) hh hk bh bk ht
  have pq := fun hp => f.2.2.2.2 i im v ⟨hv, Aux.PartD.restore_hyps f.2.2.2.1 f.2.2.1.2 e.2.2.1.1 hp vk⟩
  have qp := fun hq => e.2.2.2.2 i im v ⟨hv, Aux.PartD.restore_hyps e.2.2.2.1 e.2.2.1.2 f.2.2.1.1 hq vh⟩
  have casesB (t : term) (ot : term_ok (sigof thy) t) (bt : has_type t holSyntax.Bool) := by
    have ht := termsem_typesem mem hm (sigof thy) i t v _ _ _ ⟨rfl,rfl,hv,im.1,im.2.1.1,ot,rfl⟩
    rw [WELLTYPED_LEMMA t _ bt, typesem_Bool mem _ _ im.2.1.1] at ht
    exact (mem_boolset mem hm _).1 ht
  rcases casesB p e.2.1.1 e.2.2.1.1 with a | a
  · exact a.trans (pq a).symm
  · rcases casesB q f.2.1.1 f.2.2.1.1 with b | b
    · exact (qp b).trans b.symm
    · exact a.trans b.symm

/- HOL4: Theorem EQ_MP_correct:
   is_set_theory ^mem ⇒
    ∀thy h1 h2 p q p'.
      (thy,h1) |= p === q ∧ (thy,h2) |= p' ∧ ACONV p p' ⇒
      (thy,term_union h1 h2) |= q -/
theorem EQ_MP_correct {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (thy : holSyntax.thy) (h1 h2 : List term) (p q p' : term),
      entails0 mem (thy, h1) (p === q) ∧ entails0 mem (thy, h2) p' ∧ ACONV p p' →
      entails0 mem (thy, term_union h1 h2) q := by
  rintro hm thy h k p q p' ⟨e,f,ac⟩
  have ok := (term_ok_equation _ p q e.1.2.2).1 e.2.1.1
  have wt := term_ok_welltyped _ _ ok.1
  have wt' : welltyped p' := ⟨_,f.2.2.1.1⟩
  have tq := (WELLTYPED q).1 (term_ok_welltyped _ _ ok.2.1)
  rw [ok.2.2, ACONV_TYPE p p' ac ⟨wt,wt'⟩, WELLTYPED_LEMMA _ _ f.2.2.1.1] at tq
  apply binary_inference_rule mem hm thy h k (p === q) p' q
  refine ⟨tq,ok.2.1,?_,e,f⟩
  rintro i v ⟨hs,eq,hp⟩
  exact ((Aux.PartD.equation_true hm hs e.2.1.1).1 eq).symm.trans
    ((termsem_aconv mem _ i v p p' ⟨ac,wt,wt'⟩).trans hp)

/- HOL4: Theorem INST_correct:
   is_set_theory ^mem ⇒
    ∀thy h c.
      (∀s s'. MEM (s',s) ilist ⇒
              ∃x ty. (s = Var x ty) ∧ s' has_type ty ∧ term_ok (sigof thy) s') ∧
      (thy, h) |= c
    ⇒ (thy, term_image (VSUBST ilist) h) |= VSUBST ilist c
   (`ilist` is free, hence universally quantified.) -/
theorem INST_correct {U : Type} [Nonempty U] (mem : U → U → Prop) (ilist : List (term × term)) :
    is_set_theory mem →
    ∀ (thy : holSyntax.thy) (h : List term) (c : term),
      (∀ (s s' : term), MEM (s', s) ilist →
        ∃ (x : mlstring) (ty : type), s = Var x ty ∧ has_type s' ty ∧ term_ok (sigof thy) s') ∧
      entails0 mem (thy, h) c →
      entails0 mem (thy, term_image (VSUBST ilist) h) (VSUBST ilist c) := by
  rintro hm thy h c ⟨hsub,e⟩
  have typed (s s' : term) (hs : MEM (s',s) ilist) : ∃ x ty, s = Var x ty ∧ has_type s' ty := by
    obtain ⟨x,ty,eq,ht,_⟩ := hsub s s' hs
    exact ⟨x,ty,eq,ht⟩
  apply Aux.PartD.image_entails (VSUBST ilist) e
  · exact fun t ok => term_ok_VSUBST _ _ _ ⟨ok,hsub⟩
  · exact fun t bt => VSUBST_HAS_TYPE _ _ _ ⟨bt,typed⟩
  · intro i v hs
    let Γ := thy_tmsof thy
    let edits := MAP (PAIR_MAP dest_var (termsem0 mem Γ i v) ∘ (fun p : term × term => (p.2,p.1))) (REVERSE ilist)
    refine ⟨(tyvof v,misc.UPDATE_LIST (tmvof v) edits),⟨hs.2.2.2.1,?_⟩,fun t ok =>
      termsem_VSUBST mem t ilist ⟨term_ok_welltyped _ _ ok,typed⟩ Γ i v⟩
    have valid (ls : List ((mlstring × type) × U)) (σ : tmval U)
        (hσ : is_term_valuation0 mem (thy_tysof thy) (tyaof i) (tyvof v) σ)
        (good : ∀ p ∈ ls, mem p.2 (typesem (tyaof i) (tyvof v) p.1.2)) :
        is_term_valuation0 mem (thy_tysof thy) (tyaof i) (tyvof v) (misc.UPDATE_LIST σ ls) := by
      induction ls generalizing σ with
      | nil => exact hσ
      | cons head tl ih =>
        change is_term_valuation0 _ _ _ _ (misc.UPDATE_LIST (UPDATE head.1 head.2 σ) tl)
        apply ih _ _ (fun p hp => good p (.tail _ hp))
        intro y τ ot
        by_cases eq : head.1 = (y,τ)
        · simpa only [UPDATE,eq,if_true] using (show mem head.2 (typesem _ _ head.1.2) from good head (.head _))
        · simpa only [UPDATE,if_neg eq] using hσ y τ ot
    apply valid _ _ hs.2.2.2.2
    intro p hp
    obtain ⟨⟨s',s⟩,hs',rfl⟩ := List.mem_map.mp hp
    obtain ⟨x,ty,rfl,bt,ok⟩ := hsub s s' (List.mem_reverse.mp hs')
    change mem (termsem0 mem Γ i v s') (typesem (tyaof i) (tyvof v) ty)
    rw [← WELLTYPED_LEMMA _ _ bt]
    exact termsem_typesem mem hm _ i s' v _ _ _ ⟨rfl,rfl,hs.2.2.2,hs.2.2.1,hs.2.1.1,ok,rfl⟩

/- HOL4: Theorem INST_TYPE_correct:
   is_set_theory ^mem ⇒
    ∀thy h c.
      EVERY (type_ok (tysof thy)) (MAP FST tyin) ∧
      (thy, h) |= c
    ⇒ (thy, term_image (INST tyin) h) |= INST tyin c
   (`tyin` is free, hence universally quantified.) -/
theorem INST_TYPE_correct {U : Type} [Nonempty U] (mem : U → U → Prop) (tyin : List (type × type)) :
    is_set_theory mem →
    ∀ (thy : holSyntax.thy) (h : List term) (c : term),
      EVERY (type_ok (thy_tysof thy)) (MAP Prod.fst tyin) ∧
      entails0 mem (thy, h) c →
      entails0 mem (thy, term_image (INST tyin) h) (INST tyin c) := by
  rintro hm thy h c ⟨hsub,e⟩
  apply Aux.PartD.image_entails (INST tyin) e
  · exact fun t ok => term_ok_INST _ _ t ⟨ok,hsub⟩
  · exact fun t bt => INST_HAS_TYPE _ _ _ _ ⟨bt,(TYPE_SUBST_Bool _).symm⟩
  · intro i v hs
    let τ := fun x => typesem (tyaof i) (tyvof v) (TYPE_SUBST tyin (Tyvar x))
    let σ := fun p : mlstring × type => tmvof v (p.1,TYPE_SUBST tyin p.2)
    refine ⟨(τ,σ),⟨?_,?_⟩,fun t ok => termsem_INST mem _ t _ _ ⟨ok,rfl⟩ i v⟩
    · intro x
      exact typesem_inhabited mem hm _ _ _ _ ⟨hs.2.2.2.1,hs.2.2.1.1,
        type_ok_TYPE_SUBST _ tyin (Tyvar x) ⟨by simp [type_ok],hsub⟩⟩
    · intro x ty ok
      change mem (tmvof v (x,TYPE_SUBST tyin ty)) (typesem (tyaof i) τ ty)
      rw [show typesem (tyaof i) τ ty = _ from (typesem_TYPE_SUBST tyin ty _ _).symm]
      exact hs.2.2.2.2 x _ (type_ok_TYPE_SUBST _ _ _ ⟨ok,hsub⟩)

/- HOL4: Theorem MK_COMB_correct:
   is_set_theory ^mem ⇒
    ∀thy h1 h2 l1 r1 l2 r2.
      (thy,h1) |= l1 === r1 ∧ (thy,h2) |= l2 === r2 ∧
      welltyped (Comb l1 l2)
      ⇒ (thy,term_union h1 h2) |= Comb l1 l2 === Comb r1 r2 -/
theorem MK_COMB_correct {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (thy : holSyntax.thy) (h1 h2 : List term) (l1 r1 l2 r2 : term),
      entails0 mem (thy, h1) (l1 === r1) ∧ entails0 mem (thy, h2) (l2 === r2) ∧
      welltyped (Comb l1 l2) →
      entails0 mem (thy, term_union h1 h2) (Comb l1 l2 === Comb r1 r2) := by
  rintro hm thy h k a b c d ⟨e,f,wt⟩
  have st := e.1.2.2
  obtain ⟨oa,ob,ba⟩ := (term_ok_equation _ a b st).1 e.2.1.1
  obtain ⟨oc,od,dc⟩ := (term_ok_equation _ c d st).1 f.2.1.1
  obtain ⟨_,_,r,tr⟩ := (WELLTYPED_CLAUSES.2.2.1 a c).1 wt
  have wt' := (WELLTYPED_CLAUSES.2.2.1 b d).2
    ⟨term_ok_welltyped _ _ ob,term_ok_welltyped _ _ od,r,by rw [ba,dc,tr]⟩
  have ok := (term_ok_equation _ (Comb a c) (Comb b d) st).2
    ⟨⟨oa,oc,wt⟩,⟨ob,od,wt'⟩,congrArg codomain ba⟩
  apply binary_inference_rule mem hm thy h k (a === b) (c === d) _
  refine ⟨Aux.PartD.eq_bool ok,ok,?_,e,f⟩
  rintro i v ⟨hs,hab,hcd⟩
  apply (Aux.PartD.equation_true hm hs ok).2
  simp only [termsem0, (Aux.PartD.equation_true hm hs e.2.1.1).1 hab,
    (Aux.PartD.equation_true hm hs f.2.1.1).1 hcd]

/- HOL4: Theorem REFL_correct:
   is_set_theory ^mem ⇒
    ∀thy t.
      theory_ok thy ∧ term_ok (sigof thy) t ⇒
      (thy,[]) |= t === t -/
theorem REFL_correct {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (thy : holSyntax.thy) (t : term),
      theory_ok thy ∧ term_ok (sigof thy) t →
      entails0 mem (thy, []) (t === t) := by
  rintro hm thy t ⟨th,ht⟩
  have ok := (term_ok_equation _ t t th.2.2).2 ⟨ht,ht,rfl⟩
  refine ⟨th,⟨ok,trivial⟩,⟨Aux.PartD.eq_bool ok,trivial⟩,trivial,?_⟩
  intro i im v hv
  exact (Aux.PartD.equation_true hm ⟨th.2.2,im.2.1,im.1,hv.1⟩ ok).2 rfl

/- HOL4: Theorem proves_sound:
   is_set_theory ^mem ⇒ ∀thyh c. thyh |- c ⇒ thyh |= c -/
theorem proves_sound {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (thyh : holSyntax.thy × List term) (c : term), proves thyh c → entails0 mem thyh c := by
  intro hm thyh c h
  induction h with
  | ABS h ty _ ih => exact ABS_correct mem hm _ _ _ _ _ _ ⟨h,ty,ih⟩
  | ASSUME th bt ok => exact ASSUME_correct mem _ _ ⟨th,bt,ok⟩
  | BETA th ty ok => exact BETA_correct mem hm _ _ _ _ ⟨th,ty,ok⟩
  | DEDUCT_ANTISYM _ _ ih jh => exact DEDUCT_ANTISYM_correct mem hm _ _ _ _ _ ⟨ih,jh⟩
  | EQ_MP _ _ ac ih jh => exact EQ_MP_correct mem hm _ _ _ _ _ _ ⟨ih,jh,ac⟩
  | INST ok _ ih => exact INST_correct mem _ hm _ _ _ ⟨ok,ih⟩
  | INST_TYPE ok _ ih => exact INST_TYPE_correct mem _ hm _ _ _ ⟨ok,ih⟩
  | MK_COMB _ _ wt ih jh => exact MK_COMB_correct mem hm _ _ _ _ _ _ _ ⟨ih,jh,wt⟩
  | REFL th ok => exact REFL_correct mem hm _ _ ⟨th,ok⟩
  | axioms th hc =>
    have hp := th.2.1 _ hc
    exact ⟨th,⟨hp.1,trivial⟩,⟨hp.2,trivial⟩,trivial,fun i im => im.2.2 _ hc⟩

end holSoundness

end
