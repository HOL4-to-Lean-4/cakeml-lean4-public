import CakeML.Candle.Overloading.Semantics.HolSemanticsExtra
open Classical
noncomputable section
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics
open overloading_holSemanticsExtra
namespace Aux.M14PartC
variable {U : Type} [Nonempty U] {m : U → U → Prop} {th : thy} {d : Delta U}
  {g v : valuation U} {s : SigmaTy} {a b : term} {h : List term}

def world (m : U → U → Prop) (th : thy) (d : Delta U) (g v : valuation U) (s : SigmaTy) :=
  is_set_theory m ∧ theory_ok th ∧ is_frag_interpretation m (total_fragment th.1) d g ∧
  valuates_frag m (total_fragment th.1) d v s ∧
  (∀ x, tyvars (s x) = []) ∧ (∀ x, type_ok th.1.1 (s x))

theorem worldIntro (M : is_set_theory m) (T : theory_ok th) (D : models m d g th)
    (V : valuates_frag m (total_fragment th.1) (ext_type_frag_builtins m d) v s)
    (H : ∀ x, tyvars (s x) = []) (K : ∀ x, type_ok th.1.1 (s x)) : world m th d g v s :=
  ⟨M,T,D.1,(valuates_frag_builtins m _ _ _ _).mp V,H,K⟩

theorem groundBool (W : world m th d g v s) (A : has_type a overloading_holSyntax.Bool) :
    a ∈ ground_terms_uninst th.1 s := by
  refine ⟨_,A,ground_TYPE_SUBSTf _ _ W.2.2.2.2.1,type_ok_TYPE_SUBSTf _ _ _ ⟨?_,W.2.2.2.2.2⟩⟩
  rw [overloading_holSyntax.Bool,type_ok]
  exact ⟨W.2.1.2.2.2.1,trivial⟩

theorem inFrag (W : world m th d g v s) (A : term_ok th.1 a) :
    a ∈ terms_of_frag_uninst (total_fragment th.1) s :=
  terms_of_frag_uninst_term_ok _ _ _ ⟨A,W.2.2.2.2⟩

theorem valType (W : world m th d g v s) (A : term_ok th.1 a) :
    m (termsem_ext m d g v s a) (ext_type_frag_builtins m d (TYPE_SUBSTf s (typeof a))) := by
  refine termsem_in_type_ext2 m _ _ _ _ _ _ th.1
    ⟨W.1,total_fragment_is_fragment _,W.2.2.1,inFrag W A,?_⟩
  intro x y r
  exact W.2.2.2.1 x y (term_frag_uninst_in_type_frag s _ (Var x y) () th.1
    ⟨total_fragment_is_fragment _,inFrag W (term_ok_VFREE_IN _ _ _ ⟨r,A⟩)⟩)

theorem eqTrue (W : world m th d g v s) (A : term_ok th.1 (a === b)) :
    termsem_ext m d g v s (a === b) = setSpec.true m ↔
      termsem_ext m d g v s a = termsem_ext m d g v s b := by
  obtain ⟨p,q,_⟩ := (term_ok_equation _ _ _ W.2.1.2.2).mp A
  rw [termsem_ext_equation m s W.1 th.1 (total_fragment th.1) d g v a b
    ⟨total_fragment_is_fragment _,W.2.2.1,W.2.2.2.1,inFrag W p,inFrag W q,A⟩,boolean_eq_true m W.1]

theorem entailUse (W : world m th d g v s) (D : models m d g th) (E : entails m (th,h) a)
    (H : ∀ p ∈ h, termsem_ext m d g v s p = setSpec.true m) :
    termsem_ext m d g v s a = setSpec.true m := by
  exact E.2.2.2.2 _ _ D s W.2.2.2.2.1 W.2.2.2.2.2
    ((every _ _).mpr fun b r => groundBool W ((every _ _).mp E.2.2.1.2 b r))
    (groundBool W E.2.2.1.1) v ((valuates_frag_builtins m _ _ _ _).mpr W.2.2.2.1)
    (inFrag W E.2.1.1) ((every _ _).mpr fun b r => inFrag W ((every _ _).mp E.2.1.2 b r))
    ((every _ _).mpr H)

theorem unionTruth {l r : List term} (L : hypset_ok l) (R : hypset_ok r)
    (B : EVERY (fun t => has_type t overloading_holSyntax.Bool) (term_union l r))
    (E : EVERY (fun t => termsem_ext m d g v s t = setSpec.true m) (term_union l r))
    (A : has_type a overloading_holSyntax.Bool) (p : a ∈ l ∨ a ∈ r) :
    termsem_ext m d g v s a = setSpec.true m := by
  obtain ⟨y,z,h⟩ := MEM_term_union _ _ _ ⟨L,R,p⟩
  exact (termsem_aconv m s _ _ _ _ _ ⟨h,⟨_,A⟩,⟨_,(every _ _).mp B y z⟩⟩).trans ((every _ _).mp E y z)

theorem equationType {sg : sig} (A : term_ok sg (a === b)) :
    has_type (a === b) overloading_holSyntax.Bool :=
  (welltyped_equation _ _).mp (term_ok_welltyped _ _ A)

theorem imageEntails (M : is_set_theory m) (E : entails m (th,h) a) (f : term → term)
    (ok : ∀ t, term_ok th.1 t → term_ok th.1 (f t))
    (bo : ∀ t, has_type t overloading_holSyntax.Bool → has_type (f t) overloading_holSyntax.Bool)
    (tr : ∀ d g v s, world m th d g v s → ∃ w s', world m th d g w s' ∧
      ∀ t, term_ok th.1 t → termsem_ext m d g v s (f t) = termsem_ext m d g w s' t) :
    entails m (th,term_image f h) (f a) := by
  have lift : ∀ (P : term → Prop), EVERY P h → (∀ t, P t → P (f t)) → EVERY P (term_image f h) := by
    intro P H K
    rw [every]
    intro b r
    obtain ⟨t,u,rfl⟩ := MEM_term_image_imp _ _ _ r
    exact K t ((every _ _).mp H t u)
  have B := lift _ E.2.2.1.2 bo
  refine ⟨E.1,⟨ok _ E.2.1.1,lift _ E.2.1.2 ok⟩,⟨bo _ E.2.2.1.1,B⟩,
    hypset_ok_term_image _ _ E.2.2.2.1,?_⟩
  intro d g D s p q _ _ v V _ _ H
  obtain ⟨w,r,W,T⟩ := tr d g v s (worldIntro M E.1 D V p q)
  refine (T a E.2.1.1).trans (entailUse W D E ?_)
  intro b z
  obtain ⟨y,u,k⟩ := MEM_term_image h f b ⟨z,E.2.2.2.1⟩
  exact (T b ((every _ _).mp E.2.1.2 b z)).symm.trans
    ((termsem_aconv m s _ _ _ _ _ ⟨k,⟨_,bo _ ((every _ _).mp E.2.2.1.2 b z)⟩,
      ⟨_,(every _ _).mp B _ u⟩⟩).trans ((every _ _).mp H _ u))

end Aux.M14PartC
open Aux.M14PartC
namespace overloading_holSoundness
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics

-- This theory introduces only theorems.

/- HOL4: is_set_theory ^mem ⇒
    ∀thy h1 h2 p1 p2 q.
    q has_type Bool ∧ term_ok (sigof thy) q ∧
    (∀δ γ v sigma. is_frag_interpretation (total_fragment (sigof thy)) δ γ ∧
           valuates_frag (total_fragment (sigof thy)) δ v sigma ∧
           (∀ty. tyvars (sigma ty) = []) ∧
           (∀ty. type_ok (tysof (sigof thy)) (sigma ty)) ∧
           p1 ∈ ground_terms_uninst (sigof thy) sigma ∧
           p2 ∈ ground_terms_uninst (sigof thy) sigma ∧
           termsem_ext δ γ v sigma p1 = True ∧
           termsem_ext δ γ v sigma p2 = True ⇒
           termsem_ext δ γ v sigma q = True) ∧
    (thy,h1) |= p1 ∧ (thy,h2) |= p2
    ⇒ (thy, term_union h1 h2) |= q -/
theorem binary_inference_rule {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem → ∀ th h1 h2 p1 p2 q,
    has_type q overloading_holSyntax.Bool ∧ term_ok (sigof th) q ∧
    (∀ δ γ v sigma,
      is_frag_interpretation mem (total_fragment (sigof th)) δ γ ∧
      valuates_frag mem (total_fragment (sigof th)) δ v sigma ∧
      (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (tysof (sigof th)) (sigma ty)) ∧
      p1 ∈ ground_terms_uninst (sigof th) sigma ∧ p2 ∈ ground_terms_uninst (sigof th) sigma ∧
      termsem_ext mem δ γ v sigma p1 = setSpec.true mem ∧
      termsem_ext mem δ γ v sigma p2 = setSpec.true mem →
      termsem_ext mem δ γ v sigma q = setSpec.true mem) ∧
    entails mem (th,h1) p1 ∧ entails mem (th,h2) p2 →
    entails mem (th,term_union h1 h2) q := by
  rintro m th l r a b c ⟨B,A,F,L,R⟩
  have hl := L.2.2.2.1
  have hr := R.2.2.2.1
  have H := EVERY_term_union _ _ _ ⟨L.2.2.1.2,R.2.2.1.2⟩
  refine ⟨L.1,⟨A,EVERY_term_union _ _ _ ⟨L.2.1.2,R.2.1.2⟩⟩,⟨B,H⟩,hypset_ok_term_union _ _ ⟨hl,hr⟩,?_⟩
  intro d g D s h k _ _ v V _ _ E
  have W := worldIntro m L.1 D V h k
  refine F d g v s ⟨D.1,W.2.2.2.1,h,k,groundBool W L.2.2.1.1,groundBool W R.2.2.1.1,
    entailUse W D L ?_,entailUse W D R ?_⟩
  · exact fun p z => unionTruth (m := mem) (d := d) (g := g) (v := v) (s := s) hl hr H E
      ((every _ _).mp L.2.2.1.2 p z) (.inl z)
  · exact fun p z => unionTruth (m := mem) (d := d) (g := g) (v := v) (s := s) hl hr H E
      ((every _ _).mp R.2.2.1.2 p z) (.inr z)

/- HOL4: is_set_theory ^mem ⇒
    ∀thy x ty h l r.
    ¬EXISTS (VFREE_IN (Var x ty)) h ∧ type_ok (tysof thy) ty ∧
    (thy,h) |= l === r
    ⇒ (thy,h) |= Abs (Var x ty) l === Abs (Var x ty) r -/
theorem ABS_correct {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem → ∀ th x ty h l r,
    ¬ EXISTS (VFREE_IN (Var x ty)) h ∧ type_ok (thy_tysof th) ty ∧
    entails mem (th,h) (equation l r) →
    entails mem (th,h) (equation (Abs (Var x ty) l) (Abs (Var x ty) r)) := by
  rintro m th x y l a b ⟨n,Y,L⟩
  obtain ⟨p,q,e⟩ := (term_ok_equation _ _ _ L.1.2.2).mp L.2.1.1
  have T := (term_ok_equation _ (Abs (Var x y) a) (Abs (Var x y) b) L.1.2.2).mpr
    ⟨⟨_,_,rfl,Y,p⟩,⟨_,_,rfl,Y,q⟩,by simp [typeof,e]⟩
  refine ⟨L.1,⟨T,L.2.1.2⟩,⟨equationType T,L.2.2.1.2⟩,L.2.2.2.1,?_⟩
  intro d g D s h k _ _ v V _ _ E
  have W := worldIntro m L.1 D V h k
  apply (eqTrue W T).mpr
  simp only [termsem_ext,termsem_ext0,termsem0]
  apply abstract_eq mem m
  intro z r
  have W' : world mem th d g (UPDATE (x,y) z v) s := by
    refine ⟨m,L.1,D.1,?_,h,k⟩
    intro u t j
    unfold UPDATE
    split
    · rename_i e; cases e; exact r
    · exact W.2.2.2.1 _ _ j
  refine ⟨valType W' p,valType W' q,(eqTrue W' L.2.1.1).mp (entailUse W' D L ?_)⟩
  intro t u
  refine (termsem_frees mem s _ _ t _ _ ⟨⟨_,(every _ _).mp L.2.2.1.2 t u⟩,?_⟩).trans ((every _ _).mp E t u)
  intro i j o
  apply if_neg
  intro a
  cases a
  apply n
  suffices ∀ l, t ∈ l → EXISTS (VFREE_IN (Var x y)) l from this l u
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    intro r
    rcases List.mem_cons.mp r with rfl|r
    · exact .inl o
    · exact .inr (ih r)

/- HOL4: ∀thy p.
      theory_ok thy ∧ p has_type Bool ∧ term_ok (sigof thy) p
      ⇒ (thy,[p]) |= p -/
theorem ASSUME_correct {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ th p,
    theory_ok th ∧ has_type p overloading_holSyntax.Bool ∧ term_ok (sigof th) p → entails mem (th,[p]) p := by
  rintro th p ⟨t,a,b⟩
  refine ⟨t,⟨b,b,trivial⟩,⟨a,a,trivial⟩,hypset_ok_sing _,?_⟩
  intro d g D s h k _ _ v V _ _ E
  exact E.1

/- HOL4: is_set_theory ^mem ⇒
    ∀thy x ty t.
      theory_ok thy ∧ type_ok (tysof thy) ty ∧ term_ok (sigof thy) t ⇒
      (thy,[]) |= Comb (Abs (Var x ty) t) (Var x ty) === t -/
theorem BETA_correct {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem → ∀ th x ty t,
    theory_ok th ∧ type_ok (thy_tysof th) ty ∧ term_ok (sigof th) t →
    entails mem (th,[]) (equation (Comb (Abs (Var x ty) t) (Var x ty)) t) := by
  rintro m th x y t ⟨T,Y,A⟩
  have w := (WELLTYPED _).mp (term_ok_welltyped _ _ A)
  have ct : has_type (Comb (Abs (Var x y) t) (Var x y)) (typeof t) := .comb (.abs w) .var
  have e := (term_ok_equation _ (Comb (Abs (Var x y) t) (Var x y)) t T.2.2).mpr
    ⟨⟨⟨x,y,rfl,Y,A⟩,Y,_,ct⟩,A,(WELLTYPED_LEMMA _ _ ct).symm⟩
  refine ⟨T,⟨e,trivial⟩,⟨equationType e,trivial⟩,hypset_ok_nil,?_⟩
  intro d g D s h k _ _ v V _ _ _
  have W := worldIntro m T D V h k
  apply (eqTrue W e).mpr
  simp only [termsem_ext,termsem_ext0,termsem0]
  rw [apply_abstract mem m]
  · rw [show UPDATE (x,y) (v (x,y)) v = v by funext p; unfold UPDATE; split <;> simp_all only]
  · refine ⟨valType W (a := Var x y) Y,?_⟩
    rw [show UPDATE (x,y) (v (x,y)) v = v by funext p; unfold UPDATE; split <;> simp_all only]
    exact valType W A

/- HOL4: is_set_theory ^mem ⇒
    ∀thy h1 p1 h2 p2.
      (thy,h1) |= p1 ∧ (thy,h2) |= p2 ⇒
      (thy,
       term_union (term_remove p2 h1)
                  (term_remove p1 h2))
      |= p1 === p2 -/
theorem DEDUCT_ANTISYM_correct {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem → ∀ th h1 p1 h2 p2,
    entails mem (th,h1) p1 ∧ entails mem (th,h2) p2 →
    entails mem (th,term_union (term_remove p2 h1) (term_remove p1 h2)) (equation p1 p2) := by
  rintro m th l a r b ⟨L,R⟩
  have T := (term_ok_equation _ a b L.1.2.2).mpr ⟨L.2.1.1,R.2.1.1,
    (WELLTYPED_LEMMA _ _ R.2.2.1.1).trans (WELLTYPED_LEMMA _ _ L.2.2.1.1).symm⟩
  have hl := hypset_ok_term_remove _ L.2.2.2.1 b
  have hr := hypset_ok_term_remove _ R.2.2.2.1 a
  have B := EVERY_term_union _ _ _ ⟨EVERY_term_remove _ _ b L.2.2.1.2,EVERY_term_remove _ _ a R.2.2.1.2⟩
  refine ⟨L.1,⟨T,EVERY_term_union _ _ _ ⟨EVERY_term_remove _ _ b L.2.1.2,EVERY_term_remove _ _ a R.2.1.2⟩⟩,
    ⟨equationType T,B⟩,hypset_ok_term_union _ _ ⟨hl,hr⟩,?_⟩
  intro d g D s h k _ _ v V _ _ E
  have W := worldIntro m L.1 D V h k
  apply (eqTrue W T).mpr
  let F := termsem_ext mem d g v s
  have val : ∀ t, term_ok th.1 t → has_type t overloading_holSyntax.Bool → F t = setSpec.true mem ∨ F t = one mem := by
    intro t u w
    have z := valType W u
    rw [WELLTYPED_LEMMA _ _ w] at z
    apply (mem_two mem m _).mp
    simpa [overloading_holSyntax.Bool,TYPE_SUBSTf,ext_type_frag_builtins,ext_type_frag_builtins0] using z
  have U' := fun t w r => unionTruth (m := mem) (d := d) (g := g) (v := v) (s := s) (a := t) hl hr B E w r
  have get : ∀ l a b, entails mem (th,l) a → has_type b overloading_holSyntax.Bool →
      (∀ t ∈ term_remove b l, has_type t overloading_holSyntax.Bool → F t = setSpec.true mem) →
      F b = setSpec.true mem → F a = setSpec.true mem := by
    intro l a b A w j o
    apply entailUse W D A
    intro t u
    have z := (every _ _).mp A.2.2.1.2 t u
    by_cases e : ACONV b t
    · exact (termsem_aconv mem s _ _ _ _ _ ⟨e,⟨_,w⟩,⟨_,z⟩⟩).symm.trans o
    · exact j t (MEM_term_remove _ _ _ ⟨u,e,A.2.2.2.1⟩) z
  rcases val a L.2.1.1 L.2.2.1.1 with i|i
  · exact i.trans (get _ _ _ R L.2.2.1.1 (fun t z w => U' t w (.inr z)) i).symm
  rcases val b R.2.1.1 R.2.2.1.1 with j|j
  · exact (get _ _ _ L R.2.2.1.1 (fun t z w => U' t w (.inl z)) j).trans j.symm
  · exact i.trans j.symm

/- HOL4: is_set_theory ^mem ⇒
    ∀thy h1 h2 p q p'.
      (thy,h1) |= p === q ∧ (thy,h2) |= p' ∧ ACONV p p' ⇒
      (thy,term_union h1 h2) |= q -/
theorem EQ_MP_correct {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem → ∀ th h1 h2 p q p',
    entails mem (th,h1) (equation p q) ∧ entails mem (th,h2) p' ∧ ACONV p p' →
    entails mem (th,term_union h1 h2) q := by
  rintro m th l r a b a' ⟨L,R,H⟩
  obtain ⟨p,q,e⟩ := (term_ok_equation _ _ _ L.1.2.2).mp L.2.1.1
  have bo : typeof b = overloading_holSyntax.Bool :=
    e.trans ((ACONV_TYPE _ _ H ⟨term_ok_welltyped _ _ p,⟨_,R.2.2.1.1⟩⟩).trans
      (WELLTYPED_LEMMA _ _ R.2.2.1.1))
  have hb := (WELLTYPED _).mp (term_ok_welltyped _ _ q)
  rw [bo] at hb
  refine binary_inference_rule mem m _ _ _ _ _ _ ⟨hb,q,?_,L,R⟩
  rintro d g v s ⟨D,V,h,k,_,_,u,z⟩
  have W : world mem th d g v s := ⟨m,L.1,D,V,h,k⟩
  exact ((eqTrue W L.2.1.1).mp u).symm.trans
    ((termsem_aconv mem s _ _ _ _ _ ⟨H,term_ok_welltyped _ _ p,⟨_,R.2.2.1.1⟩⟩).trans z)

/- HOL4: is_set_theory ^mem ⇒
    ∀thy h c.
      (∀s s'. MEM (s',s) ilist ⇒
              ∃x ty. (s = Var x ty) ∧ s' has_type ty ∧ term_ok (sigof thy) s') ∧
      (thy, h) |= c
    ⇒ (thy, term_image (VSUBST ilist) h) |= VSUBST ilist c -/
theorem INST_correct {U : Type} [Nonempty U] (mem : U → U → Prop) (ilist : List (term × term)) : is_set_theory mem → ∀ th h c,
    (∀ s s', (s',s) ∈ ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty ∧ term_ok (sigof th) s') ∧
    entails mem (th,h) c → entails mem (th,term_image (VSUBST ilist) h) (VSUBST ilist c) := by
  rintro m th h c ⟨k,E⟩
  have K := fun a b r => (show ∃ x t, a = Var x t ∧ has_type b t from by
    obtain ⟨x,t,e,w,_⟩ := k a b r
    exact ⟨x,t,e,w⟩)
  refine imageEntails m E _ (fun t w => term_ok_VSUBST _ _ _ ⟨w,k⟩)
    (fun t w => VSUBST_HAS_TYPE _ _ _ ⟨w,K⟩) ?_
  intro d g v s W
  refine ⟨misc.UPDATE_LIST v (MAP (fun p : term × term => (dest_var p.2,termsem_ext mem d g v s p.1)) (REVERSE ilist)),s,
    ⟨m,E.1,W.2.2.1,?_,W.2.2.2.2⟩,fun t w => termsem_VSUBST mem _ _ ⟨term_ok_welltyped _ _ w,K⟩
      (ext_type_frag_builtins mem d) (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) v s⟩
  clear K
  induction ilist with
  | nil => exact W.2.2.2.1
  | cons p l ih =>
    obtain ⟨b,a⟩ := p
    obtain ⟨x,t,rfl,w,u⟩ := k a b (.head _)
    specialize ih (fun _ _ r => k _ _ (.tail _ r))
    intro y z r
    simp only [REVERSE,MAP,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      misc.UPDATE_LIST,FOLDL,List.foldl_append,List.foldl_cons,List.foldl_nil,C,UNCURRY,dest_var,UPDATE]
    split
    · rename_i e
      cases e
      have h := valType W u
      rw [WELLTYPED_LEMMA _ _ w] at h
      exact h
    · exact ih y z r

/- HOL4: is_set_theory ^mem ⇒
    ∀thy h c.
      EVERY (type_ok (tysof thy)) (MAP FST tyin) ∧
      (thy, h) |= c
    ⇒ (thy, term_image (INST tyin) h) |= INST tyin c -/
theorem INST_TYPE_correct {U : Type} [Nonempty U] (mem : U → U → Prop) (tyin : List (type × type)) : is_set_theory mem → ∀ th h c,
    EVERY (type_ok (thy_tysof th)) (MAP Prod.fst tyin) ∧ entails mem (th,h) c →
    entails mem (th,term_image (INST tyin) h) (INST tyin c) := by
  rintro m th h c ⟨k,E⟩
  refine imageEntails m E _ (fun t w => term_ok_INST _ _ _ ⟨w,k⟩)
    (fun t w => INST_HAS_TYPE t _ _ _ ⟨w,by simp [overloading_holSyntax.Bool,TYPE_SUBST]⟩) ?_
  intro d g v s W
  refine ⟨fun (x,t) => v (x,TYPE_SUBST tyin t),fun x => TYPE_SUBSTf s (REV_ASSOCD (Tyvar x) tyin (Tyvar x)),
    ⟨m,E.1,W.2.2.1,?_,fun x => ground_TYPE_SUBSTf _ _ W.2.2.2.2.1,?_⟩,?_⟩
  · intro x t z
    have e := TYPE_SUBSTf_TYPE_SUBST_compose t s tyin
    rw [← e] at z ⊢
    exact W.2.2.2.1 _ _ z
  · intro x
    apply type_ok_TYPE_SUBSTf
    refine ⟨?_,W.2.2.2.2.2⟩
    simpa only [TYPE_SUBST] using type_ok_TYPE_SUBST th.1.1 tyin (Tyvar x) ⟨by simp [type_ok],k⟩
  · exact fun t w => termsem_INST mem _ _ _ _ _ _ w _

/- HOL4: is_set_theory ^mem ⇒
    ∀thy h1 h2 l1 r1 l2 r2.
      (thy,h1) |= l1 === r1 ∧ (thy,h2) |= l2 === r2 ∧
      welltyped (Comb l1 l2)
      ⇒ (thy,term_union h1 h2) |= Comb l1 l2 === Comb r1 r2 -/
theorem MK_COMB_correct {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem → ∀ th h1 h2 l1 r1 l2 r2,
    entails mem (th,h1) (equation l1 r1) ∧ entails mem (th,h2) (equation l2 r2) ∧
    welltyped (Comb l1 l2) →
    entails mem (th,term_union h1 h2) (equation (Comb l1 l2) (Comb r1 r2)) := by
  rintro m th l r a b x y ⟨L,R,w⟩
  obtain ⟨p,q,e⟩ := (term_ok_equation _ _ _ L.1.2.2).mp L.2.1.1
  obtain ⟨u,z,f⟩ := (term_ok_equation _ _ _ R.1.2.2).mp R.2.1.1
  have w' := (WELLTYPED_CLAUSES.2.2.1 b y).mpr ⟨term_ok_welltyped _ _ q,term_ok_welltyped _ _ z,
    by rw [e,f]; exact ((WELLTYPED_CLAUSES.2.2.1 _ _).mp w).2.2⟩
  have T := (term_ok_equation _ (Comb a x) (Comb b y) L.1.2.2).mpr
    ⟨⟨p,u,w⟩,⟨q,z,w'⟩,by simp [typeof,e]⟩
  refine binary_inference_rule mem m _ _ _ _ _ _ ⟨equationType T,T,?_,L,R⟩
  rintro d g v s ⟨D,V,h,k,_,_,A,B⟩
  have W : world mem th d g v s := ⟨m,L.1,D,V,h,k⟩
  apply (eqTrue W T).mpr
  have h' := congr (congrArg (setSpec.apply mem) ((eqTrue W L.2.1.1).mp A)) ((eqTrue W R.2.1.1).mp B)
  exact h'

/- HOL4: is_set_theory ^mem ⇒
    ∀thy t.
      theory_ok thy ∧ term_ok (sigof thy) t ⇒
      (thy,[]) |= t === t -/
theorem REFL_correct {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem → ∀ th t,
    theory_ok th ∧ term_ok (sigof th) t → entails mem (th,[]) (equation t t) := by
  rintro m th t ⟨T,A⟩
  have e := (term_ok_equation _ t t T.2.2).mpr ⟨A,A,rfl⟩
  refine ⟨T,⟨e,trivial⟩,⟨equationType e,trivial⟩,hypset_ok_nil,?_⟩
  intro d g D s h k _ _ v V _ _ _
  exact (eqTrue (worldIntro m T D V h k) e).mpr rfl

/- HOL4: is_set_theory ^mem ⇒ ∀thyh c. thyh |- c ⇒ thyh |= c -/
theorem proves_sound {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ thyh c, proves thyh c → entails mem thyh c := by
  intro m p c h
  induction h with
  | ABS a b _ i => exact ABS_correct mem m _ _ _ _ _ _ ⟨a,b,i⟩
  | ASSUME t a b => exact ASSUME_correct mem _ _ ⟨t,a,b⟩
  | BETA t a b => exact BETA_correct mem m _ _ _ _ ⟨t,a,b⟩
  | DEDUCT_ANTISYM _ _ i j => exact DEDUCT_ANTISYM_correct mem m _ _ _ _ _ ⟨i,j⟩
  | EQ_MP _ _ a i j => exact EQ_MP_correct mem m _ _ _ _ _ _ ⟨i,j,a⟩
  | INST a _ i => exact INST_correct mem _ m _ _ _ ⟨a,i⟩
  | INST_TYPE a _ i => exact INST_TYPE_correct mem _ m _ _ _ ⟨a,i⟩
  | MK_COMB _ _ a i j => exact MK_COMB_correct mem m _ _ _ _ _ _ _ ⟨i,j,a⟩
  | REFL t a => exact REFL_correct mem m _ _ ⟨t,a⟩
  | axioms t a =>
    have k := t.2.1 _ a
    exact ⟨t,⟨k.1,trivial⟩,⟨k.2,trivial⟩,hypset_ok_nil,fun _ _ D => D.2 _ a⟩

end overloading_holSoundness
