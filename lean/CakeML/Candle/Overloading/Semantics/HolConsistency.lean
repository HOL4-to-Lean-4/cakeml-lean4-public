import CakeML.Candle.Overloading.Semantics.HolModelConservativity
open Classical
noncomputable section
namespace overloading_holConsistency
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

/- HOL4: Definition definitional_extension_def:
  definitional_extension ctxt1 ctxt2 =
    (ctxt1 extends ctxt2 /\ (!p. ~MEM (NewAxiom p) (TAKE (LENGTH ctxt1 - LENGTH ctxt2) ctxt1))) -/
def definitional_extension (a b : List update) :=
  «extends» a b ∧ ∀ p, NewAxiom p ∉ TAKE (a.length - b.length) a
/- HOL4: Definition consistent_theory_def:
  consistent_theory thy ⇔
        (thy,[]) |- (Var «x» Bool === Var «x» Bool) ∧
      ¬((thy,[]) |- (Var «x» Bool === Var «y» Bool)) -/
def consistent_theory (th : thy) :=
  let x := Var (mlit "x") overloading_holSyntax.Bool
  let y := Var (mlit "y") overloading_holSyntax.Bool
  proves (th,[]) (equation x x) ∧ ¬ proves (th,[]) (equation x y)

open setSpec overloading_holSemantics overloading_holExtension

variable {U : Type} [Nonempty U] (mem : U → U → Prop)

/- HOL4: is_set_theory ^mem ⇒
    ∀thy. theory_ok thy ∧ (∃δ γ. models δ γ thy) ⇒
      consistent_theory thy -/
theorem proves_consistent :
  is_set_theory mem → ∀ th, theory_ok th ∧ (∃ δ γ, models mem δ γ th) → consistent_theory th := by
  rintro st th ⟨ok,d,g,m⟩
  let B := overloading_holSyntax.Bool
  let x := Var (mlit "x") B
  let y := Var (mlit "y") B
  let σ : SigmaTy := K B
  have ob : type_ok (tysof th.1) B := by
    unfold B
    rw [overloading_holSyntax.Bool,type_ok]
    exact ⟨ok.2.2.2.1,trivial⟩
  have ox : term_ok th.1 x := by unfold x; rw [term_ok]; exact ob
  have oy : term_ok th.1 y := by unfold y; rw [term_ok]; exact ob
  refine ⟨proves.REFL ok ox,?_⟩
  intro p
  have h := overloading_holSoundness.proves_sound mem st _ _ p
  have a : ∀ t, tyvars (σ t) = [] := by
    intro t; change tyvars (Tyapp _ []) = []; rw [tyvars]; rfl
  have b : ∀ t, type_ok (tysof th.1) (σ t) := fun _ => ob
  have sb : TYPE_SUBSTf σ B = B := Aux.M14PartD.subB σ
  obtain ⟨v,w⟩ := overloading_holExtension.exists_valuation mem th.1 d g σ ⟨st,m.1,a,b⟩
  let v' := UPDATE (mlit "x",B) (setSpec.true mem)
    (UPDATE (mlit "y",B) (setSpec.false mem) v)
  have u : valuates_frag mem (total_fragment th.1) d v' σ := by
    intro n t ht
    unfold v' UPDATE
    split
    · next e =>
      have e' := (Prod.mk.inj e).2
      subst t
      rw [sb]
      change mem _ (ext_type_frag_builtins mem d B)
      unfold B; rw [Aux.M14PartD.extBool]
      exact (mem_boolset mem st _).mpr (.inl rfl)
    · split
      · next e =>
        have e' := (Prod.mk.inj e).2
        subst t
        rw [sb]
        change mem _ (ext_type_frag_builtins mem d B)
        unfold B; rw [Aux.M14PartD.extBool]
        exact (mem_boolset mem st _).mpr (.inr rfl)
      · exact w n t ht
  have tfrag := overloading_holSemanticsExtra.terms_of_frag_uninst_term_ok th.1 σ
  have oe : term_ok th.1 (equation x y) := h.2.1.1
  have z : termsem_ext mem d g v' σ (equation x y) = setSpec.true mem :=
    h.2.2.2.2 d g m σ a b trivial ⟨B,h.2.2.1.1,by rw [sb]; exact ⟨a (mlit "x"),ob⟩⟩ v'
      ((overloading_holSemanticsExtra.valuates_frag_builtins mem _ _ _ _).mpr u)
      (tfrag _ ⟨oe,a,b⟩) trivial trivial
  rw [overloading_holSemanticsExtra.termsem_ext_equation mem σ st _ _ d g v' x y
    ⟨total_fragment_is_fragment th.1,m.1,u,tfrag _ ⟨ox,a,b⟩,tfrag _ ⟨oy,a,b⟩,oe⟩,
    boolean_eq_true mem st] at z
  have ne : mlit "x" ≠ mlit "y" := by intro e; cases e
  apply true_neq_false mem st
  simpa [termsem_ext,termsem_ext0,x,y,termsem0,v',UPDATE,ne] using z

/- HOL4: !ty. type_ok (tysof init_ctxt) ty /\ tyvars ty = [] ==> is_builtin_type ty -/
theorem init_ctxt_builtin :
  ∀ ty, type_ok (ctxt_tysof init_ctxt) ty ∧ tyvars ty = [] → is_builtin_type ty := by
  rintro t ⟨o,k⟩
  cases t with
  | Tyvar => rw [tyvars] at k; contradiction
  | Tyapp n l =>
    rw [type_ok] at o
    have h := o.1
    change (if n = mlit "bool" then some 0 else
      if n = mlit "fun" then some 2 else none) = some l.length at h
    rw [is_builtin_type]
    split at h
    · next e => exact .inr ⟨e,(Option.some.inj h).symm⟩
    · split at h
      · next e => exact .inl ⟨e,(Option.some.inj h).symm⟩
      · contradiction

/- HOL4: !ty. ty ∈ ground_types (sigof init_ctxt) ∩ nonbuiltin_types ==> F' -/
theorem init_ctxt_no_ground :
  ∀ (F' : Prop) ty, ty ∈ INTER (ground_types (ctxt_sigof init_ctxt)) nonbuiltin_types → F' := by
  exact fun _ t h => (h.2 (init_ctxt_builtin t ⟨h.1.2,h.1.1⟩)).elim

/- HOL4: ground_types (sigof init_ctxt) ∩ nonbuiltin_types = {} -/
theorem init_ctxt_no_ground_set :
  INTER (ground_types (ctxt_sigof init_ctxt)) nonbuiltin_types = EMPTY := by
  funext t
  exact propext ⟨init_ctxt_no_ground _ t,False.elim⟩

/- HOL4: is_set_theory ^mem ⇒ ∃δ γ. models δ γ (thyof init_ctxt) -/
theorem init_ctxt_has_model :
  is_set_theory mem → ∃ δ γ, models mem δ γ (thyof init_ctxt) := by
  intro st
  refine ⟨fun _ => one mem, fun _ => empty mem,⟨fun t h => init_ctxt_no_ground _ t h,?_⟩,?_⟩
  · rintro n t ⟨⟨_,o⟩,k⟩
    rw [term_ok] at o
    obtain ⟨a,h,_,s,rfl⟩ := o
    change (if n = mlit "=" then some (Fun (Tyvar (mlit "A"))
      (Fun (Tyvar (mlit "A")) overloading_holSyntax.Bool)) else none) = some a at h
    split at h
    · next e =>
      cases Option.some.inj h
      apply False.elim
      apply k
      refine ⟨e,TYPE_SUBST s (Tyvar (mlit "A")),?_⟩
      simp only [Fun,overloading_holSyntax.Bool,TYPE_SUBST,MAP,List.map_cons,List.map_nil]
    · contradiction
  · intro p h
    change p ∈ ([] : List term) at h
    contradiction

/- HOL4: is_set_theory ^mem ⇒
  ctxt extends init_ctxt ∧ inhabited ind ∧ axioms_admissible ^mem ind ctxt ⇒
  ∃Δ Γ. models Δ Γ (thyof ctxt) -/
theorem interpretation_exists_model :
  ∀ ctxt ind, is_set_theory mem →
    «extends» ctxt init_ctxt ∧ inhabited mem ind ∧ axioms_admissible mem ind ctxt →
    ∃ Δ Γ, models mem Δ Γ (thyof ctxt) := by
  intro c ind st
  rintro ⟨e,k,a⟩
  let P := fun b => axioms_admissible mem ind b → ∃ d g, models mem d g (thyof b) ∧
    holModelConservativity.models_ConstSpec_witnesses mem d g b
  have h : P c := by
    apply extends_init_ind c init_ctxt
    refine ⟨e,?_,?_⟩
    · intro _
      obtain ⟨d,g,m⟩ := init_ctxt_has_model mem st
      refine ⟨d,g,m,?_⟩
      intro o l p n r t s h
      simp [init_ctxt] at h
    · rintro u b ⟨eb,up,ih⟩ adm
      have ab : axioms_admissible mem ind b := by
        intro l p r h
        exact adm (u::l) p r (congrArg (List.cons u) h)
      obtain ⟨d,g,m,w⟩ := ih ab
      have eu : «extends» (u :: b) init_ctxt := RTC.step _ b _ ⟨u,rfl,up⟩ eb
      have ort := extends_nil_orth _ (extends_trans _ _ _ ⟨eu,init_ctxt_extends⟩)
      exact ⟨_,_,holModelConservativity.interpretation_is_model mem ind st u b d g
        ⟨eb,k,up,adm,m,w⟩,holModelConservativity.models_ConstSpec_witnesses_model_ext
          mem u ind d g st b ⟨ort,extends_init_ctxt_terminating _ eu,
            extends_trans _ _ _ ⟨eb,init_ctxt_extends⟩,eb,k,up,m.1,w⟩⟩
  obtain ⟨d,g,m,_⟩ := h a
  exact ⟨d,g,m⟩

/- HOL4: is_set_theory ^mem ⇒
    ∀ctxt. definitional_extension ctxt init_ctxt ⇒
      consistent_theory (thyof ctxt) -/
theorem min_hol_consistent :
  is_set_theory mem → ∀ ctxt, definitional_extension ctxt init_ctxt →
    consistent_theory (thyof ctxt) := by
  rintro st c ⟨e,k⟩
  have a : ∀ p, NewAxiom p ∉ c := by
    obtain ⟨l,rfl⟩ := extends_appends _ _ e
    intro p
    simpa [TAKE,init_ctxt] using k p
  exact proves_consistent mem st _ ⟨extends_theory_ok _ _ e init_theory_ok,
    interpretation_exists_model mem c (one mem) st
      ⟨e,⟨_,(mem_one mem st _).mpr rfl⟩,min_hol_admissible_axioms mem st c ⟨e,a⟩⟩⟩

/- HOL4: is_set_theory ^mem ⇒
    ∀ctxt. definitional_extension ctxt finite_hol_ctxt ⇒
      consistent_theory (thyof ctxt) -/
theorem finite_hol_consistent :
  is_set_theory mem → ∀ ctxt, definitional_extension ctxt finite_hol_ctxt →
    consistent_theory (thyof ctxt) := by
  intro st c h
  have e := extends_trans _ _ _ ⟨h.1,finite_hol_ctxt_extends_init⟩
  exact proves_consistent mem st _ ⟨extends_theory_ok _ _ e init_theory_ok,
    interpretation_exists_model mem c (one mem) st
      ⟨e,⟨_,(mem_one mem st _).mpr rfl⟩,finite_hol_admissible_axioms mem st c h⟩⟩

/- HOL4: is_set_theory ^mem /\ is_infinite ^mem ind ⇒
    ∀ctxt. definitional_extension ctxt hol_ctxt ⇒
      consistent_theory (thyof ctxt) -/
theorem hol_consistent :
  ∀ ind, is_set_theory mem ∧ is_infinite mem ind →
    ∀ ctxt, definitional_extension ctxt hol_ctxt → consistent_theory (thyof ctxt) := by
  rintro ind ⟨st,k⟩ c h
  have e := extends_trans _ _ _ ⟨h.1,hol_ctxt_extends_init⟩
  exact proves_consistent mem st _ ⟨extends_theory_ok _ _ e init_theory_ok,
    interpretation_exists_model mem c ind st
      ⟨e,indset_inhabited mem ind k,hol_admissible_axioms mem ind ⟨st,k⟩ c h⟩⟩

end overloading_holConsistency
