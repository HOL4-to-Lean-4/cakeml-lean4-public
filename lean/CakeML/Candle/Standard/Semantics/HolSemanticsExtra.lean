/-
  Translation of CakeML `candle/standard/semantics/holSemanticsExtraScript.sml` (milestone 2).
  Everything of HOL4 theory `holSemanticsExtra` is in namespace `holSemanticsExtra`.
  Ancestors: holSyntaxLib holSyntax holSyntaxExtra holSemantics setSpec.
  The only definition of the script is `equal_on`.
-/
import CakeML.Candle.Standard.Semantics.HolSemantics
import CakeML.Aux.PartB.Helpers
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace holSemanticsExtra
open Aux.PartB
open HOL mlstring holSyntaxLib holSyntax holSemantics

/- HOL4: Theorem is_std_interpretation_is_type:
   is_std_interpretation i ⇒ is_std_type_assignment (FST i) -/
theorem is_std_interpretation_is_type {U : Type} [Nonempty U] (mem : U → U → Prop)
    (i : interpretation U) :
    is_std_interpretation0 mem i → is_std_type_assignment0 mem (tyaof i) := by
  exact fun h => h.1

/- HOL4: Theorem typesem_inhabited:
   is_set_theory ^mem ⇒
    ∀tyenv δ τ ty.
    is_type_valuation τ ∧
    is_type_assignment tyenv δ ∧
    type_ok tyenv ty
    ⇒
    inhabited (typesem δ τ ty) -/
theorem typesem_inhabited {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (tyenv : tysig) (δ : tyass U) (τ : tyval U) (ty : type),
      is_type_valuation0 mem τ ∧
      is_type_assignment0 mem tyenv δ ∧
      type_ok tyenv ty →
      holSemantics.inhabited mem (typesem δ τ ty) := by
  intro _ tys δ τ ty ⟨hv, ha, hok⟩
  induction ty using typeInd with
  | v x => simpa only [typesem] using hv x
  | a n ts ih =>
    rw [type_ok] at hok
    obtain ⟨hd, he⟩ := lookupFacts hok.1
    rw [typesem]
    apply ha n hd
    refine ⟨by simp [LENGTH, MAP, he], (every _).2 ?_⟩
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact ih t ht ((every _).1 hok.2 t ht)

/- HOL4: Theorem typesem_Fun:
   ∀δ τ dom rng.
    is_std_type_assignment δ ⇒
    typesem δ τ (Fun dom rng) =
    Funspace (typesem δ τ dom) (typesem δ τ rng) -/
theorem typesem_Fun {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (δ : tyass U) (τ : tyval U) (dom rng : type),
      is_std_type_assignment0 mem δ →
      typesem δ τ (Fun dom rng) =
        setSpec.funspace mem (typesem δ τ dom) (typesem δ τ rng) := by
  intro δ τ d r h
  simpa only [Fun, typesem, MAP, List.map_cons, List.map_nil] using h.1 (typesem δ τ d) (typesem δ τ r)

/- HOL4: Theorem typesem_Bool:
   ∀δ τ.
    is_std_type_assignment δ ⇒
    typesem δ τ Bool = boolset -/
theorem typesem_Bool {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (δ : tyass U) (τ : tyval U),
      is_std_type_assignment0 mem δ →
      typesem δ τ holSyntax.Bool = setSpec.two mem := by
  intro δ τ h
  simpa only [holSyntax.Bool, typesem, MAP, List.map_nil] using h.2

/- HOL4: Theorem typesem_TYPE_SUBST:
   ∀tyin ty δ τ.
      typesem δ τ (TYPE_SUBST tyin ty) =
      typesem δ (λx. typesem δ τ (TYPE_SUBST tyin (Tyvar x))) ty -/
theorem typesem_TYPE_SUBST {α : Type} :
    ∀ (tyin : List (type × type)) (ty : type) (δ : tyass α) (τ : tyval α),
      typesem δ τ (TYPE_SUBST tyin ty) =
        typesem δ (fun x => typesem δ τ (TYPE_SUBST tyin (Tyvar x))) ty := by
  intro s t δ τ
  induction t using typeInd with
  | v x => symm; apply typesem.eq_1
  | a n ts ih =>
    rw [TYPE_SUBST.eq_2, typesem.eq_2, typesem.eq_2]
    simp only [MAP, List.map_map]
    exact congrArg (δ n) (List.map_congr_left ih)

/- HOL4: Theorem typesem_tyvars:
   ∀δ τ ty τ'.
    (∀x. MEM x (tyvars ty) ⇒ τ' x = τ x) ⇒
    typesem δ τ' ty = typesem δ τ ty -/
theorem typesem_tyvars {α : Type} :
    ∀ (δ : tyass α) (τ : tyval α) (ty : type) (τ' : tyval α),
      (∀ x, MEM x (tyvars ty) → τ' x = τ x) →
      typesem δ τ' ty = typesem δ τ ty := by
  intro δ τ t τ' h
  induction t using typeInd with
  | v x => simpa only [typesem] using h x (by simp [tyvars, MEM])
  | a n ts ih =>
    simp only [typesem]
    exact congrArg (δ n) (List.map_congr_left fun t ht => ih t ht fun x hx => h x (argVars ht hx n))

/- HOL4: Theorem typesem_consts:
   ∀δ τ ty δ'.
    (∀name args. (Tyapp name args) subtype ty ⇒
      δ' name = δ name ∨
      ∃vars. args = MAP Tyvar vars ∧
             δ' name (MAP τ vars) = δ name (MAP τ vars))
    ⇒ typesem δ' τ ty = typesem δ τ ty -/
theorem typesem_consts {α : Type} :
    ∀ (δ : tyass α) (τ : tyval α) (ty : type) (δ' : tyass α),
      (∀ (name : mlstring) (args : List type), holSyntaxExtra.subtype (Tyapp name args) ty →
        δ' name = δ name ∨
        ∃ vars : List mlstring, args = MAP Tyvar vars ∧
          δ' name (MAP τ vars) = δ name (MAP τ vars)) →
      typesem δ' τ ty = typesem δ τ ty := by
  intro δ τ t δ' h
  induction t using typeInd with
  | v x => simp [typesem]
  | a n ts ih =>
    have hm := List.map_congr_left fun t (ht : t ∈ ts) => ih t ht fun k args hs =>
      h k args ((holSyntaxExtra.subtype_Tyapp _ _ _).2 (.inr ⟨t, hs, ht⟩))
    simp only [typesem, MAP, hm]
    rcases h n ts (.refl _) with eq | ⟨vs, rfl, eq⟩
    · rw [eq]
    · simpa only [MAP, List.map_map, Function.comp_def, typesem] using eq

/- HOL4: Theorem termsem_typesem:
   is_set_theory ^mem ⇒
    ∀sig i tm v δ τ tmenv.
      δ = FST i ∧ τ = FST v ∧
      is_valuation (tysof sig) δ v ∧
      is_interpretation sig i ∧
      is_std_type_assignment δ ∧
      term_ok sig tm ∧ tmenv = tmsof sig
      ⇒
      termsem tmenv i v tm <: typesem δ τ (typeof tm) -/
theorem termsem_typesem {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (sg : sig) (i : interpretation U) (tm : term) (v : valuation U) (δ : tyass U) (τ : tyval U)
      (tmenv : tmsig),
      δ = tyaof i ∧ τ = tyvof v ∧
      is_valuation0 mem (tysof sg) δ v ∧
      is_interpretation0 mem sg i ∧
      is_std_type_assignment0 mem δ ∧
      term_ok sg tm ∧ tmenv = tmsof sg →
      mem (termsem0 mem tmenv i v tm) (typesem δ τ (typeof tm)) := by
  rintro hs sg i tm v _ _ _ ⟨rfl, rfl, hv, hi, std, ok, rfl⟩
  induction tm generalizing v with
  | Var x ty => exact hv.2 x ty ok
  | Const n ty =>
    obtain ⟨base, hl, ht, s, rfl⟩ := ok
    let f : tyval U := typesem i.1 v.1 ∘ TYPE_SUBST s ∘ Tyvar
    let τ : tyval U := fun x => if x ∈ tyvars base then f x else v.1 x
    have he (x) (hx : x ∈ tyvars base) : τ x = f x := if_pos hx
    have hτ : is_type_valuation0 mem τ := by
      intro x
      unfold τ
      split
      · apply typesem_inhabited mem hs sg.1 _ _ _ ⟨hv.1, hi.1, ?_⟩
        exact holSyntaxExtra.type_ok_TYPE_SUBST_imp _ _ _ ht x (by assumption)
      · exact hv.1 x
    obtain ⟨hd, heq⟩ := lookupFacts hl
    have hh := hi.2 n hd
    dsimp only at hh
    rw [heq] at hh
    have hh' := hh τ hτ
    have hm := List.map_congr_left fun x hx => he x (sortedMem hx)
    rw [show MAP τ (MAP implode (STRING_SORT (MAP explode (tyvars base)))) = _ from hm,
      typesem_tyvars _ f _ τ he] at hh'
    rw [termsem0.eq_2, typeof, instanceSpec _ _ _ _ _ hl, typesem_TYPE_SUBST]
    exact hh'
  | Comb s t ihs iht =>
    obtain ⟨sw, tw, ⟨r, hf⟩⟩ := (holSyntaxExtra.WELLTYPED_CLAUSES.2.2.1 s t).1 ok.2.2
    have h := ihs v hv ok.1
    rw [hf, typesem_Fun mem _ _ _ _ std] at h
    simp only [termsem0, typeof, hf, codomain]
    exact setSpec.apply_in_rng mem hs _ _ _ _ ⟨iht v hv ok.2.1, h⟩
  | Abs b t _ ih =>
    obtain ⟨x, ty, rfl, _, ht⟩ := ok
    simp only [termsem0, typeof, typesem_Fun mem _ _ _ _ std]
    apply setSpec.abstract_in_funspace mem hs
    intro m hm
    apply ih _ _ ht
    refine ⟨hv.1, ?_⟩
    intro y a ha
    change mem (UPDATE (x,ty) m v.2 (y,a)) _
    unfold UPDATE
    split
    · rename_i e
      cases e
      exact hm
    · exact hv.2 y a ha

/- HOL4: Theorem termsem_typesem_matchable:
   is_set_theory ^mem ⇒
     ∀sig i tm v δ τ tmenv ty.
       δ = tyaof i ∧ τ = tyvof v ∧ is_valuation (tysof sig) δ v ∧
       is_interpretation sig i ∧ is_std_type_assignment δ ∧
       term_ok sig tm ∧ tmenv = tmsof sig ∧
       ty = typesem δ τ (typeof tm) ⇒
       termsem tmenv i v tm <: ty -/
theorem termsem_typesem_matchable {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (sg : sig) (i : interpretation U) (tm : term) (v : valuation U) (δ : tyass U) (τ : tyval U)
      (tmenv : tmsig) (ty : U),
      δ = tyaof i ∧ τ = tyvof v ∧ is_valuation0 mem (tysof sg) δ v ∧
      is_interpretation0 mem sg i ∧ is_std_type_assignment0 mem δ ∧
      term_ok sg tm ∧ tmenv = tmsof sg ∧
      ty = typesem δ τ (typeof tm) →
      mem (termsem0 mem tmenv i v tm) ty := by
  rintro hs sg i tm v δ τ env _ ⟨hd, ht, hv, hi, hstd, hok, he, rfl⟩
  exact termsem_typesem mem hs sg i tm v δ τ env ⟨hd, ht, hv, hi, hstd, hok, he⟩

/- HOL4: Theorem termsem_consts:
   ∀tmsig i v tm i'.
      welltyped tm ∧
      (∀name ty. VFREE_IN (Const name ty) tm ⇒
                 instance tmsig i' name ty (tyvof v) =
                 instance tmsig i name ty (tyvof v)) ∧
      (∀t. t subterm tm ⇒
         typesem (tyaof i') (tyvof v) (typeof t) =
         typesem (tyaof i ) (tyvof v) (typeof t))
      ⇒
      termsem tmsig i' v tm = termsem tmsig i v tm -/
theorem termsem_consts {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (tms : tmsig) (i : interpretation U) (v : valuation U) (tm : term) (i' : interpretation U),
      welltyped tm ∧
      (∀ (name : mlstring) (ty : type), VFREE_IN (Const name ty) tm →
        holSemantics.instance tms i' name ty (tyvof v) =
          holSemantics.instance tms i name ty (tyvof v)) ∧
      (∀ t, holSyntaxExtra.subterm t tm →
        typesem (tyaof i') (tyvof v) (typeof t) =
          typesem (tyaof i) (tyvof v) (typeof t)) →
      termsem0 mem tms i' v tm = termsem0 mem tms i v tm := by
  intro env i v t j
  induction t generalizing v with
  | Var => intro; rfl
  | Const n ty => intro h; exact h.2.1 n ty rfl
  | Comb s t ihs iht =>
    rintro ⟨hw, hc, ht⟩
    simp only [termsem0]
    rw [ihs v ⟨(wtComb hw).1, fun n ty h => hc n ty (.inl h), fun a h =>
      ht a ((holSyntaxExtra.subterm_Comb _ _ _).2 (.inr (.inl h)))⟩]
    rw [iht v ⟨(wtComb hw).2, fun n ty h => hc n ty (.inr h), fun a h =>
      ht a ((holSyntaxExtra.subterm_Comb _ _ _).2 (.inr (.inr h)))⟩]
  | Abs b t _ ih =>
    rintro ⟨hw, hc, ht⟩
    obtain ⟨x, ty, rfl, wt⟩ := wtAbs hw
    have body := fun a h => ht a ((holSyntaxExtra.subterm_Abs _ _ _).2 (.inr (.inl h)))
    have binder := ht (Var x ty) ((holSyntaxExtra.subterm_Abs _ _ _).2 (.inr (.inr (.refl _))))
    simp only [typeof] at binder
    simp only [termsem0, binder, body t (.refl _)]
    congr 1
    funext m
    apply ih
    exact ⟨wt, fun n a h => hc n a ⟨term.noConfusion, h⟩, body⟩

/- HOL4: Theorem termsem_Equal:
   is_set_theory ^mem ⇒
    ∀Γ i v ty.
      is_structure Γ i v ∧ type_ok (tysof Γ) ty ⇒
      termsem (tmsof Γ) i v (Equal ty) = ^Equalsem [typesem (FST i) (FST v) ty]
   (`^Equalsem` is the function of the `«=»` clause of `is_std_interpretation_def`; HOL4 stores:
    termsem (tmsof Γ) i v (Equal ty) =
    (λl. Abstract (HD l) (Funspace (HD l) boolset) (λx. Abstract (HD l) boolset (λy. Boolean (x = y))))
      [typesem (tyaof i) (tyvof v) ty]) -/
theorem termsem_Equal {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (Γ : sig) (i : interpretation U) (v : valuation U) (ty : type),
      is_structure0 mem Γ i v ∧ type_ok (tysof Γ) ty →
      termsem0 mem (tmsof Γ) i v (holSyntax.Equal ty) =
        (fun l : List U => setSpec.abstract mem (HD l) (setSpec.funspace mem (HD l) (setSpec.two mem))
          (fun x => setSpec.abstract mem (HD l) (setSpec.two mem) (fun y => setSpec.boolean mem (x = y))))
          [typesem (tyaof i) (tyvof v) ty] := by
  rintro hs sg i v ty ⟨h, ok⟩
  let A := mlit "A"
  let base := Fun (Tyvar A) (Fun (Tyvar A) holSyntax.Bool)
  let sub := [(ty, Tyvar A)]
  have hty : TYPE_SUBST sub base = Fun ty (Fun ty holSyntax.Bool) := by
    simp [base, Fun, holSyntax.Bool, TYPE_SUBST, sub, REV_ASSOCD, MAP]
  have hv := typesem_inhabited mem hs sg.1 i.1 v.1 ty ⟨h.2.2.2.1, h.2.2.1.1, ok⟩
  have eqn := instanceSpec (tmsof sg) i (mlit "=") base sub h.1.2.2 v.1
  rw [hty] at eqn
  have vars : tyvars base = [A] := by
    simp [base, Fun, holSyntax.Bool, tyvars, FOLDR, LIST_UNION, LIST_INSERT, MEM]
  rw [vars] at eqn
  have sorted : MAP implode (STRING_SORT (MAP explode [A])) = [A] := by
    have hx : implode (explode A) ∈ [A] := sortedMem (xs := [A]) (by
      simp [MAP, STRING_SORT, FOLDR, INORDER_INSERT, FILTER, APPEND])
    simpa [MAP, STRING_SORT, FOLDR, INORDER_INSERT, FILTER, APPEND] using hx
  rw [sorted] at eqn
  simp only [MAP, List.map_cons, List.map_nil, Function.comp_apply, TYPE_SUBST, sub, REV_ASSOCD] at eqn
  exact eqn.trans (h.2.1.2 (fun _ => typesem i.1 v.1 ty) (fun _ => hv))

/- HOL4: Theorem termsem_equation:
   is_set_theory ^mem ⇒
    ∀sig i v s t tmenv.
    is_structure sig i v ∧
    term_ok sig (s === t) ∧
    tmenv = tmsof sig
    ⇒ termsem tmenv i v (s === t) = Boolean (termsem tmenv i v s = termsem tmenv i v t) -/
theorem termsem_equation {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (sg : sig) (i : interpretation U) (v : valuation U) (s t : term) (tmenv : tmsig),
      is_structure0 mem sg i v ∧
      term_ok sg (s === t) ∧
      tmenv = tmsof sg →
      termsem0 mem tmenv i v (s === t) =
        setSpec.boolean mem (termsem0 mem tmenv i v s = termsem0 mem tmenv i v t) := by
  rintro hs sg i v s t _ ⟨hh, hok, rfl⟩
  obtain ⟨hso, hto, he⟩ := (holSyntaxExtra.term_ok_equation sg s t hh.1).1 hok
  have sm := termsem_typesem mem hs sg i s v _ _ _ ⟨rfl, rfl, hh.2.2.2, hh.2.2.1, hh.2.1.1, hso, rfl⟩
  have tm := termsem_typesem mem hs sg i t v _ _ _ ⟨rfl, rfl, hh.2.2.2, hh.2.2.1, hh.2.1.1, hto, rfl⟩
  rw [he] at tm
  have eqn := termsem_Equal mem hs sg i v (typeof s) ⟨hh, holSyntaxExtra.term_ok_type_ok _ _ ⟨hh.1, hso⟩⟩
  unfold equation
  rw [termsem0.eq_3, termsem0.eq_3, eqn]
  dsimp only [HD]
  rw [setSpec.apply_abstract mem hs _ _ _ _ ⟨sm, setSpec.abstract_in_funspace mem hs _ _ _
    (fun y _ => setSpec.boolean_in_boolset mem hs _)⟩]
  exact setSpec.apply_abstract mem hs _ _ _ _ ⟨tm, setSpec.boolean_in_boolset mem hs _⟩

/- HOL4: Theorem termsem_raconv:
   ∀env tp. RACONV env tp ⇒
      ∀Γ i v1 v2.
        (FST v1 = FST v2) ∧
        (∀x1 ty1 x2 ty2.
          ALPHAVARS env (Var x1 ty1,Var x2 ty2) ⇒
            (termsem Γ i v1 (Var x1 ty1) =
             termsem Γ i v2 (Var x2 ty2))) ∧
        EVERY (λ(x,y). welltyped x ∧ welltyped y ∧ typeof x = typeof y) env ∧
        welltyped (FST tp) ∧ welltyped (SND tp)
        ⇒
        termsem Γ i v1 (FST tp) = termsem Γ i v2 (SND tp) -/
theorem termsem_raconv {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (env : List (term × term)) (tp : term × term), RACONV env tp →
      ∀ (Γ : tmsig) (i : interpretation U) (v1 v2 : valuation U),
        (tyvof v1 = tyvof v2) ∧
        (∀ (x1 : mlstring) (ty1 : type) (x2 : mlstring) (ty2 : type),
          ALPHAVARS env (Var x1 ty1, Var x2 ty2) →
            (termsem0 mem Γ i v1 (Var x1 ty1) =
             termsem0 mem Γ i v2 (Var x2 ty2))) ∧
        EVERY (fun p : term × term => welltyped p.1 ∧ welltyped p.2 ∧ typeof p.1 = typeof p.2) env ∧
        welltyped tp.1 ∧ welltyped tp.2 →
        termsem0 mem Γ i v1 tp.1 = termsem0 mem Γ i v2 tp.2 := by
  intro env p h
  induction h with
  | var h =>
    intro Γ i v w hv
    exact hv.2.1 _ _ _ _ h
  | const =>
    rintro Γ i v w ⟨he, _⟩
    simp only [termsem0, he]
  | comb _ _ ihs iht =>
    rintro Γ i v w ⟨he, hv, henv, hs, ht⟩
    simp only [termsem0]
    rw [ihs Γ i v w ⟨he, hv, henv, (wtComb hs).1, (wtComb ht).1⟩,
      iht Γ i v w ⟨he, hv, henv, (wtComb hs).2, (wtComb ht).2⟩]
  | @abs env a b s t eq rel ih =>
    rintro Γ i v w ⟨he, hv, henv, hs, ht⟩
    obtain ⟨x, ty, rfl, ws⟩ := wtAbs hs
    obtain ⟨y, ty', rfl, wt⟩ := wtAbs ht
    change ty = ty' at eq
    subst ty'
    have env' : EVERY (fun p : term × term => welltyped p.1 ∧ welltyped p.2 ∧ typeof p.1 = typeof p.2)
        ((Var x ty, Var y ty) :: env) := ⟨⟨⟨_, .var⟩, ⟨_, .var⟩, rfl⟩, henv⟩
    have et : typeof s = typeof t := holSyntaxExtra.RACONV_TYPE _ _ rel ⟨env', ws, wt⟩
    simp only [termsem0]
    congr 1
    · rw [he]
    · rw [he, et]
    funext m
    apply ih
    refine ⟨he, ?_, env', ws, wt⟩
    intro x₁ a x₂ b h
    rcases h with h | ⟨h₁, h₂, old⟩
    · cases h
      simp [termsem0, tmvof, UPDATE]
    · have n₁ : (x,ty) ≠ (x₁,a) := fun e => h₁ (by cases e; rfl)
      have n₂ : (y,ty) ≠ (x₂,b) := fun e => h₂ (by cases e; rfl)
      simpa only [termsem0, tmvof, UPDATE, if_neg n₁, if_neg n₂] using hv _ _ _ _ old

/- HOL4: Theorem termsem_aconv:
   ∀Γ i v t1 t2. ACONV t1 t2 ∧ welltyped t1 ∧ welltyped t2 ⇒ termsem Γ i v t1 = termsem Γ i v t2 -/
theorem termsem_aconv {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (Γ : tmsig) (i : interpretation U) (v : valuation U) (t1 t2 : term),
      ACONV t1 t2 ∧ welltyped t1 ∧ welltyped t2 →
      termsem0 mem Γ i v t1 = termsem0 mem Γ i v t2 := by
  rintro Γ i v s t ⟨ha, hs, ht⟩
  apply termsem_raconv mem [] (s,t) ha Γ i v v
  refine ⟨rfl, ?_, trivial, hs, ht⟩
  intro x a y b h
  exact congrArg (termsem0 mem Γ i v) h

/- HOL4: Theorem termsem_frees:
   ∀Γ i t v1 v2.
      welltyped t ∧ FST v1 = FST v2 ∧
      (∀x ty. VFREE_IN (Var x ty) t ⇒ SND v1 (x,ty) = SND v2 (x,ty))
      ⇒ termsem Γ i v1 t = termsem Γ i v2 t -/
theorem termsem_frees {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (Γ : tmsig) (i : interpretation U) (t : term) (v1 v2 : valuation U),
      welltyped t ∧ tyvof v1 = tyvof v2 ∧
      (∀ (x : mlstring) (ty : type), VFREE_IN (Var x ty) t → tmvof v1 (x, ty) = tmvof v2 (x, ty)) →
      termsem0 mem Γ i v1 t = termsem0 mem Γ i v2 t := by
  intro Γ i t
  induction t with
  | Var x ty => exact fun _ _ h => h.2.2 x ty rfl
  | Const n ty =>
    intro v w ⟨_, he, _⟩
    simp only [termsem0, he]
  | Comb s t ihs iht =>
    rintro v w ⟨hw, he, hf⟩
    simp only [termsem0]
    rw [ihs v w ⟨(wtComb hw).1, he, fun x ty h => hf x ty (.inl h)⟩,
        iht v w ⟨(wtComb hw).2, he, fun x ty h => hf x ty (.inr h)⟩]
  | Abs b t _ ih =>
    rintro v w ⟨hw, he, hf⟩
    obtain ⟨x, ty, rfl, ht⟩ := wtAbs hw
    simp only [termsem0]
    congr 1
    · rw [he]
    · rw [he]
    funext m
    apply ih
    refine ⟨ht, he, ?_⟩
    intro y a hy
    change UPDATE _ _ _ _ = UPDATE _ _ _ _
    unfold UPDATE
    split
    · rfl
    · rename_i hn
      exact hf y a ⟨fun eq => hn (by cases eq; rfl), hy⟩

/- HOL4: Theorem typesem_frees:
   ∀ty τ1 τ2 δ.
      (∀a. MEM a (tyvars ty) ⇒ τ1 a = τ2 a) ⇒
      typesem δ τ1 ty = typesem δ τ2 ty -/
theorem typesem_frees {α : Type} :
    ∀ (ty : type) (τ1 τ2 : tyval α) (δ : tyass α),
      (∀ a, MEM a (tyvars ty) → τ1 a = τ2 a) →
      typesem δ τ1 ty = typesem δ τ2 ty := by
  exact fun t τ₁ τ₂ δ => typesem_tyvars δ τ₂ t τ₁

/- HOL4: Theorem termsem_tyfrees:
   ∀Γ i t v1 v2 tmenv.
      term_ok Γ t ∧
      SND v1 = SND v2 ∧
      (∀a. MEM a (tvars t) ⇒ FST v1 a = FST v2 a) ∧
      tmenv = tmsof Γ
      ⇒ termsem tmenv i v1 t = termsem tmenv i v2 t -/
theorem termsem_tyfrees {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (Γ : sig) (i : interpretation U) (t : term) (v1 v2 : valuation U) (tmenv : tmsig),
      term_ok Γ t ∧
      tmvof v1 = tmvof v2 ∧
      (∀ a, MEM a (tvars t) → tyvof v1 a = tyvof v2 a) ∧
      tmenv = tmsof Γ →
      termsem0 mem tmenv i v1 t = termsem0 mem tmenv i v2 t := by
  intro sg i t
  induction t with
  | Var x ty =>
    rintro v w _ ⟨_, h, _, rfl⟩
    exact congrFun h _
  | Const n ty =>
    rintro v w _ ⟨⟨base, hl, _, s, rfl⟩, _, hf, rfl⟩
    simp only [termsem0, instanceSpec _ _ _ _ _ hl]
    apply congrArg (i.2 n)
    apply List.map_congr_left
    intro x hx
    exact typesem_frees _ _ _ _ fun a ha => hf a (substVarMem (sortedMem hx) ha)
  | Comb s t ihs iht =>
    rintro v w _ ⟨ok, h, hf, rfl⟩
    simp only [termsem0]
    rw [ihs v w _ ⟨ok.1, h, fun a ha => hf a (unionMem.2 (.inl ha)), rfl⟩,
        iht v w _ ⟨ok.2.1, h, fun a ha => hf a (unionMem.2 (.inr ha)), rfl⟩]
  | Abs b t _ ih =>
    rintro v w _ ⟨⟨x, ty, rfl, _, ok⟩, h, hf, rfl⟩
    have hb := fun a (ha : a ∈ tvars t) => hf a (unionMem.2 (.inr ha))
    have ht := holSyntaxExtra.tyvars_typeof_subset_tvars t _ ((holSyntaxExtra.WELLTYPED t).1
      (holSyntaxExtra.term_ok_welltyped _ _ ok))
    simp only [termsem0]
    rw [typesem_frees ty _ _ _ (fun a ha => hf a (unionMem.2 (.inl ha))),
        typesem_frees (typeof t) _ _ _ (fun a ha => hb a (ht a ha))]
    congr 1
    funext m
    apply ih
    exact ⟨ok, congrArg (UPDATE (x,ty) m) h, hb, rfl⟩

/- HOL4: Theorem termsem_simple_subst:
   ∀tm ilist.
      welltyped tm ∧
      DISJOINT (set (bv_names tm)) {y | ∃ty u. VFREE_IN (Var y ty) u ∧ MEM u (MAP FST ilist)} ∧
      (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty)
      ⇒
      ∀Γ i v.
        termsem Γ i v (simple_subst ilist tm) =
        termsem Γ i
          (FST v, SND v =++
                  MAP ((dest_var ## termsem Γ i v) o (λ(s',s). (s,s')))
                      (REVERSE ilist))
          tm -/
theorem termsem_simple_subst {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (tm : term) (ilist : List (term × term)),
      welltyped tm ∧
      DISJOINT (LIST_TO_SET (holSyntaxExtra.bv_names tm))
        (fun y => ∃ (ty : type) (u : term), VFREE_IN (Var y ty) u ∧ MEM u (MAP Prod.fst ilist)) ∧
      (∀ s s' : term, MEM (s', s) ilist → ∃ (x : mlstring) (ty : type), s = Var x ty ∧ has_type s' ty) →
      ∀ (Γ : tmsig) (i : interpretation U) (v : valuation U),
        termsem0 mem Γ i v (holSyntaxExtra.simple_subst ilist tm) =
        termsem0 mem Γ i
          (tyvof v, misc.UPDATE_LIST (tmvof v)
                  (MAP (PAIR_MAP dest_var (termsem0 mem Γ i v) ∘ (fun p : term × term => (p.2, p.1)))
                      (REVERSE ilist)))
          tm := by
  intro t
  induction t with
  | Var x a =>
    rintro ls ⟨_, _, valid⟩ env i v
    exact substLookup v.2 (termsem0 mem env i v) ls valid x a rfl
  | Const => rintro ls h env i v; rfl
  | Comb s t ihs iht =>
    rintro ls ⟨wt, dis, valid⟩ env i v
    have hj := (Aux.DISJOINT_iff _ _).1 dis
    simp only [holSyntaxExtra.simple_subst, termsem0]
    rw [ihs ls ⟨(wtComb wt).1, (Aux.DISJOINT_iff _ _).2
      (fun x ⟨hx, h⟩ => hj x ⟨List.mem_append_left _ hx, h⟩), valid⟩,
        iht ls ⟨(wtComb wt).2, (Aux.DISJOINT_iff _ _).2
      (fun x ⟨hx, h⟩ => hj x ⟨List.mem_append_right _ hx, h⟩), valid⟩]
  | Abs b t _ ih =>
    rintro ls ⟨wt, dis, valid⟩ env i v
    obtain ⟨x, a, rfl, ht⟩ := wtAbs wt
    let rest := FILTER (fun p : term × term => p.2 ≠ Var x a) ls
    have incl : ∀ p ∈ rest, p ∈ ls := fun _ h => Aux.mem_FILTER_of _ h
    have hr : substTyped rest := fun k u h => valid k u (incl _ h)
    have hj := (Aux.DISJOINT_iff _ _).1 dis
    have dj : DISJOINT (LIST_TO_SET (holSyntaxExtra.bv_names t))
        (fun y => ∃ ty u, VFREE_IN (Var y ty) u ∧ MEM u (MAP Prod.fst rest)) := by
      apply (Aux.DISJOINT_iff _ _).2
      rintro y ⟨hy, ty, u, hu, hm⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hj y ⟨List.mem_cons_of_mem _ hy, ty, p.1, hu, List.mem_map_of_mem (incl p hp)⟩
    have typed := holSyntaxExtra.simple_subst_has_type t _ ((holSyntaxExtra.WELLTYPED t).1 ht) rest
      ((every _).2 (fun ⟨u,k⟩ hk => by
        obtain ⟨_, _, rfl, h⟩ := hr k u hk
        exact h))
    have eqty := holSyntaxExtra.WELLTYPED_LEMMA _ _ typed
    simp only [holSyntaxExtra.simple_subst, termsem0, tyvof, tmvof]
    change setSpec.abstract _ _ (typesem _ _ (typeof (holSyntaxExtra.simple_subst rest t))) _ = _
    rw [eqty]
    congr 1
    funext m
    rw [ih rest ⟨ht, dj, hr⟩]
    have agree (k u : term) (hk : (u,k) ∈ ls) :
        termsem0 mem env i (v.1, UPDATE (x,a) m v.2) u = termsem0 mem env i v u := by
      obtain ⟨_, _, _, hu⟩ := valid k u hk
      apply termsem_frees
      refine ⟨⟨_, hu⟩, rfl, ?_⟩
      intro y ty hy
      have hn : (x,a) ≠ (y,ty) := by
        intro eq
        cases eq
        exact hj x ⟨List.mem_cons_self .., _, u, hy, List.mem_map_of_mem (f := Prod.fst) hk⟩
      exact if_neg hn
    have eqv := substBinder v.2 _ _ ls x a m valid agree
    exact congrArg (fun σ => termsem0 mem env i (v.1, σ) t) eqv

/- HOL4: Theorem termsem_VSUBST:
    ∀tm ilist.
      welltyped tm ∧
      (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty) ⇒
      ∀Γ i v.
       termsem Γ i v (VSUBST ilist tm) =
       termsem Γ i (FST v,
                    SND v =++
                    MAP ((dest_var ## termsem Γ i v) o (λ(s',s). (s,s')))
                      (REVERSE ilist)) tm -/
theorem termsem_VSUBST {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (tm : term) (ilist : List (term × term)),
      welltyped tm ∧
      (∀ s s' : term, MEM (s', s) ilist → ∃ (x : mlstring) (ty : type), s = Var x ty ∧ has_type s' ty) →
      ∀ (Γ : tmsig) (i : interpretation U) (v : valuation U),
        termsem0 mem Γ i v (VSUBST ilist tm) =
        termsem0 mem Γ i (tyvof v,
                    misc.UPDATE_LIST (tmvof v)
                    (MAP (PAIR_MAP dest_var (termsem0 mem Γ i v) ∘ (fun p : term × term => (p.2, p.1)))
                      (REVERSE ilist))) tm := by
  rintro t ls ⟨wt, valid⟩ env i v
  obtain ⟨r, ha, wr, _, dis, _⟩ := freshTerm t wt _ (holSyntaxExtra.FINITE_VFREE_IN_list (MAP Prod.fst ls))
  have ea := holSyntaxExtra.ACONV_VSUBST t r ls ⟨wt, wr, valid, ha⟩
  rw [termsem_aconv mem env i v _ _ ⟨ea, holSyntaxExtra.VSUBST_WELLTYPED t () ls ⟨wt, valid⟩,
    holSyntaxExtra.VSUBST_WELLTYPED r () ls ⟨wr, valid⟩⟩]
  rw [holSyntaxExtra.VSUBST_simple_subst r ls ⟨dis, fun k u h => by
    obtain ⟨x, ty, e, _⟩ := valid k u h
    exact ⟨x, ty, e⟩, wr⟩, termsem_simple_subst mem r ls ⟨wr, dis, valid⟩]
  exact (termsem_aconv mem _ _ _ _ _ ⟨ha, wt, wr⟩).symm

/- HOL4: Theorem termsem_simple_inst:
   ∀Γ tm tyin tmenv.
      welltyped tm ∧ term_ok Γ tm ∧
      ALL_DISTINCT (bv_names tm) ∧
      DISJOINT (set (bv_names tm)) {x | ∃ty. VFREE_IN (Var x ty) tm} ∧
      tmenv = tmsof Γ
      ⇒
      ∀i v.
        termsem tmenv i v (simple_inst tyin tm) =
        termsem tmenv i
          ((λx. typesem (FST i) (FST v) (TYPE_SUBST tyin (Tyvar x))),
           (λ(x,ty). SND v (x, TYPE_SUBST tyin ty)))
          tm -/
theorem termsem_simple_inst {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (Γ : sig) (tm : term) (tyin : List (type × type)) (tmenv : tmsig),
      welltyped tm ∧ term_ok Γ tm ∧
      ALL_DISTINCT (holSyntaxExtra.bv_names tm) ∧
      DISJOINT (LIST_TO_SET (holSyntaxExtra.bv_names tm)) (fun x => ∃ ty : type, VFREE_IN (Var x ty) tm) ∧
      tmenv = tmsof Γ →
      ∀ (i : interpretation U) (v : valuation U),
        termsem0 mem tmenv i v (holSyntaxExtra.simple_inst tyin tm) =
        termsem0 mem tmenv i
          ((fun x => typesem (tyaof i) (tyvof v) (TYPE_SUBST tyin (Tyvar x))),
           (fun p : mlstring × type => tmvof v (p.1, TYPE_SUBST tyin p.2)))
          tm := by
  intro sg t sub env
  induction t with
  | Var => rintro _ i v; rfl
  | Const n ty =>
    rintro ⟨_, ⟨base, hl, _, s, rfl⟩, _, _, rfl⟩ i v
    simp only [holSyntaxExtra.simple_inst, termsem0]
    rw [holSyntaxExtra.TYPE_SUBST_compose, instanceSpec _ _ _ _ _ hl, instanceSpec _ _ _ _ _ hl]
    apply congrArg (i.2 n)
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, ← holSyntaxExtra.TYPE_SUBST_compose]
    exact typesem_TYPE_SUBST sub _ _ _
  | Comb s t ihs iht =>
    rintro ⟨wt, ok, hd, dis, rfl⟩ i v
    have hj := (Aux.DISJOINT_iff _ _).1 dis
    have nd := (Aux.ALL_DISTINCT_iff _).1 hd
    change List.Nodup (holSyntaxExtra.bv_names s ++ holSyntaxExtra.bv_names t) at nd
    simp only [holSyntaxExtra.simple_inst, termsem0]
    rw [ihs ⟨(wtComb wt).1, ok.1, (Aux.ALL_DISTINCT_iff _).2 (List.nodup_append.mp nd).1,
      (Aux.DISJOINT_iff _ _).2 (fun x ⟨hx, a, ha⟩ =>
        hj x ⟨List.mem_append_left _ hx, a, Or.inl ha⟩), rfl⟩ i v]
    rw [iht ⟨(wtComb wt).2, ok.2.1, (Aux.ALL_DISTINCT_iff _).2 (List.nodup_append.mp nd).2.1,
      (Aux.DISJOINT_iff _ _).2 (fun x ⟨hx, a, ha⟩ =>
        hj x ⟨List.mem_append_right _ hx, a, Or.inr ha⟩), rfl⟩ i v]
  | Abs b t _ ih =>
    rintro ⟨wt, ok, hd, dis, rfl⟩ i v
    obtain ⟨x, ty, rfl, ht⟩ := wtAbs wt
    have hj := (Aux.DISJOINT_iff _ _).1 dis
    change x ∉ holSyntaxExtra.bv_names t ∧ ALL_DISTINCT (holSyntaxExtra.bv_names t) at hd
    have hb : DISJOINT (LIST_TO_SET (holSyntaxExtra.bv_names t)) (fun y => ∃ a, VFREE_IN (Var y a) t) := by
      apply (Aux.DISJOINT_iff _ _).2
      rintro y ⟨hy, a, ha⟩
      have ne : x ≠ y := fun eq => hd.1 (eq ▸ hy)
      exact hj y ⟨List.mem_cons_of_mem _ hy, a, fun eq => ne (term.Var.inj eq).1, ha⟩
    have ot : term_ok sg t := by
      obtain ⟨_, _, _, _, h⟩ := ok
      exact h
    have et := holSyntaxExtra.WELLTYPED_LEMMA _ _ (holSyntaxExtra.simple_inst_has_type t sub ht)
    simp only [holSyntaxExtra.simple_inst, termsem0, et, tyvof, tmvof]
    rw [typesem_TYPE_SUBST sub ty, typesem_TYPE_SUBST sub (typeof t)]
    congr 1
    funext m
    rw [ih ⟨ht, ot, hd.2, hb, rfl⟩]
    apply termsem_frees
    refine ⟨ht, rfl, ?_⟩
    intro y a ha
    by_cases hn : x = y
    · subst y
      by_cases he : ty = a
      · subst a
        simp [UPDATE, tmvof]
      · exact False.elim (hj x ⟨List.mem_cons_self .., a, fun e => he (term.Var.inj e).2, ha⟩)
    · simp [tmvof, UPDATE, hn]

/- HOL4: Theorem termsem_INST:
   ∀Γ tm tyin tmenv.
      term_ok Γ tm ∧ tmenv = tmsof Γ ⇒
      ∀i v.
        termsem tmenv i v (INST tyin tm) =
        termsem tmenv i
          ((λx. typesem (FST i) (FST v) (TYPE_SUBST tyin (Tyvar x))),
           (λ(x,ty). SND v (x, TYPE_SUBST tyin ty)))
          tm -/
theorem termsem_INST {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (Γ : sig) (tm : term) (tyin : List (type × type)) (tmenv : tmsig),
      term_ok Γ tm ∧ tmenv = tmsof Γ →
      ∀ (i : interpretation U) (v : valuation U),
        termsem0 mem tmenv i v (INST tyin tm) =
        termsem0 mem tmenv i
          ((fun x => typesem (tyaof i) (tyvof v) (TYPE_SUBST tyin (Tyvar x))),
           (fun p : mlstring × type => tmvof v (p.1, TYPE_SUBST tyin p.2)))
          tm := by
  rintro sg t s _ ⟨ok, rfl⟩ i v
  have wt := holSyntaxExtra.term_ok_welltyped sg t ok
  obtain ⟨r, ha, wr, hd, _, dis⟩ := freshTerm t wt EMPTY FINITE.empty
  have ea := holSyntaxExtra.ACONV_INST t r s ⟨wt, wr, ha⟩
  rw [termsem_aconv mem _ i v _ _ ⟨ea, holSyntaxExtra.INST_WELLTYPED t s wt, holSyntaxExtra.INST_WELLTYPED r s wr⟩]
  rw [holSyntaxExtra.INST_simple_inst s r ⟨hd, dis, wr⟩, termsem_simple_inst mem sg r s _
    ⟨wr, holSyntaxExtra.term_ok_aconv sg t r ⟨ha, ok, wr⟩, hd, dis, rfl⟩]
  exact (termsem_aconv mem _ _ _ _ _ ⟨ha, wt, wr⟩).symm

/- HOL4: Theorem termsem_extend:
   ∀tyenv tmenv tyenv' tmenv' tm.
      tmenv ⊑ tmenv' ∧
      term_ok (tyenv,tmenv) tm ⇒
      ∀i v. termsem tmenv' i v tm =
            termsem tmenv i v tm
   (HOL4 type variables 'U 'a: `tyenv'` does not occur in the body and has type 'a.) -/
theorem termsem_extend {U : Type} [Nonempty U] {α : Type} (mem : U → U → Prop) :
    ∀ (tyenv : tysig) (tmenv : tmsig) (tyenv' : α) (tmenv' : tmsig) (tm : term),
      SUBMAP tmenv tmenv' ∧
      term_ok (tyenv, tmenv) tm →
      ∀ (i : interpretation U) (v : valuation U), termsem0 mem tmenv' i v tm =
            termsem0 mem tmenv i v tm := by
  rintro a b _ c t ⟨hsub, hok⟩
  induction t with
  | Var => intros; rfl
  | Const n ty =>
    obtain ⟨base, hl, _, s, rfl⟩ := hok
    intro i v
    simp only [termsem0, instanceSpec _ _ _ _ _ hl, instanceSpec _ _ _ _ _ (lookupExtend hsub hl)]
  | Comb s t ihs iht =>
    intro i v
    simp only [termsem0, ihs hok.1, iht hok.2.1]
  | Abs b t _ ih =>
    obtain ⟨x, ty, rfl, _, ht⟩ := hok
    intro i v
    simp only [termsem0, ih ht]

/- HOL4: Theorem is_valuation_reduce:
   ∀tyenv tyenv' δ v. tyenv ⊑ tyenv' ∧ is_valuation tyenv' δ v ⇒
    is_valuation tyenv δ v -/
theorem is_valuation_reduce {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (tyenv tyenv' : tysig) (δ : tyass U) (v : valuation U),
      SUBMAP tyenv tyenv' ∧ is_valuation0 mem tyenv' δ v →
      is_valuation0 mem tyenv δ v := by
  rintro tys tys' δ v ⟨hsub, hv, hm⟩
  exact ⟨hv, fun x ty hok => hm x ty (holSyntaxExtra.type_ok_extend ty _ _ ⟨hsub, hok⟩)⟩

/- HOL4: Theorem satisfies_extend:
   ∀tyenv tmenv tyenv' tmenv' tm i h c.
      tmenv ⊑ tmenv' ∧ tyenv ⊑ tyenv' ∧
      EVERY (term_ok (tyenv,tmenv)) (c::h) ∧
      i satisfies ((tyenv,tmenv),h,c) ⇒
      i satisfies ((tyenv',tmenv'),h,c)
   (HOL4 type variables 'U 'a: `tm` does not occur in the body and has type 'a.) -/
theorem satisfies_extend {U : Type} [Nonempty U] {α : Type} (mem : U → U → Prop) :
    ∀ (tyenv : tysig) (tmenv : tmsig) (tyenv' : tysig) (tmenv' : tmsig) (tm : α)
      (i : interpretation U) (h : List term) (c : term),
      SUBMAP tmenv tmenv' ∧ SUBMAP tyenv tyenv' ∧
      EVERY (term_ok (tyenv, tmenv)) (c :: h) ∧
      satisfies0 mem i ((tyenv, tmenv), h, c) →
      satisfies0 mem i ((tyenv', tmenv'), h, c) := by
  rintro a b a' b' _ i h c ⟨hb, ha, hc, hs⟩ v ⟨hv, hh⟩
  have tr := fun t (ht : term_ok (a,b) t) => termsem_extend mem a b () b' t ⟨hb, ht⟩ i v
  rw [tr c hc.1]
  apply hs v ⟨is_valuation_reduce mem a a' _ v ⟨ha,hv⟩, (every _).2 ?_⟩
  intro t ht
  rw [← tr t ((every _).1 hc.2 t ht)]
  exact (every _).1 hh t ht

/- HOL4: Definition equal_on_def:
  equal_on (sig:sig) i i' ⇔
  (∀name. name ∈ FDOM (tysof sig) ⇒ tyaof i' name = tyaof i name) ∧
  (∀name. name ∈ FDOM (tmsof sig) ⇒ tmaof i' name = tmaof i name)
   (type variable 'a: `i i' : 'a interpretation`) -/
def equal_on {α : Type} (sg : sig) (i i' : interpretation α) : Prop :=
  (∀ name, name ∈ FDOM (tysof sg) → tyaof i' name = tyaof i name) ∧
  (∀ name, name ∈ FDOM (tmsof sg) → tmaof i' name = tmaof i name)

/- HOL4: Theorem equal_on_refl:
   ∀sig i. equal_on sig i i -/
theorem equal_on_refl {α : Type} :
    ∀ (sg : sig) (i : interpretation α), equal_on sg i i := by
  exact fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/- HOL4: Theorem equal_on_sym:
   ∀sig i i'. equal_on sig i i' ⇒ equal_on sig i' i -/
theorem equal_on_sym {α : Type} :
    ∀ (sg : sig) (i i' : interpretation α), equal_on sg i i' → equal_on sg i' i := by
  intro sg i j h
  exact ⟨fun n hn => (h.1 n hn).symm, fun n hn => (h.2 n hn).symm⟩

/- HOL4: Theorem equal_on_trans:
   ∀sig i1 i2 i3. equal_on sig i1 i2 ∧ equal_on sig i2 i3
    ⇒ equal_on sig i1 i3 -/
theorem equal_on_trans {α : Type} :
    ∀ (sg : sig) (i1 i2 i3 : interpretation α), equal_on sg i1 i2 ∧ equal_on sg i2 i3 →
      equal_on sg i1 i3 := by
  rintro sg i j k ⟨h, g⟩
  exact ⟨fun n hn => (g.1 n hn).trans (h.1 n hn), fun n hn => (g.2 n hn).trans (h.2 n hn)⟩

/- HOL4: Theorem equal_on_interprets:
   ∀sig i1 i2 name args ty m.
      equal_on sig i1 i2 ∧
      tmaof i1 interprets name on args as m ∧
      (FLOOKUP (tmsof sig) name = SOME ty) ∧
      type_ok (tysof sig) ty ∧
      (set (tyvars ty) = set args) ⇒
      tmaof i2 interprets name on args as m -/
theorem equal_on_interprets {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (sg : sig) (i1 i2 : interpretation U) (name : mlstring) (args : List mlstring) (ty : type)
      (m : List U → U),
      equal_on sg i1 i2 ∧
      interprets0 mem (tmaof i1) name args m ∧
      (FLOOKUP (tmsof sg) name = some ty) ∧
      type_ok (tysof sg) ty ∧
      (LIST_TO_SET (tyvars ty) = LIST_TO_SET args) →
      interprets0 mem (tmaof i2) name args m := by
  rintro sg i j n args ty f ⟨he, hi, hl, _, _⟩ τ hτ
  rw [he.2 n (lookupFacts hl).1]
  exact hi τ hτ

/- HOL4: Theorem equal_on_reduce:
   ∀ls ctxt i i'. equal_on (sigof (ls++ctxt)) i i' ∧
                 DISJOINT (FDOM (tysof ls)) (FDOM (tysof ctxt)) ∧
                 DISJOINT (FDOM (tmsof ls)) (FDOM (tmsof ctxt))
    ⇒ equal_on (sigof ctxt) i i'
   (`ls ctxt : update list`, so `sigof`, `tysof`, `tmsof` are the context overloads.) -/
theorem equal_on_reduce {α : Type} :
    ∀ (ls ctxt : List update) (i i' : interpretation α),
      equal_on (ctxt_sigof (ls ++ ctxt)) i i' ∧
      DISJOINT (FDOM (ctxt_tysof ls)) (FDOM (ctxt_tysof ctxt)) ∧
      DISJOINT (FDOM (ctxt_tmsof ls)) (FDOM (ctxt_tmsof ctxt)) →
      equal_on (ctxt_sigof ctxt) i i' := by
  rintro l r i j ⟨he, _, _⟩
  exact ⟨fun n h => he.1 n (contextDomain types_of_upd l r n h),
    fun n h => he.2 n (contextDomain consts_of_upd l r n h)⟩

/- HOL4: Theorem typesem_sig:
   ∀ty τ δ δ' tyenv. type_ok tyenv ty ∧ (∀name. name ∈ FDOM tyenv ⇒ δ' name = δ name) ⇒
                    typesem δ' τ ty = typesem δ τ ty -/
theorem typesem_sig {α : Type} :
    ∀ (ty : type) (τ : tyval α) (δ δ' : tyass α) (tyenv : tysig),
      type_ok tyenv ty ∧ (∀ name, name ∈ FDOM tyenv → δ' name = δ name) →
      typesem δ' τ ty = typesem δ τ ty := by
  intro ty τ δ δ' tys ⟨hok, he⟩
  induction ty using typeInd with
  | v x => simp [typesem]
  | a n ts ih =>
    rw [type_ok] at hok
    rw [typesem, typesem, he n (lookupFacts hok.1).1]
    exact congrArg (δ n) (List.map_congr_left fun t ht => ih t ht ((every _).1 hok.2 t ht))

/- HOL4: Theorem termsem_sig:
   ∀tm Γ i v i' tmenv.
      is_std_sig Γ ∧ term_ok Γ tm ∧ tmenv = tmsof Γ ∧ equal_on Γ i i'
      ⇒
      termsem tmenv i' v tm = termsem tmenv i v tm -/
theorem termsem_sig {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (tm : term) (Γ : sig) (i : interpretation U) (v : valuation U) (i' : interpretation U)
      (tmenv : tmsig),
      is_std_sig Γ ∧ term_ok Γ tm ∧ tmenv = tmsof Γ ∧ equal_on Γ i i' →
      termsem0 mem tmenv i' v tm = termsem0 mem tmenv i v tm := by
  rintro t sg i v j _ ⟨std, ok, rfl, he⟩
  induction t generalizing v with
  | Var => rfl
  | Const n ty =>
    obtain ⟨base, hl, ht, s, rfl⟩ := ok
    simp only [termsem0, instanceSpec _ _ _ _ _ hl]
    rw [show j.2 n = i.2 n from he.2 n (lookupFacts hl).1]
    apply congrArg (i.2 n)
    apply List.map_congr_left
    intro x hx
    exact typesem_sig _ _ _ _ _ ⟨holSyntaxExtra.type_ok_TYPE_SUBST_imp _ _ _ ht x (sortedMem hx), he.1⟩
  | Comb s t ihs iht => simp only [termsem0, ihs _ ok.1, iht _ ok.2.1]
  | Abs b t _ ih =>
    obtain ⟨x, ty, rfl, hb, ht⟩ := ok
    simp only [termsem0, ih _ ht, typesem_sig ty _ _ _ _ ⟨hb, he.1⟩,
      typesem_sig (typeof t) _ _ _ _ ⟨holSyntaxExtra.term_ok_type_ok _ _ ⟨std, ht⟩, he.1⟩]

/- HOL4: Theorem satisfies_sig:
   ∀i i' sig h c.
    is_std_sig sig ∧
    EVERY (term_ok sig) (c::h) ∧
    equal_on sig i i' ∧
    i satisfies (sig,h,c)
    ⇒
    i' satisfies (sig,h,c) -/
theorem satisfies_sig {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (i i' : interpretation U) (sg : sig) (h : List term) (c : term),
      is_std_sig sg ∧
      EVERY (term_ok sg) (c :: h) ∧
      equal_on sg i i' ∧
      satisfies0 mem i (sg, h, c) →
      satisfies0 mem i' (sg, h, c) := by
  rintro i j sg h c ⟨std, hok, he, hs⟩ v ⟨hv, hh⟩
  have tr := fun t (ht : term_ok sg t) => termsem_sig mem t sg i v j _ ⟨std, ht, rfl, he⟩
  rw [tr c hok.1]
  apply hs v
  refine ⟨⟨hv.1, ?_⟩, (every _).2 ?_⟩
  · intro x ty ht
    rw [← typesem_sig ty v.1 i.1 j.1 sg.1 ⟨ht, he.1⟩]
    exact hv.2 x ty ht
  · intro t ht
    rw [← tr t ((every _).1 hok.2 t ht)]
    exact (every _).1 hh t ht

/- HOL4: Theorem term_valuation_exists:
   is_set_theory ^mem ⇒
    ∀tyenv δ τ. is_type_valuation τ ∧ is_type_assignment tyenv δ ⇒
      ∃σ. is_valuation tyenv δ (τ,σ) -/
theorem term_valuation_exists {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (tyenv : tysig) (δ : tyass U) (τ : tyval U),
      is_type_valuation0 mem τ ∧ is_type_assignment0 mem tyenv δ →
      ∃ σ : tmval U, is_valuation0 mem tyenv δ (τ, σ) := by
  rintro hs tys δ τ ⟨hv, ha⟩
  let σ : tmval U := fun p => Classical.epsilon fun x => mem x (typesem δ τ p.2)
  exact ⟨σ, hv, fun _ ty ht => Classical.epsilon_spec (typesem_inhabited mem hs tys δ τ ty ⟨hv, ha, ht⟩)⟩

/- HOL4: Theorem valuation_exists:
   is_set_theory ^mem ⇒
    ∀tyenv δ. is_type_assignment tyenv δ ⇒
      ∃v. is_valuation tyenv δ v -/
theorem valuation_exists {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (tyenv : tysig) (δ : tyass U), is_type_assignment0 mem tyenv δ →
      ∃ v : valuation U, is_valuation0 mem tyenv δ v := by
  intro hs tys δ ha
  let τ : tyval U := fun _ => setSpec.two mem
  obtain ⟨σ, h⟩ := term_valuation_exists mem hs tys δ τ
    ⟨fun _ => ⟨_, setSpec.boolean_in_boolset mem hs True⟩, ha⟩
  exact ⟨(τ, σ), h⟩

/- HOL4: Theorem extend_valuation_exists:
   is_set_theory ^mem ⇒
    ∀tysig δ v tysig'.
    is_valuation tysig δ v ∧ tysig ⊑ tysig' ∧
    is_type_assignment tysig' δ ⇒
    ∃v'. is_valuation tysig' δ v' ∧
         (tyvof v' = tyvof v) ∧
         (∀x ty. type_ok tysig ty ⇒ (tmvof v (x,ty) = tmvof v' (x,ty))) -/
theorem extend_valuation_exists {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (tys : tysig) (δ : tyass U) (v : valuation U) (tys' : tysig),
      is_valuation0 mem tys δ v ∧ SUBMAP tys tys' ∧
      is_type_assignment0 mem tys' δ →
      ∃ v' : valuation U, is_valuation0 mem tys' δ v' ∧
        (tyvof v' = tyvof v) ∧
        (∀ (x : mlstring) (ty : type), type_ok tys ty → (tmvof v (x, ty) = tmvof v' (x, ty))) := by
  rintro hs tys δ v tys' ⟨hv, _, ha⟩
  obtain ⟨σ, hσ⟩ := term_valuation_exists mem hs tys' δ v.1 ⟨hv.1, ha⟩
  let σ' : tmval U := fun p => if type_ok tys p.2 then v.2 p else σ p
  refine ⟨(v.1, σ'), ⟨hv.1, ?_⟩, rfl, ?_⟩
  · intro x ty ht
    change mem (if type_ok tys ty then _ else _) _
    split
    · exact hv.2 x ty (by assumption)
    · exact hσ.2 x ty ht
  · intro x ty ht
    simp [σ', tmvof, ht]

/- HOL4: Theorem is_type_valuation_UPDATE_LIST:
   ∀t ls. is_type_valuation t ∧ EVERY (inhabited o SND) ls ⇒
           is_type_valuation (t =++ ls) -/
theorem is_type_valuation_UPDATE_LIST {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (t : tyval U) (ls : List (mlstring × U)),
      is_type_valuation0 mem t ∧ EVERY (holSemantics.inhabited mem ∘ Prod.snd) ls →
      is_type_valuation0 mem (misc.UPDATE_LIST t ls) := by
  intro t ls
  induction ls generalizing t with
  | nil => exact fun h => h.1
  | cons p ps ih =>
    rintro ⟨ht, hp, hps⟩
    apply ih (UPDATE p.1 p.2 t)
    refine ⟨fun x => ?_, hps⟩
    unfold UPDATE
    split
    · exact hp
    · exact ht x

/- HOL4: Theorem identity_instance:
   ∀tmenv (i:'U interpretation) name ty τ. FLOOKUP tmenv name = SOME ty ⇒
      instance tmenv i name ty = λτ. tmaof i name (MAP τ (MAP implode (STRING_SORT (MAP explode (tyvars ty)))))
   (HOL4 type variables 'U 'a: the outer `τ` is not used in the body and has type 'a.) -/
theorem identity_instance {U : Type} [Nonempty U] {α : Type} :
    ∀ (tmenv : tmsig) (i : interpretation U) (name : mlstring) (ty : type) (τ : α),
      FLOOKUP tmenv name = some ty →
      holSemantics.instance tmenv i name ty =
        fun τ : tyval U => tmaof i name (MAP τ (MAP implode (STRING_SORT (MAP explode (tyvars ty))))) := by
  intro env i n ty _ h
  funext τ
  have e := instanceSpec env i n ty [] h τ
  simpa only [holSyntaxExtra.TYPE_SUBST_NIL, Function.comp_def, typesem] using e

/- HOL4: Theorem interprets_nil (derived in the source from interprets_def; stored statement,
   with the hypothesis `is_set_theory mem`):
   [is_set_theory mem] ⊢ ∀γ name f. γ interprets name on [] as f ⇔ γ name [] = f []
   (HOL4 type variables 'U 'a 'b: `γ : 'a -> 'U list -> 'b`.) -/
theorem interprets_nil {U : Type} [Nonempty U] {α β : Type} (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (γ : α → List U → β) (name : α) (f : List U → β),
      interprets0 mem γ name [] f ↔ γ name [] = f [] := by
  intro hs γ n f
  constructor
  · intro h
    exact h (fun _ => setSpec.two mem) (fun _ => ⟨_, setSpec.boolean_in_boolset mem hs True⟩)
  · exact fun h _ _ => h

/- HOL4: Theorem interprets_one:
   i interprets name on [v] as f ⇔
    (∀x. inhabited x ⇒ (i name [x] = f [x]))
   (HOL4 type variables 'U 'a 'b: `i : 'a -> 'U list -> 'b`, `v : mlstring`.) -/
theorem interprets_one {U : Type} [Nonempty U] {α β : Type} (mem : U → U → Prop)
    (i : α → List U → β) (name : α) (v : mlstring) (f : List U → β) :
    interprets0 mem i name [v] f ↔
      (∀ x : U, holSemantics.inhabited mem x → (i name [x] = f [x])) := by
  constructor
  · intro h x hx
    exact h (fun _ => x) (fun _ => hx)
  · exact fun h τ ht => h (τ v) (ht v)

/- HOL4: Theorem is_type_assignment_reduce:
   ∀tyenv tyenv' δ.
     tyenv ⊑ tyenv' ∧
     is_type_assignment tyenv' δ ⇒
     is_type_assignment tyenv δ -/
theorem is_type_assignment_reduce {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (tyenv tyenv' : tysig) (δ : tyass U),
      SUBMAP tyenv tyenv' ∧
      is_type_assignment0 mem tyenv' δ →
      is_type_assignment0 mem tyenv δ := by
  rintro f g δ ⟨hs, h⟩ x hx
  obtain ⟨hg, he⟩ := hs x hx
  simpa only [he] using h x hg

/- HOL4: Theorem is_term_assignment_reduce:
   ∀tmenv tmenv' δ γ.
     tmenv ⊑ tmenv' ∧
     is_term_assignment tmenv' δ γ ⇒
     is_term_assignment tmenv δ γ -/
theorem is_term_assignment_reduce {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (tmenv tmenv' : tmsig) (δ : tyass U) (γ : tmass U),
      SUBMAP tmenv tmenv' ∧
      is_term_assignment0 mem tmenv' δ γ →
      is_term_assignment0 mem tmenv δ γ := by
  rintro f g δ γ ⟨hs, h⟩ x hx
  obtain ⟨hg, he⟩ := hs x hx
  simpa only [he] using h x hg

/- HOL4: Theorem is_interpretation_reduce:
   ∀i tyenv tmenv tyenv' tmenv'.
     tyenv ⊑ tyenv' ∧ tmenv ⊑ tmenv' ∧
     is_interpretation (tyenv',tmenv') i ⇒
     is_interpretation (tyenv,tmenv) i -/
theorem is_interpretation_reduce {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (i : interpretation U) (tyenv : tysig) (tmenv : tmsig) (tyenv' : tysig) (tmenv' : tmsig),
      SUBMAP tyenv tyenv' ∧ SUBMAP tmenv tmenv' ∧
      is_interpretation0 mem (tyenv', tmenv') i →
      is_interpretation0 mem (tyenv, tmenv) i := by
  rintro i a b a' b' ⟨ha, hb, h⟩
  exact ⟨is_type_assignment_reduce mem a a' _ ⟨ha, h.1⟩, is_term_assignment_reduce mem b b' _ _ ⟨hb, h.2⟩⟩

/- HOL4: Theorem is_valuation_extend_sig:
   is_set_theory ^mem ⇒
    ∀tyenv tyenv' tyass v.
    is_valuation tyenv tyass v ∧
    is_type_assignment tyenv' tyass ∧
    tyenv ⊑ tyenv' ⇒
    ∃v'.
      (tyvof v' = tyvof v) ∧
      (∀ty. type_ok tyenv ty ⇒ ∀x. tmvof v' (x,ty) = tmvof v (x,ty)) ∧
      is_valuation tyenv' tyass v' -/
theorem is_valuation_extend_sig {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (tyenv tyenv' : tysig) (tya : tyass U) (v : valuation U),
      is_valuation0 mem tyenv tya v ∧
      is_type_assignment0 mem tyenv' tya ∧
      SUBMAP tyenv tyenv' →
      ∃ v' : valuation U,
        (tyvof v' = tyvof v) ∧
        (∀ ty : type, type_ok tyenv ty → ∀ x : mlstring, tmvof v' (x, ty) = tmvof v (x, ty)) ∧
        is_valuation0 mem tyenv' tya v' := by
  rintro hs a b δ v ⟨hv, ha, hsub⟩
  obtain ⟨w, hw, e, f⟩ := extend_valuation_exists mem hs a δ v b ⟨hv, hsub, ha⟩
  exact ⟨w, e, fun ty ht x => (f x ty ht).symm, hw⟩

/- HOL4: Theorem satisfies_reduce:
   is_set_theory ^mem ⇒
    ∀i tyenv tmenv tyenv' tmenv' h c.
      is_std_sig (tyenv,tmenv) ∧
      tyenv ⊑ tyenv' ∧
      tmenv ⊑ tmenv' ∧
      EVERY (term_ok (tyenv,tmenv)) (c::h) ∧
      is_type_assignment tyenv' (tyaof i) ∧
      i satisfies ((tyenv',tmenv'),h,c) ⇒
      i satisfies ((tyenv,tmenv),h,c) -/
theorem satisfies_reduce {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (i : interpretation U) (tyenv : tysig) (tmenv : tmsig) (tyenv' : tysig) (tmenv' : tmsig)
      (h : List term) (c : term),
      is_std_sig (tyenv, tmenv) ∧
      SUBMAP tyenv tyenv' ∧
      SUBMAP tmenv tmenv' ∧
      EVERY (term_ok (tyenv, tmenv)) (c :: h) ∧
      is_type_assignment0 mem tyenv' (tyaof i) ∧
      satisfies0 mem i ((tyenv', tmenv'), h, c) →
      satisfies0 mem i ((tyenv, tmenv), h, c) := by
  rintro hset i a b a' b' h c ⟨_, ha, hb, hok, ht, hs⟩ v ⟨hv, hh⟩
  obtain ⟨w, he, hf, hw⟩ := is_valuation_extend_sig mem hset a a' i.1 v ⟨hv, ht, ha⟩
  have tr (t : term) (ok : term_ok (a,b) t) : termsem0 mem b' i w t = termsem0 mem b i v t := by
    rw [termsem_extend mem a b () b' t ⟨hb, ok⟩]
    exact termsem_frees mem _ _ _ _ _ ⟨holSyntaxExtra.term_ok_welltyped _ _ ok, he,
      fun x ty hx => hf ty (freeOk ok hx) x⟩
  rw [← tr c hok.1]
  apply hs w ⟨hw, (every _).2 ?_⟩
  intro t hmem
  rw [tr t ((every _).1 hok.2 t hmem)]
  exact (every _).1 hh t hmem

/- HOL4: Theorem models_reduce:
   is_set_theory ^mem ⇒
    ∀i tyenv tmenv axs tyenv' tmenv' axs'.
     is_std_sig (tyenv,tmenv) ∧
     tyenv ⊑ tyenv' ∧ tmenv ⊑ tmenv' ∧ (axs ⊆ axs') ∧
     i models ((tyenv',tmenv'),axs') ∧
     (∀p. p ∈ axs ⇒ (term_ok (tyenv,tmenv)) p)
     ⇒
     i models ((tyenv,tmenv),axs) -/
theorem models_reduce {U : Type} [Nonempty U] (mem : U → U → Prop) :
    setSpec.is_set_theory mem →
    ∀ (i : interpretation U) (tyenv : tysig) (tmenv : tmsig) (axs : set term) (tyenv' : tysig)
      (tmenv' : tmsig) (axs' : set term),
      is_std_sig (tyenv, tmenv) ∧
      SUBMAP tyenv tyenv' ∧ SUBMAP tmenv tmenv' ∧ (SUBSET axs axs') ∧
      models0 mem i ((tyenv', tmenv'), axs') ∧
      (∀ p, p ∈ axs → (term_ok (tyenv, tmenv)) p) →
      models0 mem i ((tyenv, tmenv), axs) := by
  rintro hs i a b axs a' b' axs' ⟨hstd, ha, hb, hax, hi, hok⟩
  refine ⟨is_interpretation_reduce mem i a b a' b' ⟨ha, hb, hi.1⟩, hi.2.1, ?_⟩
  intro p hp
  exact satisfies_reduce mem hs i a b a' b' [] p
    ⟨hstd, ha, hb, ⟨hok p hp, trivial⟩, hi.1.1, hi.2.2 p (hax p hp)⟩

end holSemanticsExtra

end
