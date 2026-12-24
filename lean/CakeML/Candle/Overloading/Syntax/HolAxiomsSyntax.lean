import CakeML.Candle.Overloading.Syntax.HolBoolSyntax
open Classical
noncomputable section
namespace overloading_holAxiomsSyntax
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra overloading_holBoolSyntax

/- HOL4: Overload A[local] = ``Tyvar «A»`` -/
abbrev A  := Tyvar (mlit "A")
/- HOL4: Overload B[local] = ``Tyvar «B»`` -/
abbrev B  := Tyvar (mlit "B")
/- HOL4: Overload x[local] = ``Var «x» A`` -/
abbrev x  := Var (mlit "x") A
/- HOL4: Overload g[local] = ``Var «f» (Fun A B)`` -/
abbrev g  := Var (mlit "f") (Fun A B)
/- HOL4: Overload Select = ``λty. Const «@» (Fun (Fun ty Bool) ty)`` -/
abbrev Select ty := Const (mlit "@") (Fun (Fun ty overloading_holSyntax.Bool) ty)
/- HOL4: Overload P[local] = ``Var «P» (Fun A Bool)`` -/
abbrev P  := Var (mlit "P") (Fun A overloading_holSyntax.Bool)
/- HOL4: Overload One_One = ``λf. Comb (Const «ONE_ONE» (Fun (typeof f) Bool)) f`` -/
abbrev One_One f := Comb (Const (mlit "ONE_ONE") (Fun (typeof f) overloading_holSyntax.Bool)) f
/- HOL4: Overload Onto = ``λf. Comb (Const «ONTO» (Fun (typeof f) Bool)) f`` -/
abbrev Onto f := Comb (Const (mlit "ONTO") (Fun (typeof f) overloading_holSyntax.Bool)) f
/- HOL4: Overload Ind = ``Tyapp «ind» []`` -/
abbrev Ind  := Tyapp (mlit "ind") []
/- HOL4: Overload EXx[local] = ``Exists «x» A`` -/
abbrev EXx  := objExists (mlit "x") A
/- HOL4: Overload x1[local] = ``Var «x1» A`` -/
abbrev x1  := Var (mlit "x1") A
/- HOL4: Overload FAx1[local] = ``Forall «x1» A`` -/
abbrev FAx1  := objForall (mlit "x1") A
/- HOL4: Overload x2[local] = ``Var «x2» A`` -/
abbrev x2  := Var (mlit "x2") A
/- HOL4: Overload FAx2[local] = ``Forall «x2» A`` -/
abbrev FAx2  := objForall (mlit "x2") A
/- HOL4: Overload y[local] = ``Var «y» B`` -/
abbrev y  := Var (mlit "y") B
/- HOL4: Overload FAy[local] = ``Forall «y» B`` -/
abbrev FAy  := objForall (mlit "y") B
/- HOL4: Overload h[local] = ``Var «f» (Fun Ind Ind)`` -/
abbrev h  := Var (mlit "f") (Fun Ind Ind)
/- HOL4: Overload Exh[local] = ``Exists «f» (Fun Ind Ind)`` -/
abbrev Exh  := objExists (mlit "f") (Fun Ind Ind)
/- HOL4: Definition mk_eta_ctxt_def:
  mk_eta_ctxt ctxt = NewAxiom ((Abs x (Comb g x)) === g)::ctxt -/
def mk_eta_ctxt (ctxt : List update) := NewAxiom ((Abs x (Comb g x)) === g)::ctxt
/- HOL4: Definition mk_select_ctxt_def:
  mk_select_ctxt ctxt =
    NewAxiom (Implies (Comb P x) (Comb P (Comb (Select A) P))) ::
    NewConst «@» (Fun (Fun A Bool) A) ::
    ctxt -/
def mk_select_ctxt (ctxt : List update) :=
    NewAxiom (objImplies (Comb P x) (Comb P (Comb (Select A) P))) ::
    NewConst (mlit "@") (Fun (Fun A overloading_holSyntax.Bool) A) ::
    ctxt
/- HOL4: Definition mk_infinity_ctxt_def:
  mk_infinity_ctxt ctxt =
    NewAxiom (Exh (And (One_One h) (Not (Onto h)))) ::
    NewType «ind» 0 ::
    ConstDef «ONTO» (Abs g (FAy (EXx (y === Comb g x)))) ::
    ConstDef «ONE_ONE»
      (Abs g (FAx1 (FAx2 (Implies (Comb g x1 === Comb g x2) (x1 === x2))))) ::
    ctxt -/
def mk_infinity_ctxt (ctxt : List update) :=
    NewAxiom (Exh (objAnd (One_One h) (objNot (Onto h)))) ::
    NewType (mlit "ind") 0 ::
    ConstDef (mlit "ONTO") (Abs g (FAy (EXx (y === Comb g x)))) ::
    ConstDef (mlit "ONE_ONE")
      (Abs g (FAx1 (FAx2 (objImplies (Comb g x1 === Comb g x2) (x1 === x2))))) ::
    ctxt

/- HOL4: ∀ctxt. is_std_sig (sigof ctxt) ⇒ mk_eta_ctxt ctxt extends ctxt -/
theorem eta_extends : ∀ ctxt, is_std_sig (ctxt_sigof ctxt) → «extends» (mk_eta_ctxt ctxt) ctxt := by
  intro c hs
  refine RTC.step _ c _ ⟨_, rfl, updates.new_axiom ?_ ?_⟩ (.refl _)
  · exact .comb (.comb .const (.abs (.comb .var .var))) .var
  have hf : type_ok (ctxt_tysof c) (Fun A B) := by simp [Fun,A,B,overloading_holSyntax.Bool,type_ok,EVERY,show FLOOKUP (ctxt_tysof c) (mlit "fun") = some 2 from hs.1,show FLOOKUP (ctxt_tysof c) (mlit "bool") = some 0 from hs.2.1,LENGTH]
  have he : term_ok (ctxt_sigof c) (overloading_holSyntax.Equal (Fun A B)) := by
    refine ⟨_, hs.2.2, by simp [Fun,A,B,overloading_holSyntax.Bool,type_ok,EVERY,hs.1,hs.2.1,LENGTH], [(Fun A B,A)], ?_⟩
    simp [Fun, A, TYPE_SUBST, MAP, REV_ASSOCD, overloading_holSyntax.Bool]
  exact ⟨⟨he, ⟨_,_,rfl,by simp [A,type_ok],hf,by simp [x,A,term_ok,type_ok],_,.comb .var .var⟩,_,.comb .const (.abs (.comb .var .var))⟩,
    hf, _, .comb (.comb .const (.abs (.comb .var .var))) .var⟩

/- HOL4: ∀ctxt. is_std_sig (sigof ctxt) ∧
           «@» ∉ FDOM (tmsof ctxt) ∧
           (FLOOKUP (tmsof ctxt) «==>» = SOME (Fun Bool (Fun Bool Bool)))
    ⇒ mk_select_ctxt ctxt extends ctxt -/
theorem select_extends : ∀ ctxt,
    is_std_sig (ctxt_sigof ctxt) ∧ mlit "@" ∉ FDOM (ctxt_tmsof ctxt) ∧
    FLOOKUP (ctxt_tmsof ctxt) (mlit "==>") = some (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) →
    «extends» (mk_select_ctxt ctxt) ctxt := by
  rintro c ⟨hs,hfresh,hi⟩
  let u := NewConst (mlit "@") (Fun (Fun A overloading_holSyntax.Bool) A)
  have hb : type_ok (ctxt_tysof c) overloading_holSyntax.Bool := by rw [overloading_holSyntax.Bool,type_ok]; exact ⟨hs.2.1,trivial⟩
  have hp : type_ok (ctxt_tysof c) (Fun A overloading_holSyntax.Bool) := by rw [Fun,type_ok]; exact ⟨hs.1,by simp [A,type_ok],hb,trivial⟩
  have ht : type_ok (ctxt_tysof c) (Fun (Fun A overloading_holSyntax.Bool) A) := by rw [Fun,type_ok]; exact ⟨hs.1,hp,by simp [A,type_ok],trivial⟩
  have hu : updates u c := .new_constant hfresh ht
  refine RTC.step _ (u::c) _ ⟨_,rfl,updates.new_axiom ?_ ?_⟩ (.step _ c _ ⟨_,rfl,hu⟩ (.refl _))
  · exact .comb (.comb .const (.comb .var .var)) (.comb .var (.comb .const .var))
  have hi' := FLOOKUP_tmsof_updates _ _ _ _ hu hi
  have ht' : term_ok (ctxt_sigof (u::c)) (Select A) := by
    refine ⟨Fun (Fun A overloading_holSyntax.Bool) A, ?_, ht, [], ?_⟩
    · change (if mlit "@" = mlit "@" then some _ else _) = _
      simp
    · simp [Fun,A,overloading_holSyntax.Bool,TYPE_SUBST,MAP,REV_ASSOCD]
  have hbi : type_ok (ctxt_tysof c) (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) := by simp [Fun,A,B,overloading_holSyntax.Bool,type_ok,EVERY,show FLOOKUP (ctxt_tysof c) (mlit "fun") = some 2 from hs.1,show FLOOKUP (ctxt_tysof c) (mlit "bool") = some 0 from hs.2.1,LENGTH]
  exact ⟨⟨⟨_,hi',hbi,is_instance_refl _⟩,
    ⟨hp,by simp [term_ok,x,A,type_ok],_,.comb .var .var⟩,_,.comb .const (.comb .var .var)⟩,
    ⟨hp,⟨ht',hp,_,.comb .const .var⟩,_,.comb .var (.comb .const .var)⟩,_,
    .comb (.comb .const (.comb .var .var)) (.comb .var (.comb .const .var))⟩

/- HOL4: ∃i. ty = REV_ASSOCD (Tyvar a) i b -/
theorem tyvar_inst_exists {α : Type} [Nonempty α] (ty : α) (a : mlstring) (b : α) :
    ∃ i, ty = REV_ASSOCD (Tyvar a) i b := by
  exact ⟨[(ty,Tyvar a)], by simp [REV_ASSOCD]⟩

/- HOL4: ∀ctxt. theory_ok (thyof ctxt) ∧
           DISJOINT (FDOM (tmsof ctxt)) (IMAGE strlit {"ONE_ONE";"ONTO"}) ∧
           «ind» ∉ FDOM (tysof ctxt) ∧
           (FLOOKUP (tmsof ctxt) «==>» = SOME (Fun Bool (Fun Bool Bool))) ∧
           (FLOOKUP (tmsof ctxt) «/\\» = SOME (Fun Bool (Fun Bool Bool))) ∧
           (FLOOKUP (tmsof ctxt) «!» = SOME (Fun (Fun A Bool) Bool)) ∧
           (FLOOKUP (tmsof ctxt) «?» = SOME (Fun (Fun A Bool) Bool)) ∧
           (FLOOKUP (tmsof ctxt) «~» = SOME (Fun Bool Bool))
       ⇒ mk_infinity_ctxt ctxt extends ctxt -/
end overloading_holAxiomsSyntax

namespace Aux.M14PartC
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra overloading_holAxiomsSyntax
open overloading_holBoolSyntax (objImplies objAnd objForall objExists objNot)
abbrev injectiveBody := Abs g (FAx1 (FAx2 (objImplies (Comb g x1 === Comb g x2) (x1 === x2))))
abbrev surjectiveBody := Abs g (FAy (EXx (y === Comb g x)))
abbrev predicateType := Fun (Fun A B) overloading_holSyntax.Bool
abbrev quantType (t : type) := Fun (Fun t overloading_holSyntax.Bool) overloading_holSyntax.Bool
abbrev binaryBool := Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)

theorem closedInjective : CLOSED injectiveBody := by
  intro n t
  simp [injectiveBody,FAx1,FAx2,objForall,objImplies,equation,overloading_holSyntax.Equal,
    x1,x2,g,VFREE_IN]
  grind

theorem closedSurjective : CLOSED surjectiveBody := by
  intro n t
  simp [surjectiveBody,FAy,EXx,objForall,objExists,equation,overloading_holSyntax.Equal,
    x,y,g,VFREE_IN]
  grind

theorem memUnionVars (n : mlstring) (a b : List mlstring) :
    n ∈ LIST_UNION a b ↔ n ∈ a ∨ n ∈ b := by
  change LIST_TO_SET _ n ↔ _
  rw [MEM_LIST_UNION]
  rfl

theorem injectiveVars : SUBSET (LIST_TO_SET (tvars injectiveBody)) (LIST_TO_SET (tyvars (typeof injectiveBody))) := by
  intro n
  simp [LIST_TO_SET,injectiveBody,FAx1,FAx2,objForall,objImplies,equation,overloading_holSyntax.Equal,
    x1,x2,g,tvars,typeof,codomain,Fun,A,B,overloading_holSyntax.Bool,tyvars,FOLDR,memUnionVars]
  grind

theorem surjectiveVars : SUBSET (LIST_TO_SET (tvars surjectiveBody)) (LIST_TO_SET (tyvars (typeof surjectiveBody))) := by
  intro n
  simp [LIST_TO_SET,surjectiveBody,FAy,EXx,objForall,objExists,equation,overloading_holSyntax.Equal,
    x,y,g,tvars,typeof,codomain,Fun,A,B,overloading_holSyntax.Bool,tyvars,FOLDR,memUnionVars]
  grind

theorem funOk {sg : sig} (s : is_std_sig sg) {a b : type}
    (p : type_ok (tysof sg) a) (q : type_ok (tysof sg) b) : type_ok (tysof sg) (Fun a b) := by
  rw [Fun,type_ok]
  exact ⟨s.1,p,q,trivial⟩

theorem boolOk {sg : sig} (s : is_std_sig sg) : type_ok (tysof sg) overloading_holSyntax.Bool := by
  rw [overloading_holSyntax.Bool,type_ok]
  exact ⟨s.2.1,trivial⟩

theorem quantOk {sg : sig} (s : is_std_sig sg) (n z : mlstring) (t : type) (p : term)
    (f : FLOOKUP (tmsof sg) n = some (quantType A)) (u : type_ok (tysof sg) t)
    (w : term_ok sg p) (v : has_type p overloading_holSyntax.Bool) :
    term_ok sg (Comb (Const n (quantType t)) (Abs (Var z t) p)) := by
  refine ⟨⟨_,f,funOk s (funOk s u (boolOk s)) (boolOk s),[(t,A)],?_⟩,
    ⟨_,_,rfl,u,w⟩,_,.comb .const (.abs v)⟩
  simp [quantType,Fun,overloading_holSyntax.Bool,TYPE_SUBST,MAP,A,REV_ASSOCD]

theorem injectiveOk {sg : sig} (s : is_std_sig sg)
    (i : FLOOKUP (tmsof sg) (mlit "==>") = some binaryBool)
    (f : FLOOKUP (tmsof sg) (mlit "!") = some (quantType A)) : term_ok sg injectiveBody := by
  have a : type_ok (tysof sg) A := by simp [A,type_ok]
  have b : type_ok (tysof sg) B := by simp [B,type_ok]
  have k := funOk s a b
  have l : term_ok sg (Comb g x1 === Comb g x2) :=
    (term_ok_equation _ _ _ s).mpr ⟨⟨k,a,_,.comb .var .var⟩,⟨k,a,_,.comb .var .var⟩,rfl⟩
  have r : term_ok sg (x1 === x2) := (term_ok_equation _ _ _ s).mpr ⟨a,a,rfl⟩
  have pl := (welltyped_equation _ _).mp (term_ok_welltyped _ _ l)
  have pr := (welltyped_equation _ _).mp (term_ok_welltyped _ _ r)
  have h := boolOk s
  have ci : term_ok sg (Const (mlit "==>") binaryBool) :=
    ⟨_,i,funOk s h (funOk s h h),is_instance_refl _⟩
  refine ⟨_,_,rfl,k,quantOk s _ _ _ _ f a (quantOk s _ _ _ _ f a ?_ ?_) ?_⟩
  · exact ⟨⟨ci,l,_,.comb .const pl⟩,r,_,.comb (.comb .const pl) pr⟩
  · exact .comb (.comb .const pl) pr
  · exact .comb .const (.abs (.comb (.comb .const pl) pr))

theorem surjectiveOk {sg : sig} (s : is_std_sig sg)
    (f : FLOOKUP (tmsof sg) (mlit "!") = some (quantType A))
    (e : FLOOKUP (tmsof sg) (mlit "?") = some (quantType A)) : term_ok sg surjectiveBody := by
  have a : type_ok (tysof sg) A := by simp [A,type_ok]
  have b : type_ok (tysof sg) B := by simp [B,type_ok]
  have k := funOk s a b
  have l : term_ok sg (y === Comb g x) :=
    (term_ok_equation _ _ _ s).mpr ⟨b,⟨k,a,_,.comb .var .var⟩,rfl⟩
  have pl := (welltyped_equation _ _).mp (term_ok_welltyped _ _ l)
  exact ⟨_,_,rfl,k,quantOk s _ _ _ _ f b (quantOk s _ _ _ _ e a l pl) (.comb .const (.abs pl))⟩

theorem infiniteOk {sg : sig} (s : is_std_sig sg) (u : type_ok (tysof sg) Ind)
    (a : FLOOKUP (tmsof sg) (mlit "/\\") = some binaryBool)
    (e : FLOOKUP (tmsof sg) (mlit "?") = some (quantType A))
    (n : FLOOKUP (tmsof sg) (mlit "~") = some (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))
    (i : FLOOKUP (tmsof sg) (mlit "ONE_ONE") = some predicateType)
    (j : FLOOKUP (tmsof sg) (mlit "ONTO") = some predicateType) :
    term_ok sg (Exh (objAnd (One_One h) (objNot (Onto h)))) := by
  have z := boolOk s
  have k := funOk s u u
  have app : ∀ c, FLOOKUP (tmsof sg) c = some predicateType →
      term_ok sg (Comb (Const c (Fun (Fun Ind Ind) overloading_holSyntax.Bool)) h) := by
    intro c l
    refine ⟨⟨_,l,funOk s k z,[(Ind,A),(Ind,B)],?_⟩,k,_,.comb .const .var⟩
    have ne : mlit "A" ≠ mlit "B" := by simp [mlit]; decide
    simp [predicateType,Fun,TYPE_SUBST,A,B,MAP,REV_ASSOCD,ne,overloading_holSyntax.Bool]
  refine quantOk s _ _ _ _ e k ?_ ?_
  · exact ⟨⟨⟨_,a,funOk s z (funOk s z z),is_instance_refl _⟩,app _ i,_,.comb .const (.comb .const .var)⟩,
      ⟨⟨_,n,funOk s z z,is_instance_refl _⟩,app _ j,_,.comb .const (.comb .const .var)⟩,_,
      .comb (.comb .const (.comb .const .var)) (.comb .const (.comb .const .var))⟩
  · exact .comb (.comb .const (.comb .const .var)) (.comb .const (.comb .const .var))

theorem lookupDefinition (c : List update) (x y : mlstring) (t : term) :
    FLOOKUP (ctxt_tmsof (ConstDef x t :: c)) y =
      if y = x then some (typeof t) else FLOOKUP (ctxt_tmsof c) y := by
  simp [ctxt_tmsof,ConstDef,const_list,FLAT,MAP,consts_of_upd,alist_to_fmap,FLOOKUP,FUPDATE]

end Aux.M14PartC
open Aux.M14PartC
namespace overloading_holAxiomsSyntax
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra overloading_holBoolSyntax

theorem infinity_extends : ∀ ctxt,
    theory_ok (thyof ctxt) ∧
    DISJOINT (FDOM (ctxt_tmsof ctxt)) (IMAGE implode (LIST_TO_SET [lit "ONE_ONE", lit "ONTO"])) ∧
    mlit "ind" ∉ FDOM (ctxt_tysof ctxt) ∧
    FLOOKUP (ctxt_tmsof ctxt) (mlit "==>") = some (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) ∧
    FLOOKUP (ctxt_tmsof ctxt) (mlit "/\\") = some (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) ∧
    FLOOKUP (ctxt_tmsof ctxt) (mlit "!") = some (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool) ∧
    FLOOKUP (ctxt_tmsof ctxt) (mlit "?") = some (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool) ∧
    FLOOKUP (ctxt_tmsof ctxt) (mlit "~") = some (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool) →
    «extends» (mk_infinity_ctxt ctxt) ctxt := by
  rintro c ⟨T,d,ind,i,a,f,e,n⟩
  let u := ConstDef (mlit "ONE_ONE") injectiveBody
  let v := ConstDef (mlit "ONTO") surjectiveBody
  let w := NewType (mlit "ind") 0
  have fresh : ∀ s ∈ [lit "ONE_ONE",lit "ONTO"], ¬ IN (implode s) (FDOM (ctxt_tmsof c)) := by
    intro z k h
    have p : INTER (FDOM (ctxt_tmsof c)) (IMAGE implode (LIST_TO_SET [lit "ONE_ONE",lit "ONTO"]))
        (implode z) := ⟨h,z,rfl,k⟩
    unfold DISJOINT at d
    rw [d] at p
    exact p
  have hu : updates u c := ConstDef_updates _ _ _
    ⟨T,injectiveOk T.2.2 i f,fresh _ (.head _),closedInjective,injectiveVars⟩
  have ne : mlit "ONTO" ≠ mlit "ONE_ONE" := by simp [mlit]; decide
  have fv : ¬ IN (mlit "ONTO") (FDOM (ctxt_tmsof (u::c))) := by
    change ¬ (FLOOKUP (ctxt_tmsof (u::c)) (mlit "ONTO")).isSome = true
    unfold u
    rw [lookupDefinition,if_neg ne]
    exact fresh _ (.tail _ (.head _))
  have hv : updates v (u::c) := ConstDef_updates _ _ _
    ⟨updates_theory_ok _ _ hu T,term_ok_updates _ _ _ hu (surjectiveOk T.2.2 f e),
      fv,closedSurjective,surjectiveVars⟩
  have hw : updates w (v::u::c) := .new_type ind
  have ex : «extends» (w::v::u::c) c :=
    .step _ _ _ ⟨_,rfl,hw⟩ (.step _ _ _ ⟨_,rfl,hv⟩ (.step _ _ _ ⟨_,rfl,hu⟩ (.refl _)))
  have lu : FLOOKUP (ctxt_tmsof (u::c)) (mlit "ONE_ONE") = some predicateType := by
    unfold u
    rw [lookupDefinition,if_pos rfl]
    rfl
  have lv : FLOOKUP (ctxt_tmsof (v::u::c)) (mlit "ONTO") = some predicateType := by
    unfold v
    rw [lookupDefinition,if_pos rfl]
    rfl
  have ti : type_ok (ctxt_tysof (w::v::u::c)) Ind := by
    rw [Ind,type_ok]
    refine ⟨?_,trivial⟩
    change (if mlit "ind" = mlit "ind" then some 0 else FLOOKUP (ctxt_tysof c) (mlit "ind")) = some 0
    rw [if_pos rfl]
  have lift := fun k t => FLOOKUP_tmsof_extends k t _ _ ex
  have ok := infiniteOk (is_std_sig_extends _ _ ex T.2.2) ti (lift _ _ a) (lift _ _ e) (lift _ _ n)
    (FLOOKUP_tmsof_updates _ _ _ _ hw (FLOOKUP_tmsof_updates _ _ _ _ hv lu))
    (FLOOKUP_tmsof_updates _ _ _ _ hw lv)
  exact RTC.step _ _ _ ⟨_,rfl,updates.new_axiom
    (.comb .const (.abs (.comb (.comb .const (.comb .const .var)) (.comb .const (.comb .const .var))))) ok⟩ ex

end overloading_holAxiomsSyntax
