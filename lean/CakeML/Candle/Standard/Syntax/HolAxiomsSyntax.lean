import CakeML.Candle.Standard.Syntax.HolBoolSyntax

noncomputable section
open Classical
namespace holAxiomsSyntax
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra holBoolSyntax

local infix:50 " ≐ " => holSyntax.equation

/- HOL4: Overload A[local] = ``Tyvar «A»`` -/
abbrev A := Tyvar (mlit "A")

/- HOL4: Overload B[local] = ``Tyvar «B»`` -/
abbrev B := Tyvar (mlit "B")

/- HOL4: Overload x[local] = ``Var «x» A`` -/
abbrev x := Var (mlit "x") A

/- HOL4: Overload g[local] = ``Var «f» (Fun A B)`` -/
abbrev g := Var (mlit "f") (Fun A B)

/- HOL4: Definition mk_eta_ctxt_def:
  mk_eta_ctxt ctxt = NewAxiom ((Abs x (Comb g x)) === g)::ctxt -/
def mk_eta_ctxt (ctxt : List update) := NewAxiom ((Abs x (Comb g x)) ≐ g)::ctxt

/- HOL4: Overload Select = ``λty. Const «@» (Fun (Fun ty Bool) ty)`` -/
abbrev Select := fun ty => Const (mlit "@") (Fun (Fun ty holSyntax.Bool) ty)

/- HOL4: Overload P[local] = ``Var «P» (Fun A Bool)`` -/
abbrev P := Var (mlit "P") (Fun A holSyntax.Bool)

/- HOL4: Definition mk_select_ctxt_def:
  mk_select_ctxt ctxt =
    NewAxiom (Implies (Comb P x) (Comb P (Comb (Select A) P))) ::
    NewConst «@» (Fun (Fun A Bool) A) ::
    ctxt -/
def mk_select_ctxt (ctxt : List update) :=
    NewAxiom (Implies (Comb P x) (Comb P (Comb (Select A) P))) ::
    NewConst (mlit "@") (Fun (Fun A holSyntax.Bool) A) ::
    ctxt



/- HOL4: Overload One_One = ``λf. Comb (Const «ONE_ONE» (Fun (typeof f) Bool)) f`` -/
abbrev One_One := fun f => Comb (Const (mlit "ONE_ONE") (Fun (typeof f) holSyntax.Bool)) f

/- HOL4: Overload Onto = ``λf. Comb (Const «ONTO» (Fun (typeof f) Bool)) f`` -/
abbrev Onto := fun f => Comb (Const (mlit "ONTO") (Fun (typeof f) holSyntax.Bool)) f

/- HOL4: Overload Ind = ``Tyapp «ind» []`` -/
abbrev Ind := Tyapp (mlit "ind") []

/- HOL4: Overload EXx[local] = ``Exists «x» A`` -/
abbrev EXx := holBoolSyntax.Exists (mlit "x") A

/- HOL4: Overload x1[local] = ``Var «x1» A`` -/
abbrev x1 := Var (mlit "x1") A

/- HOL4: Overload FAx1[local] = ``Forall «x1» A`` -/
abbrev FAx1 := Forall (mlit "x1") A

/- HOL4: Overload x2[local] = ``Var «x2» A`` -/
abbrev x2 := Var (mlit "x2") A

/- HOL4: Overload FAx2[local] = ``Forall «x2» A`` -/
abbrev FAx2 := Forall (mlit "x2") A

/- HOL4: Overload y[local] = ``Var «y» B`` -/
abbrev y := Var (mlit "y") B

/- HOL4: Overload FAy[local] = ``Forall «y» B`` -/
abbrev FAy := Forall (mlit "y") B

/- HOL4: Overload h[local] = ``Var «f» (Fun Ind Ind)`` -/
abbrev h := Var (mlit "f") (Fun Ind Ind)

/- HOL4: Overload Exh[local] = ``Exists «f» (Fun Ind Ind)`` -/
abbrev Exh := holBoolSyntax.Exists (mlit "f") (Fun Ind Ind)

/- HOL4: Definition mk_infinity_ctxt_def:
  mk_infinity_ctxt ctxt =
    NewAxiom (Exh (And (One_One h) (Not (Onto h)))) ::
    NewType «ind» 0 ::
    ConstDef «ONTO» (Abs g (FAy (EXx (y === Comb g x)))) ::
    ConstDef «ONE_ONE»
      (Abs g (FAx1 (FAx2 (Implies (Comb g x1 === Comb g x2) (x1 === x2))))) ::
    ctxt -/
def mk_infinity_ctxt (ctxt : List update) :=
    NewAxiom (Exh (holBoolSyntax.And (One_One h) (holBoolSyntax.Not (Onto h)))) ::
    NewType (mlit "ind") 0 ::
    ConstDef (mlit "ONTO") (Abs g (FAy (EXx (y ≐ Comb g x)))) ::
    ConstDef (mlit "ONE_ONE")
      (Abs g (FAx1 (FAx2 (Implies (Comb g x1 ≐ Comb g x2) (x1 ≐ x2))))) ::
    ctxt

/- HOL4: ∀ctxt. is_std_sig (sigof ctxt) ⇒ mk_eta_ctxt ctxt extends ctxt -/
open Aux.M24PartC

theorem eta_extends :
    ∀ ctxt, is_std_sig (ctxt_sigof ctxt) → holSyntax.extends (mk_eta_ctxt ctxt) ctxt := by
  intro c hs
  have ht : term_ok (ctxt_sigof c) (Abs x (Comb g x) ≐ g) := by
    exact okEq hs (okLam okTyVar (okApp (okVar (okArrow hs okTyVar okTyVar)) (okVar okTyVar) rfl)) (okVar (okArrow hs okTyVar okTyVar)) rfl
  exact .step _ c _ ⟨_,rfl,.new_axiom ((WELLTYPED _).mp (term_ok_welltyped _ _ ht)) ht⟩ (.refl _)

/- HOL4: ∀ctxt. is_std_sig (sigof ctxt) ∧
           «@» ∉ FDOM (tmsof ctxt) ∧
           (FLOOKUP (tmsof ctxt) «==>» = SOME (Fun Bool (Fun Bool Bool)))
    ⇒ mk_select_ctxt ctxt extends ctxt -/
theorem select_extends :
    ∀ ctxt, is_std_sig (ctxt_sigof ctxt) ∧
      mlit "@" ∉ FDOM (ctxt_tmsof ctxt) ∧
      FLOOKUP (ctxt_tmsof ctxt) (mlit "==>") = some (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool)) →
      holSyntax.extends (mk_select_ctxt ctxt) ctxt := by
  rintro c ⟨h,hfresh,hi⟩
  let u := NewConst (mlit "@") (Fun (Fun A holSyntax.Bool) A)
  have hu : updates u c := .new_constant hfresh (okArrow h (okArrow h okTyVar (boolOk h)) okTyVar)
  have hs := is_std_sig_extends c (u :: c) (.step _ _ _ ⟨_,rfl,hu⟩ (.refl _)) h
  have hm := FLOOKUP_tmsof_updates _ _ _ _ hu hi
  have hn : FLOOKUP (ctxt_tmsof (u :: c)) (mlit "@") = some (Fun (Fun A holSyntax.Bool) A) := by
    change (if mlit "@" = mlit "@" then some (Fun (Fun A holSyntax.Bool) A) else FLOOKUP (ctxt_tmsof c) (mlit "@")) = _
    rw [if_pos rfl]
  have ht : term_ok (ctxt_sigof (u :: c)) (Implies (Comb P x) (Comb P (Comb (Select A) P))) := by
    exact (binaryOk hs hm _ _).mpr ⟨okApp (okVar (okArrow hs okTyVar (boolOk hs))) (okVar okTyVar) rfl,
      okApp (okVar (okArrow hs okTyVar (boolOk hs))) (okApp (constOk hn (okArrow hs (okArrow hs okTyVar (boolOk hs)) okTyVar)) (okVar (okArrow hs okTyVar (boolOk hs))) rfl) rfl,rfl,rfl⟩
  exact .step _ (u :: c) _ ⟨_,rfl,.new_axiom ((WELLTYPED _).mp (term_ok_welltyped _ _ ht)) ht⟩
    (.step _ c _ ⟨_,rfl,hu⟩ (.refl _))

/- HOL4: ∃i. ty = REV_ASSOCD (Tyvar a) i b -/
theorem tyvar_inst_exists {α : Type} [Nonempty α] (ty : α) (a : mlstring) (b : α) :
    ∃ i, ty = REV_ASSOCD (Tyvar a) i b := by
  exact ⟨[(ty,Tyvar a)],by simp [REV_ASSOCD]⟩

/- HOL4: ∀ctxt. theory_ok (thyof ctxt) ∧
           DISJOINT (FDOM (tmsof ctxt)) (IMAGE strlit {"ONE_ONE";"ONTO"}) ∧
           «ind» ∉ FDOM (tysof ctxt) ∧
           (FLOOKUP (tmsof ctxt) «==>» = SOME (Fun Bool (Fun Bool Bool))) ∧
           (FLOOKUP (tmsof ctxt) «/\\» = SOME (Fun Bool (Fun Bool Bool))) ∧
           (FLOOKUP (tmsof ctxt) «!» = SOME (Fun (Fun A Bool) Bool)) ∧
           (FLOOKUP (tmsof ctxt) «?» = SOME (Fun (Fun A Bool) Bool)) ∧
           (FLOOKUP (tmsof ctxt) «~» = SOME (Fun Bool Bool))
       ⇒ mk_infinity_ctxt ctxt extends ctxt -/
set_option maxHeartbeats 500000 in
theorem infinity_extends :
    ∀ ctxt, theory_ok (thyof ctxt) ∧
      DISJOINT (FDOM (ctxt_tmsof ctxt)) (IMAGE strlit (LIST_TO_SET [lit "ONE_ONE", lit "ONTO"])) ∧
      mlit "ind" ∉ FDOM (ctxt_tysof ctxt) ∧
      FLOOKUP (ctxt_tmsof ctxt) (mlit "==>") = some (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool)) ∧
      FLOOKUP (ctxt_tmsof ctxt) (mlit "/\\") = some (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool)) ∧
      FLOOKUP (ctxt_tmsof ctxt) (mlit "!") = some (Fun (Fun A holSyntax.Bool) holSyntax.Bool) ∧
      FLOOKUP (ctxt_tmsof ctxt) (mlit "?") = some (Fun (Fun A holSyntax.Bool) holSyntax.Bool) ∧
      FLOOKUP (ctxt_tmsof ctxt) (mlit "~") = some (Fun holSyntax.Bool holSyntax.Bool) →
      holSyntax.extends (mk_infinity_ctxt ctxt) ctxt := by
  rintro c ⟨th,hd,hind,hi,ha,hf,he,hn⟩
  let one := Abs g (FAx1 (FAx2 (Implies (Comb g x1 ≐ Comb g x2) (x1 ≐ x2))))
  let onto := Abs g (FAy (EXx (y ≐ Comb g x)))
  let u := ConstDef (mlit "ONE_ONE") one
  let v := ConstDef (mlit "ONTO") onto
  let w := NewType (mlit "ind") 0
  have hu : updates u c := by
    have hs : is_std_sig (ctxt_sigof c) := th.2.2
    refine ConstDef_updates _ _ _ ⟨th,?_,newName hd (by decide),?_,?_⟩
    · exact okLam (okArrow hs okTyVar okTyVar) (okBinder hs hf okTyVar
        (okBinder hs hf okTyVar ((binaryOk hs hi _ _).mpr
          ⟨okEq hs (okApp (okVar (okArrow hs okTyVar okTyVar)) (okVar okTyVar) rfl) (okApp (okVar (okArrow hs okTyVar okTyVar)) (okVar okTyVar) rfl) rfl,okEq hs (okVar okTyVar) (okVar okTyVar) rfl,rfl,rfl⟩) rfl) rfl)
    · intro n t
      simp [one,g,x1,x2,FAx1,FAx2,Forall,Implies,equation,holSyntax.Equal,VFREE_IN] <;> grind
    · intro z
      simp [one,g,x1,x2,A,B,FAx1,FAx2,Forall,Implies,equation,holSyntax.Equal,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion] <;> grind
  have th' := updates_theory_ok _ _ hu th
  have hv : updates v (u :: c) := by
    have hs : is_std_sig (ctxt_sigof (u :: c)) := th'.2.2
    have hf' := FLOOKUP_tmsof_updates _ _ _ _ hu hf
    have he' := FLOOKUP_tmsof_updates _ _ _ _ hu he
    refine ConstDef_updates _ _ _ ⟨th',?_,freshDef (litNe (by decide)) (newName hd (by decide)),?_,?_⟩
    · exact okLam (okArrow hs okTyVar okTyVar) (okBinder hs hf' okTyVar
        (okBinder hs he' okTyVar (okEq hs (okVar okTyVar) (okApp (okVar (okArrow hs okTyVar okTyVar)) (okVar okTyVar) rfl) rfl) rfl) rfl)
    · intro n t
      simp [onto,g,x,y,FAy,EXx,Forall,holBoolSyntax.Exists,equation,holSyntax.Equal,VFREE_IN] <;> grind
    · intro z
      simp [onto,g,x,y,A,B,FAy,EXx,Forall,holBoolSyntax.Exists,equation,holSyntax.Equal,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion] <;> grind
  have hw : updates w (v :: u :: c) := .new_type hind
  let d := w :: v :: u :: c
  have ext : holSyntax.extends d c :=
    .step _ _ _ ⟨_,rfl,hw⟩ (.step _ _ _ ⟨_,rfl,hv⟩ (.step _ _ _ ⟨_,rfl,hu⟩ (.refl _)))
  have hs := is_std_sig_extends c d ext th.2.2
  have indOk : type_ok (ctxt_tysof d) Ind := by
    rw [show Ind = Tyapp (mlit "ind") [] from rfl,type_ok]
    refine ⟨?_,trivial⟩
    change (if mlit "ind" = mlit "ind" then some 0 else FLOOKUP (ctxt_tysof c) (mlit "ind")) = some 0
    rw [if_pos rfl]
  have inst (n : mlstring)
      (hl : FLOOKUP (ctxt_tmsof d) n = some (Fun (Fun A B) holSyntax.Bool)) :
      term_ok (ctxt_sigof d) (Const n (Fun (Fun Ind Ind) holSyntax.Bool)) := by
    refine ⟨_,hl,okArrow hs (okArrow hs indOk indOk) (boolOk hs),[(Ind,A),(Ind,B)],?_⟩
    have hba : mlit "B" ≠ mlit "A" := litNe (by decide)
    simp [Fun,holSyntax.Bool,A,B,TYPE_SUBST,MAP,REV_ASSOCD,hba]
  have ho := inst (mlit "ONE_ONE") (by
    change FLOOKUP (ctxt_tmsof (v :: u :: c)) _ = _
    unfold v u
    rw [lookDef,if_neg (litNe (by decide)),lookDef,if_pos rfl]
    rfl)
  have ht := inst (mlit "ONTO") (by
    change FLOOKUP (ctxt_tmsof (v :: u :: c)) _ = _
    unfold v
    rw [lookDef,if_pos rfl]
    rfl)
  have ha' := FLOOKUP_tmsof_extends _ _ c d ext ha
  have hn' := FLOOKUP_tmsof_extends _ _ c d ext hn
  have he' := FLOOKUP_tmsof_extends _ _ c d ext he
  have ok : term_ok (ctxt_sigof d) (Exh (holBoolSyntax.And (One_One h) (holBoolSyntax.Not (Onto h)))) := by
    have hh : term_ok (ctxt_sigof d) h := okVar (okArrow hs indOk indOk)
    exact okBinder hs he' (okArrow hs indOk indOk) ((binaryOk hs ha' _ _).mpr
      ⟨okApp ho hh rfl,okApp (constOk hn' (okArrow hs (boolOk hs) (boolOk hs))) (okApp ht hh rfl) rfl,
        rfl,rfl⟩) rfl
  exact .step _ d _ ⟨_,rfl,.new_axiom ((WELLTYPED _).mp (term_ok_welltyped _ _ ok)) ok⟩ ext

end holAxiomsSyntax
