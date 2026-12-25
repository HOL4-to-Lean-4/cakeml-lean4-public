import CakeML.Candle.Standard.Syntax.HolSyntaxExtra

noncomputable section
open Classical
namespace holBoolSyntax
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra

local infix:50 " ≐ " => holSyntax.equation

/- HOL4: Overload True = ``Const «T» Bool`` -/
abbrev True := Const (mlit "T") holSyntax.Bool

/- HOL4: Overload And = ``λp1 p2. Comb (Comb (Const «/\\» (Fun Bool (Fun Bool Bool))) p1) p2`` -/
abbrev And := fun p1 p2 => Comb (Comb (Const (mlit "/\\") (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool))) p1) p2

/- HOL4: Overload Implies = ``λp1 p2. Comb (Comb (Const «==>» (Fun Bool (Fun Bool Bool))) p1) p2`` -/
abbrev Implies := fun p1 p2 => Comb (Comb (Const (mlit "==>") (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool))) p1) p2

/- HOL4: Overload Forall = ``λx ty p. Comb (Const «!» (Fun (Fun ty Bool) Bool)) (Abs (Var x ty) p)`` -/
abbrev Forall := fun x ty p => Comb (Const (mlit "!") (Fun (Fun ty holSyntax.Bool) holSyntax.Bool)) (Abs (Var x ty) p)

/- HOL4: Overload Exists = ``λx ty p. Comb (Const «?» (Fun (Fun ty Bool) Bool)) (Abs (Var x ty) p)`` -/
abbrev Exists := fun x ty p => Comb (Const (mlit "?") (Fun (Fun ty holSyntax.Bool) holSyntax.Bool)) (Abs (Var x ty) p)

/- HOL4: Overload Or = ``λp1 p2. Comb (Comb (Const «\\/» (Fun Bool (Fun Bool Bool))) p1) p2`` -/
abbrev Or := fun p1 p2 => Comb (Comb (Const (mlit "\\/") (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool))) p1) p2

/- HOL4: Overload False = ``Const «F» Bool`` -/
abbrev False := Const (mlit "F") holSyntax.Bool

/- HOL4: Overload Not = ``λp. Comb (Const «~» (Fun Bool Bool)) p`` -/
abbrev Not := fun p => Comb (Const (mlit "~") (Fun holSyntax.Bool holSyntax.Bool)) p

/- HOL4: Overload p[local] = ``Var «p» Bool`` -/
abbrev p := Var (mlit "p") holSyntax.Bool

/- HOL4: Overload FAp[local] = ``Forall «p» Bool`` -/
abbrev FAp := Forall (mlit "p") holSyntax.Bool

/- HOL4: Overload q[local] = ``Var «q» Bool`` -/
abbrev q := Var (mlit "q") holSyntax.Bool

/- HOL4: Overload FAq[local] = ``Forall «q» Bool`` -/
abbrev FAq := Forall (mlit "q") holSyntax.Bool

/- HOL4: Overload r[local] = ``Var «r» Bool`` -/
abbrev r := Var (mlit "r") holSyntax.Bool

/- HOL4: Overload FAr[local] = ``Forall «r» Bool`` -/
abbrev FAr := Forall (mlit "r") holSyntax.Bool

/- HOL4: Overload f[local] = ``Var «f» (Fun Bool (Fun Bool Bool))`` -/
abbrev f := Var (mlit "f") (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool))

/- HOL4: Overload A[local] = ``Tyvar «A»`` -/
abbrev A := Tyvar (mlit "A")

/- HOL4: Overload P[local] = ``Var «P» (Fun A Bool)`` -/
abbrev P := Var (mlit "P") (Fun A holSyntax.Bool)

/- HOL4: Overload x[local] = ``Var «x» A`` -/
abbrev x := Var (mlit "x") A

/- HOL4: Overload FAx[local] = ``Forall «x» A`` -/
abbrev FAx := Forall (mlit "x") A

/- HOL4: Definition TrueDef_def:
  TrueDef = Abs p p === Abs p p -/
def TrueDef := Abs p p ≐ Abs p p

/- HOL4: Definition AndDef_def:
  AndDef = Abs p (Abs q (Abs f (Comb (Comb f p) q) === Abs f (Comb (Comb f True) True))) -/
def AndDef := Abs p (Abs q (Abs f (Comb (Comb f p) q) ≐ Abs f (Comb (Comb f True) True)))

/- HOL4: Definition ImpliesDef_def:
  ImpliesDef = Abs p (Abs q (And p q === p)) -/
def ImpliesDef := Abs p (Abs q (And p q ≐ p))

/- HOL4: Definition ForallDef_def:
  ForallDef = Abs P (P === Abs x True) -/
def ForallDef := Abs P (P ≐ Abs x True)

/- HOL4: Definition ExistsDef_def:
  ExistsDef = Abs P (FAq (Implies (FAx (Implies (Comb P x) q)) q)) -/
def ExistsDef := Abs P (FAq (Implies (FAx (Implies (Comb P x) q)) q))

/- HOL4: Definition OrDef_def:
  OrDef = Abs p (Abs q (FAr (Implies (Implies p r) (Implies (Implies q r) r)))) -/
def OrDef := Abs p (Abs q (FAr (Implies (Implies p r) (Implies (Implies q r) r))))

/- HOL4: Definition FalseDef_def:
  FalseDef = FAp p -/
def FalseDef := FAp p

/- HOL4: Definition NotDef_def:
  NotDef = Abs p (Implies p False) -/
def NotDef := Abs p (Implies p False)

/- HOL4: Definition mk_bool_ctxt_def:
  mk_bool_ctxt ctxt =
    ConstDef «~» NotDef ::
    ConstDef «F» FalseDef ::
    ConstDef «\\/» OrDef ::
    ConstDef «?» ExistsDef ::
    ConstDef «!» ForallDef ::
    ConstDef «==>» ImpliesDef ::
    ConstDef «/\\» AndDef ::
    ConstDef «T»  TrueDef ::
    ctxt -/
def mk_bool_ctxt (ctxt : List update) :=
    ConstDef (mlit "~") NotDef ::
    ConstDef (mlit "F") FalseDef ::
    ConstDef (mlit "\\/") OrDef ::
    ConstDef (mlit "?") ExistsDef ::
    ConstDef (mlit "!") ForallDef ::
    ConstDef (mlit "==>") ImpliesDef ::
    ConstDef (mlit "/\\") AndDef ::
    ConstDef (mlit "T")  TrueDef ::
    ctxt

/- HOL4: Definition is_true_sig_def:
  is_true_sig tmsig ⇔ FLOOKUP tmsig «T» = SOME Bool -/
def is_true_sig (tmsig : tmsig) : Prop := FLOOKUP tmsig (mlit "T") = some holSyntax.Bool

/- HOL4: Definition is_false_sig_def:
  is_false_sig tmsig ⇔ FLOOKUP tmsig «F» = SOME Bool -/
def is_false_sig (tmsig : tmsig) : Prop := FLOOKUP tmsig (mlit "F") = some holSyntax.Bool

/- HOL4: Definition is_implies_sig_def:
  is_implies_sig tmsig ⇔ FLOOKUP tmsig «==>» = SOME (Fun Bool (Fun Bool Bool)) -/
def is_implies_sig (tmsig : tmsig) : Prop := FLOOKUP tmsig (mlit "==>") = some (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool))

/- HOL4: Definition is_and_sig_def:
  is_and_sig tmsig ⇔ FLOOKUP tmsig «/\\» = SOME (Fun Bool (Fun Bool Bool)) -/
def is_and_sig (tmsig : tmsig) : Prop := FLOOKUP tmsig (mlit "/\\") = some (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool))

/- HOL4: Definition is_or_sig_def:
  is_or_sig tmsig ⇔ FLOOKUP tmsig «\\/» = SOME (Fun Bool (Fun Bool Bool)) -/
def is_or_sig (tmsig : tmsig) : Prop := FLOOKUP tmsig (mlit "\\/") = some (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool))

/- HOL4: Definition is_not_sig_def:
  is_not_sig tmsig ⇔ FLOOKUP tmsig «~» = SOME (Fun Bool Bool) -/
def is_not_sig (tmsig : tmsig) : Prop := FLOOKUP tmsig (mlit "~") = some (Fun holSyntax.Bool holSyntax.Bool)

/- HOL4: Definition is_forall_sig_def:
  is_forall_sig tmsig ⇔ FLOOKUP tmsig «!» = SOME (Fun (Fun A Bool) Bool) -/
def is_forall_sig (tmsig : tmsig) : Prop := FLOOKUP tmsig (mlit "!") = some (Fun (Fun A holSyntax.Bool) holSyntax.Bool)

/- HOL4: Definition is_exists_sig_def:
  is_exists_sig tmsig ⇔ FLOOKUP tmsig «?» = SOME (Fun (Fun A Bool) Bool) -/
def is_exists_sig (tmsig : tmsig) : Prop := FLOOKUP tmsig (mlit "?") = some (Fun (Fun A holSyntax.Bool) holSyntax.Bool)

/- HOL4: Definition is_bool_sig_def:
  is_bool_sig (sig:sig) ⇔
  is_std_sig sig ∧
  is_true_sig (tmsof sig) ∧
  is_false_sig (tmsof sig) ∧
  is_implies_sig (tmsof sig) ∧
  is_and_sig (tmsof sig) ∧
  is_or_sig (tmsof sig) ∧
  is_not_sig (tmsof sig) ∧
  is_forall_sig (tmsof sig) ∧
  is_exists_sig (tmsof sig) -/
def is_bool_sig (sig:sig) : Prop :=
  is_std_sig sig ∧
  is_true_sig (tmsof sig) ∧
  is_false_sig (tmsof sig) ∧
  is_implies_sig (tmsof sig) ∧
  is_and_sig (tmsof sig) ∧
  is_or_sig (tmsof sig) ∧
  is_not_sig (tmsof sig) ∧
  is_forall_sig (tmsof sig) ∧
  is_exists_sig (tmsof sig)

end holBoolSyntax

namespace Aux.M24PartC
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra

theorem litNe {a b : String} (h : lit a ≠ lit b) : mlit a ≠ mlit b :=
  fun e => h (mlstring.implode.inj e)

theorem lookDef (n k : mlstring) (t : term) (c : List update) :
    FLOOKUP (ctxt_tmsof (ConstDef n t :: c)) k =
      if k = n then some (typeof t) else FLOOKUP (ctxt_tmsof c) k := by
  rfl

theorem freshDef {n k : mlstring} {t : term} {c : List update} (h : k ≠ n)
    (m : k ∉ FDOM (ctxt_tmsof c)) : k ∉ FDOM (ctxt_tmsof (ConstDef n t :: c)) := by
  change ¬ (FLOOKUP _ k).isSome = true
  rw [lookDef, if_neg h]
  exact m

theorem combOk {s : sig} {l r : term} {a b : holSyntax.type}
    (hl : term_ok s l) (ht : typeof l = Fun a b) :
    term_ok s (Comb l r) ↔ term_ok s r ∧ typeof r = a := by
  constructor
  · rintro ⟨_,hr,h⟩
    obtain ⟨_,_,ty,he⟩ := (WELLTYPED_CLAUSES.2.2.1 ..).mp h
    rw [ht] at he
    simp [Fun] at he
    exact ⟨hr,he.1.symm⟩
  · rintro ⟨hr,he⟩
    exact ⟨hl,hr,(WELLTYPED_CLAUSES.2.2.1 ..).mpr
      ⟨term_ok_welltyped _ _ hl,term_ok_welltyped _ _ hr,b,by rw [he,ht]⟩⟩

theorem boolOk {s : sig} (hs : is_std_sig s) : type_ok s.1 holSyntax.Bool := by
  simp [holSyntax.Bool,type_ok,EVERY,LENGTH,hs.2.1]

theorem constOk {s : sig} {n : mlstring} {a : holSyntax.type}
    (h : FLOOKUP (tmsof s) n = some a) (ht : type_ok s.1 a) : term_ok s (Const n a) :=
  ⟨_,h,ht,[],(TYPE_SUBST_NIL _).symm⟩

theorem binaryOk {s : sig} (hs : is_std_sig s) {n : mlstring}
    (h : FLOOKUP (tmsof s) n = some (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool)))
    (l r : term) :
    term_ok s (Comb (Comb (Const n (Fun holSyntax.Bool (Fun holSyntax.Bool holSyntax.Bool))) l) r) ↔
      term_ok s l ∧ term_ok s r ∧ typeof l = holSyntax.Bool ∧ typeof r = holSyntax.Bool := by
  have hc := constOk h (by simp only [Aux.PartA.okFun hs.1,boolOk hs,and_self])
  have hl := combOk (r := l) hc (a := holSyntax.Bool) (b := Fun holSyntax.Bool holSyntax.Bool) rfl
  constructor
  · intro hr
    have hh := (combOk (a := holSyntax.Bool) (b := holSyntax.Bool) hr.1 rfl).mp hr
    exact ⟨(hl.mp hr.1).1,hh.1,(hl.mp hr.1).2,hh.2⟩
  · rintro ⟨tl,tr,el,er⟩
    exact (combOk (a := holSyntax.Bool) (b := holSyntax.Bool) (hl.mpr ⟨tl,el⟩) rfl).mpr ⟨tr,er⟩

theorem quantOk {s : sig} (hs : is_std_sig s) {n : mlstring}
    (h : FLOOKUP (tmsof s) n = some (Fun (Fun holBoolSyntax.A holSyntax.Bool) holSyntax.Bool))
    (z : mlstring) (a : holSyntax.type) (p : term) :
    term_ok s (Comb (Const n (Fun (Fun a holSyntax.Bool) holSyntax.Bool)) (Abs (Var z a) p)) ↔
      type_ok s.1 a ∧ term_ok s p ∧ typeof p = holSyntax.Bool := by
  have ha : term_ok s (Abs (Var z a) p) ↔ type_ok s.1 a ∧ term_ok s p := by
    simp [term_ok,tysof]; grind
  constructor
  · intro ht
    have hp := (combOk (a := Fun a holSyntax.Bool) (b := holSyntax.Bool) ht.1 rfl).mp ht
    have he := hp.2
    simp [typeof,Fun] at he
    exact ⟨(ha.mp hp.1).1,(ha.mp hp.1).2,he⟩
  · rintro ⟨ta,tp,ep⟩
    have hc : term_ok s (Const n (Fun (Fun a holSyntax.Bool) holSyntax.Bool)) := by
      refine ⟨_,h,?_,[(a,holBoolSyntax.A)],?_⟩
      · simp only [Aux.PartA.okFun hs.1,boolOk hs,ta,and_self]
      · simp [holBoolSyntax.A,Fun,holSyntax.Bool,TYPE_SUBST,REV_ASSOCD,MAP]
    exact (combOk (a := Fun a holSyntax.Bool) (b := holSyntax.Bool) hc rfl).mpr
      ⟨ha.mpr ⟨ta,tp⟩,by simp [typeof,ep]⟩

theorem okApp {s : sig} {l r : term} (hl : term_ok s l) (hr : term_ok s r)
    (he : typeof l = Fun (typeof r) (typeof (Comb l r))) : term_ok s (Comb l r) :=
  (combOk hl he).mpr ⟨hr,rfl⟩

theorem okLam {s : sig} {n : mlstring} {a : holSyntax.type} {p : term}
    (ha : type_ok s.1 a) (hp : term_ok s p) : term_ok s (Abs (Var n a) p) :=
  ⟨_,_,rfl,ha,hp⟩

theorem okVar {s : sig} {n : mlstring} {a : holSyntax.type}
    (ha : type_ok s.1 a) : term_ok s (Var n a) := ha

theorem okEq {s : sig} (hs : is_std_sig s) {l r : term} (hl : term_ok s l)
    (hr : term_ok s r) (he : typeof r = typeof l) : term_ok s (equation l r) :=
  (term_ok_equation _ _ _ hs).mpr ⟨hl,hr,he⟩

theorem okBinder {s : sig} (hs : is_std_sig s) {n z : mlstring} {a : holSyntax.type} {p : term}
    (h : FLOOKUP (tmsof s) n = some (Fun (Fun holBoolSyntax.A holSyntax.Bool) holSyntax.Bool))
    (ha : type_ok s.1 a) (hp : term_ok s p) (he : typeof p = holSyntax.Bool) :
    term_ok s (Comb (Const n (Fun (Fun a holSyntax.Bool) holSyntax.Bool)) (Abs (Var z a) p)) :=
  (quantOk hs h z a p).mpr ⟨ha,hp,he⟩

theorem newName {s : List string} {c : List update} {n : String}
    (h : DISJOINT (FDOM (ctxt_tmsof c)) (IMAGE strlit (LIST_TO_SET s)))
    (hm : lit n ∈ s) : mlit n ∉ FDOM (ctxt_tmsof c) :=
  fun hx => (Aux.PartA.disjointForall ..).mp h _ hx ⟨_,rfl,hm⟩

theorem memUnion {α : Type} (x : α) (l r : List α) :
    x ∈ LIST_UNION l r ↔ x ∈ l ∨ x ∈ r :=
  Iff.of_eq (congrFun (MEM_LIST_UNION l r) x)

theorem okArrow {s : sig} (hs : is_std_sig s) {a b : holSyntax.type}
    (ha : type_ok s.1 a) (hb : type_ok s.1 b) : type_ok s.1 (Fun a b) :=
  (Aux.PartA.okFun hs.1 ..).mpr ⟨ha,hb⟩

theorem okTyVar {s : tysig} {a : mlstring} : type_ok s (Tyvar a) := by simp [type_ok]

end Aux.M24PartC

namespace holBoolSyntax
open HOL mlstring holSyntaxLib holSyntax holSyntaxExtra Aux.M24PartC

/- HOL4: ∀ctxt.
      theory_ok (thyof ctxt) ∧
      DISJOINT (FDOM (tmsof ctxt)) (IMAGE strlit {"T";"F";"==>";"/\\";"\\/";"~";"!";"?"}) ⇒
      mk_bool_ctxt ctxt extends ctxt -/
set_option maxHeartbeats 650000 in
theorem bool_extends :
    ∀ ctxt, theory_ok (thyof ctxt) ∧
      DISJOINT (FDOM (ctxt_tmsof ctxt))
        (IMAGE strlit (LIST_TO_SET [lit "T", lit "F", lit "==>", lit "/\\", lit "\\/", lit "~", lit "!", lit "?"])) →
      holSyntax.extends (mk_bool_ctxt ctxt) ctxt := by
  rintro c0 ⟨th0,hd⟩
  have u0 : updates (ConstDef (mlit "T") TrueDef) c0 := by
    have hs : is_std_sig (ctxt_sigof c0) := th0.2.2
    refine ConstDef_updates _ _ _ ⟨th0,?_,?_,?_,?_⟩
    · refine okEq hs (okLam (boolOk hs) (okVar (boolOk hs))) (okLam (boolOk hs) (okVar (boolOk hs))) rfl
    · exact newName hd (by decide)
    · intro n ty
      simp [TrueDef,equation,holSyntax.Equal,VFREE_IN,p] <;> grind
    · intro v
      simp [TrueDef,equation,holSyntax.Equal,p,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion]
  let c1 := (ConstDef (mlit "T") TrueDef) :: c0
  have th1 : theory_ok (thyof c1) := updates_theory_ok _ _ u0 th0
  have u1 : updates (ConstDef (mlit "/\\") AndDef) c1 := by
    have hs : is_std_sig (ctxt_sigof c1) := th1.2.2
    refine ConstDef_updates _ _ _ ⟨th1,?_,?_,?_,?_⟩
    · refine okLam (boolOk hs) (okLam (boolOk hs) (okEq hs (okLam (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs))) (okApp (okApp (okVar (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (okVar (boolOk hs)) rfl) (okVar (boolOk hs)) rfl)) (okLam (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs))) (okApp (okApp (okVar (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (constOk ?_ (boolOk hs)) rfl) (constOk ?_ (boolOk hs)) rfl)) rfl))
      all_goals
        simp only [tmsof,c1,lookDef,↓reduceIte]
        repeat' first | rw [if_neg (litNe (by decide))] | rw [if_pos rfl]
        all_goals try rfl
    · repeat' (apply freshDef; · apply litNe; decide)
      exact newName hd (by decide)
    · intro n ty
      simp [AndDef,equation,holSyntax.Equal,VFREE_IN,p,q,f,holBoolSyntax.True] <;> grind
    · intro v
      simp [AndDef,equation,holSyntax.Equal,p,q,f,holBoolSyntax.True,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion]
  let c2 := (ConstDef (mlit "/\\") AndDef) :: c1
  have th2 : theory_ok (thyof c2) := updates_theory_ok _ _ u1 th1
  have u2 : updates (ConstDef (mlit "==>") ImpliesDef) c2 := by
    have hs : is_std_sig (ctxt_sigof c2) := th2.2.2
    refine ConstDef_updates _ _ _ ⟨th2,?_,?_,?_,?_⟩
    · refine okLam (boolOk hs) (okLam (boolOk hs) (okEq hs (okApp (okApp (constOk ?_ (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (okVar (boolOk hs)) rfl) (okVar (boolOk hs)) rfl) (okVar (boolOk hs)) rfl))
      all_goals
        simp only [tmsof,c1,c2,lookDef,↓reduceIte]
        repeat' first | rw [if_neg (litNe (by decide))] | rw [if_pos rfl]
        all_goals try rfl
    · repeat' (apply freshDef; · apply litNe; decide)
      exact newName hd (by decide)
    · intro n ty
      simp [ImpliesDef,equation,holSyntax.Equal,VFREE_IN,p,q,holBoolSyntax.And] <;> grind
    · intro v
      simp [ImpliesDef,equation,holSyntax.Equal,p,q,holBoolSyntax.And,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion]
  let c3 := (ConstDef (mlit "==>") ImpliesDef) :: c2
  have th3 : theory_ok (thyof c3) := updates_theory_ok _ _ u2 th2
  have u3 : updates (ConstDef (mlit "!") ForallDef) c3 := by
    have hs : is_std_sig (ctxt_sigof c3) := th3.2.2
    refine ConstDef_updates _ _ _ ⟨th3,?_,?_,?_,?_⟩
    · refine okLam (okArrow hs okTyVar (boolOk hs)) (okEq hs (okVar (okArrow hs okTyVar (boolOk hs))) (okLam okTyVar (constOk ?_ (boolOk hs))) rfl)
      all_goals
        simp only [tmsof,c1,c2,c3,lookDef,↓reduceIte]
        repeat' first | rw [if_neg (litNe (by decide))] | rw [if_pos rfl]
        all_goals try rfl
    · repeat' (apply freshDef; · apply litNe; decide)
      exact newName hd (by decide)
    · intro n ty
      simp [ForallDef,equation,holSyntax.Equal,VFREE_IN,P,x,holBoolSyntax.True] <;> grind
    · intro v
      simp [ForallDef,equation,holSyntax.Equal,P,x,holBoolSyntax.True,A,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion]
  let c4 := (ConstDef (mlit "!") ForallDef) :: c3
  have th4 : theory_ok (thyof c4) := updates_theory_ok _ _ u3 th3
  have u4 : updates (ConstDef (mlit "?") ExistsDef) c4 := by
    have hs : is_std_sig (ctxt_sigof c4) := th4.2.2
    refine ConstDef_updates _ _ _ ⟨th4,?_,?_,?_,?_⟩
    · refine okLam (okArrow hs okTyVar (boolOk hs)) (okBinder hs ?_ (boolOk hs) (okApp (okApp (constOk ?_ (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (okBinder hs ?_ okTyVar (okApp (okApp (constOk ?_ (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (okApp (okVar (okArrow hs okTyVar (boolOk hs))) (okVar okTyVar) rfl) rfl) (okVar (boolOk hs)) rfl) rfl) rfl) (okVar (boolOk hs)) rfl) rfl)
      all_goals
        simp only [tmsof,c1,c2,c3,c4,lookDef,↓reduceIte]
        repeat' first | rw [if_neg (litNe (by decide))] | rw [if_pos rfl]
        all_goals try rfl
    · repeat' (apply freshDef; · apply litNe; decide)
      exact newName hd (by decide)
    · intro n ty
      simp [ExistsDef,VFREE_IN,P,x,q,FAq,FAx,Forall,Implies] <;> grind
    · intro v
      simp [ExistsDef,P,x,q,FAq,FAx,Forall,Implies,A,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion]
  let c5 := (ConstDef (mlit "?") ExistsDef) :: c4
  have th5 : theory_ok (thyof c5) := updates_theory_ok _ _ u4 th4
  have u5 : updates (ConstDef (mlit "\\/") OrDef) c5 := by
    have hs : is_std_sig (ctxt_sigof c5) := th5.2.2
    refine ConstDef_updates _ _ _ ⟨th5,?_,?_,?_,?_⟩
    · refine okLam (boolOk hs) (okLam (boolOk hs) (okBinder hs ?_ (boolOk hs) (okApp (okApp (constOk ?_ (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (okApp (okApp (constOk ?_ (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (okVar (boolOk hs)) rfl) (okVar (boolOk hs)) rfl) rfl) (okApp (okApp (constOk ?_ (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (okApp (okApp (constOk ?_ (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (okVar (boolOk hs)) rfl) (okVar (boolOk hs)) rfl) rfl) (okVar (boolOk hs)) rfl) rfl) rfl))
      all_goals
        simp only [tmsof,c1,c2,c3,c4,c5,lookDef,↓reduceIte]
        repeat' first | rw [if_neg (litNe (by decide))] | rw [if_pos rfl]
        all_goals try rfl
    · repeat' (apply freshDef; · apply litNe; decide)
      exact newName hd (by decide)
    · intro n ty
      simp [OrDef,VFREE_IN,p,q,r,FAr,Forall,Implies] <;> grind
    · intro v
      simp [OrDef,p,q,r,FAr,Forall,Implies,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion]
  let c6 := (ConstDef (mlit "\\/") OrDef) :: c5
  have th6 : theory_ok (thyof c6) := updates_theory_ok _ _ u5 th5
  have u6 : updates (ConstDef (mlit "F") FalseDef) c6 := by
    have hs : is_std_sig (ctxt_sigof c6) := th6.2.2
    refine ConstDef_updates _ _ _ ⟨th6,?_,?_,?_,?_⟩
    · refine okBinder hs ?_ (boolOk hs) (okVar (boolOk hs)) rfl
      all_goals
        simp only [tmsof,c1,c2,c3,c4,c5,c6,lookDef,↓reduceIte]
        repeat' first | rw [if_neg (litNe (by decide))] | rw [if_pos rfl]
        all_goals try rfl
    · repeat' (apply freshDef; · apply litNe; decide)
      exact newName hd (by decide)
    · intro n ty
      simp [FalseDef,VFREE_IN,p,FAp,Forall] <;> grind
    · intro v
      simp [FalseDef,p,FAp,Forall,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion]
  let c7 := (ConstDef (mlit "F") FalseDef) :: c6
  have th7 : theory_ok (thyof c7) := updates_theory_ok _ _ u6 th6
  have u7 : updates (ConstDef (mlit "~") NotDef) c7 := by
    have hs : is_std_sig (ctxt_sigof c7) := th7.2.2
    refine ConstDef_updates _ _ _ ⟨th7,?_,?_,?_,?_⟩
    · refine okLam (boolOk hs) (okApp (okApp (constOk ?_ (okArrow hs (boolOk hs) (okArrow hs (boolOk hs) (boolOk hs)))) (okVar (boolOk hs)) rfl) (constOk ?_ (boolOk hs)) rfl)
      all_goals
        simp only [tmsof,c1,c2,c3,c4,c5,c6,c7,lookDef,↓reduceIte]
        repeat' first | rw [if_neg (litNe (by decide))] | rw [if_pos rfl]
        all_goals try rfl
    · repeat' (apply freshDef; · apply litNe; decide)
      exact newName hd (by decide)
    · intro n ty
      simp [NotDef,VFREE_IN,p,Implies,holBoolSyntax.False] <;> grind
    · intro v
      simp [NotDef,p,Implies,holBoolSyntax.False,
        LIST_TO_SET,tvars,typeof,codomain,tyvars,Fun,holSyntax.Bool,FOLDR,memUnion]
  exact .step _ _ _ ⟨_,rfl,u7⟩ (
    .step _ _ _ ⟨_,rfl,u6⟩ (
    .step _ _ _ ⟨_,rfl,u5⟩ (
    .step _ _ _ ⟨_,rfl,u4⟩ (
    .step _ _ _ ⟨_,rfl,u3⟩ (
    .step _ _ _ ⟨_,rfl,u2⟩ (
    .step _ _ _ ⟨_,rfl,u1⟩ (
    .step _ _ _ ⟨_,rfl,u0⟩ (
    .refl _))))))))

/- HOL4: mk_bool_ctxt init_ctxt extends init_ctxt -/
theorem bool_extends_init :
    holSyntax.extends (mk_bool_ctxt init_ctxt) init_ctxt := by
  apply bool_extends
  refine ⟨init_theory_ok,(Aux.PartA.disjointForall ..).mpr ?_⟩
  rintro x hx ⟨s,rfl,hs⟩
  have hm := (Aux.PartA.fmapDomList (const_list init_ctxt) (strlit s)).mp hx
  change strlit s ∈ [mlit "="] at hm
  have he : s = lit "=" := mlstring.implode.inj (List.mem_singleton.mp hm)
  subst s
  exact (by decide : lit "=" ∉ [lit "T",lit "F",lit "==>",lit "/\\",lit "\\/",lit "~",lit "!",lit "?"]) hs

/- HOL4: ∀ctxt. is_std_sig (sigof ctxt)
  ⇒ is_bool_sig (sigof (mk_bool_ctxt ctxt)) -/
theorem bool_has_bool_sig :
    ∀ ctxt, is_std_sig (ctxt_sigof ctxt) → is_bool_sig (ctxt_sigof (mk_bool_ctxt ctxt)) := by
  intro c h
  refine ⟨⟨h.1,h.2.1,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [is_true_sig,is_false_sig,is_implies_sig,is_and_sig,is_or_sig,is_not_sig,
    is_forall_sig,is_exists_sig,mk_bool_ctxt,tmsof,lookDef,↓reduceIte]
    repeat' first | rw [if_neg (litNe (by decide))] | rw [if_pos rfl]
    first | rfl | exact h.2.2

/- HOL4: is_bool_sig sig ⇒ is_std_sig sig -/
theorem is_bool_sig_std (s : sig) : is_bool_sig s → is_std_sig s := by
  exact fun h => h.1

/- HOL4: ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒ is_bool_sig (sigof ctxt1) ⇒ is_bool_sig (sigof ctxt2) -/
theorem is_bool_sig_extends :
    ∀ ctxt1 ctxt2, holSyntax.extends ctxt2 ctxt1 →
      is_bool_sig (ctxt_sigof ctxt1) → is_bool_sig (ctxt_sigof ctxt2) := by
  rintro c d e ⟨hs,ht,hf,hi,ha,ho,hn,hall,hex⟩
  exact ⟨is_std_sig_extends _ _ e hs,
    FLOOKUP_tmsof_extends _ _ _ _ e ht,
    FLOOKUP_tmsof_extends _ _ _ _ e hf,
    FLOOKUP_tmsof_extends _ _ _ _ e hi,
    FLOOKUP_tmsof_extends _ _ _ _ e ha,
    FLOOKUP_tmsof_extends _ _ _ _ e ho,
    FLOOKUP_tmsof_extends _ _ _ _ e hn,
    FLOOKUP_tmsof_extends _ _ _ _ e hall,
    FLOOKUP_tmsof_extends _ _ _ _ e hex⟩

/- HOL4: ∀sig. is_bool_sig sig ⇒
    term_ok sig True ∧
    (∀p1 p2. term_ok sig (And p1 p2) ⇔ term_ok sig p1 ∧ term_ok sig p2 ∧ typeof p1 = Bool ∧ typeof p2 = Bool) ∧
    (∀p1 p2. term_ok sig (Implies p1 p2) ⇔ term_ok sig p1 ∧ term_ok sig p2 ∧ typeof p1 = Bool ∧ typeof p2 = Bool) ∧
    (∀z ty p. term_ok sig (Forall z ty p) ⇔ type_ok (tysof sig) ty ∧ term_ok sig p ∧ typeof p = Bool) ∧
    (∀z ty p. term_ok sig (Exists z ty p) ⇔ type_ok (tysof sig) ty ∧ term_ok sig p ∧ typeof p = Bool) ∧
    (∀p1 p2. term_ok sig (Or p1 p2) ⇔ term_ok sig p1 ∧ term_ok sig p2 ∧ typeof p1 = Bool ∧ typeof p2 = Bool) ∧
    term_ok sig False ∧
    (∀p. term_ok sig (Not p) ⇔ term_ok sig p ∧ typeof p = Bool) -/
theorem bool_term_ok :
    ∀ s, is_bool_sig s →
      term_ok s holBoolSyntax.True ∧
      (∀ p1 p2, term_ok s (holBoolSyntax.And p1 p2) ↔
        term_ok s p1 ∧ term_ok s p2 ∧ typeof p1 = holSyntax.Bool ∧ typeof p2 = holSyntax.Bool) ∧
      (∀ p1 p2, term_ok s (Implies p1 p2) ↔
        term_ok s p1 ∧ term_ok s p2 ∧ typeof p1 = holSyntax.Bool ∧ typeof p2 = holSyntax.Bool) ∧
      (∀ z ty p, term_ok s (Forall z ty p) ↔
        type_ok (tysof s) ty ∧ term_ok s p ∧ typeof p = holSyntax.Bool) ∧
      (∀ z ty p, term_ok s (holBoolSyntax.Exists z ty p) ↔
        type_ok (tysof s) ty ∧ term_ok s p ∧ typeof p = holSyntax.Bool) ∧
      (∀ p1 p2, term_ok s (holBoolSyntax.Or p1 p2) ↔
        term_ok s p1 ∧ term_ok s p2 ∧ typeof p1 = holSyntax.Bool ∧ typeof p2 = holSyntax.Bool) ∧
      term_ok s holBoolSyntax.False ∧
      (∀ p, term_ok s (holBoolSyntax.Not p) ↔ term_ok s p ∧ typeof p = holSyntax.Bool) := by
  rintro s ⟨hs,ht,hf,hi,ha,ho,hn,hall,hex⟩
  refine ⟨constOk ht (boolOk hs),binaryOk hs ha,binaryOk hs hi,quantOk hs hall,
    quantOk hs hex,binaryOk hs ho,constOk hf (boolOk hs),fun _ => ?_⟩
  exact combOk (constOk hn ((Aux.PartA.okFun hs.1 ..).mpr ⟨boolOk hs,boolOk hs⟩))
    (b := holSyntax.Bool) rfl

end holBoolSyntax
