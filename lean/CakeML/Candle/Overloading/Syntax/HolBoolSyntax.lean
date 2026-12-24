import CakeML.Candle.Overloading.Syntax.HolSyntaxExtra
open Classical
noncomputable section
namespace overloading_holBoolSyntax
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra

/- HOL4: Overload True = ``Const «T» Bool`` -/
abbrev objTrue  := Const (mlit "T") overloading_holSyntax.Bool
/- HOL4: Overload And = ``λp1 p2. Comb (Comb (Const «/\\» (Fun Bool (Fun Bool Bool))) p1) p2`` -/
abbrev objAnd p1 p2 := Comb (Comb (Const (mlit "/\\") (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))) p1) p2
/- HOL4: Overload Implies = ``λp1 p2. Comb (Comb (Const «==>» (Fun Bool (Fun Bool Bool))) p1) p2`` -/
abbrev objImplies p1 p2 := Comb (Comb (Const (mlit "==>") (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))) p1) p2
/- HOL4: Overload Forall = ``λx ty p. Comb (Const «!» (Fun (Fun ty Bool) Bool)) (Abs (Var x ty) p)`` -/
abbrev objForall x ty p := Comb (Const (mlit "!") (Fun (Fun ty overloading_holSyntax.Bool) overloading_holSyntax.Bool)) (Abs (Var x ty) p)
/- HOL4: Overload Exists = ``λx ty p. Comb (Const «?» (Fun (Fun ty Bool) Bool)) (Abs (Var x ty) p)`` -/
abbrev objExists x ty p := Comb (Const (mlit "?") (Fun (Fun ty overloading_holSyntax.Bool) overloading_holSyntax.Bool)) (Abs (Var x ty) p)
/- HOL4: Overload Or = ``λp1 p2. Comb (Comb (Const «\\/» (Fun Bool (Fun Bool Bool))) p1) p2`` -/
abbrev objOr p1 p2 := Comb (Comb (Const (mlit "\\/") (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))) p1) p2
/- HOL4: Overload False = ``Const «F» Bool`` -/
abbrev objFalse  := Const (mlit "F") overloading_holSyntax.Bool
/- HOL4: Overload Not = ``λp. Comb (Const «~» (Fun Bool Bool)) p`` -/
abbrev objNot p := Comb (Const (mlit "~") (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) p
/- HOL4: Overload p[local] = ``Var «p» Bool`` -/
abbrev p  := Var (mlit "p") overloading_holSyntax.Bool
/- HOL4: Overload FAp[local] = ``Forall «p» Bool`` -/
abbrev FAp  := objForall (mlit "p") overloading_holSyntax.Bool
/- HOL4: Overload q[local] = ``Var «q» Bool`` -/
abbrev q  := Var (mlit "q") overloading_holSyntax.Bool
/- HOL4: Overload FAq[local] = ``Forall «q» Bool`` -/
abbrev FAq  := objForall (mlit "q") overloading_holSyntax.Bool
/- HOL4: Overload r[local] = ``Var «r» Bool`` -/
abbrev r  := Var (mlit "r") overloading_holSyntax.Bool
/- HOL4: Overload FAr[local] = ``Forall «r» Bool`` -/
abbrev FAr  := objForall (mlit "r") overloading_holSyntax.Bool
/- HOL4: Overload f[local] = ``Var «f» (Fun Bool (Fun Bool Bool))`` -/
abbrev f  := Var (mlit "f") (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))
/- HOL4: Overload A[local] = ``Tyvar «A»`` -/
abbrev A  := Tyvar (mlit "A")
/- HOL4: Overload P[local] = ``Var «P» (Fun A Bool)`` -/
abbrev P  := Var (mlit "P") (Fun A overloading_holSyntax.Bool)
/- HOL4: Overload x[local] = ``Var «x» A`` -/
abbrev x  := Var (mlit "x") A
/- HOL4: Overload FAx[local] = ``Forall «x» A`` -/
abbrev FAx  := objForall (mlit "x") A
/- HOL4: Definition TrueDef_def:
  TrueDef = Abs p p === Abs p p -/
def TrueDef := Abs p p === Abs p p
/- HOL4: Definition AndDef_def:
  AndDef = Abs p (Abs q (Abs f (Comb (Comb f p) q) === Abs f (Comb (Comb f True) True))) -/
def AndDef := Abs p (Abs q (Abs f (Comb (Comb f p) q) === Abs f (Comb (Comb f objTrue) objTrue)))
/- HOL4: Definition ImpliesDef_def:
  ImpliesDef = Abs p (Abs q (And p q === p)) -/
def ImpliesDef := Abs p (Abs q (objAnd p q === p))
/- HOL4: Definition ForallDef_def:
  ForallDef = Abs P (P === Abs x True) -/
def ForallDef := Abs P (P === Abs x objTrue)
/- HOL4: Definition ExistsDef_def:
  ExistsDef = Abs P (FAq (Implies (FAx (Implies (Comb P x) q)) q)) -/
def ExistsDef := Abs P (FAq (objImplies (FAx (objImplies (Comb P x) q)) q))
/- HOL4: Definition OrDef_def:
  OrDef = Abs p (Abs q (FAr (Implies (Implies p r) (Implies (Implies q r) r)))) -/
def OrDef := Abs p (Abs q (FAr (objImplies (objImplies p r) (objImplies (objImplies q r) r))))
/- HOL4: Definition FalseDef_def:
  FalseDef = FAp p -/
def FalseDef := FAp p
/- HOL4: Definition NotDef_def:
  NotDef = Abs p (Implies p False) -/
def NotDef := Abs p (objImplies p objFalse)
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
def is_true_sig (tmsig : tmsig) := FLOOKUP tmsig (mlit "T") = some overloading_holSyntax.Bool
/- HOL4: Definition is_false_sig_def:
  is_false_sig tmsig ⇔ FLOOKUP tmsig «F» = SOME Bool -/
def is_false_sig (tmsig : tmsig) := FLOOKUP tmsig (mlit "F") = some overloading_holSyntax.Bool
/- HOL4: Definition is_implies_sig_def:
  is_implies_sig tmsig ⇔ FLOOKUP tmsig «==>» = SOME (Fun Bool (Fun Bool Bool)) -/
def is_implies_sig (tmsig : tmsig) := FLOOKUP tmsig (mlit "==>") = some (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))
/- HOL4: Definition is_and_sig_def:
  is_and_sig tmsig ⇔ FLOOKUP tmsig «/\\» = SOME (Fun Bool (Fun Bool Bool)) -/
def is_and_sig (tmsig : tmsig) := FLOOKUP tmsig (mlit "/\\") = some (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))
/- HOL4: Definition is_or_sig_def:
  is_or_sig tmsig ⇔ FLOOKUP tmsig «\\/» = SOME (Fun Bool (Fun Bool Bool)) -/
def is_or_sig (tmsig : tmsig) := FLOOKUP tmsig (mlit "\\/") = some (Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))
/- HOL4: Definition is_not_sig_def:
  is_not_sig tmsig ⇔ FLOOKUP tmsig «~» = SOME (Fun Bool Bool) -/
def is_not_sig (tmsig : tmsig) := FLOOKUP tmsig (mlit "~") = some (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)
/- HOL4: Definition is_forall_sig_def:
  is_forall_sig tmsig ⇔ FLOOKUP tmsig «!» = SOME (Fun (Fun A Bool) Bool) -/
def is_forall_sig (tmsig : tmsig) := FLOOKUP tmsig (mlit "!") = some (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool)
/- HOL4: Definition is_exists_sig_def:
  is_exists_sig tmsig ⇔ FLOOKUP tmsig «?» = SOME (Fun (Fun A Bool) Bool) -/
def is_exists_sig (tmsig : tmsig) := FLOOKUP tmsig (mlit "?") = some (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool)
/- HOL4: Definition bool_ops_not_overloadable_def:
 bool_ops_not_overloadable ctxt =
   (~overloadable_in «T» ctxt /\
    ~overloadable_in «F» ctxt /\
    ~overloadable_in «==>» ctxt /\
    ~overloadable_in «/\\» ctxt /\
    ~overloadable_in «\\/» ctxt /\
    ~overloadable_in «~» ctxt /\
    ~overloadable_in «!» ctxt /\
    ~overloadable_in «?» ctxt /\
    ~overloadable_in «=» ctxt) -/
def bool_ops_not_overloadable (ctxt : List update) :=
   (¬overloadable_in (mlit "T") ctxt ∧
    ¬overloadable_in (mlit "F") ctxt ∧
    ¬overloadable_in (mlit "==>") ctxt ∧
    ¬overloadable_in (mlit "/\\") ctxt ∧
    ¬overloadable_in (mlit "\\/") ctxt ∧
    ¬overloadable_in (mlit "~") ctxt ∧
    ¬overloadable_in (mlit "!") ctxt ∧
    ¬overloadable_in (mlit "?") ctxt ∧
    ¬overloadable_in (mlit "=") ctxt)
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
def is_bool_sig (sig:sig) :=
  is_std_sig sig ∧
  is_true_sig (tmsof sig) ∧
  is_false_sig (tmsof sig) ∧
  is_implies_sig (tmsof sig) ∧
  is_and_sig (tmsof sig) ∧
  is_or_sig (tmsof sig) ∧
  is_not_sig (tmsof sig) ∧
  is_forall_sig (tmsof sig) ∧
  is_exists_sig (tmsof sig)

/- HOL4: Theorem bool_extends:
   ∀ctxt.
      theory_ok (thyof ctxt) ∧
      DISJOINT (FDOM (tmsof ctxt)) (IMAGE strlit {"T";"F";"==>";"/\\";"\\/";"~";"!";"?"}) ⇒
      mk_bool_ctxt ctxt extends ctxt -/
set_option maxHeartbeats 6000000 in
theorem bool_extends :
    ∀ ctxt, theory_ok (thyof ctxt) ∧
      DISJOINT (FDOM (ctxt_tmsof ctxt))
        (IMAGE strlit (INSERT (lit "T") (INSERT (lit "F") (INSERT (lit "==>")
          (INSERT (lit "/\\") (INSERT (lit "\\/") (INSERT (lit "~")
            (INSERT (lit "!") (INSERT (lit "?") EMPTY))))))))) →
      «extends» (mk_bool_ctxt ctxt) ctxt := by
  rintro c ⟨hc,hd⟩
  have look (k : mlstring) (t : term) (d : List update) (n : mlstring) :
      FLOOKUP (ctxt_tmsof (ConstDef k t :: d)) n =
        if n = k then some (typeof t) else FLOOKUP (ctxt_tmsof d) n := by
    simp [ctxt_tmsof, const_list, ConstDef, consts_of_upd, MAP, FLAT, alist_to_fmap, FLOOKUP, FUPDATE]
  have step (n : mlstring) (t : term) (d : List update) (e : «extends» d c)
      (ok : term_ok (ctxt_sigof d) t) (fresh : FLOOKUP (ctxt_tmsof d) n = none)
      (cl : CLOSED t) (tv : SUBSET (LIST_TO_SET (tvars t)) (LIST_TO_SET (tyvars (typeof t)))) :
      «extends» (ConstDef n t :: d) c := by
    refine .step _ d _ ⟨_,rfl,ConstDef_updates _ _ _ ⟨extends_theory_ok _ _ e hc,ok,?_,cl,tv⟩⟩ e
    change ¬(FLOOKUP (ctxt_tmsof d) n).isSome = true
    simp [fresh]
  have free (s : HOL.string) (h : (INSERT (lit "T") (INSERT (lit "F") (INSERT (lit "==>")
      (INSERT (lit "/\\") (INSERT (lit "\\/") (INSERT (lit "~") (INSERT (lit "!") (INSERT (lit "?") EMPTY)))))))) s) :
      FLOOKUP (ctxt_tmsof c) (strlit s) = none := by
    cases he : FLOOKUP (ctxt_tmsof c) (strlit s) with
    | none => rfl
    | some a =>
      have hbad := congrFun hd (strlit s)
      have hf : FDOM (ctxt_tmsof c) (strlit s) := by
        change (FLOOKUP _ _).isSome = true
        rw [he]; rfl
      exact False.elim (Eq.mp hbad ⟨hf,s,rfl,h⟩)
  have hs : is_std_sig (ctxt_sigof c) := hc.2.2
  have eqok (d : List update) (e : FLOOKUP (ctxt_tmsof d) (mlit "=") =
      FLOOKUP (ctxt_tmsof c) (mlit "=")) (ty : type) (g : type_ok (ctxt_tysof d) ty)
      (ed : ctxt_tysof d = ctxt_tysof c) :
      term_ok (ctxt_sigof d) (overloading_holSyntax.Equal ty) := by
    rw [term_ok]
    refine ⟨_,e.trans hs.2.2,?_,[(ty,A)],?_⟩
    · rw [type_ok]
      change type_ok (ctxt_tysof d) ty at g
      have hf : FLOOKUP (ctxt_tysof d) (mlit "fun") = some 2 := by rw [ed]; exact hs.1
      have hb : FLOOKUP (ctxt_tysof d) (mlit "bool") = some 0 := by rw [ed]; exact hs.2.1
      refine ⟨hf,g,?_,trivial⟩
      rw [type_ok]; refine ⟨hf,g,?_,trivial⟩
      rw [type_ok]; exact ⟨hb,trivial⟩
    · simp [TYPE_SUBST, MAP, A, Fun, overloading_holSyntax.Bool, REV_ASSOCD]
  have basic (d : List update) (n : mlstring) (a : type)
      (he : FLOOKUP (ctxt_tmsof d) n = some a) (g : type_ok (ctxt_tysof d) a) :
      term_ok (ctxt_sigof d) (Const n a) := by
    rw [term_ok]; exact ⟨_,he,g,is_instance_refl a⟩
  have special (d : List update)
      (he : FLOOKUP (ctxt_tmsof d) (mlit "!") = some (typeof ForallDef))
      (g : type_ok (ctxt_tysof d) (Fun (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool) overloading_holSyntax.Bool)) :
      term_ok (ctxt_sigof d) (Const (mlit "!") (Fun (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool) overloading_holSyntax.Bool)) := by
    rw [term_ok]
    refine ⟨_,he,g,[(overloading_holSyntax.Bool,A)],?_⟩
    change _ = TYPE_SUBST _ (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool)
    simp [TYPE_SUBST, MAP, A, Fun, overloading_holSyntax.Bool, REV_ASSOCD]
  unfold mk_bool_ctxt
  iterate 8 apply step
  all_goals first
    | exact RTC.refl _
    | (apply free; simp [INSERT, EMPTY])
    | (simp only [look, mlit, mlstring.implode.injEq]
       simp (config := { decide := true }) only [ite_false]
       apply free; simp [INSERT, EMPTY])
    | (unfold CLOSED; intro a b
       simp only [TrueDef, AndDef, ImpliesDef, ForallDef, ExistsDef, OrDef, FalseDef, NotDef,
         FAp, FAq, FAr, FAx, objForall, objImplies, objAnd, equation, overloading_holSyntax.Equal,
         objTrue, objFalse, p,q,r,f,x,P,VFREE_IN,reduceCtorEq, or_false, false_or]
       grind)
    | (unfold SUBSET; intro v
       simp [LIST_TO_SET, TrueDef, AndDef, ImpliesDef, ForallDef, ExistsDef, OrDef, FalseDef, NotDef,
         FAp, FAq, FAr, FAx, objForall, objImplies, objAnd, equation, overloading_holSyntax.Equal,
         objTrue, objFalse, p,q,r,f,x,P,A,typeof,codomain,Fun,overloading_holSyntax.Bool,
         tyvars,tvars,LIST_UNION,FOLDR,LIST_INSERT,MEM])
    | skip
  all_goals
    simp only [TrueDef, AndDef, ImpliesDef, ForallDef, ExistsDef, OrDef, FalseDef, NotDef,
      FAp, FAq, FAr, FAx, objForall, objImplies, objAnd, equation, objTrue, objFalse, p,q,r,f,x,P]
    repeat' first
      | apply eqok
      | rw [term_ok]; refine ⟨_,_,rfl,?_,?_⟩
      | apply special
      | apply basic
      | rw [term_ok]; refine ⟨?_,?_,?_⟩
      | rw [term_ok]
      | exact rfl
      | (unfold welltyped; refine ⟨_,by repeat' first | apply has_type.comb | apply has_type.abs | exact has_type.var | exact has_type.const⟩)
      | apply has_type.comb
      | apply has_type.abs
      | exact has_type.var
      | exact has_type.const
    all_goals first
      | (simp (config := { decide := true }) only [look, mlit, mlstring.implode.injEq, ite_true, ite_false] <;> rfl)
      | (simp only [typeof,codomain,Fun,A,overloading_holSyntax.Bool,type_ok,EVERY,LENGTH,List.length_cons,List.length_nil]
         repeat' first | constructor | exact hs.1 | exact hs.2.1)
      | skip

/- HOL4: Theorem bool_extends_init:
   mk_bool_ctxt init_ctxt extends init_ctxt -/
theorem bool_extends_init :
    «extends» (mk_bool_ctxt init_ctxt) init_ctxt := by
  apply bool_extends
  refine ⟨init_theory_ok, ?_⟩
  funext n
  apply propext
  apply iff_false_intro
  rintro ⟨hf,s,rfl,hs⟩
  simp [INSERT, EMPTY] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [FDOM, ctxt_tmsof, init_ctxt, const_list, FLAT, MAP, consts_of_upd, alist_to_fmap,
      FUPDATE, FEMPTY, mlit, strlit] at hf <;>
    simp (config := { decide := true }) at hf

/- HOL4: Theorem bool_has_bool_sig:
   ∀ctxt. is_std_sig (sigof ctxt)
  ⇒ is_bool_sig (sigof (mk_bool_ctxt ctxt)) -/
theorem bool_has_bool_sig :
    ∀ ctxt, is_std_sig (ctxt_sigof ctxt) → is_bool_sig (ctxt_sigof (mk_bool_ctxt ctxt)) := by
  intro c h
  have look (k : mlstring) (t : term) (d : List update) (n : mlstring) :
      FLOOKUP (ctxt_tmsof (ConstDef k t :: d)) n =
        if n = k then some (typeof t) else FLOOKUP (ctxt_tmsof d) n := by
    simp [ctxt_tmsof, const_list, ConstDef, consts_of_upd, MAP, FLAT, alist_to_fmap, FLOOKUP, FUPDATE]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.1
  · exact h.2.1
  all_goals
    simp only [mk_bool_ctxt, is_true_sig, is_false_sig, is_or_sig, is_and_sig, is_implies_sig,
      is_forall_sig, is_exists_sig, is_not_sig, tmsof, look, mlit, mlstring.implode.injEq]
    simp (config := { decide := true }) only [ite_true, ite_false]
    first | rfl | exact h.2.2

/- HOL4: Theorem is_bool_sig_std:
   is_bool_sig sig ⇒ is_std_sig sig -/
theorem is_bool_sig_std (sg : sig) :
    is_bool_sig sg → is_std_sig sg := by
  exact fun h => h.1

/- HOL4: Theorem overloadable_in_extends:
   ∀name ctxt1 ctxt2. ctxt2 extends ctxt1 ==>
    overloadable_in name ctxt1 ==> overloadable_in name ctxt2 -/
theorem overloadable_in_extends :
    ∀ name ctxt1 ctxt2, «extends» ctxt2 ctxt1 →
      overloadable_in name ctxt1 → overloadable_in name ctxt2 := by
  intro n a b h ho
  induction h with
  | refl => exact ho
  | step _ _ _ he _ ih =>
    obtain ⟨u,rfl,_⟩ := he
    obtain ⟨hn,t,ht⟩ := ih ho
    exact ⟨hn,t,List.mem_cons_of_mem _ ht⟩

/- HOL4: Theorem ALOOKUP_MEM_FST:
  ALOOKUP al k = SOME v ⇒ MEM k (MAP FST al) -/
theorem ALOOKUP_MEM_FST {α β : Type} [Nonempty α] [Nonempty β] (al : List (α × β)) (k : α) (v : β) :
    ALOOKUP al k = some v → MEM k (MAP Prod.fst al) := by
  induction al with
  | nil => simp [ALOOKUP]
  | cons e l ih =>
    rcases e with ⟨x,y⟩
    by_cases h : x = k
    · subst x
      exact fun _ => List.Mem.head _
    · simp only [ALOOKUP, if_neg h]
      exact fun he => List.mem_cons_of_mem _ (ih he)

/- HOL4: Theorem not_mem_mem_distinct[local]:
  !P x y l. ~MEM x l /\ MEM y l ==> x <> y -/
theorem not_mem_mem_distinct {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (_P : β) (x y : α) (l : List α), ¬MEM x l ∧ MEM y l → x ≠ y := by
  rintro _ x y l ⟨hx,hy⟩ rfl
  exact hx hy

/- HOL4: Theorem bool_ops_not_overloadable_extends:
   ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ==>
    is_bool_sig (sigof ctxt1) /\ bool_ops_not_overloadable ctxt1 ==>
    is_bool_sig (sigof ctxt2) /\ bool_ops_not_overloadable ctxt2 -/
theorem bool_ops_not_overloadable_extends :
    ∀ ctxt1 ctxt2, «extends» ctxt2 ctxt1 →
      is_bool_sig (ctxt_sigof ctxt1) ∧ bool_ops_not_overloadable ctxt1 →
      is_bool_sig (ctxt_sigof ctxt2) ∧ bool_ops_not_overloadable ctxt2 := by
  rintro a b e ⟨⟨hs,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,hn⟩
  have keep := fun k t => FLOOKUP_tmsof_extends k t a b e
  refine ⟨⟨is_std_sig_extends _ _ e hs, keep _ _ h₁, keep _ _ h₂, keep _ _ h₃, keep _ _ h₄,
    keep _ _ h₅, keep _ _ h₆, keep _ _ h₇, keep _ _ h₈⟩, ?_⟩
  have stable (k : mlstring) (t : type) (ht : FLOOKUP (tmsof (ctxt_sigof a)) k = some t)
      (hnk : ¬overloadable_in k a) : ¬overloadable_in k b := by
    clear hn hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ keep
    induction e with
    | refl => exact hnk
    | step _ d _ he hd ih =>
      obtain ⟨u,rfl,hu⟩ := he
      rintro ⟨hk,ty,hm⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · cases hu with
        | new_constant hf _ =>
          apply hf
          change (FLOOKUP (tmsof (ctxt_sigof d)) k).isSome = true
          rw [FLOOKUP_tmsof_extends k t _ _ hd ht]
          rfl
      · exact ih ht hnk ⟨hk,ty,hm⟩
  obtain ⟨n₁,n₂,n₃,n₄,n₅,n₆,n₇,n₈,n₉⟩ := hn
  exact ⟨stable _ _ h₁ n₁,stable _ _ h₂ n₂,stable _ _ h₃ n₃,stable _ _ h₄ n₄,
    stable _ _ h₅ n₅,stable _ _ h₆ n₆,stable _ _ h₇ n₇,stable _ _ h₈ n₈,stable _ _ hs.2.2 n₉⟩

/- HOL4: Theorem is_bool_sig_extends:
   ∀ctxt1 ctxt2. ctxt2 extends ctxt1 ⇒ is_bool_sig (sigof ctxt1) ⇒ bool_ops_not_overloadable ctxt1 ⇒ is_bool_sig (sigof ctxt2) -/
theorem is_bool_sig_extends :
    ∀ ctxt1 ctxt2, «extends» ctxt2 ctxt1 → is_bool_sig (ctxt_sigof ctxt1) →
      bool_ops_not_overloadable ctxt1 → is_bool_sig (ctxt_sigof ctxt2) := by
  exact fun a b e h n => (bool_ops_not_overloadable_extends a b e ⟨h,n⟩).1

/- HOL4: Theorem bool_term_ok:
   ∀sig. is_bool_sig sig ⇒
    term_ok sig True ∧
    (∀p1 p2. term_ok sig (And p1 p2) ⇔ term_ok sig p1 ∧ term_ok sig p2 ∧ typeof p1 = Bool ∧ typeof p2 = Bool) ∧
    (∀p1 p2. term_ok sig (Implies p1 p2) ⇔ term_ok sig p1 ∧ term_ok sig p2 ∧ typeof p1 = Bool ∧ typeof p2 = Bool) ∧
    (∀z ty p. term_ok sig (Forall z ty p) ⇔ type_ok (tysof sig) ty ∧ term_ok sig p ∧ typeof p = Bool) ∧
    (∀z ty p. term_ok sig (Exists z ty p) ⇔ type_ok (tysof sig) ty ∧ term_ok sig p ∧ typeof p = Bool) ∧
    (∀p1 p2. term_ok sig (Or p1 p2) ⇔ term_ok sig p1 ∧ term_ok sig p2 ∧ typeof p1 = Bool ∧ typeof p2 = Bool) ∧
    term_ok sig False ∧
    (∀p. term_ok sig (Not p) ⇔ term_ok sig p ∧ typeof p = Bool) -/
theorem bool_term_ok :
    ∀ sg, is_bool_sig sg →
      term_ok sg objTrue ∧
      (∀ p1 p2, term_ok sg (objAnd p1 p2) ↔ term_ok sg p1 ∧ term_ok sg p2 ∧
        typeof p1 = overloading_holSyntax.Bool ∧ typeof p2 = overloading_holSyntax.Bool) ∧
      (∀ p1 p2, term_ok sg (objImplies p1 p2) ↔ term_ok sg p1 ∧ term_ok sg p2 ∧
        typeof p1 = overloading_holSyntax.Bool ∧ typeof p2 = overloading_holSyntax.Bool) ∧
      (∀ z ty p, term_ok sg (objForall z ty p) ↔
        type_ok (tysof sg) ty ∧ term_ok sg p ∧ typeof p = overloading_holSyntax.Bool) ∧
      (∀ z ty p, term_ok sg (objExists z ty p) ↔
        type_ok (tysof sg) ty ∧ term_ok sg p ∧ typeof p = overloading_holSyntax.Bool) ∧
      (∀ p1 p2, term_ok sg (objOr p1 p2) ↔ term_ok sg p1 ∧ term_ok sg p2 ∧
        typeof p1 = overloading_holSyntax.Bool ∧ typeof p2 = overloading_holSyntax.Bool) ∧
      term_ok sg objFalse ∧
      (∀ p, term_ok sg (objNot p) ↔ term_ok sg p ∧ typeof p = overloading_holSyntax.Bool) := by
  rintro sg ⟨hs,hT,hF,hi,ha,ho,hn,hall,hex⟩
  have ht {t : term} {a : type} (h : has_type t a) : typeof t = a := by
    induction h with
    | var | const => rfl
    | abs _ ih => simp [typeof, ih]
    | comb _ _ ih _ => rw [typeof, ih]; rfl
  have wt {t : term} (h : term_ok sg t) : has_type t (typeof t) := by
    obtain ⟨a,ha'⟩ := term_ok_welltyped sg t h
    rw [ht ha']; exact ha'
  have app (t u : term) (a b : type) (he : typeof t = Fun a b) :
      term_ok sg (Comb t u) ↔ term_ok sg t ∧ term_ok sg u ∧ typeof u = a := by
    rw [term_ok]
    constructor
    · rintro ⟨h,g,_,hw⟩
      cases hw with
      | comb h₁ h₂ =>
        have e := (ht h₁).symm.trans he
        cases e
        exact ⟨h,g,ht h₂⟩
    · rintro ⟨h,g,e⟩
      exact ⟨h,g,b,.comb (he ▸ wt h : has_type t (Fun a b)) (e ▸ wt g)⟩
  have basic {k : mlstring} {a : type} (h : FLOOKUP (tmsof sg) k = some a)
      (g : type_ok (tysof sg) a) : term_ok sg (Const k a) := by
    rw [term_ok]; exact ⟨a,h,g,is_instance_refl a⟩
  let B := overloading_holSyntax.Bool
  have hb : type_ok (tysof sg) B := by unfold B; rw [type_ok]; exact ⟨hs.2.1, trivial⟩
  have hf {a b : type} (g : type_ok (tysof sg) a) (j : type_ok (tysof sg) b) :
      type_ok (tysof sg) (Fun a b) := by
    rw [type_ok]; exact ⟨hs.1,g,j,trivial⟩
  have bin (k : mlstring) (h : FLOOKUP (tmsof sg) k = some (Fun B (Fun B B))) (u v : term) :
      term_ok sg (Comb (Comb (Const k (Fun B (Fun B B))) u) v) ↔
      term_ok sg u ∧ term_ok sg v ∧ typeof u = B ∧ typeof v = B := by
    rw [app _ _ B B rfl, app _ _ B (Fun B B) rfl]
    simp only [basic h (hf hb (hf hb hb)), true_and, and_assoc, and_left_comm]
  have quant (k : mlstring) (h : FLOOKUP (tmsof sg) k = some (Fun (Fun A B) B)) (z : mlstring)
      (a : type) (u : term) :
      term_ok sg (Comb (Const k (Fun (Fun a B) B)) (Abs (Var z a) u)) ↔
        type_ok (tysof sg) a ∧ term_ok sg u ∧ typeof u = B := by
    rw [app _ _ (Fun a B) B rfl, term_ok, term_ok]
    simp only [typeof, Fun, type.Tyapp.injEq, List.cons.injEq, term.Var.injEq, true_and,
      and_true, and_assoc]
    constructor
    · rintro ⟨_,⟨_,_,rfl,rfl,g,j⟩,e⟩
      exact ⟨g,j,e⟩
    · rintro ⟨g,j,e⟩
      refine ⟨⟨_,h,hf (hf g hb) hb, [(a,A)], ?_⟩,⟨z,a,rfl,rfl,g,j⟩,e⟩
      simp [TYPE_SUBST, MAP, A, B, overloading_holSyntax.Bool, REV_ASSOCD]
  refine ⟨basic hT hb, bin _ ha, bin _ hi, quant _ hall, quant _ hex, bin _ ho, basic hF hb, ?_⟩
  intro u
  rw [objNot, app _ _ B B rfl]
  simp only [basic hn (hf hb hb), true_and, B]

end overloading_holBoolSyntax
