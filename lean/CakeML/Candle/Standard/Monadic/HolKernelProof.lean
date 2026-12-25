import CakeML.Candle.Standard.Monadic.HolKernel

noncomputable section
open Classical
namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase

/- HOL4: Overload impossible_term = ``holSyntax$Comb (Var «x» Bool) (Var «x» Bool)`` -/
abbrev impossible_term := Comb (Var (mlit "x") holSyntax.Bool) (Var (mlit "x") holSyntax.Bool)



/- HOL4: Definition TYPE_def:
  TYPE ctxt ty = type_ok (tysof ctxt) ty -/
def TYPE (ctxt : List update) := type_ok (ctxt_tysof ctxt)



/- HOL4: Definition TERM_def:
  TERM ctxt tm = term_ok (sigof (ctxt:update list)) tm -/
def TERM (ctxt : List update) := term_ok (ctxt_sigof ctxt)



/- HOL4: Definition CONTEXT_def:
  CONTEXT ctxt ⇔ ctxt extends init_ctxt -/
def CONTEXT (ctxt : List update) := holSyntax.extends ctxt init_ctxt



/- HOL4: Definition THM_def:
  THM ctxt (Sequent asl c) = ((thyof ctxt, asl) |- c) -/
def THM (ctxt : List update) : thm → Prop
  | Sequent h p => proves (thyof ctxt,h) p



/- HOL4: Definition lift_tm_def:
  lift_tm c = Sequent [] c -/
def lift_tm (c : term) := Sequent [] c



/- HOL4: Definition STATE_def:
  STATE ctxt state <=>
      (ctxt = state.the_context) /\ CONTEXT ctxt /\
      (state.the_type_constants = type_list ctxt) /\
      (state.the_term_constants = const_list ctxt) /\
      (state.the_axioms = MAP lift_tm (axexts ctxt)) -/
def STATE (ctxt : List update) (s : hol_refs) :=
  ctxt = s.the_context ∧ CONTEXT ctxt ∧ s.the_type_constants = type_list ctxt ∧
  s.the_term_constants = const_list ctxt ∧ s.the_axioms = MAP lift_tm (axexts ctxt)



/- HOL4: Definition term_type_def:
  term_type tm =
    case tm of
      Var _ ty => ty
    | Const _ ty => ty
    | Comb s _ => (case term_type s of Tyapp «fun» (_::ty1::_) => ty1
                                    | _ => Tyvar «»)
    | Abs (Var _ ty) t => Tyapp «fun» [ty; term_type t]
    | _ => Tyvar «» -/
def term_type : term → type
  | Var _ t | Const _ t => t
  | Comb s _ =>
    match term_type s with
    | Tyapp n (_::t::_) => if n = mlit "fun" then t else Tyvar (mlit "")
    | _ => Tyvar (mlit "")
  | Abs (Var _ t) b => Fun t (term_type b)
  | _ => Tyvar (mlit "")

/- HOL4: Definition STRCAT_SHADOW_def[nocompute]:
  STRCAT_SHADOW = STRCAT -/
def STRCAT_SHADOW := HOL.STRCAT

/- HOL4: rev_assocd = REV_ASSOCD -/
theorem rev_assocd_thm {α β : Type} :
    (rev_assocd : β → List (α × β) → α → α) = holSyntaxLib.REV_ASSOCD := by
  funext a l d
  induction l with
  | nil => rfl
  | cons p l ih => cases p; simp [rev_assocd, holSyntaxLib.REV_ASSOCD, ih]

/- HOL4: !m n x. (REPLICATE n x = REPLICATE m x) = (m = n) -/
theorem REPLICATE_11 {α : Type} :
    ∀ m n (x : α), REPLICATE n x = REPLICATE m x ↔ m = n := by
  intro m n x
  have len (k : Nat) : (REPLICATE k x).length = k := by
    induction k <;> simp_all [REPLICATE]
  exact ⟨fun h => by simpa only [len] using congrArg List.length h.symm, fun h => by rw [h]⟩

/- HOL4: ~(term_ok defs impossible_term) -/
theorem term_ok_impossible_term (defs : holSyntax.sig) :
    ¬ term_ok defs impossible_term := by
  intro h
  rw [term_ok] at h
  obtain ⟨_, _, t, he⟩ := (holSyntaxExtra.WELLTYPED_CLAUSES.2.2.1 _ _).mp h.2.2
  simp [typeof, holSyntax.Bool, Fun] at he

/- HOL4: TERM defs tm ==> tm <> impossible_term -/
theorem impossible_term_thm (defs : List update) (tm : term) :
    TERM defs tm → tm ≠ impossible_term := by
  rintro h rfl
  exact term_ok_impossible_term _ h

/- HOL4: TERM defs (Abs v tm) ==> ?s ty. v = Var s ty -/
theorem Abs_Var (defs : List update) (v tm : term) :
    TERM defs (Abs v tm) → ∃ s ty, v = Var s ty := by
  intro h
  obtain ⟨x,t,e,_⟩ := (term_ok.eq_4 ..).mp h
  exact ⟨x,t,e⟩

/- HOL4: CONTEXT defs ⇒ ALL_DISTINCT (MAP FST (type_list defs)) ∧
                   ALL_DISTINCT (MAP FST (const_list defs)) -/
theorem CONTEXT_ALL_DISTINCT (defs : List update) :
    CONTEXT defs → ALL_DISTINCT (MAP Prod.fst (type_list defs)) ∧
      ALL_DISTINCT (MAP Prod.fst (const_list defs)) := by
  intro h
  have d := holSyntaxExtra.extends_ALL_DISTINCT _ _ h
  exact ⟨d.1 holSyntaxExtra.init_ALL_DISTINCT.2, d.2 holSyntaxExtra.init_ALL_DISTINCT.1⟩

/- HOL4: STATE defs s ⇒ ALL_DISTINCT (MAP FST s.the_type_constants) ∧
                   ALL_DISTINCT (MAP FST s.the_term_constants) -/
theorem STATE_ALL_DISTINCT (defs : List update) (s : hol_refs) :
    STATE defs s → ALL_DISTINCT (MAP Prod.fst s.the_type_constants) ∧
      ALL_DISTINCT (MAP Prod.fst s.the_term_constants) := by
  intro h
  rw [h.2.2.1, h.2.2.2.1]
  exact CONTEXT_ALL_DISTINCT _ h.2.1

/- HOL4: MEM (tyop,LENGTH args) r.the_type_constants /\
    STATE defs r /\ EVERY (TYPE defs) args ==>
    TYPE defs (Tyapp tyop args) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase

theorem kernelBind {α β : Type} (x : holKernel.M α) (f : α → holKernel.M β) :
    @Bind.bind holKernel.M holKernel.instMonadM.toBind α β x f = st_ex_bind x f := rfl

theorem kernelPure {α : Type} (x : α) :
    @Pure.pure holKernel.M holKernel.instMonadM.toPure α x = st_ex_return x := rfl

open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem ctxTheory {d} (h : CONTEXT d) : theory_ok (thyof d) :=
  holSyntaxExtra.extends_theory_ok _ _ h holSyntaxExtra.init_theory_ok

theorem lookupMem {α β : Type} {l : List (α × β)} {k : α} {v : β}
    (hd : ALL_DISTINCT (MAP Prod.fst l)) :
    FLOOKUP (alist_to_fmap l) k = some v ↔ MEM (k,v) l := by
  refine ⟨?_, fun h => by simpa using headLookup l [] hd h⟩
  clear hd
  induction l with
  | nil => simp [FLOOKUP, alist_to_fmap, FEMPTY]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases e : k = a
    · simp [FLOOKUP, alist_to_fmap, FUPDATE, e, MEM, eq_comm]; grind
    · simpa [FLOOKUP, alist_to_fmap, FUPDATE, e, MEM] using ih

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem TYPE_Tyapp (tyop : mlstring) (args : List type) (r : hol_refs) (defs : List update) :
    MEM (tyop, LENGTH args) r.the_type_constants ∧ STATE defs r ∧ EVERY (TYPE defs) args →
      TYPE defs (Tyapp tyop args) := by
  rintro ⟨hm,hs,ha⟩
  rw [hs.2.2.1] at hm
  exact (type_ok.eq_2 ..).mpr ⟨(lookupMem (CONTEXT_ALL_DISTINCT _ hs.2.1).1).mpr hm, ha⟩

/- HOL4: CONTEXT defs ⇒ is_std_sig (sigof defs) -/
theorem CONTEXT_std_sig (defs : List update) :
    CONTEXT defs → is_std_sig (ctxt_sigof defs) := by
  exact fun h => (ctxTheory h).2.2

/- HOL4: CONTEXT defs ⇒
      ∀a. MEM («fun»,a) (type_list defs) ⇔ (a = 2) -/
theorem CONTEXT_fun (defs : List update) :
    CONTEXT defs → ∀ a, MEM (mlit "fun", a) (type_list defs) ↔ a = 2 := by
  intro h a
  rw [← lookupMem (CONTEXT_ALL_DISTINCT _ h).1]
  change FLOOKUP (ctxt_tysof defs) _ = _ ↔ _
  have hf : FLOOKUP (ctxt_tysof defs) (mlit "fun") = some 2 := (CONTEXT_std_sig defs h).1
  simp [hf, eq_comm]

/- HOL4: (STATE defs state ==> TYPE defs (Tyvar v)) /\
  (TYPE defs (Tyapp op tys) ==> EVERY (TYPE defs) tys) -/
theorem TYPE_thm (defs : List update) (state : hol_refs) (v op : mlstring) (tys : List type) :
    (STATE defs state → TYPE defs (Tyvar v)) ∧
    (TYPE defs (Tyapp op tys) → EVERY (TYPE defs) tys) := by
  exact ⟨fun _ => (type_ok.eq_1 ..).mpr trivial, fun h => ((type_ok.eq_2 ..).mp h).2⟩

/- HOL4: (TERM defs (Var n ty) ==> TYPE defs ty) /\
  (TERM defs (Const n ty) ==> TYPE defs ty) /\
  (TERM defs (Abs (Var v ty) x) ==> TERM defs x /\ TYPE defs ty) /\
  (TERM defs (Comb x y) ==> TERM defs x /\ TERM defs y) -/
theorem TERM_thm (defs : List update) (n v : mlstring) (ty : type) (x y : term) :
    (TERM defs (Var n ty) → TYPE defs ty) ∧
    (TERM defs (Const n ty) → TYPE defs ty) ∧
    (TERM defs (Abs (Var v ty) x) → TERM defs x ∧ TYPE defs ty) ∧
    (TERM defs (Comb x y) → TERM defs x ∧ TERM defs y) := by
  unfold TERM TYPE
  simp [term_ok, tysof, ctxt_sigof]
  <;> grind

/- HOL4: CONTEXT defs ∧ TYPE defs ty1 /\ TYPE defs ty2 ==>
    TYPE defs (Tyapp «fun» [ty1;ty2]) -/
theorem TYPE_Fun (defs : List update) (ty1 ty2 : type) :
    CONTEXT defs ∧ TYPE defs ty1 ∧ TYPE defs ty2 →
      TYPE defs (Tyapp (mlit "fun") [ty1, ty2]) := by
  rintro ⟨hc,hx,hy⟩
  exact (type_ok.eq_2 ..).mpr ⟨(CONTEXT_std_sig _ hc).1, hx, hy, trivial⟩

/- HOL4: (TERM defs (Var n ty) = TYPE defs ty) -/
theorem TERM_Var_SIMP (defs : List update) (n : mlstring) (ty : type) :
    TERM defs (Var n ty) ↔ TYPE defs ty := by
  simp [TERM, TYPE, term_ok, tysof]

/- HOL4: TYPE defs ty ==> TERM defs (Var n ty) -/
theorem TERM_Var (defs : List update) (n : mlstring) (ty : type) :
    TYPE defs ty → TERM defs (Var n ty) := by
  exact (TERM_Var_SIMP ..).mpr

/- HOL4: TERM defs (Var str ty) /\ TERM defs bod ==>
    TERM defs (Abs (Var str ty) bod) -/
theorem IMP_TERM_Abs (defs : List update) (str : mlstring) (ty : type) (bod : term) :
    TERM defs (Var str ty) ∧ TERM defs bod → TERM defs (Abs (Var str ty) bod) := by
  rintro ⟨h,b⟩
  exact (term_ok.eq_4 ..).mpr ⟨_,_,rfl,(TERM_Var_SIMP ..).mp h,b⟩

/- HOL4: TERM defs f /\
    TERM defs a /\
    (typeof a = ty1) /\
    (typeof f = Fun ty1 ty2) ==>
    TERM defs (Comb f a) -/
theorem IMP_TERM_Comb (defs : List update) (f a : term) (ty1 ty2 : type) :
    TERM defs f ∧ TERM defs a ∧ typeof a = ty1 ∧ typeof f = Fun ty1 ty2 →
      TERM defs (Comb f a) := by
  rintro ⟨hf,ha,ea,ef⟩
  exact (term_ok.eq_3 ..).mpr ⟨hf,ha,(holSyntaxExtra.WELLTYPED_CLAUSES.2.2.1 _ _).mpr
    ⟨holSyntaxExtra.term_ok_welltyped _ _ hf, holSyntaxExtra.term_ok_welltyped _ _ ha,ty2,ea.symm ▸ ef⟩⟩

/- HOL4: TERM defs (Abs (Var v ty) tm) <=> TYPE defs ty /\ TERM defs tm -/
theorem TERM_Abs (defs : List update) (v : mlstring) (ty : type) (tm : term) :
    TERM defs (Abs (Var v ty) tm) ↔ TYPE defs ty ∧ TERM defs tm := by
  constructor
  · intro h
    obtain ⟨x,u,e,ht,hm⟩ := (term_ok.eq_4 ..).mp h
    cases e
    exact ⟨ht,hm⟩
  · rintro ⟨ht,hm⟩
    exact (term_ok.eq_4 ..).mpr ⟨v,ty,rfl,ht,hm⟩

/- HOL4: THM defs (Sequent asl c) ==> EVERY (TERM defs) asl /\ TERM defs c -/
theorem THM_thm (defs : List update) (asl : List term) (c : term) :
    THM defs (Sequent asl c) → EVERY (TERM defs) asl ∧ TERM defs c := by
  intro h
  have hp := everyMem.mp (holSyntaxExtra.proves_term_ok (thyof defs,asl) c h).2
  exact ⟨everyMem.mpr fun t ht => (hp t (List.mem_cons_of_mem _ ht)).1, (hp c (.head _)).1⟩

/- HOL4: !ty. type_subst [] ty = ty -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem substEq (i : List (type × type)) (ty : type) :
    holKernel.type_subst i ty = TYPE_SUBST i ty := by
  induction ty using TYPE_SUBST.induct with
  | case1 => simp [holKernel.type_subst, TYPE_SUBST, rev_assocd_thm]
  | case2 v ts ih =>
    simp only [holKernel.type_subst, TYPE_SUBST, type.Tyapp.injEq, true_and, MAP]
    exact List.map_congr_left ih

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem type_subst_EMPTY :
    ∀ ty, holKernel.type_subst [] ty = ty := by
  intro ty
  rw [substEq, holSyntaxExtra.TYPE_SUBST_NIL]

/- HOL4: (MAP f l = [x;y]) ⇔ ∃x0 y0. (l = [x0;y0]) ∧ (x = f x0) ∧ (y = f y0) -/
theorem MAP_EQ_2 {α β : Type} (f : α → β) (l : List α) (x y : β) :
    MAP f l = [x, y] ↔ ∃ x0 y0, l = [x0, y0] ∧ x = f x0 ∧ y = f y0 := by
  cases l with
  | nil => simp [MAP]
  | cons a l =>
    cases l with
    | nil => simp [MAP]
    | cons b l =>
      cases l with
      | nil => simp [MAP]; grind
      | cons c l => simp [MAP]

/- HOL4: (d,h) |- c ⇒ EVERY (λt. t has_type Bool) (c::h) -/
theorem sequent_has_type_bool (d : thy) (h : List term) (c : term) :
    proves (d, h) c → EVERY (fun t => has_type t holSyntax.Bool) (c :: h) := by
  intro hp
  exact everyMem.mpr fun t ht => (everyMem.mp (holSyntaxExtra.proves_term_ok _ _ hp).2 t ht).2

/- HOL4: THM defs (Sequent asl p) ⇒
    EVERY (λt. term_ok (sigof defs) t ∧ (typeof t = Bool)) (p::asl) -/
theorem THM_term_ok_bool (defs : List update) (asl : List term) (p : term) :
    THM defs (Sequent asl p) →
      EVERY (fun t => term_ok (ctxt_sigof defs) t ∧ typeof t = holSyntax.Bool) (p :: asl) := by
  intro hp
  apply everyMem.mpr
  intro t ht
  have h := everyMem.mp (holSyntaxExtra.proves_term_ok (thyof defs,asl) p hp).2 t ht
  exact ⟨h.1, holSyntaxExtra.WELLTYPED_LEMMA _ _ h.2⟩

/- HOL4: (?k. MEM (k,v) alist) /\
    ALL_DISTINCT (MAP FST alist)
    ==>
    ?k. ALOOKUP alist k = SOME v -/
theorem ALOOKUP_ALL_DISTINCT_MEM_EXISTS {α β : Type} (v : β) (alist : List (α × β)) :
    (∃ k, MEM (k, v) alist) ∧ ALL_DISTINCT (MAP Prod.fst alist) →
      ∃ k, ALOOKUP alist k = some v := by
  rintro ⟨⟨k,h⟩,hd⟩
  refine ⟨k,?_⟩
  have he := (lookupMem hd).mpr h
  suffices ALOOKUP alist k = FLOOKUP (alist_to_fmap alist) k from this.trans he
  clear h hd he
  induction alist with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : k = a
    · simp [ALOOKUP, FLOOKUP, alist_to_fmap, FUPDATE, h]
    · simp [ALOOKUP, FLOOKUP, alist_to_fmap, FUPDATE, h, Ne.symm h]
      exact ih

/- HOL4: STATE defs refs
   ==>
   EVERY (\(_, ty). TYPE defs ty) refs.the_term_constants -/
theorem the_term_constants_TYPE (defs : List update) (refs : hol_refs) :
    STATE defs refs → EVERY (fun (_, ty) => TYPE defs ty) refs.the_term_constants := by
  intro hs
  rw [hs.2.2.2.1, everyMem]
  rintro ⟨k,v⟩ hm
  have he := (lookupMem (CONTEXT_ALL_DISTINCT _ hs.2.1).2).mpr hm
  apply (ctxTheory hs.2.1).1
  change (ctxt_tmsof defs).look k = some v at he
  exact ⟨k, by change ((ctxt_tmsof defs).look k).isSome = true; rw [he]; rfl,
    by change FAPPLY (ctxt_tmsof defs) k = v; simp [FAPPLY, he]⟩

/- HOL4: STATE defs refs
   ==>
   EVERY (THM defs) refs.the_axioms -/
theorem the_axioms_THM (defs : List update) (refs : hol_refs) :
    STATE defs refs → EVERY (THM defs) refs.the_axioms := by
  intro hs
  rw [hs.2.2.2.2, everyMem]
  intro th hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  apply proves.axioms (ctxTheory hs.2.1)
  change p ∈ axiom_list defs
  clear hs hm
  induction defs with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons d ds ih =>
    simp only [axexts, axiom_list, MAP, List.map_cons, FLAT, List.mem_append, axioms_of_upd] at *
    rcases hp with hp|hp
    · exact .inl (.inl hp)
    · exact .inr (ih hp)

/- HOL4: can f x s = case f x s of (M_success _,s) => (M_success T,s) |
                              (_,s) => (M_success F,s) -/
theorem can_thm {α β σ ε : Type} (f : α → ml_monadBase.M σ β ε) (x : α) (s : σ) :
    can f x s = match f x s with
      | (M_success _, s') => (M_success True, s')
      | (_, s') => (M_success False, s') := by
  unfold can otherwise st_ex_ignore_bind st_ex_bind
  cases f x s with
  | mk r s' => cases r <;> rfl

/- HOL4: !xs y z s s'.
     (assoc y xs s = (z, s')) ==>
     (s' = s) /\ (!i. (z = M_success i) ==> MEM (y,i) xs) /\
                 (!e. (z = M_failure e) ==> !i. ~MEM (y,i) xs) -/
theorem assoc_thm {α β : Type} :
    ∀ (xs : List (α × β)) y z s s', assoc y xs s = (z, s') →
      s' = s ∧ (∀ i, z = M_success i → MEM (y, i) xs) ∧
      (∀ e, z = M_failure e → ∀ i, ¬ MEM (y, i) xs) := by
  intro xs y z s s'
  induction xs with
  | nil => simp [assoc,failwith,raise_Failure,MEM]; grind
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    rw [assoc]
    split
    · change (M_success b,s) = _ → _
      simp [MEM]; grind
    · intro e
      obtain ⟨h,ok,bad⟩ := ih e
      exact ⟨h,fun i hi => List.mem_cons_of_mem _ (ok i hi),fun e he i hi =>
        (List.mem_cons.mp hi).elim (fun h => by grind) (bad e he i)⟩

/- HOL4: !name s z s'.
      (get_type_arity name s = (z,s')) ==> (s' = s) /\
      (!i. (z = M_success i) ==> MEM (name,i) s.the_type_constants) /\
      (!e. (z = M_failure e) ==> !i. ~MEM (name,i) s.the_type_constants) -/
theorem get_type_arity_thm :
    ∀ name s z s', get_type_arity name s = (z, s') →
      s' = s ∧ (∀ i, z = M_success i → MEM (name, i) s.the_type_constants) ∧
      (∀ e, z = M_failure e → ∀ i, ¬ MEM (name, i) s.the_type_constants) := by
  exact fun n s z s' => assoc_thm _ _ _ _ _

/- HOL4: !name s.
      STATE ctxt s ⇒
      TYPE ctxt (mk_vartype name) -/
theorem mk_vartype_thm (ctxt : List update) :
    ∀ name s, STATE ctxt s → TYPE ctxt (mk_vartype name) := by
  exact fun n _ _ => (type_ok.eq_1 ..).mpr trivial

/- HOL4: !tyop args s z s'.
      (mk_type (tyop,args) s = (z,s')) /\
      STATE defs s /\
      EVERY (TYPE defs) args ==>
        (s' = s) /\
        ((tyop = «fun») /\ (LENGTH args = 2) ==> ?i. z = M_success i) /\
        !i. (z = M_success i) ==> TYPE defs i /\ (i = Tyapp tyop args) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem arityRun {d s} (hs : STATE d s) (n : mlstring) :
    (∃ k, FLOOKUP (ctxt_tysof d) n = some k ∧ get_type_arity n s = (M_success k,s)) ∨
    (∃ e, FLOOKUP (ctxt_tysof d) n = none ∧ get_type_arity n s = (M_failure e,s)) := by
  generalize h : get_type_arity n s = p
  obtain ⟨z,t⟩ := p
  obtain ⟨rfl,h1,h2⟩ := get_type_arity_thm _ _ _ _ h
  rw [hs.2.2.1] at h1 h2
  have hm : ∀ {v}, FLOOKUP (ctxt_tysof d) n = some v ↔ MEM (n,v) (type_list d) :=
    lookupMem (l := type_list d) (k := n) (hd := (CONTEXT_ALL_DISTINCT _ hs.2.1).1)
  cases z with
  | M_success k => exact .inl ⟨k, (hm (v := k)).mpr (h1 _ rfl), rfl⟩
  | M_failure e =>
    refine .inr ⟨e,?_, rfl⟩
    cases he : FLOOKUP (ctxt_tysof d) n with
    | none => rfl
    | some k => exact (h2 _ rfl k ((hm (v := k)).mp he)).elim

theorem mkTypeRun (n : mlstring) (ts : List type) (s : hol_refs) {d} (hs : STATE d s) :
    mk_type (n,ts) s = if FLOOKUP (ctxt_tysof d) n = some ts.length then (M_success (Tyapp n ts),s)
      else (M_failure (Failure (if FLOOKUP (ctxt_tysof d) n = none then
        strcat (strcat (mlit "mk_type: type ") n) (mlit " has not been defined")
        else strcat (mlit "mk_type: wrong number of arguments to ") n)),s) := by
  rcases arityRun hs n with ⟨k,h,e⟩|⟨k,h,e⟩
  · simp [mk_type, kernelBind, kernelPure, e, h, «try», otherwise, st_ex_bind, failwith]; split <;> rfl
  · simp [mk_type, kernelBind, kernelPure, e, h, «try», otherwise, st_ex_bind, failwith, raise_Failure]

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem mk_type_thm (defs : List update) :
    ∀ tyop args s z s',
      mk_type (tyop, args) s = (z, s') ∧ STATE defs s ∧ EVERY (TYPE defs) args →
      s' = s ∧ (tyop = mlit "fun" ∧ LENGTH args = 2 → ∃ i, z = M_success i) ∧
      ∀ i, z = M_success i → TYPE defs i ∧ i = Tyapp tyop args := by
  rintro n ts s z s' ⟨he,hs,ha⟩
  rw [mkTypeRun _ _ _ hs] at he
  split at he
  · next h =>
    cases he
    exact ⟨rfl, fun _ => ⟨_, rfl⟩, fun i hi => by
      cases hi
      exact ⟨(type_ok.eq_2 ..).mpr ⟨h,ha⟩, rfl⟩⟩
  · next h =>
    cases he
    refine ⟨rfl, ?_, by simp⟩
    rintro ⟨rfl,ht⟩
    apply False.elim; apply h; change ts.length = 2 at ht; rw [ht]; exact (CONTEXT_std_sig _ hs.2.1).1

/- HOL4: STATE defs s ⇒ (mk_type («bool»,[]) s = (M_success Bool, s)) -/
theorem mk_type_bool (defs : List update) (s : hol_refs) :
    STATE defs s → mk_type (mlit "bool", []) s = (M_success holSyntax.Bool, s) := by
  intro hs
  have hb : FLOOKUP (ctxt_tysof defs) (mlit "bool") = some 0 :=
    (CONTEXT_std_sig _ hs.2.1).2.1
  simp [mkTypeRun _ _ _ hs, hb, holSyntax.Bool]

/- HOL4: !ty s z s'.
      STATE defs s /\
      (dest_type ty s = (z,s')) /\ TYPE defs ty ==> (s' = s) /\
      !i. (z = M_success i) ==> ?n tys. (ty = Tyapp n tys) /\ (i = (n,tys)) /\
                                     EVERY (TYPE defs) tys -/
theorem dest_type_thm (defs : List update) :
    ∀ ty s z s', STATE defs s ∧ dest_type ty s = (z, s') ∧ TYPE defs ty →
      s' = s ∧ ∀ i, z = M_success i →
        ∃ n tys, ty = Tyapp n tys ∧ i = (n, tys) ∧ EVERY (TYPE defs) tys := by
  rintro ty s z s' ⟨_,he,ht⟩
  cases ty with
  | Tyvar => cases he; exact ⟨rfl,by simp⟩
  | Tyapp n ts =>
    cases he
    exact ⟨rfl,fun i hi => by cases hi; exact ⟨_,_,rfl,rfl,((type_ok.eq_2 ..).mp ht).2⟩⟩

/- HOL4: !ty s z s'.
      (dest_vartype ty s = (z,s')) ==> (s' = s) /\
      !i. (z = M_success i) ==> (ty = Tyvar i) -/
theorem dest_vartype_thm :
    ∀ ty s z s', dest_vartype ty s = (z, s') →
      s' = s ∧ ∀ i, z = M_success i → ty = Tyvar i := by
  intro ty s z s' he
  cases ty <;> cases he <;> exact ⟨rfl,fun i hi => by cases hi <;> rfl⟩

/- HOL4: !ty. is_type ty = ?s tys. ty = Tyapp s tys -/
theorem is_type_thm :
    ∀ ty, is_type ty ↔ ∃ s tys, ty = Tyapp s tys := by
  intro ty; cases ty <;> simp [is_type]

/- HOL4: !ty. is_vartype ty = ?s. ty = Tyvar s -/
theorem is_vartype_thm :
    ∀ ty, is_vartype ty ↔ ∃ s, ty = Tyvar s := by
  intro ty; cases ty <;> simp [is_vartype]

/- HOL4: !ty s. MEM s (holKernel$tyvars ty) = MEM s (holSyntax$tyvars ty) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem unionEq {α : Type} (xs ys : List α) : holSyntaxExtra.union xs ys = holSyntaxLib.LIST_UNION xs ys := by
  unfold holSyntaxExtra.union holSyntaxLib.LIST_UNION FOLDR
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [holSyntaxExtra.itlist, List.foldr_cons, ih]; rfl

theorem varsEq (ty : type) : holKernel.tyvars ty = holSyntax.tyvars ty := by
  induction ty using holKernel.tyvars.induct with
  | case1 n ts ih =>
    rw [holKernel.tyvars, holSyntax.tyvars]
    induction ts with
    | nil => rfl
    | cons a t ht =>
      rw [List.map_cons, holSyntaxExtra.itlist, unionEq, ih a (.head _), ht (fun b hb => ih b (.tail _ hb))]
      rfl
  | case2 => simp [holKernel.tyvars,holSyntax.tyvars]

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem tyvars_thm :
    ∀ ty s, MEM s (holKernel.tyvars ty) ↔ MEM s (holSyntax.tyvars ty) := by
  intro ty s; rw [varsEq]

/- HOL4: !i ty.
      (type_subst i ty = TYPE_SUBST i ty) /\
      (EVERY (\(x,y). TYPE s x /\ TYPE s y) i /\ TYPE s ty ==>
       TYPE s (type_subst i ty)) -/
theorem type_subst (s : List update) :
    ∀ i ty, holKernel.type_subst i ty = TYPE_SUBST i ty ∧
      (EVERY (fun (x, y) => TYPE s x ∧ TYPE s y) i ∧ TYPE s ty →
        TYPE s (holKernel.type_subst i ty)) := by
  intro i t
  rw [substEq]
  refine ⟨rfl,fun ⟨hi,ht⟩ => holSyntaxExtra.type_ok_TYPE_SUBST _ _ _ ⟨ht,everyMem.mpr ?_⟩⟩
  intro x hx
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp hx
  exact (everyMem.mp hi _ hm).1

/- HOL4: ∀ty1 ty2.
    CONTEXT defs ∧ EVERY (TYPE defs) [ty1; ty2] ∧
    (mk_fun_ty ty1 ty2 = i) ⇒
    (i = Fun ty1 ty2) ∧ TYPE defs i -/
theorem mk_fun_ty_thm (defs : List update) (i : type) :
    ∀ ty1 ty2, CONTEXT defs ∧ EVERY (TYPE defs) [ty1, ty2] ∧ mk_fun_ty ty1 ty2 = i →
      i = Fun ty1 ty2 ∧ TYPE defs i := by
  rintro a b ⟨hc,h,rfl⟩
  exact ⟨rfl, TYPE_Fun _ _ _ ⟨hc,h.1,h.2.1⟩⟩

/- HOL4: !name s z s'.
      (get_const_type name s = (z,s')) ==> (s' = s) /\
      (!i. (z = M_success i) ==> MEM (name,i) s.the_term_constants) /\
      (!e. (z = M_failure e) ==> !i. ~(MEM (name,i) s.the_term_constants)) -/
theorem get_const_type_thm :
    ∀ name s z s', get_const_type name s = (z, s') →
      s' = s ∧ (∀ i, z = M_success i → MEM (name, i) s.the_term_constants) ∧
      (∀ e, z = M_failure e → ∀ i, ¬ MEM (name, i) s.the_term_constants) := by
  exact fun n s z s' => assoc_thm _ _ _ _ _

/- HOL4: !defs tm. CONTEXT defs ∧ TERM defs tm ==>
    (term_type tm = typeof tm) /\
    TYPE defs (term_type tm) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem combInfo {d f a} (h : TERM d (Comb f a)) :
    TERM d f ∧ TERM d a ∧ ∃ t, typeof f = Fun (typeof a) t := by
  obtain ⟨hf,ha,hw⟩ := (term_ok.eq_3 ..).mp h
  exact ⟨hf,ha,((holSyntaxExtra.WELLTYPED_CLAUSES.2.2.1 _ _).mp hw).2.2⟩

theorem ttEq {d t} (h : TERM d t) : term_type t = typeof t := by
  induction t with
  | Var | Const => rfl
  | Abs v t _ ih =>
    obtain ⟨x,u,rfl⟩ := Abs_Var _ _ _ h
    simp [term_type, typeof, ih ((TERM_Abs ..).mp h).2]
  | Comb f a ih _ =>
    obtain ⟨hf,_,t,e⟩ := combInfo h
    rw [term_type, typeof, ih hf, e, codomain_def]
    simp

theorem typeRun {d t} (h : TERM d t) {s : hol_refs} :
    type_of t s = (M_success (term_type t),s) := by
  induction t with
  | Var | Const => rfl
  | Abs v t _ ih =>
    obtain ⟨x,u,rfl⟩ := Abs_Var _ _ _ h
    simp [type_of, term_type, kernelBind, kernelPure, st_ex_bind, ih ((TERM_Abs ..).mp h).2,
      st_ex_return, mk_fun_ty, Fun]
  | Comb f a ih _ =>
    obtain ⟨hf,_,t,e⟩ := combInfo h
    simp [type_of, term_type, kernelBind, kernelPure, st_ex_bind, ih hf, ttEq hf, e,
      Fun, dest_type, st_ex_return]

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem term_type_thm :
    ∀ defs tm, CONTEXT defs ∧ TERM defs tm →
      term_type tm = typeof tm ∧ TYPE defs (term_type tm) := by
  rintro d t ⟨hc,ht⟩
  rw [ttEq ht]
  exact ⟨rfl,holSyntaxExtra.term_ok_type_ok _ _ ⟨CONTEXT_std_sig _ hc, ht⟩⟩

/- HOL4: !tm refs ty refs'.
     STATE defs refs /\
     TERM defs tm /\
     (type_of tm refs = (M_success ty, refs'))
     ==>
     tm has_type ty /\
     (typeof tm = ty) -/
theorem type_of_has_type (defs : List update) :
    ∀ tm refs ty refs',
      STATE defs refs ∧ TERM defs tm ∧ type_of tm refs = (M_success ty, refs') →
      has_type tm ty ∧ typeof tm = ty := by
  rintro t s ty s' ⟨hs,ht,e⟩
  rw [typeRun ht,ttEq ht] at e
  cases e
  exact ⟨(holSyntaxExtra.WELLTYPED _).mp (holSyntaxExtra.term_ok_welltyped _ _ ht),rfl⟩

/- HOL4: !tm. TERM defs tm /\ STATE defs s ==>
       (type_of tm s = (M_success (term_type tm),s)) -/
theorem type_of_thm (defs : List update) (s : hol_refs) :
    ∀ tm, TERM defs tm ∧ STATE defs s → type_of tm s = (M_success (term_type tm), s) := by
  exact fun t h => typeRun h.1

/- HOL4: !env.
      STATE defs s /\ TERM defs tm1 /\ TERM defs tm2 /\
      EVERY (\(v1,v2). TERM defs v1 /\ TERM defs v2) env ==>
      (alphavars env tm1 tm2 = ALPHAVARS env (tm1, tm2)) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem alphaVars (env : List (term × term)) (x y : term) :
    alphavars env x y ↔ holSyntaxLib.ALPHAVARS env (x,y) := by
  induction env with
  | nil => rfl
  | cons p l ih =>
    cases p
    simp [alphavars,holSyntaxLib.ALPHAVARS,← ih]
    grind

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem alphavars_thm (defs : List update) (s : hol_refs) (tm1 tm2 : term) :
    ∀ env, STATE defs s ∧ TERM defs tm1 ∧ TERM defs tm2 ∧
      EVERY (fun (v1, v2) => TERM defs v1 ∧ TERM defs v2) env →
      (alphavars env tm1 tm2 ↔ holSyntaxLib.ALPHAVARS env (tm1, tm2)) := by
  exact fun env _ => alphaVars env tm1 tm2

/- HOL4: !tm1 tm2 env.
      STATE defs s /\ TERM defs tm1 /\ TERM defs tm2 /\
      EVERY (\(v1,v2). TERM defs v1 /\ TERM defs v2) env ==>
      (raconv env tm1 tm2 = RACONV env (tm1, tm2)) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem raEq {d a b} (ha : TERM d a) (hb : TERM d b) (env : List (term × term)) :
    raconv env a b ↔ RACONV env (a,b) := by
  induction a generalizing b env with
  | Var =>
    cases b <;> simp only [raconv,alphaVars] <;> constructor <;> intro h
    all_goals first | exact .var h | cases h; assumption | cases h
  | Const =>
    cases b <;> simp only [raconv] <;> constructor <;> intro h
    all_goals first | cases h; exact .const | cases h; rfl | cases h
  | Comb f x ih jh =>
    obtain ⟨hf,hx,_⟩ := combInfo ha
    cases b with
    | Comb g y =>
      obtain ⟨hg,hy,_⟩ := combInfo hb
      rw [raconv, ih hf hg, jh hx hy]
      exact ⟨fun h => .comb h.1 h.2,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩
    | _ => simp only [raconv]; constructor <;> intro h <;> cases h
  | Abs v t _ ih =>
    obtain ⟨n,u,rfl⟩ := Abs_Var _ _ _ ha
    cases b with
    | Abs w q =>
      obtain ⟨m,z,rfl⟩ := Abs_Var _ _ _ hb
      rw [raconv, ih ((TERM_Abs ..).mp ha).2 ((TERM_Abs ..).mp hb).2]
      exact ⟨fun h => .abs h.1 h.2,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩
    | _ => simp only [raconv]; constructor <;> intro h <;> cases h

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem raconv_thm (defs : List update) (s : hol_refs) :
    ∀ tm1 tm2 env, STATE defs s ∧ TERM defs tm1 ∧ TERM defs tm2 ∧
      EVERY (fun (v1, v2) => TERM defs v1 ∧ TERM defs v2) env →
      (raconv env tm1 tm2 ↔ RACONV env (tm1, tm2)) := by
  rintro a b env ⟨_,ha,hb,_⟩
  exact raEq ha hb env

/- HOL4: !tm1 tm2 env.
      STATE defs s /\ TERM defs tm1 /\ TERM defs tm2 ==>
      (aconv tm1 tm2 = ACONV tm1 tm2) -/
theorem aconv_thm {α : Type} (defs : List update) (s : hol_refs) :
    ∀ tm1 tm2 (_env : α), STATE defs s ∧ TERM defs tm1 ∧ TERM defs tm2 →
      (aconv tm1 tm2 ↔ ACONV tm1 tm2) := by
  rintro a b _ ⟨_,ha,hb⟩
  exact raEq ha hb []

/- HOL4: (is_var tm = ?n ty. tm = Var n ty) /\
    (is_const tm = ?n ty. tm = Const n ty) /\
    (is_abs tm = ?v x. tm = Abs v x) /\
    (is_comb tm = ?x y. tm = Comb x y) -/
theorem is_term_thm (tm : term) :
    (is_var tm ↔ ∃ n ty, tm = Var n ty) ∧
    (is_const tm ↔ ∃ n ty, tm = Const n ty) ∧
    (is_abs tm ↔ ∃ v x, tm = Abs v x) ∧
    (is_comb tm ↔ ∃ x y, tm = Comb x y) := by
  cases tm <;> simp [is_var,is_const,is_abs,is_comb]

/- HOL4: STATE defs s /\ TYPE defs ty ==> TERM defs (mk_var(v,ty)) -/
theorem mk_var_thm :
    ∀ defs s ty v, STATE defs s ∧ TYPE defs ty → TERM defs (mk_var (v, ty)) := by
  exact fun _ _ _ _ h => TERM_Var _ _ _ h.2

/- HOL4: !res.
      (mk_abs(bvar,bod) s = (res,s1)) /\
      TERM defs bvar /\
      TERM defs bod ==>
      (s1 = s) /\ !t. (res = M_success t) ==> TERM defs t /\ (t = Abs bvar bod) -/
theorem mk_abs_thm :
    ∀ bvar bod s s1 defs res,
      mk_abs (bvar, bod) s = (res, s1) ∧ TERM defs bvar ∧ TERM defs bod →
      s1 = s ∧ ∀ t, res = M_success t → TERM defs t ∧ t = Abs bvar bod := by
  rintro v t s s' d z ⟨he,hv,ht⟩
  rw [mk_abs] at he
  split at he
  · next h =>
    obtain ⟨n,u,rfl⟩ := (is_term_thm v).1.mp h
    cases he
    exact ⟨rfl,fun t' h => by cases h; exact ⟨IMP_TERM_Abs _ _ _ _ ⟨hv,ht⟩,rfl⟩⟩
  · cases he; exact ⟨rfl,by simp⟩

/- HOL4: (mk_comb(f,a)s = (res,s1)) /\
  TERM defs f /\
  TERM defs a /\
  STATE defs s ==>
    (s1 = s) /\
    (!t. (res = M_failure t) ==> !ty. term_type f <> Fun (term_type a) ty) /\
    !t. (res = M_success t) ==> TERM defs t /\ (t = Comb f a) -/
theorem mk_comb_thm :
    ∀ f a s res s1 defs,
      mk_comb (f, a) s = (res, s1) ∧ TERM defs f ∧ TERM defs a ∧ STATE defs s →
      s1 = s ∧ (∀ t, res = M_failure t → ∀ ty, term_type f ≠ Fun (term_type a) ty) ∧
      ∀ t, res = M_success t → TERM defs t ∧ t = Comb f a := by
  rintro f a s z s' d ⟨he,hf,ha,hs⟩
  simp only [mk_comb, kernelBind, kernelPure, st_ex_bind, typeRun hf, typeRun ha] at he
  by_cases h : ∃ t, term_type f = Fun (term_type a) t
  · obtain ⟨t,et⟩ := h
    simp only [et,Fun, and_self, ↓reduceIte] at he
    cases he
    refine ⟨rfl,by simp,fun _ e => ?_⟩
    cases e
    exact ⟨IMP_TERM_Comb _ _ _ _ t ⟨hf,ha,rfl,by rw [← ttEq hf, et, ttEq ha]⟩,rfl⟩
  · have hf' : (∀ t, term_type f ≠ Fun (term_type a) t) := fun t e => h ⟨t,e⟩
    generalize et : term_type f = ft at he
    suffices z = M_failure (Failure (mlit "mk_comb: types do not agree")) ∧ s' = s by
      exact ⟨this.2,fun _ _ => by rw [← et]; exact hf',by simp [this.1]⟩
    cases ft with
    | Tyvar => cases he; exact ⟨rfl,rfl⟩
    | Tyapp n ts =>
      match ts with
      | [] | [_] | _::_::_::_ => cases he; exact ⟨rfl,rfl⟩
      | [x,y] =>
        have hn : ¬ (n = mlit "fun" ∧ term_type a = x) := by
          rintro ⟨rfl,rfl⟩
          exact hf' y et
        simp only [if_neg hn] at he
        cases he
        exact ⟨rfl,rfl⟩

/- HOL4: TERM defs v /\ STATE defs s ==>
    (dest_var v s = (res,s')) ==>
    (s' = s) /\ !n ty. (res = M_success (n,ty)) ==> TYPE defs ty -/
theorem dest_var_thm :
    ∀ defs v s res s', TERM defs v ∧ STATE defs s → holKernel.dest_var v s = (res, s') →
      s' = s ∧ ∀ n ty, res = M_success (n, ty) → TYPE defs ty := by
  rintro d v s z s' ⟨h,_⟩ e
  cases v <;> cases e <;> refine ⟨rfl,?_⟩ <;> intros <;> first | contradiction | skip
  all_goals
    simp [TERM,term_ok,TYPE,tysof] at *
    grind

/- HOL4: TERM defs v /\ STATE defs s ==>
    (dest_const v s = (res,s')) ==>
    (s' = s) /\ !n ty. (res = M_success (n,ty)) ==> TYPE defs ty -/
theorem dest_const_thm :
    ∀ defs v s res s', TERM defs v ∧ STATE defs s → dest_const v s = (res, s') →
      s' = s ∧ ∀ n ty, res = M_success (n, ty) → TYPE defs ty := by
  rintro d v s z s' ⟨h,_⟩ e
  cases v <;> cases e <;> refine ⟨rfl,?_⟩ <;> intros <;> first | contradiction | skip
  all_goals
    simp [TERM,term_ok,TYPE,ctxt_sigof,tysof] at *
    grind

/- HOL4: (dest_comb v s = (res,s')) ==>
   TERM defs v /\ STATE defs s ==>
    (s' = s) /\ !x y. (res = M_success (x,y)) ==> TERM defs x /\ TERM defs y -/
theorem dest_comb_thm :
    ∀ v s res s' defs, dest_comb v s = (res, s') → TERM defs v ∧ STATE defs s →
      s' = s ∧ ∀ x y, res = M_success (x, y) → TERM defs x ∧ TERM defs y := by
  rintro v s z s' d e ⟨h,_⟩
  cases v <;> cases e <;> refine ⟨rfl,?_⟩ <;> intros <;> first | contradiction | skip
  all_goals
    simp [TERM,term_ok,ctxt_sigof] at *
    grind

/- HOL4: TERM defs v /\ STATE defs s ==>
    (dest_abs v s = (res,s')) ==>
    (s' = s) /\ !x y. (res = M_success (x,y)) ==> TERM defs x /\ TERM defs y -/
theorem dest_abs_thm :
    ∀ defs v s res s', TERM defs v ∧ STATE defs s → dest_abs v s = (res, s') →
      s' = s ∧ ∀ x y, res = M_success (x, y) → TERM defs x ∧ TERM defs y := by
  rintro d v s z s' ⟨h,_⟩ e
  cases v <;> cases e <;> refine ⟨rfl,?_⟩ <;> intro x y he <;> cases he
  obtain ⟨n,t,rfl⟩ := Abs_Var _ _ _ h
  exact ⟨(TERM_Var_SIMP ..).mpr ((TERM_Abs ..).mp h).1, ((TERM_Abs ..).mp h).2⟩

/- HOL4: TERM defs v /\ STATE defs s ==>
    (rator v s = (res,s')) ==>
    (s' = s) /\ !x. (res = M_success x) ==> TERM defs x -/
theorem rator_thm :
    ∀ defs v s res s', TERM defs v ∧ STATE defs s → rator v s = (res, s') →
      s' = s ∧ ∀ x, res = M_success x → TERM defs x := by
  rintro d v s z s' ⟨h,_⟩ e
  cases v <;> cases e <;> refine ⟨rfl,?_⟩ <;> intros <;> first | contradiction | skip
  all_goals
    simp [TERM,term_ok,ctxt_sigof] at *
    grind

/- HOL4: TERM defs v /\ STATE defs s ==>
    (rand v s = (res,s')) ==>
    (s' = s) /\ !x. (res = M_success x) ==> TERM defs x -/
theorem rand_thm :
    ∀ defs v s res s', TERM defs v ∧ STATE defs s → rand v s = (res, s') →
      s' = s ∧ ∀ x, res = M_success x → TERM defs x := by
  rintro d v s z s' ⟨h,_⟩ e
  cases v <;> cases e <;> refine ⟨rfl,?_⟩ <;> intros <;> first | contradiction | skip
  all_goals
    simp [TERM,term_ok,ctxt_sigof] at *
    grind

/- HOL4: type_subst i Bool = Bool -/
theorem type_subst_bool :
    ∀ i, holKernel.type_subst i holSyntax.Bool = holSyntax.Bool := by
  intro i; simp [holSyntax.Bool,holKernel.type_subst]

/- HOL4: type_subst i (Fun ty1 ty2) = Fun (type_subst i ty1) (type_subst i ty2) -/
theorem type_subst_fun :
    ∀ i ty1 ty2, holKernel.type_subst i (Fun ty1 ty2) =
      Fun (holKernel.type_subst i ty1) (holKernel.type_subst i ty2) := by
  intro i a b; simp [Fun,holKernel.type_subst]

/- HOL4: STATE defs r /\ MEM (name,a) r.the_term_constants ==>
    TERM defs (Const name a) -/
theorem TERM_Const :
    ∀ defs r name a, STATE defs r ∧ MEM (name, a) r.the_term_constants → TERM defs (Const name a) := by
  rintro d s n t ⟨hs,hm⟩
  have ht := everyMem.mp (the_term_constants_TYPE _ _ hs) _ hm
  rw [hs.2.2.2.1] at hm
  exact (term_ok.eq_2 ..).mpr ⟨t,(lookupMem (CONTEXT_ALL_DISTINCT _ hs.2.1).2).mpr hm,
    ht,holSyntaxExtra.is_instance_refl t⟩

/- HOL4: EVERY (\(x,y). TYPE defs x /\ TYPE defs y) theta /\
    TERM defs (Const name a) ==> TERM defs (Const name (type_subst theta a)) -/
theorem TERM_Const_type_subst :
    ∀ defs theta name a,
      EVERY (fun (x, y) => TYPE defs x ∧ TYPE defs y) theta ∧ TERM defs (Const name a) →
      TERM defs (Const name (holKernel.type_subst theta a)) := by
  rintro d i n t ⟨hi,ht⟩
  obtain ⟨u,he,hok,j,rfl⟩ := (term_ok.eq_2 ..).mp ht
  refine (term_ok.eq_2 ..).mpr ⟨u,he,(type_subst d i _).2 ⟨hi,hok⟩,MAP (PAIR_MAP (TYPE_SUBST i) I) j ++ i,?_⟩
  rw [substEq, holSyntaxExtra.TYPE_SUBST_compose]

/- HOL4: !name theta s z s'.
      (mk_const (name,theta) s = (z,s')) /\
      STATE defs s /\
      EVERY (\(x,y). TYPE defs x /\ TYPE defs y) theta ==>
        (s' = s) /\
        !i. (z = M_success i) ==> TERM defs i -/
theorem mk_const_thm (defs : List update) :
    ∀ name theta s z s', mk_const (name, theta) s = (z, s') ∧ STATE defs s ∧
      EVERY (fun (x, y) => TYPE defs x ∧ TYPE defs y) theta →
      s' = s ∧ ∀ i, z = M_success i → TERM defs i := by
  rintro n i s z s' ⟨he,hs,hi⟩
  generalize h : get_const_type n s = p
  obtain ⟨r,t⟩ := p
  obtain ⟨rfl,ok,_⟩ := get_const_type_thm _ _ _ _ h
  cases r <;> simp only [mk_const, kernelBind, kernelPure, st_ex_bind, «try», otherwise,h,
    failwith,raise_Failure,st_ex_return] at he <;> cases he
  · exact ⟨rfl,fun x e => by cases e; exact TERM_Const_type_subst _ _ _ _ ⟨hi,TERM_Const _ _ _ _ ⟨hs,ok _ rfl⟩⟩⟩
  · exact ⟨rfl,by simp⟩

/- HOL4: STATE defs s ==>
    (get_const_type «=» s = (M_success (Fun aty (Fun aty Bool)),s)) -/
theorem get_const_type_Equal :
    ∀ defs s, STATE defs s →
      get_const_type (mlit "=") s = (M_success (Fun aty (Fun aty holSyntax.Bool)), s) := by
  intro d s hs
  generalize h : get_const_type (mlit "=") s = p
  obtain ⟨z,s'⟩ := p
  obtain ⟨rfl,h1,h2⟩ := get_const_type_thm _ _ _ _ h
  rw [hs.2.2.2.1] at h1 h2
  have he : FLOOKUP (ctxt_tmsof d) (mlit "=") = some (Fun aty (Fun aty holSyntax.Bool)) :=
    (CONTEXT_std_sig _ hs.2.1).2.2
  have hd := (CONTEXT_ALL_DISTINCT _ hs.2.1).2
  cases z with
  | M_success t =>
    have ht := (lookupMem hd).mpr (h1 _ rfl)
    rw [he] at ht
    rw [Option.some.inj ht]
  | M_failure e => exact (h2 _ rfl _ ((lookupMem hd).mp he)).elim

/- HOL4: STATE defs s ==>
    (mk_const («=»,[]) s =
     (M_success (Const «=» (Fun aty (Fun aty Bool))),s)) -/
theorem mk_const_eq :
    ∀ defs s, STATE defs s →
      mk_const (mlit "=", []) s = (M_success (Const (mlit "=") (Fun aty (Fun aty holSyntax.Bool))), s) := by
  intro d s hs
  simp [mk_const, kernelBind, kernelPure, st_ex_bind, «try», otherwise,get_const_type_Equal _ _ hs,
    type_subst_EMPTY,st_ex_return]

/- HOL4: inst [(term_type x,aty)] (Const «=» (Fun aty (Fun aty Bool))) s =
    st_ex_return
        (Const «=»
           (Fun (term_type x) (Fun (term_type x) Bool))) s -/
theorem mk_eq_lemma :
    ∀ x s, inst [(term_type x, aty)] (Const (mlit "=") (Fun aty (Fun aty holSyntax.Bool))) s =
      st_ex_return (Const (mlit "=") (Fun (term_type x) (Fun (term_type x) holSyntax.Bool))) s := by
  intro x s
  simp [inst, inst_aux, kernelPure, aty, type_subst_fun, type_subst_bool, holKernel.type_subst, rev_assocd]

/- HOL4: (safe_mk_eq x y s = (res, s')) ⇒
  (TERM defs x ∧ TERM defs y ∧ STATE defs s) ⇒
  (typeof x = typeof y) ⇒
  (s' = s) ∧ (∀t. (res ≠ M_failure t)) ∧
  (∀t. (res = M_success t) ⇒
       (t = Comb (Comb (Equal (term_type x)) x) y) ∧ TERM defs t) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem safeRun {d x} (hx : TERM d x) {y : term} {s : hol_refs} :
    safe_mk_eq x y s = (M_success (equation x y), s) := by
  simp [safe_mk_eq, kernelBind, kernelPure, st_ex_bind, typeRun hx, st_ex_return, ttEq hx, equation]

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem safe_mk_eq_thm :
    ∀ x y s res s' defs, safe_mk_eq x y s = (res, s') → TERM defs x ∧ TERM defs y ∧ STATE defs s →
      typeof x = typeof y → s' = s ∧ (∀ t, res ≠ M_failure t) ∧
      ∀ t, res = M_success t → t = Comb (Comb (holSyntax.Equal (term_type x)) x) y ∧ TERM defs t := by
  rintro x y s z s' d he ⟨hx,hy,hs⟩ e
  rw [safeRun hx] at he
  cases he
  refine ⟨rfl,by simp,fun t h => ?_⟩
  cases h
  exact ⟨by rw [ttEq hx]; rfl,(holSyntaxExtra.term_ok_equation _ _ _ (CONTEXT_std_sig _ hs.2.1)).mpr ⟨hx,hy,e.symm⟩⟩

/- HOL4: (mk_eq(x,y)s = (res,s')) ==>
  TERM defs x /\ TERM defs y /\ STATE defs s ==>
    (s' = s) /\
    (!t. (res = M_failure t) ==> ((term_type x) <> (term_type y))) /\
    !t. (res = M_success t) ==>
    (t = Comb (Comb (Const «=» (Fun (term_type x)
                               (Fun (term_type x) Bool))) x) y) /\
    TERM defs t -/
theorem mk_eq_thm :
    ∀ x y s res s' defs, mk_eq (x, y) s = (res, s') → TERM defs x ∧ TERM defs y ∧ STATE defs s →
      s' = s ∧ (∀ t, res = M_failure t → term_type x ≠ term_type y) ∧
      ∀ t, res = M_success t → t = Comb (Comb (holSyntax.Equal (term_type x)) x) y ∧ TERM defs t := by
  rintro x y s z s' d he ⟨hx,hy,hs⟩
  have a := mk_const_eq _ _ hs
  have b := mk_eq_lemma x s
  simp only [mk_eq, «try», otherwise, kernelBind, kernelPure, st_ex_bind, typeRun hx, a, b,
    st_ex_return, mk_comb, typeRun hy, type_of, dest_type, Fun, ↓reduceIte, true_and] at he
  by_cases ht : term_type y = term_type x
  · simp only [if_pos ht, st_ex_return] at he
    cases he
    refine ⟨rfl,by simp,fun t h => ?_⟩
    cases h
    refine ⟨rfl,?_⟩
    rw [ttEq hx]
    exact (holSyntaxExtra.term_ok_equation _ _ _ (CONTEXT_std_sig _ hs.2.1)).mpr
      ⟨hx,hy,(ttEq hy).symm.trans (ht.trans (ttEq hx))⟩
  · simp only [if_neg ht, failwith, raise_Failure] at he
    cases he; exact ⟨rfl,fun _ _ => Ne.symm ht,by simp⟩

/- HOL4: STATE defs s /\ TERM defs (Comb (Const «=» ty) x) ==>
    (Fun (typeof x) (Fun (typeof x) Bool) = ty) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem equalShape {d s t} (hs : STATE d s) (ht : TERM d (Const (mlit "=") t)) :
    ∃ a, t = Fun a (Fun a holSyntax.Bool) := by
  obtain ⟨u,h,_,i,rfl⟩ := (term_ok.eq_2 ..).mp ht
  rw [(CONTEXT_std_sig _ hs.2.1).2.2] at h
  cases h
  exact ⟨TYPE_SUBST i aty, by simp [Fun,aty,TYPE_SUBST,MAP,holSyntax.Bool]⟩

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem TERM_Eq_x :
    ∀ defs s ty x, STATE defs s ∧ TERM defs (Comb (Const (mlit "=") ty) x) →
      Fun (typeof x) (Fun (typeof x) holSyntax.Bool) = ty := by
  rintro d s t x ⟨hs,h⟩
  obtain ⟨hc,_,r,he⟩ := combInfo h
  obtain ⟨a,rfl⟩ := equalShape hs hc
  simp [typeof,Fun] at he
  rw [he.1]

/- HOL4: CONTEXT defs ⇒
    (TERM defs (Comb f a) <=>
     TERM defs f /\ TERM defs a /\
     ?ty. term_type f = Fun (term_type a) ty) -/
theorem TERM_Comb :
    ∀ defs f a, CONTEXT defs →
      (TERM defs (Comb f a) ↔ TERM defs f ∧ TERM defs a ∧ ∃ ty, term_type f = Fun (term_type a) ty) := by
  intro d f a _
  constructor
  · intro h
    obtain ⟨hf,ha,t,e⟩ := combInfo h
    exact ⟨hf,ha,t,by rw [ttEq hf,ttEq ha,e]⟩
  · rintro ⟨hf,ha,t,e⟩
    rw [ttEq hf,ttEq ha] at e
    exact IMP_TERM_Comb _ _ _ _ _ ⟨hf,ha,rfl,e⟩

/- HOL4: ([x;y] = MAP f l) ⇔ (MAP f l = [x;y]) -/
theorem MAP_EQ_2_SYM {α β : Type} (x y : β) (f : α → β) (l : List α) :
    [x, y] = MAP f l ↔ MAP f l = [x, y] := by
  exact eq_comm

/- HOL4: STATE defs s ∧ TERM defs (Const «=» ty) ==> ?a. ty = Fun a (Fun a Bool) -/
theorem Equal_type :
    ∀ defs s ty, STATE defs s ∧ TERM defs (Const (mlit "=") ty) → ∃ a, ty = Fun a (Fun a holSyntax.Bool) := by
  exact fun _ _ _ h => equalShape h.1 h.2

/- HOL4: STATE defs s ∧ TERM defs (Comb (Const «=» (Fun a' (Fun a' Bool))) ll) ==>
    (typeof ll = a') -/
theorem Equal_type_IMP :
    ∀ defs s a' ll, STATE defs s ∧ TERM defs (Comb (Const (mlit "=") (Fun a' (Fun a' holSyntax.Bool))) ll) →
      typeof ll = a' := by
  rintro d s a x h
  have e := TERM_Eq_x _ _ _ _ h
  simp [Fun] at e
  exact e

/- HOL4: (dest_eq tm s = (res, s')) /\
  TERM defs tm /\
  STATE defs s ==>
    (s' = s) /\ !t1 t2. (res = M_success (t1,t2)) ==> TERM defs t1 /\ TERM defs t2 /\
    (tm = Comb (Comb (Equal (typeof t1)) t1) t2) -/
theorem dest_eq_thm :
    ∀ tm s res s' defs, dest_eq tm s = (res, s') ∧ TERM defs tm ∧ STATE defs s →
      s' = s ∧ ∀ t1 t2, res = M_success (t1, t2) → TERM defs t1 ∧ TERM defs t2 ∧
        tm = Comb (Comb (holSyntax.Equal (typeof t1)) t1) t2 := by
  rintro t s z s' d ⟨e,ht,hs⟩
  unfold dest_eq at e
  split at e
  · split at e
    · next h =>
      subst_vars
      cases e
      obtain ⟨hf,hy,_⟩ := combInfo ht
      obtain ⟨_,hx,_⟩ := combInfo hf
      exact ⟨rfl,fun a b h => by cases h; exact ⟨hx,hy,by rw [← TERM_Eq_x _ _ _ _ ⟨hs,hf⟩]⟩⟩
    · cases e; exact ⟨rfl,by simp⟩
  · cases e; exact ⟨rfl,by simp⟩

/- HOL4: !y. TERM defs y /\ TYPE defs ty /\ STATE defs s /\
        VFREE_IN (Var name ty) y ==>
        vfree_in (Var name ty) y -/
theorem VFREE_IN_IMP :
    ∀ defs ty s name y, TERM defs y ∧ TYPE defs ty ∧ STATE defs s ∧ VFREE_IN (Var name ty) y →
      holSyntaxExtra.vfree_in (Var name ty) y := by
  exact fun _ _ _ _ _ h => (holSyntaxExtra.vfree_in_thm ..).mp h.2.2.2

/- HOL4: (@f. !s s'. f (s',s) <=> s <> t) = (\(z,y). y <> t) -/
theorem SELECT_LEMMA {α β : Type} (t : β) :
    SELECT (fun f : α × β → Prop => ∀ s s', f (s', s) ↔ s ≠ t) = (fun (_, y) => y ≠ t) := by
  funext ⟨x,y⟩
  apply propext
  exact Classical.epsilon_spec (p := fun f : α × β → Prop => ∀ s s', f (s',s) ↔ s ≠ t)
    ⟨fun p => p.2 ≠ t,fun _ _ => Iff.rfl⟩ y x

/- HOL4: (@f.
       !s s''.
         f (s'',s) <=>
         VFREE_IN (Var s' ty) s'' /\ VFREE_IN s tm') =
    (\(x,y). VFREE_IN (Var s' ty) x /\ VFREE_IN y tm') -/
theorem SELECT_LEMMA2 (s' : mlstring) (ty : type) (tm' : term) :
    SELECT (fun f : term × term → Prop =>
      ∀ s s'', f (s'', s) ↔ VFREE_IN (Var s' ty) s'' ∧ VFREE_IN s tm') =
      (fun (x, y) => VFREE_IN (Var s' ty) x ∧ VFREE_IN y tm') := by
  funext ⟨x,y⟩
  apply propext
  exact Classical.epsilon_spec (p := fun f : term × term → Prop =>
    ∀ s a, f (a,s) ↔ VFREE_IN (Var s' ty) a ∧ VFREE_IN s tm')
    ⟨fun p => VFREE_IN (Var s' ty) p.1 ∧ VFREE_IN p.2 tm',fun _ _ => Iff.rfl⟩ y x

/- HOL4: !x. is_var x = ?v ty. x = Var v ty -/
theorem is_var_thm :
    ∀ x, is_var x ↔ ∃ v ty, x = Var v ty := by
  exact fun t => (is_term_thm t).1

/- HOL4: (!tm. holSyntax$VSUBST [] tm = tm) -/
theorem VSUBST_EMPTY :
    ∀ tm, VSUBST [] tm = tm := by
  exact holSyntaxExtra.VSUBST_NIL

/- HOL4: !x. VFREE_IN (Var name oty) x /\ TERM defs x ==>
        ?ty. (oty = ty) /\ TYPE defs ty -/
theorem VFREE_IN_TYPE :
    ∀ name oty defs x, VFREE_IN (Var name oty) x ∧ TERM defs x → ∃ ty, oty = ty ∧ TYPE defs ty := by
  rintro n u d t h
  exact ⟨u,rfl,(TERM_Var_SIMP ..).mp (holSyntaxExtra.term_ok_VFREE_IN _ _ _ h)⟩

/- HOL4: VFREE_IN (Var name oty) h0 /\ TERM defs h0 /\ STATE defs s ==>
    ?ty1. MEM (Var name ty1) (frees h0) /\ (oty = ty1) /\ TYPE defs ty1 -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem freeMem (n : mlstring) (u : type) (t : term) :
    MEM (Var n u) (holSyntaxExtra.frees t) ↔ VFREE_IN (Var n u) t := by
  induction t <;> simp [holSyntaxExtra.frees, VFREE_IN, holSyntaxExtra.MEM_union,
    holSyntaxExtra.subtract, filterMem, *, eq_comm, and_comm, MEM]

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem VFREE_IN_IMP_MEM :
    ∀ name oty h0 defs s, VFREE_IN (Var name oty) h0 ∧ TERM defs h0 ∧ STATE defs s →
      ∃ ty1, MEM (Var name ty1) (holSyntaxExtra.frees h0) ∧ oty = ty1 ∧ TYPE defs ty1 := by
  rintro n u t d s ⟨hv,ht,_⟩
  obtain ⟨_,rfl,hu⟩ := VFREE_IN_TYPE _ _ _ _ ⟨hv,ht⟩
  exact ⟨_,(freeMem ..).mpr hv,rfl,hu⟩

/- HOL4: term_type (Var v ty) = ty -/
theorem term_type_Var :
    ∀ v ty, term_type (Var v ty) = ty := by
  intros; rfl

/- HOL4: !t tm theta. EVERY (\(t1,t2). TERM defs t1 /\ TERM defs t2 /\
                     (term_type t1 = term_type t2) /\ is_var t2) theta /\
    TERM defs tm /\ STATE defs s /\
    (vsubst_aux theta tm = t) ==>
    TERM defs t /\
    (t = VSUBST theta tm) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem vsubstEq {d t} (ht : TERM d t) (i : List (term × term))
    (hi : ∀ a b, MEM (b,a) i → ∃ n u, a = Var n u) : vsubst_aux i t = VSUBST i t := by
  induction t generalizing i with
  | Var => simp [vsubst_aux, VSUBST, rev_assocd_thm]
  | Const => rfl
  | Comb f a ih jh =>
    obtain ⟨hf,ha,_⟩ := combInfo ht
    rw [vsubst_aux,VSUBST,ih hf i hi,jh ha i hi]
  | Abs v t _ ih =>
    obtain ⟨n,u,rfl⟩ := Abs_Var _ _ _ ht
    specialize ih ((TERM_Abs ..).mp ht).2
    rw [vsubst_aux,holSyntaxExtra.VSUBST_thm.2.2.2]
    simp only [is_var,not_true_eq_false,if_false,holSyntax.dest_var]
    let j := FILTER (fun p : term × term => p.2 ≠ Var n u) i
    have hj : ∀ a b, MEM (b,a) j → ∃ x y, a = Var x y :=
      fun a b h => hi a b ((filterMem ..).mp h).1
    generalize heq : FILTER (fun p : term × term => p.2 ≠ Var n u) i = js
    change j = js at heq
    subst js
    by_cases h : j = []
    · simp [h, EXISTS, holSyntaxExtra.VSUBST_NIL]
    have he : EXISTS (fun p : term × term => holSyntaxExtra.vfree_in (Var n u) p.1 ∧
        holSyntaxExtra.vfree_in p.2 t) j ↔ EXISTS (fun p => VFREE_IN (Var n u) p.1 ∧ VFREE_IN p.2 t) j := by
      rw [existsMem,existsMem]
      apply exists_congr
      rintro ⟨b,a⟩
      by_cases ha : (b,a) ∈ j
      · obtain ⟨x,y,rfl⟩ := hj _ _ ha
        simp [holSyntaxExtra.vfree_in_thm]
      · simp [ha]
    simp only [if_neg h, ih j hj, he]
    split
    · congr 1
      apply ih
      intro a b ha
      rcases List.mem_cons.mp ha with e | e
      · cases e; exact ⟨_,_,rfl⟩
      · exact hj _ _ e
    · rfl

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem vsubst_aux_thm (defs : List update) (s : hol_refs) :
    ∀ t tm theta,
      EVERY (fun (t1, t2) => TERM defs t1 ∧ TERM defs t2 ∧
        term_type t1 = term_type t2 ∧ is_var t2) theta ∧
      TERM defs tm ∧ STATE defs s ∧ vsubst_aux theta tm = t →
      TERM defs t ∧ t = VSUBST theta tm := by
  rintro _ tm i ⟨hi,ht,_,rfl⟩
  have hv (a b : term) (h : MEM (b,a) i) : ∃ n u, a = Var n u ∧ has_type b u ∧ TERM defs b := by
    obtain ⟨hb,ha,e,v⟩ := everyMem.mp hi (b,a) h
    obtain ⟨n,u,rfl⟩ := (is_var_thm _).mp v
    rw [ttEq hb,term_type_Var] at e
    exact ⟨n,u,rfl,e ▸ (holSyntaxExtra.WELLTYPED _).mp (holSyntaxExtra.term_ok_welltyped _ _ hb),hb⟩
  rw [vsubstEq ht i (fun a b h => by obtain ⟨x,u,rfl,_⟩ := hv a b h; exact ⟨_,_,rfl⟩)]
  exact ⟨holSyntaxExtra.term_ok_VSUBST _ _ _ ⟨ht,hv⟩,rfl⟩

/- HOL4: !f s (xs:(term # term) list). (forall f xs s = (res,s')) ==>
    (!x. ?r. f x s = (r,s)) ==>
    (s' = s) /\ ((res = M_success T) ==> EVERY (\x. FST (f x s) = M_success T) xs) -/
theorem forall_thm {σ ε : Type} (res : exc Prop ε) (s' : σ) :
    ∀ f s (xs : List (term × term)), holKernel.forall f xs s = (res, s') →
      (∀ x, ∃ r, f x s = (r, s)) →
      s' = s ∧ (res = M_success True → EVERY (fun x => (f x s).1 = M_success True) xs) := by
  intro f s l e h
  induction l with
  | nil => cases e; exact ⟨rfl,fun _ => trivial⟩
  | cons x xs ih =>
    obtain ⟨r,hr⟩ := h x
    rw [holKernel.forall, st_ex_bind, hr] at e
    cases r with
    | M_failure => cases e; exact ⟨rfl,by simp⟩
    | M_success p =>
      by_cases hp : p
      · simp only [if_pos hp] at e
        exact ⟨(ih e).1,fun he => ⟨by simp [hr,hp],(ih e).2 he⟩⟩
      · simp only [if_neg hp] at e
        cases e; exact ⟨rfl,by simp⟩

/- HOL4: !xs x. ?r. assoc x xs s = (r,s) -/
theorem assoc_state {α β : Type} (s : hol_refs) :
    ∀ (xs : List (α × β)) x, ∃ r, assoc x xs s = (r, s) := by
  intro l x
  generalize h : assoc x l s = p
  obtain ⟨r,t⟩ := p
  exact ⟨r,Prod.ext rfl (assoc_thm _ _ _ _ _ h).1⟩

/- HOL4: !tm. ?r. type_of tm s = (r,s) -/
theorem type_of_state (s : hol_refs) :
    ∀ tm, ∃ r, type_of tm s = (r, s) := by
  intro t
  induction t with
  | Var | Const => exact ⟨_,rfl⟩
  | Abs v t _ ih =>
    obtain ⟨r,e⟩ := ih
    cases v <;> simp only [type_of,kernelBind,st_ex_bind,e] <;> cases r <;> exact ⟨_,rfl⟩
  | Comb f a ih _ =>
    obtain ⟨r,e⟩ := ih
    simp only [type_of,kernelBind,st_ex_bind,e]
    cases r with
    | M_failure => exact ⟨_,rfl⟩
    | M_success u =>
      cases u with
      | Tyvar => exact ⟨_,rfl⟩
      | Tyapp n ts =>
        match ts with
        | [] | [_] | _::_::_ => exact ⟨_,rfl⟩

/- HOL4: !tms tm. EVERY (TERM defs) tms ∧ TERM defs tm ∧ STATE defs s ⇒
    TERM defs (variant tms tm) -/
theorem variant_thm (defs : List update) (s : hol_refs) :
    ∀ tms tm, EVERY (TERM defs) tms ∧ TERM defs tm ∧ STATE defs s →
      TERM defs (holSyntaxExtra.variant tms tm) := by
  rintro xs t ⟨_,ht,_⟩
  induction t using holSyntaxExtra.variant.induct xs <;>
    rw [holSyntaxExtra.variant] <;> simp_all only [↓reduceDIte, TERM_Var_SIMP]

/- HOL4: EVERY (\(t1,t2). TERM defs t1 /\ TERM defs t2) theta /\
    TERM defs tm /\ STATE defs s /\
    (vsubst theta tm s = (res, s')) ==>
    (s' = s) /\ !t. (res = M_success t) ==> TERM defs t /\
    (t = VSUBST  theta tm) /\
    (EVERY (\(p_1,p_2). ?x ty. (p_2 = Var x ty) /\
                               (p_1) has_type ty) theta) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

def checkPair (p : term × term) : holKernel.M Prop :=
  st_ex_bind (type_of p.1) fun u => st_ex_bind (holKernel.dest_var p.2) fun v => st_ex_return (u = v.2)

theorem checkState (s : hol_refs) (p : term × term) : ∃ r, checkPair p s = (r,s) := by
  obtain ⟨r,e⟩ := type_of_state s p.1
  simp only [checkPair,st_ex_bind,e]
  cases r <;> cases p.2 <;> exact ⟨_,rfl⟩

theorem checkOk {d a b s} (ha : TERM d a)
    (e : (checkPair (a,b) s).1 = M_success True) :
    ∃ x u, b = Var x u ∧ has_type a u := by
  cases b <;> simp [checkPair,st_ex_bind,typeRun ha,holKernel.dest_var,failwith,raise_Failure,
    kernelPure,st_ex_return,ttEq ha] at e
  exact ⟨_,_,rfl,e ▸ (holSyntaxExtra.WELLTYPED _).mp (holSyntaxExtra.term_ok_welltyped _ _ ha)⟩

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem vsubst_thm :
    ∀ defs theta tm s res s',
      EVERY (fun (t1, t2) => TERM defs t1 ∧ TERM defs t2) theta ∧
      TERM defs tm ∧ STATE defs s ∧ vsubst theta tm s = (res, s') →
      s' = s ∧ ∀ t, res = M_success t → TERM defs t ∧ t = VSUBST theta tm ∧
        EVERY (fun (p_1, p_2) => ∃ x ty, p_2 = Var x ty ∧ has_type p_1 ty) theta := by
  rintro d i t s z s' ⟨hi,ht,hs,e⟩
  by_cases h : i = []
  · subst i
    simp only [vsubst, ↓reduceIte] at e
    cases e
    exact ⟨rfl,fun a ha => by cases ha; exact ⟨ht,(VSUBST_EMPTY _).symm,trivial⟩⟩
  generalize he : holKernel.forall checkPair i s = p
  obtain ⟨r,u⟩ := p
  obtain ⟨rfl,hp⟩ := forall_thm _ _ _ _ _ he (checkState s)
  have eq : vsubst i t = st_ex_bind (holKernel.forall checkPair i) (fun ok =>
      if ok then st_ex_return (vsubst_aux i t) else failwith (mlit "vsubst: Bad substitution list")) := by
    rw [vsubst,if_neg h]
    rfl
  rw [eq,st_ex_bind,he] at e
  cases r with
  | M_failure => cases e; exact ⟨rfl,by simp⟩
  | M_success p =>
    by_cases hb : p
    · have hr := hp (by simp [hb])
      simp only [if_pos hb] at e
      cases e
      refine ⟨rfl,fun v hv => ?_⟩
      cases hv
      have hh (a b : term) (hm : (a,b) ∈ i) := checkOk (everyMem.mp hi (a,b) hm).1 (everyMem.mp hr _ hm)
      have hu := vsubst_aux_thm d _ (vsubst_aux i t) t i ⟨everyMem.mpr (by
        rintro ⟨a,b⟩ hm
        obtain ⟨x,u,rfl,ha⟩ := hh a b hm
        obtain ⟨ha',hb'⟩ := everyMem.mp hi _ hm
        exact ⟨ha',hb',(ttEq ha').trans (holSyntaxExtra.WELLTYPED_LEMMA _ _ ha),trivial⟩),ht,hs,rfl⟩
      exact ⟨hu.1,hu.2,everyMem.mpr fun ⟨a,b⟩ => hh a b⟩
    · simp only [if_neg hb] at e
      cases e; exact ⟨rfl,by simp⟩

/- HOL4: inst_aux [] theta (Var v ty) state =
      (M_success (Var v (type_subst theta ty)),state) -/
theorem inst_aux_Var :
    ∀ theta v ty state, inst_aux [] theta (Var v ty) state =
      (M_success (Var v (holKernel.type_subst theta ty)), state) := by
  intros; simp [inst_aux,rev_assocd,kernelPure,st_ex_return]

/- HOL4: !xs ys x. MEM x (subtract xs ys) <=> MEM x xs /\ ~MEM x ys -/
theorem MEM_subtract {α : Type} :
    ∀ xs ys (x : α), MEM x (holSyntaxExtra.subtract xs ys) ↔ MEM x xs ∧ ¬ MEM x ys := by
  exact fun _ _ _ => filterMem ..

/- HOL4: !tm y. TERM defs tm /\ MEM y (frees tm) ==>
          ?v ty. (y = Var v ty) /\ TYPE defs ty -/
theorem MEM_frees (defs : List update) :
    ∀ tm y, TERM defs tm ∧ MEM y (holSyntaxExtra.frees tm) →
      ∃ v ty, y = Var v ty ∧ TYPE defs ty := by
  rintro t y ⟨ht,hm⟩
  obtain ⟨n,u,rfl,h⟩ := (holSyntaxExtra.MEM_frees_EQ _ _).mp hm
  exact ⟨n,u,rfl,(TERM_Var_SIMP ..).mp (holSyntaxExtra.term_ok_VFREE_IN _ _ _ ⟨(freeMem ..).mp h,ht⟩)⟩

/- HOL4: !tms y. EVERY (TERM defs) tms /\ MEM y (freesl tms) ==>
  ?v ty. (y = Var v ty) /\ TYPE defs ty -/
theorem MEM_freesl (defs : List update) :
    ∀ tms y, EVERY (TERM defs) tms ∧ MEM y (freesl tms) →
      ∃ v ty, y = Var v ty ∧ TYPE defs ty := by
  intro ts y
  induction ts with
  | nil => simp [freesl,holSyntaxExtra.itlist,MEM]
  | cons t l ih =>
    rintro ⟨ht,hm⟩
    rw [freesl, holSyntaxExtra.itlist,Function.comp_apply,holSyntaxExtra.MEM_union] at hm
    exact hm.elim (fun h => MEM_frees _ _ _ ⟨ht.1,h⟩) (fun h => ih ⟨ht.2,h⟩)

/- HOL4: !env theta tm s s' res.
      EVERY (\(t1,t2). TYPE defs t1 /\ TYPE defs t2) theta /\
      EVERY (\(t1,t2). TERM defs t1 /\ TERM defs t2) env /\
      TERM defs tm /\ STATE defs s /\
      (inst_aux env theta tm s = (res, s')) ==>
      (s' = s) /\
      case res of
      | M_success t => (INST_CORE env theta tm = Result t)
      | M_failure (Clash v) => (INST_CORE env theta tm = Clash v)
      | _ => F -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

def instResult : holSyntaxLib.result term → exc term hol_exn
  | holSyntaxLib.Result t => M_success t
  | holSyntaxLib.Clash t => M_failure (holKernel.Clash t)

theorem instCoreRun {d} (i : List (type × type)) (s : hol_refs)
    (env : List (term × term)) (t : term) (ht : TERM d t) :
    inst_aux env i t s = (instResult (INST_CORE env i t),s) := by
  cases t with
  | Var n u =>
    rw [inst_aux,INST_CORE]
    simp only [substEq,rev_assocd_thm]
    split <;> rfl
  | Const n u => rw [inst_aux,INST_CORE,substEq]; rfl
  | Comb f a =>
    obtain ⟨hf,ha,_⟩ := combInfo ht
    rw [inst_aux,INST_CORE]
    simp only [kernelBind,kernelPure,st_ex_bind,instCoreRun i s env f hf]
    cases INST_CORE env i f <;> simp only [instResult,instCoreRun i s env a ha] <;> cases INST_CORE env i a <;>
      simp [holSyntaxLib.IS_CLASH,holSyntaxLib.RESULT,st_ex_return]
  | Abs v t =>
    obtain ⟨n,u,rfl⟩ := Abs_Var _ _ _ ht
    obtain ⟨hu,hb⟩ := (TERM_Abs ..).mp ht
    let v := Var n u
    let z := Var n (TYPE_SUBST i u)
    let es := (v,z)::env
    have hw := holSyntaxExtra.term_ok_welltyped _ _ hb
    have htmp : INST_CORE [] i t = holSyntaxLib.Result (holSyntax.INST i t) := by
      have h := holSyntaxExtra.INST_CORE_NIL_IS_RESULT i t hw
      unfold holSyntax.INST
      cases hh : INST_CORE [] i t <;> rw [hh] at h <;> simp_all only [holSyntaxLib.IS_RESULT,holSyntaxLib.RESULT]
    let x := VARIANT (holSyntax.INST i t) (explode n) (TYPE_SUBST i u)
    let w := Var x (TYPE_SUBST i u)
    let j := [(Var x u,v)]
    have hj : ∀ a b, MEM (b,a) j → ∃ y ty, a = Var y ty ∧ has_type b ty ∧ TERM d b := by
      intro a b h
      cases List.mem_singleton.mp h
      exact ⟨_,_,rfl,.var,TERM_Var _ _ _ hu⟩
    have hsub : TERM d (VSUBST j t) := holSyntaxExtra.term_ok_VSUBST _ _ _ ⟨hb,hj⟩
    have hvs := vsubstEq hb j (fun a b h => by
      obtain ⟨x,u,e,_⟩ := hj a b h
      exact ⟨_,_,e⟩)
    have hvar : holSyntaxExtra.variant (holSyntaxExtra.frees (holSyntax.INST i t)) z = w :=
      holSyntaxExtra.variant_inst_thm _ _ _ (holSyntaxExtra.INST_WELLTYPED _ _ hw)
    have hrec := instCoreRun i s ((Var x u,w)::env) (VSUBST j t) hsub
    rw [inst_aux,INST_CORE]
    simp only [kernelBind,kernelPure,st_ex_bind,inst_aux_Var,substEq,holSyntax.dest_var,handle_Clash,
      instCoreRun i s ((Var n u,Var n (TYPE_SUBST i u))::env) t hb]
    cases he : INST_CORE ((Var n u,Var n (TYPE_SUBST i u))::env) i t with
    | Result a => simp [instResult,holSyntaxLib.IS_RESULT,holSyntaxLib.RESULT,st_ex_return]
    | Clash a =>
      by_cases ha : a = z
      · subst a
        dsimp [z] at hvar ⊢
        simp only [st_ex_bind,instResult,holSyntaxLib.IS_RESULT,holSyntaxLib.CLASH,if_false,
          not_true_eq_false,instCoreRun i s [] t hb,htmp,holSyntaxLib.RESULT,hvar,holKernel.dest_var,
          st_ex_return,kernelPure,w]
        rw [hvs,hrec]
        cases INST_CORE ((Var x u,w)::env) i (VSUBST j t) <;>
          simp [x,instResult]
      · unfold z at ha
        simp [instResult,holSyntaxLib.IS_RESULT,holSyntaxLib.CLASH,ha,raise_Clash]
termination_by my_term_size t
decreasing_by
  all_goals subst_vars
  all_goals simp only [my_term_size]
  all_goals try omega
  rw [← hvs, holKernel.Aux.subst_size _ _ (by simp [j,my_term_size])]
  omega

theorem instRun {d t i s} (ht : TERM d t) :
    inst i t s = (M_success (holSyntax.INST i t),s) := by
  have hw := holSyntaxExtra.term_ok_welltyped _ _ ht
  rw [inst]
  split
  · subst i; rw [holSyntaxExtra.INST_nil _ hw]; rfl
  · rw [instCoreRun i s [] t ht]
    have h := holSyntaxExtra.INST_CORE_NIL_IS_RESULT i t hw
    unfold holSyntax.INST
    cases hh : INST_CORE [] i t <;> rw [hh] at h <;> simp_all only [holSyntaxLib.IS_RESULT,holSyntaxLib.RESULT,instResult]

theorem typesFst {d i} (hi : EVERY (fun p : type × type => TYPE d p.1 ∧ TYPE d p.2) i) :
    EVERY (TYPE d) (MAP Prod.fst i) := by
  apply everyMem.mpr
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact (everyMem.mp hi _ hp).1

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem inst_aux_thm (defs : List update) :
    ∀ env theta tm s s' res,
      EVERY (fun (t1, t2) => TYPE defs t1 ∧ TYPE defs t2) theta ∧
      EVERY (fun (t1, t2) => TERM defs t1 ∧ TERM defs t2) env ∧
      TERM defs tm ∧ STATE defs s ∧ inst_aux env theta tm s = (res, s') →
      s' = s ∧
      match res with
      | M_success t => INST_CORE env theta tm = holSyntaxLib.Result t
      | M_failure (holKernel.Clash v) => INST_CORE env theta tm = holSyntaxLib.Clash v
      | _ => False := by
  rintro env i t s s' z ⟨_,_,ht,_,e⟩
  rw [instCoreRun i s env t ht] at e
  cases e
  cases INST_CORE env i t <;> exact ⟨rfl,rfl⟩

/- HOL4: EVERY (\(t1,t2). TYPE defs t1 /\ TYPE defs t2) theta /\
    TERM defs tm /\ STATE defs s /\
    (inst theta tm s = (res, s')) ==>
    (s' = s) /\ !t. (res = M_success t) ==>
    (t = INST theta (tm)) -/
theorem inst_lemma :
    ∀ defs theta tm s res s',
      EVERY (fun (t1, t2) => TYPE defs t1 ∧ TYPE defs t2) theta ∧
      TERM defs tm ∧ STATE defs s ∧ inst theta tm s = (res, s') →
      s' = s ∧ ∀ t, res = M_success t → t = holSyntax.INST theta tm := by
  rintro d i t s z s' ⟨hi,ht,hs,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.symm.trans (instRun ht (i := i)))
  exact ⟨rfl,fun _ h => by cases h; rfl⟩

/- HOL4: EVERY (\(t1,t2). TYPE defs t1 /\ TYPE defs t2) theta /\
    TERM defs tm /\ STATE defs s /\
    (inst theta tm s = (res, s')) ==>
    (s' = s) /\ (res = M_success (INST theta tm)) /\ TERM defs (INST theta tm) -/
theorem inst_thm :
    ∀ defs theta tm s res s',
      EVERY (fun (t1, t2) => TYPE defs t1 ∧ TYPE defs t2) theta ∧
      TERM defs tm ∧ STATE defs s ∧ inst theta tm s = (res, s') →
      s' = s ∧ res = M_success (holSyntax.INST theta tm) ∧ TERM defs (holSyntax.INST theta tm) := by
  rintro d i t s z s' ⟨hi,ht,hs,e⟩
  rw [instRun ht] at e
  cases e
  exact ⟨rfl,rfl,holSyntaxExtra.term_ok_INST _ _ _ ⟨ht,typesFst hi⟩⟩

/- HOL4: !rhs vars.
       freesin vars rhs /\ TERM defs rhs /\ VFREE_IN (Var x ty) (rhs) ==>
       MEM (Var x ty) vars -/
theorem freesin_IMP (defs : List update) (x : mlstring) (ty : type) :
    ∀ rhs vars, freesin vars rhs ∧ TERM defs rhs ∧ VFREE_IN (Var x ty) rhs →
      MEM (Var x ty) vars := by
  intro t
  induction t with
  | Var => rintro l ⟨h,_,hv⟩; rw [VFREE_IN] at hv; exact hv ▸ h
  | Const => simp [VFREE_IN]
  | Comb f a ih jh =>
    rintro l ⟨h,ht,hv⟩
    obtain ⟨hf,ha,_⟩ := combInfo ht
    exact hv.elim (fun v => ih l ⟨h.1,hf,v⟩) (fun v => jh l ⟨h.2,ha,v⟩)
  | Abs v t _ ih =>
    rintro l ⟨h,ht,hv⟩
    obtain ⟨n,u,rfl⟩ := Abs_Var _ _ _ ht
    exact (List.mem_cons.mp (ih (_::l) ⟨h,((TERM_Abs ..).mp ht).2,hv.2⟩)).resolve_left (Ne.symm hv.1)

/- HOL4: !xs. ALL_DISTINCT (holSyntaxExtra$union xs ys) = ALL_DISTINCT ys -/
theorem ALL_DISTINCT_union {α : Type} (ys : List α) :
    ∀ xs, ALL_DISTINCT (holSyntaxExtra.union xs ys) ↔ ALL_DISTINCT ys := by
  intro xs
  unfold holSyntaxExtra.union
  induction xs with
  | nil => rfl
  | cons x l ih =>
    rw [holSyntaxExtra.itlist, holSyntaxExtra.insert]
    split
    · exact ih
    · next h => rw [ALL_DISTINCT]; exact (and_iff_right h).trans ih

/- HOL4: !h. ALL_DISTINCT (tyvars (h:type)) -/
theorem ALL_DISTINCT_tyvars_ALT :
    ∀ h, ALL_DISTINCT (holKernel.tyvars h) := by
  intro t; rw [varsEq]; exact holSyntaxExtra.tyvars_ALL_DISTINCT _

/- HOL4: !P. ALL_DISTINCT (type_vars_in_term P) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem tvarsEq (t : term) : type_vars_in_term t = tvars t := by
  induction t <;> simp [type_vars_in_term, tvars, varsEq, unionEq, *]

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem ALL_DISTINCT_type_vars_in_term :
    ∀ P, ALL_DISTINCT (type_vars_in_term P) := by
  intro t; rw [tvarsEq]; exact holSyntaxExtra.tvars_ALL_DISTINCT _

/- HOL4: !rhs v. TERM defs rhs ==>
            (MEM v (type_vars_in_term rhs) = MEM v (tvars rhs)) -/
theorem MEM_type_vars_in_term (defs : List update) :
    ∀ rhs v, TERM defs rhs → (MEM v (type_vars_in_term rhs) ↔ MEM v (tvars rhs)) := by
  intros; rw [tvarsEq]

/- HOL4: TERM defs P ==>
    (sort $<= (MAP explode (type_vars_in_term P)) = STRING_SORT (MAP explode (tvars P))) -/
theorem sort_type_vars_in_term :
    ∀ defs P, TERM defs P →
      mllist.sort HOL.string_le (MAP explode (type_vars_in_term P)) =
        holSyntaxLib.STRING_SORT (MAP explode (tvars P)) := by
  intro d p _
  rw [tvarsEq]
  let xs := MAP explode (tvars p)
  have hd : ALL_DISTINCT xs := (Aux.PD_ALL_DISTINCT_MAP_inj explode
    (fun a b => (explode_11 a b).mp) _).mpr (holSyntaxExtra.tvars_ALL_DISTINCT p)
  have ht : transitive HOL.string_le := by
    rintro x y z (rfl|h) (rfl|k)
    · exact .inl rfl
    · exact .inr k
    · exact .inr h
    · exact .inr (Aux.PD_string_lt_trans _ _ _ h k)
  have hg : total HOL.string_le := by
    intro a b
    rcases Aux.PD_string_lt_tri a b with h|h|h
    · exact .inl (.inr h)
    · exact .inl (.inl h)
    · exact .inr (.inr h)
  have pw (ys : List HOL.string) (hs : SORTED HOL.string_le ys) : ys.Pairwise HOL.string_le := by
    induction ys with
    | nil => exact .nil
    | cons a l ih =>
      cases l with
      | nil => exact .cons (by simp) .nil
      | cons b l =>
        have hl := ih hs.2
        refine .cons ?_ hl
        intro c hc
        rcases List.mem_cons.mp hc with rfl|h
        · exact hs.1
        · exact ht _ _ _ hs.1 ((List.pairwise_cons.mp hl).1 _ h)
  have q (ys : List HOL.string) : (holSyntaxLib.STRING_SORT ys).Pairwise HOL.string_lt := by
    induction ys with
    | nil => exact .nil
    | cons a l ih => exact Aux.PartD.pairwise_insert _ _ ih
  exact List.Perm.eq_of_pairwise (fun a b _ _ h k => h.elim id (fun h =>
    k.elim Eq.symm (fun k => (Aux.PD_string_lt_asym _ _ h k).elim)))
    (pw _ (mllist.sort_SORTED _ xs ⟨ht,hg⟩)) ((q xs).imp (fun h => Or.inr h))
    ((Aux.sort_perm _ xs).trans ((Aux.PERM_iff ..).mp (holSyntaxLib.PERM_STRING_SORT xs hd)))

/- HOL4: THM defs th /\ STATE defs s /\ (dest_thm th = (asl, c)) ==>
    EVERY (TERM defs) asl /\ TERM defs c -/
theorem dest_thm_thm :
    ∀ defs th s asl c, THM defs th ∧ STATE defs s ∧ dest_thm th = (asl, c) →
      EVERY (TERM defs) asl ∧ TERM defs c := by
  rintro d ⟨l,t⟩ s a c ⟨h,_,e⟩
  cases e
  exact THM_thm _ _ _ h

/- HOL4: THM defs th /\ STATE defs s /\ (hyp th = asl) ==>
    EVERY (TERM defs) asl -/
theorem hyp_thm :
    ∀ defs th s asl, THM defs th ∧ STATE defs s ∧ hyp th = asl → EVERY (TERM defs) asl := by
  rintro d ⟨l,t⟩ s a ⟨h,_,rfl⟩; exact (THM_thm _ _ _ h).1

/- HOL4: THM defs th /\ STATE defs s /\ (concl th = c) ==>
    TERM defs c -/
theorem concl_thm :
    ∀ defs th s c, THM defs th ∧ STATE defs s ∧ concl th = c → TERM defs c := by
  rintro d ⟨l,t⟩ s a ⟨h,_,rfl⟩; exact (THM_thm _ _ _ h).2

/- HOL4: TERM defs tm /\ STATE defs s /\ (REFL tm s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem REFL_thm :
    ∀ defs tm s res s', TERM defs tm ∧ STATE defs s ∧ REFL tm s = (res, s') →
      s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro d t s z s' ⟨ht,hs,e⟩
  simp only [REFL, kernelBind, kernelPure, st_ex_bind, safeRun ht, st_ex_return] at e
  cases e
  exact ⟨rfl,fun th h => by cases h; exact proves.REFL (ctxTheory hs.2.1) ht⟩

/- HOL4: THM defs th1 /\ THM defs th2 /\ STATE defs s /\
    (TRANS th1 th2 s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem eqInfo {d s l t x y} (hs : STATE d s)
    (hp : THM d (Sequent l (Comb (Comb (Const (mlit "=") t) x) y))) :
    t = Fun (typeof x) (Fun (typeof x) holSyntax.Bool) ∧ TERM d x ∧ TERM d y ∧ typeof y = typeof x := by
  have ht := (THM_thm _ _ _ hp).2
  obtain rfl := TERM_Eq_x _ _ _ _ ⟨hs,(combInfo ht).1⟩
  exact ⟨rfl,(holSyntaxExtra.term_ok_equation _ _ _ (CONTEXT_std_sig _ hs.2.1)).mp ht⟩

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem TRANS_thm :
    ∀ defs th1 th2 s res s', THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
      TRANS th1 th2 s = (res, s') → s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro d t u s z s' ⟨ht,hu,hs,e⟩
  unfold TRANS at e
  split at e
  · next l n a x y k m b v w =>
    split at e
    · next h =>
      obtain ⟨rfl,rfl,hc⟩ := h
      cases e
      obtain ⟨rfl,_,hy,_⟩ := eqInfo hs ht
      obtain ⟨rfl,hv,_,_⟩ := eqInfo hs hu
      exact ⟨rfl,fun th h => by cases h; exact holSyntaxExtra.trans_equation _ _ _ _ _ _ _ hu ht ((raEq hy hv []).mp hc)⟩
    · cases e; exact ⟨rfl,by simp⟩
  · cases e; exact ⟨rfl,by simp⟩

/- HOL4: (SYM th s = (res, s')) /\
  THM defs th /\
  STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem SYM_thm :
    ∀ th s res s' defs, SYM th s = (res, s') ∧ THM defs th ∧ STATE defs s →
      s' = s ∧ ∀ th', res = M_success th' → THM defs th' := by
  rintro t s z s' d ⟨e,ht,hs⟩
  unfold SYM at e
  split at e
  · next l n a x y =>
    split at e
    · next h =>
      subst n
      cases e
      obtain ⟨rfl,hx,hy,he⟩ := eqInfo hs ht
      refine ⟨rfl,fun th h => ?_⟩
      cases h
      have hp := holSyntaxExtra.sym_equation (thyof d,l) x y ht
      unfold equation at hp
      rw [he] at hp
      exact hp
    · cases e; exact ⟨rfl,by simp⟩
  · cases e; exact ⟨rfl,by simp⟩

/- HOL4: THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
   (PROVE_HYP th1 th2 s = (res, s')) ⇒
   (s' = s) ∧ ∀th. (res = M_success th) ⇒ THM defs th -/
theorem PROVE_HYP_thm {ε : Type} :
    ∀ defs th1 th2 s (res : exc thm ε) s', THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
      PROVE_HYP th1 th2 s = (res, s') → s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro d ⟨l,x⟩ ⟨k,y⟩ s z s' ⟨hx,hy,_,e⟩
  cases e
  exact ⟨rfl,fun th h => by cases h; exact holSyntaxExtra.proveHyp _ _ _ _ _ ⟨hx,hy⟩⟩

/- HOL4: ∀ls s r s'.
      EVERY (TERM defs) ls ∧ STATE defs s ∧
      (map type_of ls s = (M_success r,s')) ⇒
      (s' = s) ∧
      (r = MAP term_type ls) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem mapRun {d l} (hl : EVERY (TERM d) l) {s} :
    holKernel.map type_of l s = (M_success (MAP term_type l),s) := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [holKernel.map,st_ex_bind,typeRun hl.1,ih hl.2,st_ex_return,MAP]

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem map_type_of (defs : List update) :
    ∀ ls s r s', EVERY (TERM defs) ls ∧ STATE defs s ∧
      holKernel.map type_of ls s = (M_success r, s') → s' = s ∧ r = MAP term_type ls := by
  rintro l s r s' ⟨hl,_,e⟩
  rw [mapRun hl] at e
  cases e; exact ⟨rfl,rfl⟩

/- HOL4: ∀ls s r s'.
      (map type_of ls s = (r,s')) ⇒
      (s' = s) -/
theorem map_type_of_state :
    ∀ ls s r s', holKernel.map type_of ls s = (r, s') → s' = s := by
  intro l s z s'
  induction l generalizing z s' with
  | nil => intro e; cases e; rfl
  | cons a l ih =>
    obtain ⟨r,h⟩ := type_of_state s a
    generalize he : holKernel.map type_of l s = p
    obtain ⟨v,t⟩ := p
    obtain rfl := ih _ _ he
    cases r <;> cases v <;> simp [holKernel.map,st_ex_bind,h,he,st_ex_return] <;> grind

/- HOL4: ∀ls a. hypset_ok a ⇒ hypset_ok (list_to_hypset ls a) -/
theorem hypset_ok_list_to_hypset :
    ∀ ls a, hypset_ok a → hypset_ok (list_to_hypset ls a) := by
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih => exact fun a h => ih _ (holSyntaxExtra.hypset_ok_term_union _ _ ⟨holSyntaxExtra.hypset_ok_sing _,h⟩)

/- HOL4: ∀ls a. MEM x (list_to_hypset ls a) ⇒ MEM x ls ∨ MEM x a -/
theorem MEM_list_to_hypset_imp (x : term) :
    ∀ ls a, MEM x (list_to_hypset ls a) → MEM x ls ∨ MEM x a := by
  intro l
  induction l with
  | nil => exact fun _ h => .inr h
  | cons y l ih =>
    intro a h
    rcases ih _ h with hl|hu
    · exact .inl (.tail _ hl)
    · have m := holSyntaxExtra.MEM_term_union_imp [y] a x hu
      simp [MEM] at m ⊢
      exact m.imp_left Or.inl

/- HOL4: THM defs th ∧ EVERY (TERM defs) h ∧ TERM defs c ∧ STATE defs s ∧
   (ALPHA_THM th (h,c) s = (res,s')) ⇒
   (s' = s) ∧ ∀th. (res = M_success th) ⇒ THM defs th -/
theorem ALPHA_THM_thm :
    ∀ defs th h c s res s', THM defs th ∧ EVERY (TERM defs) h ∧ TERM defs c ∧
      STATE defs s ∧ ALPHA_THM th (h, c) s = (res, s') →
      s' = s ∧ ∀ th', res = M_success th' → THM defs th' := by
  rintro d ⟨l,x⟩ h c s z s' ⟨hp,hh,hc,hs,e⟩
  let k := list_to_hypset h []
  have hk : EVERY (TERM d) k := by
    apply everyMem.mpr
    intro a ha
    exact everyMem.mp hh a ((MEM_list_to_hypset_imp a _ _ ha).resolve_right (by simp [MEM]))
  rw [ALPHA_THM] at e
  split at e
  · next ha =>
    unfold k at hk
    simp only [kernelBind, kernelPure, st_ex_bind,mapRun hk] at e
    split at e
    · next hb =>
      cases e
      refine ⟨rfl,fun th he => ?_⟩
      cases he
      have hl := THM_thm _ _ _ hp
      refine holSyntaxExtra.proves_ACONV (thyof d) k c l x ⟨hp,holSyntaxExtra.term_ok_welltyped _ _ hc,
        (raEq hl.2 hc []).mp ha.1,hypset_ok_list_to_hypset _ _ holSyntaxExtra.hypset_ok_nil,?_,?_⟩
      · apply everyMem.mpr
        intro t ht
        obtain ⟨u,hu,he⟩ := existsMem.mp (everyMem.mp ha.2 t ht)
        exact existsMem.mpr ⟨u,hu,(raEq (everyMem.mp hl.1 _ ht) (everyMem.mp hk _ hu) []).mp he⟩
      · apply everyMem.mpr
        intro a hm
        have ht := everyMem.mp hk _ hm
        have he : typeof a = holSyntax.Bool := (ttEq ht).symm.trans (everyMem.mp hb _ (List.mem_map_of_mem hm))
        exact ⟨ht,he ▸ (holSyntaxExtra.WELLTYPED _).mp (holSyntaxExtra.term_ok_welltyped _ _ ht)⟩
    · cases e; exact ⟨rfl,by simp⟩
  · cases e; exact ⟨rfl,by simp⟩

/- HOL4: THM defs th1 /\ THM defs th2 /\ STATE defs s /\
    (MK_COMB (th1,th2) s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem MK_COMB_thm :
    ∀ defs th1 th2 s res s', THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
      MK_COMB (th1, th2) s = (res, s') → s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro d ⟨l,f⟩ ⟨k,t⟩ s z s' ⟨ht,hu,hs,e⟩
  rcases f with _|_|⟨g,y⟩|_ <;> try (cases e; exact ⟨rfl, by simp⟩)
  rcases g with _|_|⟨a,x⟩|_ <;> try (cases e; exact ⟨rfl, by simp⟩)
  rcases a with _|⟨n,a⟩|_|_ <;> try (cases e; exact ⟨rfl, by simp⟩)
  rcases t with _|_|⟨g,w⟩|_ <;> try (cases e; exact ⟨rfl, by simp⟩)
  rcases g with _|_|⟨b,v⟩|_ <;> try (cases e; exact ⟨rfl, by simp⟩)
  rcases b with _|⟨m,b⟩|_|_ <;> try (cases e; exact ⟨rfl, by simp⟩)
  rw [MK_COMB] at e
  split at e
  · cases e; exact ⟨rfl,by simp⟩
  · next hn =>
    simp only [not_or,not_not] at hn
    obtain ⟨rfl,rfl⟩ := hn
    obtain ⟨rfl,hx,hy,ey⟩ := eqInfo hs ht
    obtain ⟨rfl,hv,hw,ew⟩ := eqInfo hs hu
    simp only [kernelBind, kernelPure,st_ex_bind,typeRun hy,ttEq hy,ey] at e
    generalize he : typeof x = ft at e
    cases ft with
    | Tyvar => cases e; exact ⟨rfl, by simp⟩
    | Tyapp op ts =>
      match ts with
      | [] | [_] | _::_::_::_ => cases e; exact ⟨rfl, by simp⟩
      | [ty,r] =>
        dsimp only at e
        split at e
        · cases e; exact ⟨rfl,by simp⟩
        · next hn =>
          have ho := not_not.mp hn
          subst op
          simp only [st_ex_bind,typeRun hw,ttEq hw,ew] at e
          split at e
          · next hv' =>
            have ha := IMP_TERM_Comb _ x v ty r ⟨hx,hv,hv',he⟩
            simp only [st_ex_bind,safeRun ha] at e
            cases e
            exact ⟨rfl,fun th h => by cases h; exact proves.MK_COMB ht hu (holSyntaxExtra.term_ok_welltyped _ _ ha)⟩
          · cases e; exact ⟨rfl,by simp⟩

/- HOL4: term_type (Const n ty) = ty -/
theorem term_type_Const :
    ∀ n ty, term_type (Const n ty) = ty := by
  intros; rfl

/- HOL4: term_type (Comb (Equal ty) ty') = Fun ty Bool -/
theorem term_type_Comb_Equal :
    ∀ ty ty', term_type (Comb (holSyntax.Equal ty) ty') = Fun ty holSyntax.Bool := by
  intros; simp [term_type,Fun]

/- HOL4: (ABS tm th1 s = (res, s')) /\
  TERM defs tm /\
  THM defs th1 /\
  STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem ABS_thm :
    ∀ tm th1 s res s' defs, ABS tm th1 s = (res, s') ∧ TERM defs tm ∧ THM defs th1 ∧
      STATE defs s → s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro t th s z s' d ⟨e,ht,hp,hs⟩
  unfold holKernel.ABS at e
  split at e
  · next name ty l n a x y =>
    split at e
    · cases e; exact ⟨rfl,by simp⟩
    · next hn =>
      have he := not_not.mp hn
      subst n
      obtain ⟨rfl,hx,_,_⟩ := eqInfo hs hp
      split at e
      · cases e; exact ⟨rfl,by simp⟩
      · next h =>
        have ha := IMP_TERM_Abs _ _ _ _ ⟨ht,hx⟩
        simp only [kernelBind,kernelPure,st_ex_bind,safeRun ha,st_ex_return] at e
        cases e
        refine ⟨rfl,fun th h' => ?_⟩
        cases h'
        refine proves.ABS (th := thyof d) ?_ ((TERM_Var_SIMP ..).mp ht) hp
        simpa only [existsMem,holSyntaxExtra.vfree_in_thm] using h
  · cases e; exact ⟨rfl,by simp⟩

/- HOL4: (BETA tm s = (res, s')) /\
  TERM defs tm /\
  STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem BETA_thm :
    ∀ tm s res s' defs, BETA tm s = (res, s') ∧ TERM defs tm ∧ STATE defs s →
      s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro t s z s' d ⟨e,ht,hs⟩
  unfold BETA at e
  split at e
  · next v b x =>
    split at e
    · next h =>
      subst x
      obtain ⟨ha,_,_⟩ := combInfo ht
      obtain ⟨n,u,rfl⟩ := Abs_Var _ _ _ ha
      obtain ⟨hu,hb⟩ := (TERM_Abs ..).mp ha
      simp only [kernelBind,kernelPure,st_ex_bind,safeRun ht,st_ex_return] at e
      cases e
      exact ⟨rfl,fun th h => by cases h; exact proves.BETA (ctxTheory hs.2.1) hu hb⟩
    · cases e; exact ⟨rfl,by simp⟩
  · cases e; exact ⟨rfl,by simp⟩

/- HOL4: (ASSUME tm s = (res, s')) /\
  TERM defs tm /\
  STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem ASSUME_thm :
    ∀ tm s res s' defs, ASSUME tm s = (res, s') ∧ TERM defs tm ∧ STATE defs s →
      s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro t s z s' d ⟨e,ht,hs⟩
  simp only [ASSUME,kernelBind,kernelPure,st_ex_bind,typeRun ht,ttEq ht] at e
  split at e
  · next h =>
    cases e
    refine ⟨rfl,fun th he => ?_⟩
    cases he
    apply proves.ASSUME (ctxTheory hs.2.1) _ ht
    rw [show holSyntax.Bool = typeof t from h.symm]
    exact (holSyntaxExtra.WELLTYPED _).mp (holSyntaxExtra.term_ok_welltyped _ _ ht)
  · cases e; exact ⟨rfl,by simp⟩

/- HOL4: THM defs th1 /\ THM defs th2 /\ STATE defs s /\
    (EQ_MP th1 th2 s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem EQ_MP_thm :
    ∀ defs th1 th2 s res s', THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
      EQ_MP th1 th2 s = (res, s') → s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro d t u s z s' ⟨ht,hu,hs,e⟩
  unfold EQ_MP at e
  split at e
  · next l n a x y k c =>
    split at e
    · next h =>
      obtain ⟨rfl,hc⟩ := h
      cases e
      obtain ⟨rfl,hx,_,_⟩ := eqInfo hs ht
      exact ⟨rfl,fun th h => by cases h; exact proves.EQ_MP ht hu ((raEq hx (THM_thm _ _ _ hu).2 []).mp hc)⟩
    · cases e; exact ⟨rfl,by simp⟩
  · cases e; exact ⟨rfl,by simp⟩

/- HOL4: THM defs th1 /\ THM defs th2 /\ STATE defs s /\
    (DEDUCT_ANTISYM_RULE th1 th2 s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem DEDUCT_ANTISYM_RULE_thm :
    ∀ defs th1 th2 s res s', THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
      DEDUCT_ANTISYM_RULE th1 th2 s = (res, s') →
      s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro d ⟨l,x⟩ ⟨k,y⟩ s z s' ⟨hx,hy,_,e⟩
  simp only [DEDUCT_ANTISYM_RULE,kernelBind,kernelPure,st_ex_bind,safeRun (THM_thm _ _ _ hx).2,st_ex_return] at e
  cases e
  exact ⟨rfl,fun th h => by cases h; exact proves.DEDUCT_ANTISYM hx hy⟩

/- HOL4: ∀f l s g defs res s'.
      (image f l s = (res,s')) ∧ STATE defs s ⇒
      EVERY (λx. ∀s. STATE defs s ⇒
                     ((f x s = (M_success (g x),s)))) l ⇒
      (s' = s) ∧ (res = M_success (term_image g l)) -/
theorem image_lemma {ε : Type} :
    ∀ (f : term → ml_monadBase.M hol_refs term ε) l s g defs res s',
      holKernel.image f l s = (res, s') ∧ STATE defs s →
      EVERY (fun x => ∀ st, STATE defs st → f x st = (M_success (g x), st)) l →
      s' = s ∧ res = M_success (term_image g l) := by
  rintro f l s g d z s' ⟨e,hs⟩ h
  have hr : holKernel.image f l s = (M_success (term_image g l),s) := by
    clear e
    induction l with
    | nil => rfl
    | cons x l ih => simp only [holKernel.image, st_ex_bind,h.1 s hs,ih h.2,st_ex_return,term_image]
  rw [hr] at e
  cases e; exact ⟨rfl,rfl⟩

/- HOL4: EVERY (\(t1,t2). TYPE defs t1 /\ TYPE defs t2) theta /\
    THM defs th1 /\ STATE defs s /\
    (INST_TYPE theta th1 s = (res, s')) ==>
    (s' = s) /\ ?th. (res = M_success th) /\ THM defs th -/
theorem INST_TYPE_thm :
    ∀ defs theta th1 s res s',
      EVERY (fun (t1, t2) => TYPE defs t1 ∧ TYPE defs t2) theta ∧
      THM defs th1 ∧ STATE defs s ∧ INST_TYPE theta th1 s = (res, s') →
      s' = s ∧ ∃ th, res = M_success th ∧ THM defs th := by
  rintro d i ⟨l,c⟩ s z s' ⟨hi,hp,hs,e⟩
  obtain ⟨hl,hc⟩ := THM_thm _ _ _ hp
  generalize he : holKernel.image (inst i) l s = p
  obtain ⟨r,u⟩ := p
  obtain ⟨rfl,rfl⟩ := image_lemma _ _ _ (holSyntax.INST i) _ _ _ ⟨he,hs⟩
    (everyMem.mpr fun x hx _ _ => instRun (everyMem.mp hl x hx))
  simp only [INST_TYPE,kernelBind,kernelPure,st_ex_bind,he,instRun hc,st_ex_return] at e
  cases e
  exact ⟨rfl,_,rfl,proves.INST_TYPE (typesFst hi) hp⟩

/- HOL4: ∀f l s g defs res s'.
      (image f l s = (res,s')) ∧ STATE defs s ⇒
      EVERY (λx. ∀s. STATE defs s ⇒
                     ∃r s'. ((f x s = (r,s))) ∧
                            (∀t. (r = M_success t) ⇒ (t = g x))) l ⇒
      (s' = s) ∧ ∀ts. (res = M_success ts) ⇒ (ts = term_image g l) -/
theorem image_lemma_vsubst {ε α : Type} [Nonempty α] :
    ∀ (f : term → ml_monadBase.M hol_refs term ε) l s g defs res s',
      holKernel.image f l s = (res, s') ∧ STATE defs s →
      EVERY (fun x => ∀ st, STATE defs st →
        ∃ r, ∃ _s' : α, f x st = (r, st) ∧ (∀ t, r = M_success t → t = g x)) l →
      s' = s ∧ ∀ ts, res = M_success ts → ts = term_image g l := by
  rintro f l s g d z s' ⟨e,hs⟩ h
  induction l generalizing z s' with
  | nil => cases e; exact ⟨rfl,fun t he => by cases he; rfl⟩
  | cons x l ih =>
    obtain ⟨r,_,hr,hg⟩ := h.1 s hs
    generalize hv : holKernel.image f l s = p
    obtain ⟨v,t⟩ := p
    obtain ⟨rfl,hi⟩ := ih _ _ hv h.2
    cases r with
    | M_failure => simp only [holKernel.image,st_ex_bind,hr] at e; cases e; exact ⟨rfl,by simp⟩
    | M_success a =>
      obtain rfl := hg a rfl
      cases v with
      | M_failure => simp only [holKernel.image,st_ex_bind,hr,hv] at e; cases e; exact ⟨rfl,by simp⟩
      | M_success b =>
        obtain rfl := hi b rfl
        simp only [holKernel.image,st_ex_bind,hr,hv,st_ex_return] at e
        cases e
        exact ⟨rfl,fun t he => by cases he; rw [term_image]⟩

/- HOL4: (INST theta th1 s = (res, s')) /\
  EVERY (\(t1,t2). TERM defs t1 /\ TERM defs t2) theta /\
  THM defs th1 /\ STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem INST_thm :
    ∀ theta th1 s res s' defs, holKernel.INST theta th1 s = (res, s') ∧
      EVERY (fun (t1, t2) => TERM defs t1 ∧ TERM defs t2) theta ∧
      THM defs th1 ∧ STATE defs s → s' = s ∧ ∀ th, res = M_success th → THM defs th := by
  rintro i ⟨l,c⟩ s z s' d ⟨e,hi,hp,hs⟩
  obtain ⟨hl,hc⟩ := THM_thm _ _ _ hp
  generalize he : holKernel.image (vsubst i) l s = p
  obtain ⟨r,u⟩ := p
  have hall : EVERY (fun x => ∀ st, STATE d st → ∃ r, ∃ _u : Unit,
      vsubst i x st = (r,st) ∧ (∀ t, r = M_success t → t = VSUBST i x)) l := by
    apply everyMem.mpr
    intro x hx st hst
    generalize hm : vsubst i x st = q
    obtain ⟨a,b⟩ := q
    obtain ⟨rfl,hok⟩ := vsubst_thm _ _ _ _ _ _ ⟨hi,everyMem.mp hl _ hx,hst,hm⟩
    exact ⟨a,(),rfl,fun t h => (hok t h).2.1⟩
  obtain ⟨eu,hk⟩ := image_lemma_vsubst _ _ _ _ _ _ _ ⟨he,hs⟩ hall
  subst u
  generalize hq : vsubst i c s = q
  obtain ⟨a,b⟩ := q
  obtain ⟨rfl,ha⟩ := vsubst_thm _ _ _ _ _ _ ⟨hi,hc,hs,hq⟩
  simp only [holKernel.INST, kernelBind, kernelPure, st_ex_bind,he,st_ex_return] at e
  cases r with
  | M_failure => cases e; exact ⟨rfl,by simp⟩
  | M_success k =>
    obtain rfl := hk _ rfl
    simp only [hq] at e
    cases a with
    | M_failure => cases e; exact ⟨rfl,by simp⟩
    | M_success t =>
      obtain ⟨_,rfl,hv⟩ := ha _ rfl
      cases e
      refine ⟨rfl,fun th h => ?_⟩
      cases h
      apply proves.INST _ hp
      intro y x hm
      obtain ⟨n,u,hy,hu⟩ := everyMem.mp hv (x,y) hm
      exact ⟨n,u,hy,hu,(everyMem.mp hi _ hm).1⟩

/- HOL4: !xs ys. ALL_DISTINCT (xs ++ ys) ==> DISJOINT (set xs) (set ys) -/
theorem ALL_DISTINCT_DISJOINT {α : Type} :
    ∀ (xs ys : List α), ALL_DISTINCT (xs ++ ys) → DISJOINT (LIST_TO_SET xs) (LIST_TO_SET ys) := by
  intro l m h
  rw [disjointForall]
  induction l with
  | nil => simp [LIST_TO_SET]
  | cons a l ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact fun hm => h.1 (List.mem_append.mpr (.inr hm))
    · exact ih h.2 x hx

/- HOL4: STATE (d::defs) s /\ TYPE defs ty ==> TYPE (d::defs) ty -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem submaps (l d : List update) (h : CONTEXT (l ++ d)) :
    SUBMAP (ctxt_tysof d) (ctxt_tysof (l ++ d)) ∧ SUBMAP (ctxt_tmsof d) (ctxt_tmsof (l ++ d)) := by
  have key {α β : Type} [Nonempty β] (f : update → List (α × β))
      (hd : ALL_DISTINCT (MAP Prod.fst (FLAT (MAP f (l ++ d))))) :
      SUBMAP (alist_to_fmap (FLAT (MAP f d))) (alist_to_fmap (FLAT (MAP f (l ++ d)))) := by
    have he : FLAT (MAP f (l ++ d)) = FLAT (MAP f l) ++ FLAT (MAP f d) := by
      clear hd h
      induction l <;> simp_all [MAP,FLAT]
    rw [he] at hd ⊢
    simp only [MAP,List.map_append] at hd
    have hd' := (disjointForall ..).mp (ALL_DISTINCT_DISJOINT _ _ hd)
    apply alistSub
    rw [disjointForall]
    exact fun x hx hy => hd' x ((fmapDomList ..).mp hx) ((fmapDomList ..).mp hy)
  have hd := CONTEXT_ALL_DISTINCT _ h
  exact ⟨key types_of_upd hd.1,key consts_of_upd hd.2⟩

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem TYPE_CONS_EXTEND :
    ∀ d defs s ty, STATE (d :: defs) s ∧ TYPE defs ty → TYPE (d :: defs) ty := by
  rintro u d s t ⟨hs,ht⟩
  exact holSyntaxExtra.type_ok_extend _ _ _ ⟨(submaps [u] d hs.2.1).1,ht⟩

/- HOL4: STATE (ds++defs) s /\ TYPE defs ty ==> TYPE (ds++defs) ty -/
theorem TYPE_APPEND_EXTEND :
    ∀ ds defs s ty, STATE (ds ++ defs) s ∧ TYPE defs ty → TYPE (ds ++ defs) ty := by
  rintro l d s t ⟨hs,ht⟩
  exact holSyntaxExtra.type_ok_extend _ _ _ ⟨(submaps l d hs.2.1).1,ht⟩

/- HOL4: STATE (d::defs) s /\ TERM defs tm ==> TERM (d::defs) tm -/
theorem TERM_CONS_EXTEND :
    ∀ d defs s tm, STATE (d :: defs) s ∧ TERM defs tm → TERM (d :: defs) tm := by
  rintro u d s t ⟨hs,ht⟩
  have h := submaps [u] d hs.2.1
  exact holSyntaxExtra.term_ok_extend _ _ _ _ _ ⟨h.1,h.2,ht⟩

/- HOL4: STATE (ds++defs) s /\ TERM defs tm ==> TERM (ds++defs) tm -/
theorem TERM_APPEND_EXTEND :
    ∀ ds defs s tm, STATE (ds ++ defs) s ∧ TERM defs tm → TERM (ds ++ defs) tm := by
  rintro l d s t ⟨hs,ht⟩
  have h := submaps l d hs.2.1
  exact holSyntaxExtra.term_ok_extend _ _ _ _ _ ⟨h.1,h.2,ht⟩

/- HOL4: ∀ls acc. (first_dup ls acc = NONE) ⇒ ALL_DISTINCT ls ∧ (∀x. MEM x ls ⇒ ¬MEM x acc) -/
theorem first_dup_thm {α : Type} :
    ∀ (ls acc : List α), first_dup ls acc = none →
      ALL_DISTINCT ls ∧ (∀ x, MEM x ls → ¬ MEM x acc) := by
  intro l
  induction l with
  | nil => simp [first_dup,ALL_DISTINCT,MEM]
  | cons a l ih =>
    intro m e
    rw [first_dup] at e
    split at e
    · contradiction
    · obtain ⟨hl,h⟩ := ih _ e
      exact ⟨⟨fun hm => h _ hm (.head _),hl⟩,fun x hx => by
        rcases List.mem_cons.mp hx with rfl|hx
        · assumption
        · exact fun hm => h _ hx (.tail _ hm)⟩

/- HOL4: ∀ls acc. (first_dup ls acc = SOME x) ⇒ ¬ALL_DISTINCT (ls++acc) -/
theorem first_dup_SOME {α : Type} (x : α) :
    ∀ ls acc, first_dup ls acc = some x → ¬ ALL_DISTINCT (ls ++ acc) := by
  intro l
  induction l with
  | nil => simp [first_dup]
  | cons a l ih =>
    intro m e h
    rw [first_dup] at e
    split at e
    · next ha => exact h.1 (List.mem_append.mpr (.inr ha))
    · apply ih _ e
      have hn := (Aux.ALL_DISTINCT_iff _).mp h
      exact (Aux.ALL_DISTINCT_iff _).mpr ((List.perm_middle).nodup_iff.mpr hn)

/- HOL4: ∀ls s res s'. (add_constants ls s = (res,s')) ⇒
      (∀u. (res = M_success u) ∧ ALL_DISTINCT (MAP FST s.the_term_constants) ⇒
           ALL_DISTINCT (MAP FST ls ++ MAP FST s.the_term_constants) ∧
           (s' = s with the_term_constants := ls++s.the_term_constants)) ∧
      (∀msg. (res = M_failure msg) ⇒ (s' = s) ∧ (¬ALL_DISTINCT (MAP FST ls ++ MAP FST s.the_term_constants))) -/
theorem add_constants_thm :
    ∀ ls s res s', add_constants ls s = (res, s') →
      (∀ u, res = M_success u ∧ ALL_DISTINCT (MAP Prod.fst s.the_term_constants) →
        ALL_DISTINCT (MAP Prod.fst ls ++ MAP Prod.fst s.the_term_constants) ∧
        s' = { s with the_term_constants := ls ++ s.the_term_constants }) ∧
      (∀ msg, res = M_failure msg → s' = s ∧
        ¬ ALL_DISTINCT (MAP Prod.fst ls ++ MAP Prod.fst s.the_term_constants)) := by
  intro l s z s' e
  simp only [add_constants, kernelBind,st_ex_bind,get_the_term_constants] at e
  cases h : first_dup (l.map Prod.fst) (s.the_term_constants.map Prod.fst) with
  | some n =>
    rw [h] at e
    cases e
    exact ⟨by simp,fun _ _ => ⟨rfl,first_dup_SOME _ _ _ h⟩⟩
  | none =>
    rw [h] at e
    cases e
    have hd := first_dup_thm _ _ h
    exact ⟨fun u hu => ⟨disjointAppendDistinct _ _ hd.1 hu.2 ((disjointForall ..).mpr hd.2),rfl⟩,by simp⟩

/- HOL4: holKernel$tyvars = holSyntax$tyvars -/
theorem tyvars_EQ_thm :
    holKernel.tyvars = holSyntax.tyvars := by
  exact funext varsEq

/- HOL4: !r l. LIST_REL (\x y. x = f y) l r ==> (MAP f r = l) -/
theorem LIST_REL_MAP_EQ {α β : Type} (f : α → β) :
    ∀ r l, LIST_REL (fun x y => x = f y) l r → MAP f r = l := by
  intro r
  induction r with
  | nil => intro l; cases l <;> simp [LIST_REL,MAP]
  | cons a r ih =>
    intro l h
    cases l with
    | nil => contradiction
    | cons b l =>
      obtain ⟨rfl,k⟩ := h
      exact congrArg (List.cons (f a)) (ih _ k)

/- HOL4: THM defs th /\ STATE defs s ==>
    case new_specification th s of
    | (M_failure exn, s') => (s' = s)
    | (M_success th, s') => (?d. THM (d::defs) th /\
                              STATE (d::defs) s' /\
                              !th. THM defs th ==> THM (d::defs) th) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem ctxCons {u d} (hu : updates u d) (hd : CONTEXT d) : CONTEXT (u::d) :=
  .step _ _ _ ⟨u,rfl,hu⟩ hd

theorem thmCons {u d} (hu : updates u d) : ∀ th, THM d th → THM (u::d) th := by
  rintro ⟨l,c⟩
  exact holSyntaxExtra.updates_proves _ _ hu _ _

def witness (e : term) : holKernel.M ((mlstring × type) × term) :=
  st_ex_bind (dest_eq e) fun (l,r) =>
  st_ex_bind (holKernel.dest_var l) fun (s,t) =>
    if ¬ freesin [] r then
      failwith (strcat (strcat (mlit "new_specification: witness for ") s) (mlit " not closed"))
    else if ¬ subset (type_vars_in_term r) (holKernel.tyvars t) then
      failwith (strcat (strcat (mlit "new_specification: type variables for ") s)
        (mlit " not contained in the type"))
    else st_ex_return ((s,t),r)

def validWitness (r : term) := CLOSED r ∧ ∀ v, MEM v (tvars r) → MEM v (holSyntax.tyvars (typeof r))

theorem closedOf {d r} (ht : TERM d r) (h : freesin [] r) : CLOSED r := by
  intro x t hx
  exact List.not_mem_nil (freesin_IMP d x t _ [] ⟨h,ht,hx⟩)

theorem witnessOk {d s t z s'} (ht : TERM d t) (hs : STATE d s) (e : witness t s = (z,s')) :
    s' = s ∧ ∀ p, z = M_success p → ∃ n r, p = ((n,typeof r),r) ∧
      t = equation (Var n (typeof r)) r ∧ validWitness r := by
  generalize he : dest_eq t s = q
  obtain ⟨a,b⟩ := q
  obtain ⟨rfl,heq⟩ := dest_eq_thm _ _ _ _ _ ⟨he,ht,hs⟩
  simp only [witness,st_ex_bind,he] at e
  cases a with
  | M_failure => cases e; exact ⟨rfl,by simp⟩
  | M_success p =>
    obtain ⟨l,r⟩ := p
    obtain ⟨hl,hr,rfl⟩ := heq _ _ rfl
    have hh := ((holSyntaxExtra.term_ok_equation _ l r (CONTEXT_std_sig _ hs.2.1)).mp ht).2.2
    cases l with
    | Var n u =>
      change typeof r = u at hh
      subst u
      simp only [holKernel.dest_var,kernelPure,st_ex_return] at e
      split at e
      · cases e; exact ⟨rfl,by simp⟩
      · next h1 =>
        split at e
        · cases e; exact ⟨rfl,by simp⟩
        · next h2 =>
          cases e
          refine ⟨rfl,fun p ep => ?_⟩
          cases ep
          refine ⟨n,r,rfl,rfl,closedOf hr (not_not.mp h1),?_⟩
          rw [tvarsEq,varsEq] at h2
          exact everyMem.mp (not_not.mp h2)
    | _ => cases e; exact ⟨rfl,by simp⟩

def witnessVar (p : mlstring × term) := (p.1,typeof p.2)

def witnessHyp (p : mlstring × term) := equation (Var p.1 (typeof p.2)) p.2

theorem witnessesOk {d s l z s'} (hl : EVERY (TERM d) l) (hs : STATE d s)
    (e : holKernel.map witness l s = (z,s')) :
    s' = s ∧ ∀ ps, z = M_success ps → ∃ ws : List (mlstring × term),
      ps = ws.map (fun p => (witnessVar p,p.2)) ∧ l = ws.map witnessHyp ∧
      EVERY validWitness (MAP Prod.snd ws) := by
  induction l generalizing z s' with
  | nil => cases e; exact ⟨rfl,fun _ h => by cases h; exact ⟨[],rfl,rfl,trivial⟩⟩
  | cons x l ih =>
    generalize he : witness x s = q
    obtain ⟨a,b⟩ := q
    obtain ⟨eb,hx⟩ := witnessOk hl.1 hs he
    subst b
    generalize hm : holKernel.map witness l s = q
    obtain ⟨c,u⟩ := q
    obtain ⟨rfl,hc⟩ := ih hl.2 hm
    simp only [holKernel.map,st_ex_bind,he] at e
    cases a with
    | M_failure => cases e; exact ⟨rfl,by simp⟩
    | M_success p =>
      obtain ⟨n,r,rfl,rfl,hr⟩ := hx _ rfl
      simp only [hm] at e
      cases c with
      | M_failure => cases e; exact ⟨rfl,by simp⟩
      | M_success ps =>
        obtain ⟨ws,rfl,rfl,hws⟩ := hc _ rfl
        cases e
        exact ⟨rfl,fun _ h => by cases h; exact ⟨(n,r)::ws,rfl,rfl,hr,hws⟩⟩

theorem newSpecOk {d s l c} (hp : THM d (Sequent l c)) (hs : STATE d s)
    (ps : List ((mlstring × type) × term)) (ws : List (mlstring × term))
    (he : ps = ws.map (fun p => (witnessVar p,p.2))) (hl : l = ws.map witnessHyp)
    (hw : EVERY validWitness (MAP Prod.snd ws))
    (hf : freesin (ps.map Prod.fst |>.map mk_var) c)
    (hd : ALL_DISTINCT (MAP Prod.fst (ps.map Prod.fst) ++ MAP Prod.fst s.the_term_constants)) :
    let vs := ps.map Prod.fst
    let u := ConstSpec (ps.map fun ((n,_),r) => (n,r)) c
    ∃ v, THM (v::d) (Sequent [] (vsubst_aux (vs.map fun (n,t) => (Const n t,Var n t)) c)) ∧
      STATE (v::d) {s with the_term_constants := vs ++ s.the_term_constants, the_context := u::s.the_context} ∧
      ∀ t, THM d t → THM (v::d) t := by
  subst ps l
  have ht := (THM_thm _ _ _ hp).2
  rw [hs.2.2.2.1] at hd
  simp [MAP,List.map_map,Function.comp_def,witnessVar] at hd hf ⊢
  have ha : ALL_DISTINCT (MAP Prod.fst ws) :=
    (Aux.ALL_DISTINCT_iff _).mpr ((List.nodup_append.mp ((Aux.ALL_DISTINCT_iff _).mp hd)).1)
  have hu : updates (ConstSpec ws c) d := by
    refine updates.new_specification hp hw ?_ ?_ ha
    · intro x t h
      have hm := freesin_IMP d x t _ _ ⟨hf,ht,h⟩
      obtain ⟨⟨n,r⟩,hmem,eq⟩ := List.mem_map.mp hm
      simp [mk_var] at eq
      exact List.mem_map.mpr ⟨(n,r),hmem,Prod.ext eq.1 eq.2⟩
    · intro n hn h
      exact (disjointForall ..).mp (ALL_DISTINCT_DISJOINT _ _ hd) n hn ((fmapDomList ..).mp h)
  have hc := ctxCons hu hs.2.1
  refine ⟨_,?_,?_,thmCons hu⟩
  · rw [vsubstEq ht _ (by
      intro a b h
      obtain ⟨p,_,e⟩ := List.mem_map.mp h
      cases e
      exact ⟨_,_,rfl⟩)]
    apply proves.axioms (ctxTheory hc)
    exact List.mem_cons_self ..
  · exact ⟨congrArg (List.cons _) hs.1,hc,hs.2.2.1,congrArg (_ ++ ·) hs.2.2.2.1,hs.2.2.2.2⟩

theorem constCheck {d s} (hs : STATE d s) (n : mlstring) :
    ∃ b, can get_const_type n s = (M_success b,s) ∧ (¬ b → n ∉ FDOM (ctxt_tmsof d)) := by
  generalize h : get_const_type n s = q
  obtain ⟨z,t⟩ := q
  obtain ⟨ht,_,hf⟩ := get_const_type_thm _ _ _ _ h
  subst t
  rw [can_thm,h]
  cases z with
  | M_success => exact ⟨True,rfl,fun h => (h trivial).elim⟩
  | M_failure e =>
    refine ⟨False,rfl,fun _ hn => ?_⟩
    obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp ((fmapDomList ..).mp hn)
    rw [hs.2.2.2.1] at hf
    exact hf e rfl v hm

theorem typeCheck {d s} (hs : STATE d s) (n : mlstring) :
    ∃ b, can get_type_arity n s = (M_success b,s) ∧ (¬ b → n ∉ FDOM (ctxt_tysof d)) := by
  rcases arityRun hs n with ⟨k,h,e⟩|⟨k,h,e⟩
  · exact ⟨True,by rw [can_thm,e],fun h => (h trivial).elim⟩
  · refine ⟨False,by rw [can_thm,e],fun _ => ?_⟩
    change ¬ ((ctxt_tysof d).look n).isSome = true
    unfold FLOOKUP at h
    simp [h]

theorem freshConstants {s : hol_refs} {u v : mlstring} (r a : type)
    (hu : u ∉ s.the_term_constants.map Prod.fst) (hv : v ∉ s.the_term_constants.map Prod.fst)
    (hne : u ≠ v) :
    let cs := [(u, Fun r a), (v, Fun a r)]
    add_constants cs s = (M_success (), {s with the_term_constants := cs ++ s.the_term_constants}) := by
  simp only [add_constants, kernelBind, st_ex_bind, get_the_term_constants, List.map_cons,
    List.map_nil, first_dup, MEM, List.mem_cons, hu, hv, Ne.symm hne, or_self, if_false]
  rfl

theorem freshType (s : hol_refs) (n : mlstring) (vs : List type) :
    let t := {s with the_type_constants := (n,vs.length)::s.the_type_constants}
    mk_type (n,vs) t = (M_success (Tyapp n vs),t) := by
  simp [mk_type, kernelBind, kernelPure, st_ex_bind, «try», otherwise, get_type_arity,
    get_the_type_constants, assoc, st_ex_return]

theorem freshConstRun {s : hol_refs} {u v : mlstring} (r a : type) (hne : u ≠ v)
    (h : ∃ cs, s.the_term_constants = (u, Fun r a)::(v, Fun a r)::cs) :
    mk_const (v,[]) s = (M_success (Const v (Fun a r)),s) ∧
    mk_const (u,[]) s = (M_success (Const u (Fun r a)),s) := by
  obtain ⟨cs,he⟩ := h
  simp [mk_const, kernelBind, kernelPure, st_ex_bind, «try», otherwise, get_const_type,
    get_the_term_constants, he, assoc, Ne.symm hne, st_ex_return, type_subst_EMPTY]

theorem makeCombRun (s : hol_refs) (n : mlstring) (a r : type) (x : term)
    (h : type_of x s = (M_success a,s)) :
    mk_comb (Const n (Fun a r),x) s = (M_success (Comb (Const n (Fun a r)) x),s) := by
  simp only [mk_comb, kernelBind, kernelPure, st_ex_bind, h, type_of, st_ex_return, Fun]
  simp [st_ex_return]

theorem madeEq (s : hol_refs) (f x y : term) (a b : type)
    (h : type_of f s = (M_success (Fun a b),s)) (e : typeof f = Fun a b) :
    safe_mk_eq (Comb f x) y s = (M_success (equation (Comb f x) y),s) := by
  simp [safe_mk_eq, kernelBind, kernelPure, st_ex_bind, type_of, h, dest_type,
    st_ex_return, equation, typeof, e, Fun, codomain]

def typeParams (p : term) :=
  MAP Tyvar (MAP implode (holSyntaxLib.STRING_SORT (MAP explode (tvars p))))

theorem paramsLength (p : term) : (typeParams p).length = (tvars p).length := by
  have hd := (Aux.PD_ALL_DISTINCT_MAP_inj explode (fun a b => (explode_11 a b).mp) _).mpr
    (holSyntaxExtra.tvars_ALL_DISTINCT p)
  have h := ((Aux.PERM_iff ..).mp (holSyntaxLib.PERM_STRING_SORT _ hd)).length_eq
  simpa [typeParams,MAP] using h.symm

theorem typeDefState {d s n p u v} (hs : STATE d s) (hu : updates (TypeDefn n p u v) d) :
    let a := Tyapp n (typeParams p)
    let r := domain (typeof p)
    STATE (TypeDefn n p u v :: d) {s with
      the_context := TypeDefn n p u v :: s.the_context
      the_type_constants := (n,(typeParams p).length)::s.the_type_constants
      the_term_constants := (u,Fun r a)::(v,Fun a r)::s.the_term_constants} := by
  dsimp only
  rw [paramsLength]
  exact ⟨congrArg _ hs.1, ctxCons hu hs.2.1, congrArg _ hs.2.2.1,
    congrArg (fun cs => _ :: _ :: cs) hs.2.2.2.1, hs.2.2.2.2⟩

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem new_specification_thm :
    ∀ defs th s, THM defs th ∧ STATE defs s →
      match new_specification th s with
      | (M_failure _, s') => s' = s
      | (M_success th', s') => ∃ d, THM (d :: defs) th' ∧ STATE (d :: defs) s' ∧
          ∀ t, THM defs t → THM (d :: defs) t := by
  rintro d ⟨l,c⟩ s ⟨hp,hs⟩
  generalize e : holKernel.map witness l s = q
  obtain ⟨z,u⟩ := q
  obtain ⟨eu,hz⟩ := witnessesOk (THM_thm _ _ _ hp).1 hs e
  subst u
  rw [new_specification]
  simp only [kernelBind,kernelPure,st_ex_bind]
  unfold witness at e
  rw [e]
  cases z with
  | M_failure => rfl
  | M_success ps =>
    obtain ⟨ws,he,hl,hw⟩ := hz _ rfl
    dsimp only
    by_cases hf : ¬ freesin ((ps.map Prod.fst).map mk_var) c
    · rw [if_pos hf]; rfl
    · rw [if_neg hf]
      simp only [st_ex_bind]
      generalize ea : add_constants (ps.map Prod.fst) s = q
      obtain ⟨a,t⟩ := q
      have ha := add_constants_thm _ _ _ _ ea
      cases a with
      | M_failure v => exact (ha.2 v rfl).1
      | M_success v =>
        obtain ⟨hd,rfl⟩ := ha.1 _ ⟨rfl,(STATE_ALL_DISTINCT _ _ hs).2⟩
        exact newSpecOk hp hs ps ws he hl hw (not_not.mp hf) hd

/- HOL4: TERM defs tm /\ STATE defs s ==>
    case new_basic_definition tm s of
    | (M_failure exn, s') => (s' = s)
    | (M_success th, s') => (?d. THM (d::defs) th /\
                               STATE (d::defs) s' /\
                               !th. THM defs th ==> THM (d::defs) th) -/
theorem new_basic_definition_thm :
    ∀ defs tm s, TERM defs tm ∧ STATE defs s →
      match new_basic_definition tm s with
      | (M_failure _, s') => s' = s
      | (M_success th, s') => ∃ d, THM (d :: defs) th ∧ STATE (d :: defs) s' ∧
          ∀ t, THM defs t → THM (d :: defs) t := by
  rintro d t s ⟨ht,hs⟩
  generalize h : ASSUME t s = p
  obtain ⟨z,s'⟩ := p
  obtain ⟨rfl,hp⟩ := ASSUME_thm _ _ _ _ _ ⟨h,ht,hs⟩
  simp only [new_basic_definition,kernelBind,st_ex_bind,h]
  cases z with
  | M_success th => exact new_specification_thm _ _ _ ⟨hp _ rfl,hs⟩
  | M_failure => rfl

/- HOL4: THM defs th /\ STATE defs s ==>
    case new_basic_type_definition (tyname, absname, repname, th) s of
    | (M_failure exn, s') => (s' = s)
    | (M_success (th1,th2), s') =>
      (?ds. THM (ds++defs) th1 /\ THM (ds++defs) th2 /\
            STATE (ds++defs) s' /\
            !th. THM defs th ==> THM (ds++defs) th) -/
theorem new_basic_type_definition_thm :
    ∀ defs th s tyname absname repname, THM defs th ∧ STATE defs s →
      match new_basic_type_definition (tyname, absname, repname, th) s with
      | (M_failure _, s') => s' = s
      | (M_success (th1, th2), s') =>
        ∃ ds, THM (ds ++ defs) th1 ∧ THM (ds ++ defs) th2 ∧ STATE (ds ++ defs) s' ∧
          ∀ t, THM defs t → THM (ds ++ defs) t := by
  rintro d ⟨l,c⟩ s n u v ⟨hp,hs⟩
  obtain ⟨b,eb,hb⟩ := typeCheck hs n
  obtain ⟨i,ei,hi⟩ := constCheck hs u
  obtain ⟨j,ej,hj⟩ := constCheck hs v
  simp only [new_basic_type_definition, kernelBind, kernelPure, st_ex_bind, eb, ei, ej]
  by_cases hn : b
  · rw [if_pos hn]; rfl
  rw [if_neg hn]
  by_cases hc : i ∨ j
  · rw [if_pos hc]; rfl
  rw [if_neg hc]
  by_cases hne : u = v
  · rw [if_pos hne]; rfl
  rw [if_neg hne]
  by_cases hl : l ≠ []
  · rw [if_pos hl]; rfl
  rw [if_neg hl]
  have el := not_not.mp hl
  subst l
  cases c with
  | Var | Const | Abs => rfl
  | Comb p x =>
    simp only [st_ex_bind, «try», otherwise, dest_comb, kernelPure, st_ex_return]
    by_cases hf : ¬ freesin [] p
    · rw [if_pos hf]; rfl
    rw [if_neg hf]
    obtain ⟨ht,hx,t,ep⟩ := combInfo (THM_thm _ _ _ hp).2
    have hu := hi (fun h => hc (.inl h))
    have hv := hj (fun h => hc (.inr h))
    have upd := updates.new_type_definition hp (closedOf ht (not_not.mp hf)) (hb hn) hu hv hne
    let r := domain (typeof p)
    let a := Tyapp n (typeParams p)
    let s₁ := {s with the_type_constants := (n,(typeParams p).length)::s.the_type_constants}
    let s₂ := {s₁ with the_term_constants := (u,Fun r a)::(v,Fun a r)::s.the_term_constants
                       the_context := TypeDefn n p u v :: s.the_context}
    have er : typeof x = r := by simp only [r,ep,domain_def]
    have evs : (mllist.sort string_le ((type_vars_in_term p).map explode)).map (Tyvar ∘ implode) =
        typeParams p := by
      have e := sort_type_vars_in_term d p ht
      unfold MAP at e
      simp only [typeParams, MAP, e, List.map_map]
    have add := freshConstants (s := s₁) r a (u := u) (v := v)
      (by change u ∉ s.the_term_constants.map Prod.fst
          rw [hs.2.2.2.1]; exact mt (fmapDomList ..).mpr hu)
      (by change v ∉ s.the_term_constants.map Prod.fst
          rw [hs.2.2.2.1]; exact mt (fmapDomList ..).mpr hv) hne
    obtain ⟨rep,abs⟩ := freshConstRun (s := s₂) r a hne ⟨_,rfl⟩
    simp only [evs, typeRun hx, ttEq hx, er, add_type, kernelBind, st_ex_bind, eb,
      if_neg hn, get_the_type_constants, set_the_type_constants, freshType]
    simp only [mk_fun_ty, ← show ∀ x y, Fun x y = Tyapp (mlit "fun") [x,y] from fun _ _ => rfl,
      add_def, get_the_context, set_the_context, st_ex_bind]
    have v₁ := makeCombRun s₂ v a r (Var (mlit "a") a) rfl
    have u₁ := makeCombRun s₂ u r a (Var (mlit "r") r) rfl
    have v₂ := makeCombRun s₂ v a r (Comb (Const u (Fun r a)) (Var (mlit "r") r)) rfl
    simp only [mk_var]
    have e₁ := madeEq s₂ (Const u (Fun r a)) (Comb (Const v (Fun a r)) (Var (mlit "a") a))
      (Var (mlit "a") a) r a rfl rfl
    have e₂ := madeEq s₂ (Const v (Fun a r)) (Comb (Const u (Fun r a)) (Var (mlit "r") r))
      (Var (mlit "r") r) a r rfl rfl
    have e₃ := madeEq s₂ p (Var (mlit "r") r) (equation
      (Comb (Const v (Fun a r)) (Comb (Const u (Fun r a)) (Var (mlit "r") r))) (Var (mlit "r") r))
      (typeof x) t (by rw [typeRun ht,ttEq ht,ep]) ep
    simp only [st_ex_return]
    rw [add]
    dsimp only
    erw [rep]
    dsimp only
    erw [abs]
    dsimp only
    erw [v₁]
    dsimp only
    erw [e₁]
    dsimp only
    erw [u₁]
    dsimp only
    erw [v₂]
    dsimp only
    erw [e₂]
    dsimp only
    erw [e₃]
    refine ⟨[TypeDefn n p u v],?_,?_,typeDefState hs upd,thmCons upd⟩
    · exact proves.axioms (ctxTheory (ctxCons upd hs.2.1)) (List.mem_cons_self ..)
    · exact proves.axioms (ctxTheory (ctxCons upd hs.2.1))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))


/- HOL4: STATE defs s ⇒
    case new_type (name,arity) s of
    | (M_failure exn, s') => (s' = s)
    | (M_success (), s') => (?d. STATE (d::defs) s' /\
                               !th. THM defs th ==> THM (d::defs) th) -/
theorem new_type_thm :
    ∀ defs s name arity, STATE defs s →
      match new_type (name, arity) s with
      | (M_failure _, s') => s' = s
      | (M_success (), s') => ∃ d, STATE (d :: defs) s' ∧ ∀ th, THM defs th → THM (d :: defs) th := by
  intro d s n a hs
  rcases arityRun hs n with ⟨k,h,e⟩|⟨k,h,e⟩
  · simp [new_type,add_type, kernelBind,st_ex_bind,can_thm,e,failwith,raise_Failure]
  · have hu : updates (NewType n a) d := updates.new_type (by
      change ¬ ((ctxt_tysof d).look n).isSome = true
      unfold FLOOKUP at h; simp [h])
    simp only [new_type,add_type, kernelBind,st_ex_bind,can_thm,e,if_false,get_the_type_constants,
      set_the_type_constants,add_def,get_the_context,set_the_context]
    exact ⟨_,⟨congrArg _ hs.1,ctxCons hu hs.2.1,congrArg _ hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩,thmCons hu⟩

/- HOL4: STATE defs s ∧ TYPE defs ty ⇒
    case new_constant (name,ty) s of
    | (M_failure exn, s') => (s' = s)
    | (M_success (), s') => (?d. STATE (d::defs) s' /\
                           !th. THM defs th ==> THM (d::defs) th) -/
theorem new_constant_thm :
    ∀ defs s ty name, STATE defs s ∧ TYPE defs ty →
      match new_constant (name, ty) s with
      | (M_failure _, s') => s' = s
      | (M_success (), s') => ∃ d, STATE (d :: defs) s' ∧ ∀ th, THM defs th → THM (d :: defs) th := by
  rintro d s t n ⟨hs,ht⟩
  generalize h : add_constants [(n,t)] s = p
  obtain ⟨z,s'⟩ := p
  have ha := add_constants_thm _ _ _ _ h
  simp only [new_constant,kernelBind,st_ex_bind,h]
  cases z with
  | M_failure e => exact (ha.2 e rfl).1
  | M_success u =>
    obtain ⟨hd,rfl⟩ := ha.1 u ⟨rfl,(STATE_ALL_DISTINCT _ _ hs).2⟩
    rw [hs.2.2.2.1] at hd
    have hu : updates (NewConst n t) d :=
      updates.new_constant (fun h => hd.1 ((fmapDomList ..).mp h)) ht
    exact ⟨_,⟨congrArg _ hs.1,ctxCons hu hs.2.1,hs.2.2.1,congrArg _ hs.2.2.2.1,hs.2.2.2.2⟩,thmCons hu⟩

/- HOL4: STATE defs s ∧ TERM defs p ⇒
    case new_axiom p s of
    | (M_failure exn, s') => (s' = s)
    | (M_success th, s') => (?d. THM (d::defs) th ∧ STATE (d::defs) s' /\
                               !th. THM defs th ==> THM (d::defs) th) -/
theorem new_axiom_thm :
    ∀ defs s p, STATE defs s ∧ TERM defs p →
      match new_axiom p s with
      | (M_failure _, s') => s' = s
      | (M_success th, s') => ∃ d, THM (d :: defs) th ∧ STATE (d :: defs) s' ∧
          ∀ t, THM defs t → THM (d :: defs) t := by
  rintro d s p ⟨hs,hp⟩
  simp only [new_axiom,kernelBind,kernelPure,st_ex_bind,typeRun hp,ttEq hp]
  by_cases h : typeof p = bool_ty
  · rw [if_pos h]
    have hu : updates (NewAxiom p) d := updates.new_axiom (by
      rw [show holSyntax.Bool = typeof p from h.symm]
      exact (holSyntaxExtra.WELLTYPED _).mp (holSyntaxExtra.term_ok_welltyped _ _ hp)) hp
    have hc := ctxCons hu hs.2.1
    exact ⟨_,proves.axioms (ctxTheory hc) (List.mem_cons_self ..),
      ⟨congrArg _ hs.1,hc,hs.2.2.1,hs.2.2.2.1,congrArg _ hs.2.2.2.2⟩,thmCons hu⟩
  · rw [if_neg h]; rfl

/- HOL4: !f xs s.
   (!x s. f x s <> (M_failure (Clash tm),refs)) ==>
   map f xs s <> (M_failure (Clash tm),refs) -/
end holKernelProof

namespace Aux.M24PartB
open HOL mlstring holSyntax holKernel ml_monadBase holKernelProof Aux.PartA

theorem noBind {α β σ : Type} {x : ml_monadBase.M σ α hol_exn}
    {f : α → ml_monadBase.M σ β hol_exn} {s r : σ} {t : term}
    (h : x s ≠ (M_failure (holKernel.Clash t),r))
    (k : ∀ a u, f a u ≠ (M_failure (holKernel.Clash t),r)) :
    st_ex_bind x f s ≠ (M_failure (holKernel.Clash t),r) := by
  unfold st_ex_bind
  cases e : x s with
  | mk z u =>
    cases z with
    | M_success a => exact k a u
    | M_failure v => intro he; cases he; exact h e

theorem noTry {α β : Type} {f : α → holKernel.M β} {x : α} {msg s t r} :
    «try» f x msg s ≠ (M_failure (holKernel.Clash t),r) := by
  unfold «try» otherwise
  split <;> simp [failwith,raise_Failure]

theorem noCan {α β σ : Type} {f : α → ml_monadBase.M σ β hol_exn} {x : α} {s r : σ} {t} :
    can f x s ≠ (M_failure (holKernel.Clash t),r) := by
  rw [can_thm]; split <;> simp

end Aux.M24PartB

namespace holKernelProof
open HOL mlstring holSyntax holKernel ml_monadBase Aux.PartA Aux.M24PartB

theorem map_not_clash_thm {α β σ : Type} (tm : term) (refs : σ) :
    ∀ (f : α → ml_monadBase.M σ β hol_exn) xs s,
      (∀ x st, f x st ≠ (M_failure (holKernel.Clash tm), refs)) →
      holKernel.map f xs s ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro f l s h
  induction l generalizing s with
  | nil => intro e; cases e
  | cons x l ih =>
    rw [holKernel.map]
    apply noBind (h _ _)
    intro a u
    apply noBind (ih _)
    intros _ _ e; cases e

/- HOL4: !f l s.
    (!x s. f x s <> (M_failure (Clash tm),refs)) ==>
    forall f l s <> (M_failure (Clash tm),refs) -/
theorem forall_clash_thm {α σ : Type} (tm : term) (refs : σ) :
    ∀ (f : α → ml_monadBase.M σ Prop hol_exn) l s,
      (∀ x st, f x st ≠ (M_failure (holKernel.Clash tm), refs)) →
      holKernel.forall f l s ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro f l s h
  induction l generalizing s with
  | nil => intro e; cases e
  | cons x l ih =>
    rw [holKernel.forall]
    apply noBind (h _ _)
    intro a u
    split
    · exact ih _
    · intro e; cases e

/- HOL4: !f l s.
    (!x s. f x s <> (M_failure (Clash tm),refs)) ==>
    image f l s <> (M_failure (Clash tm),refs) -/
theorem image_clash_thm {σ : Type} (tm : term) (refs : σ) :
    ∀ (f : term → ml_monadBase.M σ term hol_exn) l s,
      (∀ x st, f x st ≠ (M_failure (holKernel.Clash tm), refs)) →
      holKernel.image f l s ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro f l s h
  induction l generalizing s with
  | nil => intro e; cases e
  | cons x l ih =>
    rw [holKernel.image]
    apply noBind (h _ _)
    intro a u
    apply noBind (ih _)
    intros _ _ e; cases e

/- HOL4: dest_type x y ≠ (M_failure (Clash tm),refs) -/
theorem dest_type_not_clash (tm : term) (refs : hol_refs) :
    ∀ x y, dest_type x y ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro x s; cases x <;> intro e <;> cases e

/- HOL4: ∀x y. type_of x y ≠ (M_failure (Clash tm),refs) -/
theorem type_of_not_clash (tm : term) (refs : hol_refs) :
    ∀ x y, type_of x y ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro x s
  induction x generalizing s with
  | Var | Const => intro e; cases e
  | Abs v t _ ih =>
    cases v <;> try (intro e; cases e)
    rw [type_of]
    apply noBind (ih _)
    intros _ _ e; cases e
  | Comb f a ih _ =>
    rw [type_of]
    apply noBind (ih _)
    intro t u
    apply noBind (dest_type_not_clash tm refs _ _)
    intro p v
    split <;> intro e <;> cases e

/- HOL4: mk_abs x y ≠ (M_failure (Clash tm),refs) -/
theorem mk_abs_not_clash (tm : term) (refs : hol_refs) :
    ∀ x y, mk_abs x y ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro p s
  unfold mk_abs
  split <;> try (intro he; cases he)

/- HOL4: mk_comb x y ≠ (M_failure (Clash tm),refs) -/
theorem mk_comb_not_clash (tm : term) (refs : hol_refs) :
    ∀ x y, mk_comb x y ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro p s
  unfold mk_comb
  apply noBind (type_of_not_clash tm refs _ _)
  intro _ _
  apply noBind (type_of_not_clash tm refs _ _)
  intro _ _
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)

/- HOL4: mk_eq x y ≠ (M_failure(Clash tm),refs) -/
theorem mk_eq_not_clash (tm : term) (refs : hol_refs) :
    ∀ x y, mk_eq x y ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro p s
  unfold mk_eq
  exact noTry

/- HOL4: !a b. mk_type a b <> (M_failure (Clash tm), refs) -/
theorem mk_type_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, mk_type a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro p s
  unfold mk_type
  apply noBind (noTry)
  intro _ _
  split <;> try (intro he; cases he)

/- HOL4: safe_mk_eq x y s ≠ (M_failure(Clash tm),refs) -/
theorem safe_mk_eq_not_clash (tm : term) (refs : hol_refs) :
    ∀ x y s, safe_mk_eq x y s ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro x y s
  unfold safe_mk_eq
  apply noBind (type_of_not_clash tm refs _ _)
  intro _ _
  intro he; cases he

/- HOL4: ABS x y z ≠ (M_failure (Clash tm),refs) -/
theorem ABS_not_clash (tm : term) (refs : hol_refs) :
    ∀ x y z, ABS x y z ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro x y z
  unfold holKernel.ABS
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)
  apply noBind (safe_mk_eq_not_clash tm refs _ _ _)
  intro _ _
  intro he; cases he

/- HOL4: MK_COMB (a,b) c <> (M_failure (Clash tm), refs) -/
theorem MK_COMB_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b c, MK_COMB (a, b) c ≠ (M_failure (holKernel.Clash tm), refs) := by
  rintro ⟨l,f⟩ ⟨k,t⟩ c
  rcases f with _|_|⟨g,y⟩|_ <;> try (intro e; cases e)
  rcases g with _|_|⟨a,x⟩|_ <;> try (intro e; cases e)
  rcases a with _|⟨n,a⟩|_|_ <;> try (intro e; cases e)
  rcases t with _|_|⟨g,w⟩|_ <;> try (intro e; cases e)
  rcases g with _|_|⟨b,v⟩|_ <;> try (intro e; cases e)
  rcases b with _|⟨m,b⟩|_|_ <;> try (intro e; cases e)
  rw [MK_COMB]
  split <;> try (intro he; cases he)
  apply noBind (type_of_not_clash tm refs _ _)
  intro _ _
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)
  apply noBind (type_of_not_clash tm refs _ _)
  intro _ _
  split <;> try (intro he; cases he)
  apply noBind (safe_mk_eq_not_clash tm refs _ _ _)
  intro _ _
  intro he; cases he

/- HOL4: !a b. ASSUME a b <> (M_failure (Clash tm), refs) -/
theorem ASSUME_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, ASSUME a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold ASSUME
  apply noBind (type_of_not_clash tm refs _ _)
  intro _ _
  split <;> try (intro he; cases he)

/- HOL4: BETA a b <> (M_failure (Clash tm),refs) -/
theorem BETA_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, BETA a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold BETA
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)
  apply noBind (safe_mk_eq_not_clash tm refs _ _ _)
  intro _ _
  intro he; cases he

/- HOL4: mk_const (a,b) c <> (M_failure (Clash tm),refs) -/
theorem mk_const_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b c, mk_const (a, b) c ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b c
  unfold mk_const
  apply noBind (noTry)
  intro _ _
  intro he; cases he

/- HOL4: !a b c. assoc a b c <> (M_failure (Clash tm),refs) -/
theorem assoc_not_clash {α β : Type} (tm : term) (refs : hol_refs) :
    ∀ (a : α) (b : List (α × β)) c, assoc a b c ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro x l s
  induction l with
  | nil => intro e; cases e
  | cons p l ih =>
    cases p
    rw [assoc]
    split
    · intro e; cases e
    · exact ih

/- HOL4: get_const_type a b <> (M_failure (Clash tm),refs) -/
theorem get_const_type_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, get_const_type a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b; exact assoc_not_clash tm refs _ _ _

/- HOL4: DEDUCT_ANTISYM_RULE a b c <> (M_failure (Clash tm),refs) -/
theorem DEDUCT_ANTISYM_RULE_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b c, DEDUCT_ANTISYM_RULE a b c ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b c
  unfold DEDUCT_ANTISYM_RULE
  split <;> try (intro he; cases he)
  apply noBind (safe_mk_eq_not_clash tm refs _ _ _)
  intro _ _
  intro he; cases he

/- HOL4: SYM a b <> (M_failure (Clash tm),refs) -/
theorem SYM_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, SYM a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold SYM
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)

/- HOL4: dest_comb a b <> (M_failure (Clash tm),refs) -/
theorem dest_comb_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, dest_comb a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold dest_comb
  split <;> try (intro he; cases he)

/- HOL4: dest_eq a b <> (M_failure (Clash tm),refs) -/
theorem dest_eq_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, dest_eq a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold dest_eq
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)

/- HOL4: EQ_MP a b c <> (M_failure (Clash tm),refs) -/
theorem EQ_MP_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b c, EQ_MP a b c ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b c
  unfold EQ_MP
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)

/- HOL4: PROVE_HYP a b c <> (M_failure (Clash tm),refs) -/
theorem PROVE_HYP_not_clash {σ : Type} (tm : term) (refs : σ) :
    ∀ a b c, PROVE_HYP a b c ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b c
  unfold PROVE_HYP
  split <;> try (intro he; cases he)

/- HOL4: REFL a b <> (M_failure (Clash tm),refs) -/
theorem REFL_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, REFL a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold REFL
  apply noBind (safe_mk_eq_not_clash tm refs _ _ _)
  intro _ _
  intro he; cases he

/- HOL4: TRANS a b c <> (M_failure (Clash tm),refs) -/
theorem TRANS_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b c, TRANS a b c ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b c
  unfold TRANS
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)

/- HOL4: !a b c d. ALPHA_THM a (b, c) d <> (M_failure (Clash tm),refs) -/
theorem ALPHA_THM_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b c d, ALPHA_THM a (b, c) d ≠ (M_failure (holKernel.Clash tm), refs) := by
  rintro ⟨l,x⟩ b c d
  rw [ALPHA_THM]
  split <;> try (intro he; cases he)
  apply noBind (map_not_clash_thm tm refs _ _ _ (type_of_not_clash tm refs))
  intro _ _
  split <;> try (intro he; cases he)

/- HOL4: add_constants a b <> (M_failure (Clash tm),refs) -/
theorem add_constants_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, add_constants a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold add_constants
  apply noBind ((by intro e; cases e))
  intro l s
  cases first_dup (a.map Prod.fst) (l.map Prod.fst) <;> intro e <;> cases e

/- HOL4: add_def a b <> (M_failure (Clash tm),refs) -/
theorem add_def_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, add_def a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold add_def
  apply noBind ((by intro e; cases e))
  intro _ _
  intro he; cases he

/- HOL4: dest_var a b <> (M_failure (Clash tm),refs) -/
theorem dest_var_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, holKernel.dest_var a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold holKernel.dest_var
  split <;> try (intro he; cases he)

/- HOL4: new_specification a b <> (M_failure (Clash tm),refs) -/
theorem new_specification_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, new_specification a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  rintro ⟨l,c⟩ s
  rw [new_specification]
  apply noBind (map_not_clash_thm tm refs _ _ _ ?_)
  · intro es u
    dsimp only
    split
    · intro e; cases e
    · apply noBind (add_constants_not_clash tm refs _ _)
      intro _ _
      apply noBind (add_def_not_clash tm refs _ _)
      intros _ _ e; cases e
  · intro x st
    apply noBind (dest_eq_not_clash tm refs _ _)
    rintro ⟨a,b⟩ u
    apply noBind (dest_var_not_clash tm refs _ _)
    rintro ⟨n,t⟩ v
    split <;> try (intro e; cases e)
    dsimp only
    split <;> intro e <;> cases e

/- HOL4: new_basic_definition a b <> (M_failure (Clash tm),refs) -/
theorem new_basic_definition_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b, new_basic_definition a b ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b
  unfold new_basic_definition
  apply noBind (ASSUME_not_clash tm refs _ _)
  intro _ _
  exact new_specification_not_clash tm refs _ _

/- HOL4: add_type (a,b) c <> (M_failure (Clash tm),refs) -/
theorem add_type_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b c, add_type (a, b) c ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro a b c
  unfold add_type
  apply noBind (noCan)
  intro _ _
  split <;> try (intro he; cases he)

/- HOL4: new_basic_type_definition (a, b, c, d) e <> (M_failure (Clash tm),refs) -/
theorem new_basic_type_definition_not_clash (tm : term) (refs : hol_refs) :
    ∀ a b c d e, new_basic_type_definition (a, b, c, d) e ≠ (M_failure (holKernel.Clash tm), refs) := by
  rintro a b c ⟨l,w⟩ s
  rw [new_basic_type_definition]
  apply noBind noCan
  intro _ _
  apply noBind noCan
  intro _ _
  apply noBind noCan
  intro _ _
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)
  split <;> try (intro he; cases he)
  apply noBind noTry
  rintro ⟨p,x⟩ u
  dsimp only
  split <;> try (intro he; cases he)
  apply noBind (type_of_not_clash tm refs _ _)
  intro _ _
  apply noBind (add_type_not_clash tm refs _ _ _)
  intro _ _
  apply noBind (mk_type_not_clash tm refs _ _)
  intro _ _
  apply noBind (add_constants_not_clash tm refs _ _)
  intro _ _
  apply noBind (add_def_not_clash tm refs _ _)
  intro _ _
  apply noBind (mk_const_not_clash tm refs _ _ _)
  intro _ _
  apply noBind (mk_const_not_clash tm refs _ _ _)
  intro _ _
  apply noBind (mk_comb_not_clash tm refs _ _)
  intro _ _
  apply noBind (safe_mk_eq_not_clash tm refs _ _ _)
  intro _ _
  apply noBind (mk_comb_not_clash tm refs _ _)
  intro _ _
  apply noBind (mk_comb_not_clash tm refs _ _)
  intro _ _
  apply noBind (safe_mk_eq_not_clash tm refs _ _ _)
  intro _ _
  apply noBind (safe_mk_eq_not_clash tm refs _ _ _)
  intro _ _
  intro he; cases he

/- HOL4: vsubst x y s <> (M_failure (Clash tm),refs) -/
theorem vsubst_not_clash (tm : term) (refs : hol_refs) :
    ∀ x y s, vsubst x y s ≠ (M_failure (holKernel.Clash tm), refs) := by
  intro x y s
  unfold vsubst
  split <;> try (intro he; cases he)
  apply noBind (forall_clash_thm tm refs _ _ _ ?_)
  · intro _ _; split <;> intro he <;> cases he
  · rintro ⟨a,b⟩ st
    apply noBind (type_of_not_clash tm refs _ _)
    intro _ _
    apply noBind (dest_var_not_clash tm refs _ _)
    intros _ _ he; cases he

/- HOL4: INST theta x s <> (M_failure (Clash tm),refs) -/
theorem INST_not_clash (tm : term) (refs : hol_refs) :
    ∀ theta x s, holKernel.INST theta x s ≠ (M_failure (holKernel.Clash tm), refs) := by
  rintro i ⟨l,x⟩ s
  rw [holKernel.INST]
  apply noBind (image_clash_thm tm refs _ _ _ (vsubst_not_clash tm refs i))
  intro _ _
  apply noBind (vsubst_not_clash tm refs _ _ _)
  intros _ _ he; cases he

/- HOL4: new_axiom ax s ≠ (M_failure (Clash tm), t) -/
theorem new_axiom_not_clash (tm : term) (t : hol_refs) :
    ∀ ax s, new_axiom ax s ≠ (M_failure (holKernel.Clash tm), t) := by
  intro ax s
  unfold new_axiom
  apply noBind (type_of_not_clash tm t _ _)
  intro _ _
  split <;> try (intro he; cases he)

/- HOL4: new_constant (a,b) s ≠ (M_failure (Clash tm), t) -/
theorem new_constant_not_clash (tm : term) (t : hol_refs) :
    ∀ a b s, new_constant (a, b) s ≠ (M_failure (holKernel.Clash tm), t) := by
  intro a b s
  unfold new_constant
  apply noBind (add_constants_not_clash tm t _ _)
  intro _ _
  exact add_def_not_clash tm t _ _

/- HOL4: new_type (a,b) s ≠ (M_failure (Clash tm), t) -/
theorem new_type_not_clash (tm : term) (t : hol_refs) :
    ∀ a b s, new_type (a, b) s ≠ (M_failure (holKernel.Clash tm), t) := by
  intro a b s
  unfold new_type
  apply noBind (add_type_not_clash tm t _ _ _)
  intro _ _
  exact add_def_not_clash tm t _ _

/- HOL4: dest_abs x s ≠ (M_failure (Clash tm), t) -/
theorem dest_abs_not_clash (tm : term) (t : hol_refs) :
    ∀ x s, dest_abs x s ≠ (M_failure (holKernel.Clash tm), t) := by
  intro x s
  unfold dest_abs
  split <;> try (intro he; cases he)

end holKernelProof
