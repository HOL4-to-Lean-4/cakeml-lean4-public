import CakeML.Candle.Overloading.Monadic.HolKernel

noncomputable section
open Classical
namespace Aux.M15PartB
open HOL mlstring overloading_holSyntax

theorem typed_typeof {tm : term} {ty : type} (h : has_type tm ty) : typeof tm = ty := by
  induction h with
  | var => rfl
  | const => rfl
  | comb _ _ ih _ => simp [typeof, ih, codomain]
  | abs _ ih => simp [typeof, ih]


theorem map_self {α : Type} (f : α → α) (xs : List α)
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x List.mem_cons_self]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem lookup_alist {α β : Type} (xs : List (α × β)) (x : α) :
    FLOOKUP (alist_to_fmap xs) x = ALOOKUP xs x := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    change (if x = a then some b else FLOOKUP (alist_to_fmap xs) x) =
      (if a = x then some b else ALOOKUP xs x)
    by_cases h : x = a <;> simp [h, eq_comm, ih]

theorem assoc_lookup {α β : Type} (xs : List (α × β)) (x : α) (y : β)
    (h : ALOOKUP xs x = some y) (s : overloading_holKernel.hol_refs) :
    overloading_holKernel.assoc x xs s = (ml_monadBase.M_success y,s) := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    by_cases he : x = a
    · subst a
      simp [ALOOKUP] at h
      cases h
      simp [overloading_holKernel.assoc,overloading_holKernel.instMonadM,ml_monadBase.st_ex_return]
    · have hi := ih (by simpa [ALOOKUP,Ne.symm he] using h)
      simpa [overloading_holKernel.assoc,he] using hi

theorem lookup_range {α β : Type} [Nonempty β] (f : fmap α β) (x : α) (y : β)
    (h : FLOOKUP f x = some y) : FRANGE f y := by
  change f.look x = some y at h
  exact ⟨x,by simp [FDOM,h],by simp [FAPPLY,h]⟩

theorem bind_ne_clash {α β σ : Type} (tm : term) (refs : σ)
    (m : ml_monadBase.M σ α overloading_holKernel.hol_exn)
    (f : α → ml_monadBase.M σ β overloading_holKernel.hol_exn)
    (hm : ∀ s, m s ≠ (ml_monadBase.M_failure (.Clash tm),refs))
    (hf : ∀ a s, f a s ≠ (ml_monadBase.M_failure (.Clash tm),refs)) (s : σ) :
    ml_monadBase.st_ex_bind m f s ≠ (ml_monadBase.M_failure (.Clash tm),refs) := by
  intro h
  cases he : m s with
  | mk r t =>
    cases r with
    | M_success a => exact hf a t (by simpa [ml_monadBase.st_ex_bind,he] using h)
    | M_failure e =>
      simp only [ml_monadBase.st_ex_bind, he] at h
      cases h
      exact hm s he

theorem otherwise_ne_clash {α σ : Type} (tm : term) (refs : σ)
    (m n : ml_monadBase.M σ α overloading_holKernel.hol_exn)
    (hn : ∀ s, n s ≠ (ml_monadBase.M_failure (.Clash tm),refs)) (s : σ) :
    ml_monadBase.otherwise m n s ≠ (ml_monadBase.M_failure (.Clash tm),refs) := by
  cases he : m s with
  | mk r t =>
    cases r with
    | M_success a => simp [ml_monadBase.otherwise,he]
    | M_failure e => simpa [ml_monadBase.otherwise,he] using hn t

theorem mk_type_ne_clash (p : mlstring × List type) (s : overloading_holKernel.hol_refs)
    (tm : term) (refs : overloading_holKernel.hol_refs) :
    overloading_holKernel.mk_type p s ≠ (ml_monadBase.M_failure (.Clash tm),refs) := by
  rcases p with ⟨n,args⟩
  simp only [overloading_holKernel.mk_type,overloading_holKernel.instMonadM]
  apply bind_ne_clash
  · intro s
    apply otherwise_ne_clash
    intro t
    simp [overloading_holKernel.raise_Fail]
  · intro k t
    split <;> simp [ml_monadBase.st_ex_return,overloading_holKernel.raise_Fail]
theorem itlist_foldr {α β : Type} (f : α → β → β) (xs : List α) (b : β) :
    overloading_holSyntaxExtra.itlist f xs b = xs.foldr f b := by
  induction xs <;> simp_all [overloading_holSyntaxExtra.itlist]

theorem union_list_union {α : Type} (xs ys : List α) :
    overloading_holSyntaxExtra.union xs ys = holSyntaxLib.LIST_UNION xs ys := by
  simp only [overloading_holSyntaxExtra.union,itlist_foldr,holSyntaxLib.LIST_UNION,
    HOL.FOLDR,overloading_holSyntaxExtra.insert,holSyntaxLib.LIST_INSERT,HOL.MEM]
  rfl

theorem kernel_tyvars_eq (ty : type) :
    overloading_holKernel.tyvars ty = overloading_holSyntax.tyvars ty := by
  fun_induction overloading_holKernel.tyvars ty with
  | case2 n => simp [overloading_holSyntax.tyvars]
  | case1 n ts ih =>
    simp only [overloading_holKernel.tyvars,overloading_holSyntax.tyvars,
      itlist_foldr,List.foldr_map,HOL.FOLDR]
    induction ts with
    | nil => rfl
    | cons t ts ht =>
      simp only [List.foldr_cons,ih t List.mem_cons_self]
      rw [ht (fun y hy => ih y (List.mem_cons_of_mem t hy))]
      rw [union_list_union]

theorem flatten_eq {α : Type} (xs : List (List α)) : HOL.FLAT xs = xs.flatten := by
  induction xs <;> simp_all [HOL.FLAT]

theorem update_type_lookup (c : List update) (u : update) (n : mlstring) (k : Nat)
    (hc : overloading_holSyntax.extends c []) (hu : u ∈ c)
    (hk : (n,k) ∈ types_of_upd u) : ALOOKUP (type_list c) n = some k := by
  apply (alookup_mem _ _ _ ((overloading_holSyntaxExtra.extends_ALL_DISTINCT [] c hc).1
    (by trivial))).mpr
  simp only [type_list,flatten_eq,HOL.MAP]
  exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,hk⟩

theorem update_const_lookup (c : List update) (u : update) (n : mlstring) (t : type)
    (hc : overloading_holSyntax.extends c []) (hu : u ∈ c)
    (ht : (n,t) ∈ consts_of_upd u) : ALOOKUP (const_list c) n = some t := by
  apply (alookup_mem _ _ _ ((overloading_holSyntaxExtra.extends_ALL_DISTINCT [] c hc).2
    (by trivial))).mpr
  simp only [const_list,flatten_eq,HOL.MAP]
  exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,ht⟩

end Aux.M15PartB
namespace overloading_holKernelProof
open HOL mlstring overloading_holSyntax overloading_holKernel ml_monadBase


/- HOL4: Overload impossible_term = ``holSyntax$Comb (Var «x» Bool) (Var «x» Bool)`` -/
abbrev impossible_term := Comb (Var (mlit "x") overloading_holSyntax.Bool) (Var (mlit "x") overloading_holSyntax.Bool)



/- HOL4: Definition TYPE_def:
  TYPE ctxt ty = type_ok (tysof ctxt) ty -/
def TYPE (ctxt : List update) := type_ok (ctxt_tysof ctxt)



/- HOL4: Definition TERM_def:
  TERM ctxt tm = term_ok (sigof (ctxt:update list)) tm -/
def TERM (ctxt : List update) := term_ok (ctxt_sigof ctxt)



/- HOL4: Definition CONTEXT_def:
  CONTEXT ctxt ⇔ ctxt extends init_ctxt -/
def CONTEXT (ctxt : List update) := overloading_holSyntax.extends ctxt init_ctxt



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

/- HOL4: Definition TYPE_OR_TERM_def:
  (TYPE_OR_TERM ctxt (INL ty) ⇔ TYPE ctxt ty) ∧
  (TYPE_OR_TERM ctxt (INR tm) ⇔ TERM ctxt tm) -/
def TYPE_OR_TERM (ctxt : List update) : Node → Prop
  | .inl t => TYPE ctxt t
  | .inr t => TERM ctxt t

open overloading_holSyntaxExtra holSyntaxCyclicity

/- HOL4: rev_assocd = REV_ASSOCD -/
theorem rev_assocd_thm {α β : Type} :
    (rev_assocd : β → List (α × β) → α → α) = holSyntaxLib.REV_ASSOCD := by
  funext a l d
  induction l with
  | nil => rfl
  | cons p l ih => cases p; simp [rev_assocd, holSyntaxLib.REV_ASSOCD, ih]

/- HOL4: !m n x. (REPLICATE n x = REPLICATE m x) = (m = n) -/
theorem REPLICATE_11 {α : Type} :
    ∀ m n (x : α), (REPLICATE n x = REPLICATE m x) = (m = n) := by
  intro m n x
  apply propext
  rw [holSyntaxRenaming.REPLICATE_inj1]
  exact eq_comm

/- HOL4: ~(term_ok defs impossible_term) -/
theorem term_ok_impossible_term :
    ∀ defs, ¬(term_ok defs impossible_term) := by
  intro defs h
  obtain ⟨ty,ht⟩ := h.2.2
  cases ht with
  | comb hf _ => cases hf

/- HOL4: TERM defs tm ==> tm <> impossible_term -/
theorem impossible_term_thm :
    ∀ defs tm, TERM defs tm → tm ≠ impossible_term := by
  intro defs tm h e
  subst tm
  exact term_ok_impossible_term _ h

/- HOL4: TERM defs (Abs v tm) ==> ?s ty. v = Var s ty -/
theorem Abs_Var :
    ∀ defs v tm, TERM defs (Abs v tm) → ∃ s ty, v = Var s ty := by
  rintro defs v tm ⟨s, ty, hv, _⟩
  exact ⟨s, ty, hv⟩

/- HOL4: CONTEXT defs ⇒ ALL_DISTINCT (MAP FST (type_list defs)) ∧
                   ALL_DISTINCT (MAP FST (const_list defs)) -/
theorem CONTEXT_ALL_DISTINCT :
    ∀ defs,
      CONTEXT defs → ALL_DISTINCT (MAP Prod.fst (type_list defs)) ∧
                       ALL_DISTINCT (MAP Prod.fst (const_list defs)) := by
  intro defs h
  have hp := extends_ALL_DISTINCT init_ctxt defs h
  constructor
  · apply hp.1
    simp [init_ctxt, type_list, types_of_upd, FLAT, ALL_DISTINCT, mlit, lit]
    decide
  · apply hp.2
    simp [init_ctxt, const_list, consts_of_upd, FLAT, ALL_DISTINCT, mlit, lit]

/- HOL4: STATE defs s ⇒ ALL_DISTINCT (MAP FST s.the_type_constants) ∧
                   ALL_DISTINCT (MAP FST s.the_term_constants) -/
theorem STATE_ALL_DISTINCT :
    ∀ defs s,
      STATE defs s → ALL_DISTINCT (MAP Prod.fst s.the_type_constants) ∧
                       ALL_DISTINCT (MAP Prod.fst s.the_term_constants) := by
  rintro defs s ⟨_, hc, ht, hm, _⟩
  rw [ht, hm]
  exact CONTEXT_ALL_DISTINCT defs hc

/- HOL4: MEM (tyop,LENGTH args) r.the_type_constants /\
    STATE defs r /\ EVERY (TYPE defs) args ==>
    TYPE defs (Tyapp tyop args) -/
theorem TYPE_Tyapp :
    ∀ tyop args (r : hol_refs) defs,
      MEM (tyop, LENGTH args) r.the_type_constants ∧
        STATE defs r ∧ EVERY (TYPE defs) args →
        TYPE defs (Tyapp tyop args) := by
  rintro tyop args r defs ⟨hm,hs,ha⟩
  change type_ok (ctxt_tysof defs) (Tyapp tyop args)
  rw [type_ok]
  refine ⟨?_,ha⟩
  change FLOOKUP (alist_to_fmap (type_list defs)) tyop = _
  rw [Aux.M15PartB.lookup_alist]
  apply (Aux.M15PartB.alookup_mem _ _ _ (CONTEXT_ALL_DISTINCT defs hs.2.1).1).mpr
  rw [← hs.2.2.1]
  exact hm

/- HOL4: CONTEXT defs ⇒ is_std_sig (sigof defs) -/
theorem CONTEXT_std_sig :
    ∀ defs, CONTEXT defs → is_std_sig (ctxt_sigof defs) := by
  intro defs h
  exact is_std_sig_extends init_ctxt defs h is_std_sig_init

/- HOL4: CONTEXT defs ⇒
      ∀a. MEM («fun»,a) (type_list defs) ⇔ (a = 2) -/
theorem CONTEXT_fun :
    ∀ defs,
      CONTEXT defs →
          ∀ a, MEM ((mlit "fun"), a) (type_list defs) ↔ (a = 2) := by
  intro defs hc a
  have hs := CONTEXT_std_sig defs hc
  have hd := (CONTEXT_ALL_DISTINCT defs hc).1
  have he : ALOOKUP (type_list defs) (mlit "fun") = some 2 := by
    rw [← Aux.M15PartB.lookup_alist]
    exact hs.1
  change (mlit "fun",a) ∈ type_list defs ↔ a = 2
  rw [← Aux.M15PartB.alookup_mem _ _ _ hd, he]
  simp [eq_comm]

/- HOL4: (STATE defs state ==> TYPE defs (Tyvar v)) /\
  (TYPE defs (Tyapp op tys) ==> EVERY (TYPE defs) tys) -/
theorem TYPE_thm :
    ∀ defs state v op tys,
      (STATE defs state → TYPE defs (Tyvar v)) ∧
      (TYPE defs (Tyapp op tys) → EVERY (TYPE defs) tys) := by
  intro defs state v op tys
  simp [TYPE, type_ok]

/- HOL4: (TERM defs (Var n ty) ==> TYPE defs ty) /\
  (TERM defs (Const n ty) ==> TYPE defs ty) /\
  (TERM defs (Abs (Var v ty) x) ==> TERM defs x /\ TYPE defs ty) /\
  (TERM defs (Comb x y) ==> TERM defs x /\ TERM defs y) -/
theorem TERM_thm :
    ∀ defs n ty v x y,
      (TERM defs (Var n ty) → TYPE defs ty) ∧
      (TERM defs (Const n ty) → TYPE defs ty) ∧
      (TERM defs (Abs (Var v ty) x) → TERM defs x ∧ TYPE defs ty) ∧
      (TERM defs (Comb x y) → TERM defs x ∧ TERM defs y) := by
  intro defs n ty v x y
  refine ⟨fun h => h, ?_, ?_, fun h => ⟨h.1,h.2.1⟩⟩
  · rintro ⟨_,_,ht,_⟩; exact ht
  · rintro ⟨a,t,he,ht,hb⟩
    cases he
    exact ⟨hb,ht⟩

/- HOL4: CONTEXT defs ∧ TYPE defs ty1 /\ TYPE defs ty2 ==>
    TYPE defs (Tyapp «fun» [ty1;ty2]) -/
theorem TYPE_Fun :
    ∀ defs ty1 ty2,
      CONTEXT defs ∧ TYPE defs ty1 ∧ TYPE defs ty2 →
        TYPE defs (Tyapp (mlit "fun") [ty1, ty2]) := by
  rintro defs ty1 ty2 ⟨hc,h1,h2⟩
  have hs := CONTEXT_std_sig defs hc
  simp [TYPE, type_ok, EVERY, hs.1] at *
  exact ⟨h1,h2⟩

/- HOL4: (TERM defs (Var n ty) = TYPE defs ty) -/
theorem TERM_Var_SIMP :
    ∀ defs n ty, (TERM defs (Var n ty) = TYPE defs ty) := by
  intros; rfl

/- HOL4: TYPE defs ty ==> TERM defs (Var n ty) -/
theorem TERM_Var :
    ∀ defs n ty, TYPE defs ty → TERM defs (Var n ty) := by
  intros; assumption

/- HOL4: TERM defs (Var str ty) /\ TERM defs bod ==>
    TERM defs (Abs (Var str ty) bod) -/
theorem IMP_TERM_Abs :
    ∀ defs str ty bod,
      TERM defs (Var str ty) ∧ TERM defs bod →
        TERM defs (Abs (Var str ty) bod) := by
  rintro defs str ty bod ⟨hv,hb⟩
  exact ⟨str, ty, rfl, hv, hb⟩

/- HOL4: TERM defs f /\
    TERM defs a /\
    (typeof a = ty1) /\
    (typeof f = Fun ty1 ty2) ==>
    TERM defs (Comb f a) -/
theorem IMP_TERM_Comb :
    ∀ defs f a ty1 ty2,
      TERM defs f ∧
        TERM defs a ∧
        (typeof a = ty1) ∧
        (typeof f = Fun ty1 ty2) →
        TERM defs (Comb f a) := by
  rintro defs f a ty1 ty2 ⟨hf,ha,hea,hef⟩
  refine ⟨hf,ha,?_⟩
  obtain ⟨tf,htf⟩ := term_ok_welltyped _ _ hf
  obtain ⟨ta,hta⟩ := term_ok_welltyped _ _ ha
  have htf' := Aux.M15PartB.typed_typeof htf
  have hta' := Aux.M15PartB.typed_typeof hta
  rw [hef] at htf'
  rw [hea] at hta'
  subst tf; subst ta
  exact ⟨ty2,has_type.comb htf hta⟩

/- HOL4: TERM defs (Abs (Var v ty) tm) <=> TYPE defs ty /\ TERM defs tm -/
theorem TERM_Abs :
    ∀ defs v ty tm, TERM defs (Abs (Var v ty) tm) ↔ TYPE defs ty ∧ TERM defs tm := by
  intro defs v ty tm
  constructor
  · rintro ⟨x,t,he,ht,hb⟩
    cases he
    exact ⟨ht,hb⟩
  · rintro ⟨ht,hb⟩
    exact ⟨v,ty,rfl,ht,hb⟩

/- HOL4: THM defs (Sequent asl c) ==> EVERY (TERM defs) asl /\ TERM defs c -/
theorem THM_thm :
    ∀ defs asl c, THM defs (Sequent asl c) → EVERY (TERM defs) asl ∧ TERM defs c := by
  intro defs asl c h
  have ht := (proves_term_ok (thyof defs,asl) c h).2
  rw [Aux.M15PartB.every_iff] at ht ⊢
  exact ⟨fun x hx => (ht x (List.mem_cons_of_mem c hx)).1, (ht c List.mem_cons_self).1⟩

/- HOL4: !ty. type_subst [] ty = ty -/
theorem type_subst_EMPTY :
    ∀ ty, overloading_holKernel.type_subst [] ty = ty := by
  intro ty
  fun_induction overloading_holKernel.type_subst [] ty <;> simp_all [rev_assocd]
  exact Aux.M15PartB.map_self _ _ (by assumption)

/- HOL4: (MAP f l = [x;y]) ⇔ ∃x0 y0. (l = [x0;y0]) ∧ (x = f x0) ∧ (y = f y0) -/
theorem MAP_EQ_2 {α β : Type} :
    ∀ (f : α → β) l x y,
      (MAP f l = [x, y]) ↔ ∃ x0 y0, (l = [x0, y0]) ∧ (x = f x0) ∧ (y = f y0) := by
  intro f l x y
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l => cases l <;> simp [eq_comm, and_comm] <;> grind

/- HOL4: (d,h) |- c ⇒ EVERY (λt. t has_type Bool) (c::h) -/
theorem sequent_has_type_bool :
    ∀ d h c,
      proves (d, h) c → EVERY (fun t => has_type t overloading_holSyntax.Bool) (c :: h) := by
  intro d h c hp
  have ht := (proves_term_ok (d,h) c hp).2
  rw [Aux.M15PartB.every_iff] at ht ⊢
  exact fun t hm => (ht t hm).2

/- HOL4: THM defs (Sequent asl p) ⇒
    EVERY (λt. term_ok (sigof defs) t ∧ (typeof t = Bool)) (p::asl) -/
theorem THM_term_ok_bool :
    ∀ defs asl p,
      THM defs (Sequent asl p) →
        EVERY (fun t => term_ok (ctxt_sigof defs) t ∧ (typeof t = overloading_holSyntax.Bool)) (p :: asl) := by
  intro defs asl p hp
  have ht := (proves_term_ok (thyof defs,asl) p hp).2
  rw [Aux.M15PartB.every_iff] at ht ⊢
  exact fun t hm => ⟨(ht t hm).1, Aux.M15PartB.typed_typeof (ht t hm).2⟩

/- HOL4: (?k. MEM (k,v) alist) /\
    ALL_DISTINCT (MAP FST alist)
    ==>
    ?k. ALOOKUP alist k = SOME v -/
theorem ALOOKUP_ALL_DISTINCT_MEM_EXISTS {α β : Type} :
    ∀ (v : β) (alist : List (α × β)),
      (∃ k, MEM (k, v) alist) ∧
        ALL_DISTINCT (MAP Prod.fst alist) →
        ∃ k, ALOOKUP alist k = some v := by
  rintro v alist ⟨⟨k,hk⟩,hd⟩
  exact ⟨k, (Aux.M15PartB.alookup_mem alist k v hd).mpr hk⟩

/- HOL4: STATE defs refs
   ==>
   EVERY (\(_, ty). TYPE defs ty) refs.the_term_constants -/
theorem the_term_constants_TYPE :
    ∀ defs refs,
      STATE defs refs →
       EVERY (fun (_, ty) => TYPE defs ty) refs.the_term_constants := by
  intro defs refs hs
  rw [Aux.M15PartB.every_iff]
  rintro ⟨n,ty⟩ hm
  have hl : FLOOKUP (ctxt_tmsof defs) n = some ty := by
    rw [Aux.M15PartB.lookup_alist]
    apply (Aux.M15PartB.alookup_mem _ _ _ (CONTEXT_ALL_DISTINCT defs hs.2.1).2).mpr
    simpa [← hs.2.2.2.1] using hm
  exact (extends_theory_ok _ _ hs.2.1 init_theory_ok).1 ty
    (Aux.M15PartB.lookup_range _ _ _ hl)

/- HOL4: STATE defs refs
   ==>
   EVERY (THM defs) refs.the_axioms -/
theorem the_axioms_THM :
    ∀ defs refs,
      STATE defs refs →
       EVERY (THM defs) refs.the_axioms := by
  intro defs refs hs
  rw [hs.2.2.2.2,Aux.M15PartB.every_iff]
  intro th hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  apply proves.axioms (extends_theory_ok _ _ hs.2.1 init_theory_ok)
  simp only [axexts,Aux.M15PartB.flatten_eq,MAP] at hp
  obtain ⟨xs,hxs,hp⟩ := List.mem_flatten.mp hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hxs
  change p ∈ FLAT (MAP axioms_of_upd defs)
  rw [Aux.M15PartB.flatten_eq]
  exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,List.mem_append.mpr (.inl hp)⟩

/- HOL4: can f x s = case f x s of (M_success _,s) => (M_success T,s) |
                              (_,s) => (M_success F,s) -/
theorem can_thm {α β σ ε : Type} :
    ∀ (f : α → ml_monadBase.M σ β ε) x s,
      can f x s =
        match f x s with
        | (M_success _, s) => (M_success True, s)
        | (_, s) => (M_success False, s) := by
  intro f x s
  unfold can otherwise st_ex_ignore_bind st_ex_bind st_ex_return
  cases f x s with
  | mk r t => cases r <;> rfl

/- HOL4: !xs y z s s'.
     (assoc y xs s = (z, s')) ==>
     (s' = s) /\ (!i. (z = M_success i) ==> MEM (y,i) xs) /\
                 (!e. (z = M_failure e) ==> !i. ~MEM (y,i) xs) -/
theorem assoc_thm {α β : Type} :
    ∀ (xs : List (α × β)) y z s s',
       (assoc y xs s = (z, s')) →
       (s' = s) ∧ (∀ i, (z = M_success i) → MEM (y, i) xs) ∧
                   (∀ e, (z = M_failure e) → ∀ i, ¬MEM (y, i) xs) := by
  intro xs
  induction xs with
  | nil =>
    intro y z s s' h
    change (M_failure (Fail (mlit "not in list")),s) = (z,s') at h
    cases h
    simp [MEM]
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    intro y z s s' h
    by_cases he : y = a
    · simp only [assoc,he,ite_true,overloading_holKernel.instMonadM,st_ex_return] at h
      cases h
      simp [MEM,he]
    · have hi := ih y z s s' (by simpa [assoc,he] using h)
      refine ⟨hi.1, ?_, ?_⟩
      · intro i hz; exact List.mem_cons_of_mem _ (hi.2.1 i hz)
      · intro e hz i hm
        rcases List.mem_cons.mp hm with hm | hm
        · exact he (congrArg Prod.fst hm)
        · exact hi.2.2 e hz i hm

/- HOL4: !name s z s'.
      (get_type_arity name s = (z,s')) ==> (s' = s) /\
      (!i. (z = M_success i) ==> MEM (name,i) s.the_type_constants) /\
      (!e. (z = M_failure e) ==> !i. ~MEM (name,i) s.the_type_constants) -/
theorem get_type_arity_thm :
    ∀ name s z s',
        (get_type_arity name s = (z, s')) → (s' = s) ∧
        (∀ i, (z = M_success i) → MEM (name, i) s.the_type_constants) ∧
        (∀ e, (z = M_failure e) → ∀ i, ¬MEM (name, i) s.the_type_constants) := by
  intro name s z s' h
  exact assoc_thm _ name z s s' (by simpa [get_type_arity,overloading_holKernel.instMonadM,
    st_ex_bind,get_the_type_constants] using h)

/- HOL4: !name s.
      STATE ctxt s ⇒
      TYPE ctxt (mk_vartype name) -/
theorem mk_vartype_thm :
    ∀ ctxt,
      ∀ name s,
          STATE ctxt s →
          TYPE ctxt (mk_vartype name) := by
  intros; simp [TYPE, mk_vartype, type_ok]

/- HOL4: !tyop args s z s'.
      (mk_type (tyop,args) s = (z,s')) /\
      STATE defs s /\
      EVERY (TYPE defs) args ==>
        (s' = s) /\
        ((tyop = «fun») /\ (LENGTH args = 2) ==> ?i. z = M_success i) /\
        !i. (z = M_success i) ==> TYPE defs i /\ (i = Tyapp tyop args) -/
theorem mk_type_thm :
    ∀ defs,
      ∀ tyop args s z s',
          (mk_type (tyop, args) s = (z, s')) ∧
          STATE defs s ∧
          EVERY (TYPE defs) args →
            (s' = s) ∧
            ((tyop = (mlit "fun")) ∧ (LENGTH args = 2) → ∃ i, z = M_success i) ∧
            ∀ i, (z = M_success i) → TYPE defs i ∧ (i = Tyapp tyop args) := by
  rintro defs tyop args s z s' ⟨he,hs,ha⟩
  cases hg : get_type_arity tyop s with
  | mk r t =>
    have hget := get_type_arity_thm tyop s r t hg
    have ht := hget.1
    subst t
    have hfun : MEM (mlit "fun",2) s.the_type_constants := by
      rw [hs.2.2.1]
      exact (CONTEXT_fun defs hs.2.1 2).mpr rfl
    cases r with
    | M_failure e =>
      simp only [mk_type,overloading_holKernel.instMonadM,st_ex_bind,«try»,otherwise,hg,raise_Fail] at he
      cases he
      refine ⟨rfl,?_,by simp⟩
      rintro ⟨rfl,_⟩
      exact False.elim (hget.2.2 e rfl 2 hfun)
    | M_success arity =>
      have hm := hget.2.1 arity rfl
      by_cases hk : arity = args.length
      · simp only [mk_type,overloading_holKernel.instMonadM,st_ex_bind,«try»,otherwise,hg,hk,if_true,st_ex_return] at he
        cases he
        refine ⟨rfl,fun _ => ⟨_,rfl⟩,?_⟩
        intro i hi; cases hi
        exact ⟨TYPE_Tyapp _ _ s defs ⟨by simpa [LENGTH,← hk] using hm,hs,ha⟩,rfl⟩
      · simp only [mk_type,overloading_holKernel.instMonadM,st_ex_bind,«try»,otherwise,hg,hk,if_false,raise_Fail] at he
        cases he
        refine ⟨rfl,?_,by simp⟩
        rintro ⟨rfl,hl⟩
        have har : arity = 2 := (CONTEXT_fun defs hs.2.1 arity).mp (by simpa [hs.2.2.1] using hm)
        exact False.elim (hk (har.trans hl.symm))

/- HOL4: !ty s z s'.
      STATE defs s /\
      (dest_type ty s = (z,s')) /\ TYPE defs ty ==> (s' = s) /\
      !i. (z = M_success i) ==> ?n tys. (ty = Tyapp n tys) /\ (i = (n,tys)) /\
                                     EVERY (TYPE defs) tys -/
theorem dest_type_thm :
    ∀ defs,
      ∀ ty s z s',
          STATE defs s ∧
          (dest_type ty s = (z, s')) ∧ TYPE defs ty → (s' = s) ∧
          ∀ i, (z = M_success i) → ∃ n tys, (ty = Tyapp n tys) ∧ (i = (n, tys)) ∧
                                         EVERY (TYPE defs) tys := by
  rintro defs ty s z s' ⟨_,he,ht⟩
  cases ty <;> simp only [overloading_holKernel.dest_type,
    overloading_holKernel.instMonadM,st_ex_return,raise_Fail] at he <;> cases he
  · simp
  · refine ⟨rfl,?_⟩
    intro i hi
    cases hi
    simp only [TYPE,type_ok] at ht
    exact ⟨_,_,rfl,rfl,ht.2⟩

/- HOL4: !ty s z s'.
      (dest_vartype ty s = (z,s')) ==> (s' = s) /\
      !i. (z = M_success i) ==> (ty = Tyvar i) -/
theorem dest_vartype_thm :
    ∀ ty s z s',
        (dest_vartype ty s = (z, s')) → (s' = s) ∧
        ∀ i, (z = M_success i) → (ty = Tyvar i) := by
  intro ty s z s' h
  cases ty <;> simp_all [overloading_holKernel.dest_vartype, overloading_holKernel.instMonadM,
    st_ex_return, raise_Fail] <;> grind

/- HOL4: !ty. is_type ty = ?s tys. ty = Tyapp s tys -/
theorem is_type_thm :
    ∀ ty, is_type ty = ∃ s tys, ty = Tyapp s tys := by
  intro ty; cases ty <;> simp [is_type]

/- HOL4: !ty. is_vartype ty = ?s. ty = Tyvar s -/
theorem is_vartype_thm :
    ∀ ty, is_vartype ty = ∃ s, ty = Tyvar s := by
  intro ty; cases ty <;> simp [is_vartype]

/- HOL4: !ty s. MEM s (holKernel$tyvars ty) = MEM s (holSyntax$tyvars ty) -/
theorem tyvars_thm :
    ∀ ty s, MEM s (overloading_holKernel.tyvars ty) = MEM s (overloading_holSyntax.tyvars ty) := by
  intros; rw [Aux.M15PartB.kernel_tyvars_eq]

/- HOL4: !i ty.
      (type_subst i ty = TYPE_SUBST i ty) /\
      (EVERY (\(x,y). TYPE s x /\ TYPE s y) i /\ TYPE s ty ==>
       TYPE s (type_subst i ty)) -/
theorem type_subst :
    ∀ s,
      ∀ i ty,
          (overloading_holKernel.type_subst i ty = TYPE_SUBST i ty) ∧
          (EVERY (fun (x, y) => TYPE s x ∧ TYPE s y) i ∧ TYPE s ty →
           TYPE s (overloading_holKernel.type_subst i ty)) := by
  intro s i ty
  have he : overloading_holKernel.type_subst i ty = TYPE_SUBST i ty := by
    fun_induction overloading_holKernel.type_subst i ty with
    | case2 n => simp only [TYPE_SUBST,rev_assocd_thm]
    | case1 n ts ih =>
      simp only [TYPE_SUBST,MAP]
      congr 1
      exact List.map_congr_left ih
  refine ⟨he,?_⟩
  rintro ⟨hi,ht⟩
  rw [he]
  apply type_ok_TYPE_SUBST _ _ _ ⟨ht,?_⟩
  rw [Aux.M15PartB.every_iff] at hi ⊢
  intro t hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact (hi p hp).1

/- HOL4: !ty1 ty2 s z s'.
      STATE defs s /\ EVERY (TYPE defs) [ty1;ty2] /\
      (mk_fun_ty ty1 ty2 s = (z,s')) ==> (s' = s) /\
      ?i. (z = M_success i) /\ (i = Tyapp «fun» [ty1;ty2]) /\ TYPE defs i -/
theorem mk_fun_ty_thm :
    ∀ defs,
      ∀ ty1 ty2 s z s',
          STATE defs s ∧ EVERY (TYPE defs) [ty1, ty2] ∧
          (mk_fun_ty ty1 ty2 s = (z, s')) → (s' = s) ∧
          ∃ i, (z = M_success i) ∧ (i = Tyapp (mlit "fun") [ty1, ty2]) ∧ TYPE defs i := by
  rintro defs ty1 ty2 s z s' ⟨hs,ht,he⟩
  obtain ⟨hstate,hsuc,hvalid⟩ := mk_type_thm defs (mlit "fun") [ty1,ty2] s z s' ⟨he,hs,ht⟩
  obtain ⟨i,hi⟩ := hsuc ⟨rfl,rfl⟩
  exact ⟨hstate,i,hi,(hvalid i hi).2,(hvalid i hi).1⟩

/- HOL4: !name s z s'.
      (get_const_type name s = (z,s')) ==> (s' = s) /\
      (!i. (z = M_success i) ==> MEM (name,i) s.the_term_constants) /\
      (!e. (z = M_failure e) ==> !i. ~(MEM (name,i) s.the_term_constants)) -/
theorem get_const_type_thm :
    ∀ name s z s',
        (get_const_type name s = (z, s')) → (s' = s) ∧
        (∀ i, (z = M_success i) → MEM (name, i) s.the_term_constants) ∧
        (∀ e, (z = M_failure e) → ∀ i, ¬(MEM (name, i) s.the_term_constants)) := by
  intro name s z s' h
  exact assoc_thm _ name z s s' (by simpa [get_const_type,overloading_holKernel.instMonadM,
    st_ex_bind,get_the_term_constants] using h)

/- HOL4: !defs tm. CONTEXT defs ∧ TERM defs tm ==>
    (term_type tm = typeof tm) /\
    TYPE defs (term_type tm) -/
theorem term_type_thm :
    ∀ defs tm, CONTEXT defs ∧ TERM defs tm →
      (term_type tm = typeof tm) ∧
      TYPE defs (term_type tm) := by
  rintro defs tm ⟨hc,ht⟩
  have he : ∀ t ty, has_type t ty → term_type t = ty := by
    intro t ty hh
    induction hh with
    | var => rfl
    | const => rfl
    | comb _ _ ih _ => simp [term_type,ih]
    | abs _ ih => simp [term_type,ih]
  obtain ⟨ty,hty⟩ := term_ok_welltyped _ _ ht
  have ht' := Aux.M15PartB.typed_typeof hty
  refine ⟨(he _ _ hty).trans ht'.symm,?_⟩
  rw [he _ _ hty,← ht']
  exact term_ok_type_ok _ _ ⟨CONTEXT_std_sig defs hc,ht⟩

end overloading_holKernelProof
namespace Aux.M15PartB
open HOL mlstring overloading_holSyntax overloading_holKernel ml_monadBase
open overloading_holSyntaxExtra holSyntaxCyclicity overloading_holKernelProof

theorem type_of_valid :
    ∀ defs s,
      ∀ tm, TERM defs tm ∧ STATE defs s →
           (type_of tm s = (M_success (term_type tm), s)) := by
  intro defs s tm
  fun_induction type_of tm <;> rintro ⟨ht,hs⟩
  case case1 => rfl
  case case2 => rfl
  case case3 f a ih =>
    obtain ⟨ty,hh⟩ := term_ok_welltyped _ _ ht
    cases hh with
    | comb hf ha =>
      have he := (term_type_thm defs f ⟨hs.2.1,ht.1⟩).1.trans (Aux.M15PartB.typed_typeof hf)
      simp [overloading_holKernel.instMonadM,st_ex_bind,ih ⟨ht.1,hs⟩,he,
        overloading_holKernel.dest_type,st_ex_return,term_type]
  case case4 n ty t ih =>
    have hp := (TERM_Abs defs n ty t).mp ht
    have hb := ih ⟨hp.2,hs⟩
    cases hg : mk_fun_ty ty (term_type t) s with
    | mk r u =>
      obtain ⟨hu,i,hi,he,hvalid⟩ := mk_fun_ty_thm defs ty (term_type t) s r u
        ⟨hs,⟨hp.1,(term_type_thm defs t ⟨hs.2.1,hp.2⟩).2,True.intro⟩,hg⟩
      subst u
      subst i
      subst r
      simpa [overloading_holKernel.instMonadM,st_ex_bind,hb,term_type] using hg
  all_goals
    obtain ⟨ty,hh⟩ := term_ok_welltyped _ _ ht
    cases hh <;> grind


end Aux.M15PartB
namespace overloading_holKernelProof
open HOL mlstring overloading_holSyntax overloading_holKernel ml_monadBase
open overloading_holSyntaxExtra holSyntaxCyclicity overloading_holKernelProof

/- HOL4: !tm refs ty refs'.
     STATE defs refs /\
     TERM defs tm /\
     (type_of tm refs = (M_success ty, refs'))
     ==>
     tm has_type ty /\
     (typeof tm = ty) -/
theorem type_of_has_type :
    ∀ defs,
      ∀ tm refs ty refs',
         STATE defs refs ∧
         TERM defs tm ∧
         (type_of tm refs = (M_success ty, refs')) →
         has_type tm ty ∧
         (typeof tm = ty) := by
  rintro defs tm refs ty refs' ⟨hs,ht,he⟩
  rw [Aux.M15PartB.type_of_valid defs refs tm ⟨ht,hs⟩] at he
  cases he
  obtain ⟨ty,h⟩ := term_ok_welltyped _ _ ht
  have he := (term_type_thm defs tm ⟨hs.2.1,ht⟩).1
  have hh := Aux.M15PartB.typed_typeof h
  exact ⟨by simpa [he,hh] using h,he.symm⟩

/- HOL4: !tm. TERM defs tm /\ STATE defs s ==>
       (type_of tm s = (M_success (term_type tm),s)) -/
theorem type_of_thm :
    ∀ defs s,
      ∀ tm, TERM defs tm ∧ STATE defs s →
           (type_of tm s = (M_success (term_type tm), s)) := by
  intro defs s tm
  exact Aux.M15PartB.type_of_valid defs s tm
/- HOL4: !env.
      STATE defs s /\ TERM defs tm1 /\ TERM defs tm2 /\
      EVERY (\(v1,v2). TERM defs v1 /\ TERM defs v2) env ==>
      (alphavars env tm1 tm2 = ALPHAVARS env (tm1, tm2)) -/
theorem alphavars_thm :
    ∀ defs s tm1 tm2,
      ∀ env,
          STATE defs s ∧ TERM defs tm1 ∧ TERM defs tm2 ∧
          EVERY (fun (v1, v2) => TERM defs v1 ∧ TERM defs v2) env →
          (alphavars env tm1 tm2 = holSyntaxLib.ALPHAVARS env (tm1, tm2)) := by
  intro defs s tm1 tm2 env h
  clear h
  induction env with
  | nil => rfl
  | cons p env ih =>
    rcases p with ⟨a,b⟩
    by_cases ha : a = tm1 <;> by_cases hb : b = tm2 <;>
      simp_all [alphavars,holSyntaxLib.ALPHAVARS,Prod.mk.injEq,eq_comm]

/- HOL4: !tm1 tm2 env.
      STATE defs s /\ TERM defs tm1 /\ TERM defs tm2 /\
      EVERY (\(v1,v2). TERM defs v1 /\ TERM defs v2) env ==>
      (raconv env tm1 tm2 = RACONV env (tm1, tm2)) -/
theorem raconv_thm :
    ∀ defs s,
      ∀ tm1 tm2 env,
          STATE defs s ∧ TERM defs tm1 ∧ TERM defs tm2 ∧
          EVERY (fun (v1, v2) => TERM defs v1 ∧ TERM defs v2) env →
          (raconv env tm1 tm2 = RACONV env (tm1, tm2)) := by
  intro defs s tm1
  induction tm1 with
  | Var n ty =>
    rintro tm2 env ⟨hs,ht1,ht2,he⟩
    cases tm2 <;> apply propext <;> constructor
    all_goals intro h
    all_goals first
      | exact .var ((alphavars_thm defs s _ _ env ⟨hs,ht1,ht2,he⟩) ▸ h)
      | cases h with
        | var h => simpa only [raconv,alphavars_thm defs s _ _ env ⟨hs,ht1,ht2,he⟩] using h
      | cases h
  | Const n ty =>
    rintro tm2 env ⟨hs,ht1,ht2,he⟩
    cases tm2 <;> apply propext <;> constructor
    all_goals intro h
    all_goals first | cases h; exact .const | cases h; rfl | cases h
  | Comb f a ihf iha =>
    rintro tm2 env ⟨hs,ht1,ht2,he⟩
    cases tm2 <;> apply propext <;> constructor
    all_goals intro h
    all_goals first
      | exact .comb ((ihf _ _ ⟨hs,ht1.1,ht2.1,he⟩) ▸ h.1)
          ((iha _ _ ⟨hs,ht1.2.1,ht2.2.1,he⟩) ▸ h.2)
      | cases h with
        | comb hf ha => exact ⟨(ihf _ _ ⟨hs,ht1.1,ht2.1,he⟩) ▸ hf,
            (iha _ _ ⟨hs,ht1.2.1,ht2.2.1,he⟩) ▸ ha⟩
      | cases h
  | Abs v b ihv ihb =>
    rintro tm2 env ⟨hs,ht1,ht2,he⟩
    obtain ⟨n,ty,rfl,hty,hb⟩ := ht1
    cases tm2 with
    | Var => apply propext; constructor <;> intro h <;> cases h
    | Const => apply propext; constructor <;> intro h <;> cases h
    | Comb => apply propext; constructor <;> intro h <;> cases h
    | Abs v2 b2 =>
      obtain ⟨m,u,rfl,hu,hb2⟩ := ht2
      have hi := ihb b2 ((Var n ty,Var m u)::env) ⟨hs,hb,hb2,⟨⟨hty,hu⟩,he⟩⟩
      apply propext
      constructor
      · rintro ⟨ht,hb'⟩
        exact .abs ht (hi ▸ hb')
      · intro h
        cases h with
        | abs ht hb' => exact ⟨ht,hi.symm ▸ hb'⟩

/- HOL4: !tm1 tm2 env.
      STATE defs s /\ TERM defs tm1 /\ TERM defs tm2 ==>
      (aconv tm1 tm2 = ACONV tm1 tm2) -/
theorem aconv_thm {α : Type} :
    ∀ defs s,
      ∀ tm1 tm2 (env : α),
          STATE defs s ∧ TERM defs tm1 ∧ TERM defs tm2 →
          (aconv tm1 tm2 = ACONV tm1 tm2) := by
  rintro defs s tm1 tm2 env ⟨hs,h1,h2⟩
  exact raconv_thm defs s tm1 tm2 [] ⟨hs,h1,h2,True.intro⟩

/- HOL4: (is_var tm = ?n ty. tm = Var n ty) /\
    (is_const tm = ?n ty. tm = Const n ty) /\
    (is_abs tm = ?v x. tm = Abs v x) /\
    (is_comb tm = ?x y. tm = Comb x y) -/
theorem is_term_thm :
    ∀ tm,
      (is_var tm = ∃ n ty, tm = Var n ty) ∧
        (is_const tm = ∃ n ty, tm = Const n ty) ∧
        (is_abs tm = ∃ v x, tm = Abs v x) ∧
        (is_comb tm = ∃ x y, tm = Comb x y) := by
  intro tm; cases tm <;> simp [is_var, is_const, is_abs, is_comb]

/- HOL4: STATE defs s /\ TYPE defs ty ==> TERM defs (mk_var(v,ty)) -/
theorem mk_var_thm :
    ∀ defs s ty v, STATE defs s ∧ TYPE defs ty → TERM defs (mk_var (v, ty)) := by
  rintro defs s ty v ⟨_,h⟩; exact h

/- HOL4: !res.
      (mk_abs(bvar,bod) s = (res,s1)) /\
      TERM defs bvar /\
      TERM defs bod ==>
      (s1 = s) /\ !t. (res = M_success t) ==> TERM defs t /\ (t = Abs bvar bod) -/
theorem mk_abs_thm :
    ∀ bvar bod s s1 defs,
      ∀ res,
          (mk_abs (bvar, bod) s = (res, s1)) ∧
          TERM defs bvar ∧
          TERM defs bod →
          (s1 = s) ∧ ∀ t, (res = M_success t) → TERM defs t ∧ (t = Abs bvar bod) := by
  rintro bvar bod s s1 defs res ⟨he,hv,hb⟩
  cases bvar <;> simp only [mk_abs,is_var,if_true,if_false,
    overloading_holKernel.instMonadM,st_ex_return,raise_Fail] at he <;> cases he
  all_goals try (simp; done)
  refine ⟨rfl,?_⟩
  intro t ht; cases ht
  exact ⟨(TERM_Abs _ _ _ _).mpr ⟨hv,hb⟩,rfl⟩

/- HOL4: (mk_comb(f,a)s = (res,s1)) /\
  TERM defs f /\
  TERM defs a /\
  STATE defs s ==>
    (s1 = s) /\
    (!t. (res = M_failure t) ==> !ty. term_type f <> Fun (term_type a) ty) /\
    !t. (res = M_success t) ==> TERM defs t /\ (t = Comb f a) -/
theorem mk_comb_thm :
    ∀ f a s res s1 defs,
      (mk_comb (f, a) s = (res, s1)) ∧
      TERM defs f ∧
      TERM defs a ∧
      STATE defs s →
        (s1 = s) ∧
        (∀ t, (res = M_failure t) → ∀ ty, term_type f ≠ Fun (term_type a) ty) ∧
        ∀ t, (res = M_success t) → TERM defs t ∧ (t = Comb f a) := by
  rintro f a s res s1 defs ⟨he,hf,ha,hs⟩
  have htf := type_of_thm defs s f ⟨hf,hs⟩
  have hta := type_of_thm defs s a ⟨ha,hs⟩
  have hft := (type_of_has_type defs f s _ s ⟨hs,hf,htf⟩).1
  have hat := (type_of_has_type defs a s _ s ⟨hs,ha,hta⟩).1
  simp only [mk_comb,overloading_holKernel.instMonadM,st_ex_bind,htf,hta] at he
  generalize hty : term_type f = tf at he hft
  split at he
  · rename_i n dom cod
    split at he
    · rename_i hok
      simp only [st_ex_return] at he
      cases he
      refine ⟨rfl,by simp,?_⟩
      intro t h; cases h
      refine ⟨⟨hf,ha,cod,has_type.comb ?_ hat⟩,rfl⟩
      simpa [hok.1,hok.2] using hft
    · rename_i hn
      simp only [raise_Fail] at he
      cases he
      refine ⟨rfl,?_,by simp⟩
      intro t _ ty heq
      apply hn
      simp only [Fun,type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at heq
      exact ⟨heq.1,heq.2.1.symm⟩
  · rename_i hnomatch
    simp only [raise_Fail] at he
    cases he
    refine ⟨rfl,?_,by simp⟩
    intro t _ ty heq
    exact hnomatch (mlit "fun") (term_type a) ty heq

/- HOL4: TERM defs v /\ STATE defs s ==>
    (dest_var v s = (res,s')) ==>
    (s' = s) /\ !n ty. (res = M_success (n,ty)) ==> TYPE defs ty -/
theorem dest_var_thm :
    ∀ defs v s res s',
      TERM defs v ∧ STATE defs s →
        (dest_var v s = (res, s')) →
        (s' = s) ∧ ∀ n ty, (res = M_success (n, ty)) → TYPE defs ty := by
  intro defs v s res s' ht he
  cases v <;> simp only [overloading_holKernel.dest_var, overloading_holKernel.instMonadM,
    st_ex_return, raise_Fail] at he <;> cases he
  all_goals refine ⟨rfl, ?_⟩; intro n ty h; cases h
  exact ht.1

/- HOL4: TERM defs v /\ STATE defs s ==>
    (dest_const v s = (res,s')) ==>
    (s' = s) /\ !n ty. (res = M_success (n,ty)) ==> TYPE defs ty -/
theorem dest_const_thm :
    ∀ defs v s res s',
      TERM defs v ∧ STATE defs s →
        (dest_const v s = (res, s')) →
        (s' = s) ∧ ∀ n ty, (res = M_success (n, ty)) → TYPE defs ty := by
  intro defs v s res s' ht he
  cases v <;> simp only [overloading_holKernel.dest_const, overloading_holKernel.instMonadM,
    st_ex_return, raise_Fail] at he <;> cases he
  all_goals refine ⟨rfl, ?_⟩; intro n ty h; cases h
  obtain ⟨_,_,h,_⟩ := ht.1
  exact h

/- HOL4: (dest_comb v s = (res,s')) ==>
   TERM defs v /\ STATE defs s ==>
    (s' = s) /\ !x y. (res = M_success (x,y)) ==> TERM defs x /\ TERM defs y -/
theorem dest_comb_thm :
    ∀ v s res s' defs,
      (dest_comb v s = (res, s')) →
       TERM defs v ∧ STATE defs s →
        (s' = s) ∧ ∀ x y, (res = M_success (x, y)) → TERM defs x ∧ TERM defs y := by
  intro v s res s' defs he ht
  cases v <;> simp only [overloading_holKernel.dest_comb, overloading_holKernel.instMonadM,
    st_ex_return, raise_Fail] at he <;> cases he
  all_goals refine ⟨rfl, ?_⟩; intro x y h; cases h
  exact ⟨ht.1.1,ht.1.2.1⟩

/- HOL4: TERM defs v /\ STATE defs s ==>
    (dest_abs v s = (res,s')) ==>
    (s' = s) /\ !x y. (res = M_success (x,y)) ==> TERM defs x /\ TERM defs y -/
theorem dest_abs_thm :
    ∀ defs v s res s',
      TERM defs v ∧ STATE defs s →
        (dest_abs v s = (res, s')) →
        (s' = s) ∧ ∀ x y, (res = M_success (x, y)) → TERM defs x ∧ TERM defs y := by
  intro defs v s res s' ht he
  cases v <;> simp only [overloading_holKernel.dest_abs, overloading_holKernel.instMonadM,
    st_ex_return, raise_Fail] at he <;> cases he
  all_goals refine ⟨rfl, ?_⟩; intro x y h; cases h
  obtain ⟨n,ty,he,hn,hb⟩ := ht.1
  cases he
  exact ⟨hn,hb⟩

/- HOL4: TERM defs v /\ STATE defs s ==>
    (rator v s = (res,s')) ==>
    (s' = s) /\ !x. (res = M_success x) ==> TERM defs x -/
theorem rator_thm :
    ∀ defs v s res s',
      TERM defs v ∧ STATE defs s →
        (rator v s = (res, s')) →
        (s' = s) ∧ ∀ x, (res = M_success x) → TERM defs x := by
  rintro defs v s res s' ⟨ht,_⟩ he
  cases v <;> simp only [rator,overloading_holKernel.instMonadM,
    st_ex_return,raise_Fail] at he <;> cases he
  all_goals try (simp; done)
  refine ⟨rfl,?_⟩
  intro x hx; cases hx
  exact ht.1

/- HOL4: TERM defs v /\ STATE defs s ==>
    (rand v s = (res,s')) ==>
    (s' = s) /\ !x. (res = M_success x) ==> TERM defs x -/
theorem rand_thm :
    ∀ defs v s res s',
      TERM defs v ∧ STATE defs s →
        (rand v s = (res, s')) →
        (s' = s) ∧ ∀ x, (res = M_success x) → TERM defs x := by
  rintro defs v s res s' ⟨ht,_⟩ he
  cases v <;> simp only [rand,overloading_holKernel.instMonadM,
    st_ex_return,raise_Fail] at he <;> cases he
  all_goals try (simp; done)
  refine ⟨rfl,?_⟩
  intro x hx; cases hx
  exact ht.2.1

/- HOL4: type_subst i Bool = Bool -/
theorem type_subst_bool :
    ∀ i,
      overloading_holKernel.type_subst i overloading_holSyntax.Bool = overloading_holSyntax.Bool := by
  intro i; simp [overloading_holKernel.type_subst]

/- HOL4: type_subst i (Fun ty1 ty2) = Fun (type_subst i ty1) (type_subst i ty2) -/
theorem type_subst_fun :
    ∀ i ty1 ty2,
      overloading_holKernel.type_subst i (Fun ty1 ty2) = Fun (overloading_holKernel.type_subst i ty1) (overloading_holKernel.type_subst i ty2) := by
  intros; simp [overloading_holKernel.type_subst]

/- HOL4: STATE defs r /\ MEM (name,a) r.the_term_constants ==>
    TERM defs (Const name a) -/
theorem TERM_Const :
    ∀ defs r name a,
      STATE defs r ∧ MEM (name, a) r.the_term_constants →
        TERM defs (Const name a) := by
  rintro defs r name a ⟨hs,hm⟩
  refine ⟨a,?_,?_,is_instance_refl a⟩
  · rw [Aux.M15PartB.lookup_alist]
    apply (Aux.M15PartB.alookup_mem _ _ _ (CONTEXT_ALL_DISTINCT defs hs.2.1).2).mpr
    simpa [← hs.2.2.2.1] using hm
  · exact (Aux.M15PartB.every_iff _ _).mp (the_term_constants_TYPE defs r hs) (name,a) hm

/- HOL4: EVERY (\(x,y). TYPE defs x /\ TYPE defs y) theta /\
    TERM defs (Const name a) ==> TERM defs (Const name (type_subst theta a)) -/
theorem TERM_Const_type_subst :
    ∀ defs theta name a,
      EVERY (fun (x, y) => TYPE defs x ∧ TYPE defs y) theta ∧
        TERM defs (Const name a) → TERM defs (Const name (overloading_holKernel.type_subst theta a)) := by
  rintro defs theta name a ⟨hi,base,hl,ht,i,he⟩
  refine ⟨base,hl,(type_subst defs theta a).2 ⟨hi,ht⟩,?_,?_⟩
  · exact MAP (Prod.map (TYPE_SUBST theta) id) i ++ theta
  · rw [(type_subst defs theta a).1,he]
    exact TYPE_SUBST_compose i base theta

/- HOL4: !name theta s z s'.
      (mk_const (name,theta) s = (z,s')) /\
      STATE defs s /\
      EVERY (\(x,y). TYPE defs x /\ TYPE defs y) theta ==>
        (s' = s) /\
        !i. (z = M_success i) ==> TERM defs i -/
theorem mk_const_thm :
    ∀ defs,
      ∀ name theta s z s',
          (mk_const (name, theta) s = (z, s')) ∧
          STATE defs s ∧
          EVERY (fun (x, y) => TYPE defs x ∧ TYPE defs y) theta →
            (s' = s) ∧
            ∀ i, (z = M_success i) → TERM defs i := by
  rintro defs name theta s z s' ⟨he,hs,hi⟩
  cases hg : get_const_type name s with
  | mk r t =>
    have hh := get_const_type_thm name s r t hg
    have ht := hh.1
    subst t
    simp only [mk_const,overloading_holKernel.instMonadM,st_ex_bind,«try»,otherwise,hg] at he
    cases r with
    | M_failure e =>
      simp only [raise_Fail,st_ex_bind] at he
      cases he
      exact ⟨rfl,by simp⟩
    | M_success ty =>
      simp only [st_ex_return] at he
      cases he
      refine ⟨rfl,?_⟩
      intro i he; cases he
      exact TERM_Const_type_subst defs theta name ty
        ⟨hi,TERM_Const defs s name ty ⟨hs,hh.2.1 ty rfl⟩⟩

/- HOL4: STATE defs s ==>
    (get_const_type «=» s = (M_success (Fun aty (Fun aty Bool)),s)) -/
theorem get_const_type_Equal :
    ∀ defs s,
      STATE defs s →
        (get_const_type (mlit "=") s = (M_success (Fun aty (Fun aty overloading_holSyntax.Bool)), s)) := by
  intro defs s hs
  have he := (CONTEXT_std_sig defs hs.2.1).2.2
  change FLOOKUP (alist_to_fmap (const_list defs)) (mlit "=") = _ at he
  rw [Aux.M15PartB.lookup_alist,← hs.2.2.2.1] at he
  simpa [get_const_type,overloading_holKernel.instMonadM,st_ex_bind,get_the_term_constants]
    using Aux.M15PartB.assoc_lookup _ _ _ he s

/- HOL4: STATE defs s ==>
    (mk_const («=»,[]) s =
     (M_success (Const «=» (Fun aty (Fun aty Bool))),s)) -/
theorem mk_const_eq :
    ∀ defs s,
      STATE defs s →
        (mk_const ((mlit "="), []) s =
         (M_success (Const (mlit "=") (Fun aty (Fun aty overloading_holSyntax.Bool))), s)) := by
  intro defs s hs
  simp [mk_const,«try»,otherwise,overloading_holKernel.instMonadM,st_ex_bind,
    get_const_type_Equal defs s hs,st_ex_return,type_subst_EMPTY]

/- HOL4: inst [(term_type x,aty)] (Const «=» (Fun aty (Fun aty Bool))) s =
    st_ex_return
        (Const «=»
           (Fun (term_type x) (Fun (term_type x) Bool))) s -/
theorem mk_eq_lemma :
    ∀ x s,
      inst [(term_type x, aty)] (Const (mlit "=") (Fun aty (Fun aty overloading_holSyntax.Bool))) s =
        st_ex_return
            (Const (mlit "=")
               (Fun (term_type x) (Fun (term_type x) overloading_holSyntax.Bool))) s := by
  intros
  simp [inst,inst_aux,overloading_holKernel.type_subst,rev_assocd,aty,
    overloading_holSyntax.Bool,Fun,MAP,overloading_holKernel.instMonadM,st_ex_return]

/- HOL4: (mk_eq(x,y)s = (res,s')) ==>
  TERM defs x /\ TERM defs y /\ STATE defs s ==>
    (s' = s) /\
    (!t. (res = M_failure t) ==> ((term_type x) <> (term_type y))) /\
    !t. (res = M_success t) ==>
    (t = Comb (Comb (Const «=» (Fun (term_type x)
                               (Fun (term_type x) Bool))) x) y) /\
    TERM defs t -/
theorem mk_eq_thm :
    ∀ x y s res s' defs,
      (mk_eq (x, y) s = (res, s')) →
      TERM defs x ∧ TERM defs y ∧ STATE defs s →
        (s' = s) ∧
        (∀ t, (res = M_failure t) → ((term_type x) ≠ (term_type y))) ∧
        ∀ t, (res = M_success t) →
        (t = Comb (Comb (Const (mlit "=") (Fun (term_type x)
                                   (Fun (term_type x) overloading_holSyntax.Bool))) x) y) ∧
        TERM defs t := by
  intro x y s res s' defs he
  rintro ⟨hx,hy,hs⟩
  have htx := type_of_thm defs s x ⟨hx,hs⟩
  have hty := type_of_thm defs s y ⟨hy,hs⟩
  simp only [mk_eq,overloading_holKernel.instMonadM,st_ex_bind,«try»,otherwise,
    htx,mk_const_eq defs s hs,mk_eq_lemma] at he
  simp only [st_ex_return,st_ex_bind,mk_comb,overloading_holKernel.instMonadM,
    type_of,st_ex_return,st_ex_bind,htx,hty,Fun,overloading_holKernel.dest_type] at he
  by_cases hxy : term_type y = term_type x
  · simp [st_ex_return,st_ex_bind,type_of,overloading_holKernel.instMonadM,
      hty,overloading_holKernel.dest_type,Fun,hxy] at he
    obtain ⟨hr,hstate⟩ := he
    subst s'
    subst res
    refine ⟨rfl,by simp,?_⟩
    intro t ht; cases ht
    refine ⟨rfl,?_⟩
    have heq : TERM defs (equation x y) := by
      apply (term_ok_equation _ _ _ (CONTEXT_std_sig defs hs.2.1)).mpr
      refine ⟨hx,hy,?_⟩
      rw [← (term_type_thm defs x ⟨hs.2.1,hx⟩).1,
        ← (term_type_thm defs y ⟨hs.2.1,hy⟩).1]
      exact hxy
    simpa [equation,overloading_holSyntax.Equal,(term_type_thm defs x ⟨hs.2.1,hx⟩).1] using heq
  · simp [st_ex_return,st_ex_bind,type_of,overloading_holKernel.instMonadM,
      hty,overloading_holKernel.dest_type,Fun,hxy,raise_Fail] at he
    obtain ⟨hr,hstate⟩ := he
    subst s'
    subst res
    exact ⟨rfl,fun _ _ h => hxy h.symm,by simp⟩

end overloading_holKernelProof
namespace Aux.M15PartB
open HOL mlstring overloading_holSyntax overloading_holKernel ml_monadBase
open overloading_holSyntaxExtra overloading_holKernelProof

theorem bool_ty_result (defs : List update) (s : hol_refs) (hs : STATE defs s) :
    bool_ty s = (M_success overloading_holSyntax.Bool,s) := by
  have hl := (CONTEXT_std_sig defs hs.2.1).2.1
  change FLOOKUP (alist_to_fmap (type_list defs)) (mlit "bool") = some 0 at hl
  rw [lookup_alist,← hs.2.2.1] at hl
  have ha := assoc_lookup _ _ _ hl s
  simp [bool_ty,mk_type,get_type_arity,get_the_type_constants,
    overloading_holKernel.instMonadM,st_ex_bind,«try»,otherwise,ha,LENGTH,
    st_ex_return,overloading_holSyntax.Bool]

theorem mk_eq_result (defs : List update) (x y : term) (s : hol_refs)
    (hx : TERM defs x) (hy : TERM defs y) (hs : STATE defs s)
    (he : term_type x = term_type y) :
    mk_eq (x,y) s = (M_success (equation x y),s) := by
  cases h : mk_eq (x,y) s with
  | mk r t =>
    obtain ⟨ht,hfail,hsuc⟩ := mk_eq_thm x y s r t defs h ⟨hx,hy,hs⟩
    subst t
    cases r with
    | M_failure e => exact False.elim (hfail e rfl he)
    | M_success z =>
      obtain ⟨rfl,_⟩ := hsuc z rfl
      simp only [equation,overloading_holSyntax.Equal,
        (term_type_thm defs x ⟨hs.2.1,hx⟩).1]

end Aux.M15PartB
namespace overloading_holKernelProof
open HOL mlstring overloading_holSyntax overloading_holKernel ml_monadBase
open overloading_holSyntaxExtra holSyntaxCyclicity

/- HOL4: STATE defs s /\ TERM defs (Comb (Const «=» ty) x) ==>
    (Fun (typeof x) (Fun (typeof x) Bool) = ty) -/
theorem TERM_Eq_x :
    ∀ defs s ty x,
      STATE defs s ∧ TERM defs (Comb (Const (mlit "=") ty) x) →
        (Fun (typeof x) (Fun (typeof x) overloading_holSyntax.Bool) = ty) := by
  rintro defs s ty x ⟨hs,hc,hx,rt,hh⟩
  obtain ⟨base,hl,_,i,he⟩ := hc
  have hb := Option.some.inj (hl.symm.trans (CONTEXT_std_sig defs hs.2.1).2.2)
  subst base
  have he' : ty = Fun (TYPE_SUBST i (Tyvar (mlit "A")))
      (Fun (TYPE_SUBST i (Tyvar (mlit "A"))) overloading_holSyntax.Bool) := by
    simpa [TYPE_SUBST,Fun,overloading_holSyntax.Bool,MAP] using he
  cases hh with
  | comb hf ha =>
    have hf' := Aux.M15PartB.typed_typeof hf
    have ha' := Aux.M15PartB.typed_typeof ha
    simp only [typeof,he',Fun,type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at hf'
    simp_all

/- HOL4: CONTEXT defs ⇒
    (TERM defs (Comb f a) <=>
     TERM defs f /\ TERM defs a /\
     ?ty. term_type f = Fun (term_type a) ty) -/
theorem TERM_Comb :
    ∀ defs f a,
      CONTEXT defs →
        (TERM defs (Comb f a) ↔
         TERM defs f ∧ TERM defs a ∧
         ∃ ty, term_type f = Fun (term_type a) ty) := by
  intro defs f a hc
  constructor
  · rintro ⟨hf,ha,ty,ht⟩
    cases ht with
    | comb htf hta =>
      refine ⟨hf,ha,ty,?_⟩
      rw [(term_type_thm defs f ⟨hc,hf⟩).1,
        (term_type_thm defs a ⟨hc,ha⟩).1,
        Aux.M15PartB.typed_typeof htf,Aux.M15PartB.typed_typeof hta]
  · rintro ⟨hf,ha,ty,he⟩
    obtain ⟨tf,htf⟩ := term_ok_welltyped _ _ hf
    obtain ⟨ta,hta⟩ := term_ok_welltyped _ _ ha
    have ef := (term_type_thm defs f ⟨hc,hf⟩).1.trans (Aux.M15PartB.typed_typeof htf)
    have ea := (term_type_thm defs a ⟨hc,ha⟩).1.trans (Aux.M15PartB.typed_typeof hta)
    rw [ef,ea] at he
    exact ⟨hf,ha,ty,has_type.comb (he ▸ htf) hta⟩

/- HOL4: ([x;y] = MAP f l) ⇔ (MAP f l = [x;y]) -/
theorem MAP_EQ_2_SYM {α β : Type} :
    ∀ (f : α → β) x y l, ([x, y] = MAP f l) ↔ (MAP f l = [x, y]) := by
  intros; exact eq_comm

/- HOL4: STATE defs s ∧ TERM defs (Const «=» ty) ==> ?a. ty = Fun a (Fun a Bool) -/
theorem Equal_type :
    ∀ defs s ty,
      STATE defs s ∧ TERM defs (Const (mlit "=") ty) → ∃ a, ty = Fun a (Fun a overloading_holSyntax.Bool) := by
  rintro defs s ty ⟨hs,base,hl,_,i,he⟩
  have hstd := (CONTEXT_std_sig defs hs.2.1).2.2
  have hb := Option.some.inj (hl.symm.trans hstd)
  subst base
  refine ⟨TYPE_SUBST i (Tyvar (mlit "A")),?_⟩
  simpa [TYPE_SUBST,Fun,overloading_holSyntax.Bool,MAP] using he

/- HOL4: STATE defs s ∧ TERM defs (Comb (Const «=» (Fun a' (Fun a' Bool))) ll) ==>
    (typeof ll = a') -/
theorem Equal_type_IMP :
    ∀ defs s a' ll,
      STATE defs s ∧ TERM defs (Comb (Const (mlit "=") (Fun a' (Fun a' overloading_holSyntax.Bool))) ll) →
        (typeof ll = a') := by
  rintro defs s a' ll ⟨_,_,_,ty,ht⟩
  cases ht with
  | comb hf ha =>
    have he := Aux.M15PartB.typed_typeof hf
    simp only [typeof,Fun,type.Tyapp.injEq,List.cons.injEq,List.nil_append,
      and_true,true_and] at he
    have ht := Aux.M15PartB.typed_typeof ha
    simp_all

/- HOL4: (dest_eq tm s = (res, s')) /\
  TERM defs tm /\
  STATE defs s ==>
    (s' = s) /\ !t1 t2. (res = M_success (t1,t2)) ==> TERM defs t1 /\ TERM defs t2 /\
    (tm = Comb (Comb (Equal (typeof t1)) t1) t2) -/
theorem dest_eq_thm :
    ∀ tm s res s' defs,
      (dest_eq tm s = (res, s')) ∧
      TERM defs tm ∧
      STATE defs s →
        (s' = s) ∧ ∀ t1 t2, (res = M_success (t1, t2)) → TERM defs t1 ∧ TERM defs t2 ∧
        (tm = Comb (Comb (overloading_holSyntax.Equal (typeof t1)) t1) t2) := by
  intro tm s res s' defs
  fun_cases dest_eq tm <;> rintro ⟨he,ht,hs⟩
  all_goals try simp only [dest_eq] at he
  all_goals try split at he
  all_goals simp only [overloading_holKernel.instMonadM,raise_Fail,st_ex_return] at he
  all_goals cases he
  all_goals try (solve | constructor <;> simp)
  refine ⟨rfl,?_⟩
  intro t1 t2 he
  cases he
  refine ⟨ht.1.2.1,ht.2.1,?_⟩
  have hty := TERM_Eq_x defs s _ _ ⟨hs,ht.1⟩
  simp_all [overloading_holSyntax.Equal]

/- HOL4: !y. TERM defs y /\ TYPE defs ty /\ STATE defs s /\
        VFREE_IN (Var name ty) y ==>
        vfree_in (Var name ty) y -/
theorem VFREE_IN_IMP :
    ∀ defs ty s name,
      ∀ y, TERM defs y ∧ TYPE defs ty ∧ STATE defs s ∧
            VFREE_IN (Var name ty) y →
            vfree_in (Var name ty) y := by
  rintro defs ty s name y ⟨_,_,_,h⟩
  exact (overloading_holSyntaxExtra.vfree_in_thm name ty y).mp h

/- HOL4: (@f. !s s'. f (s',s) <=> s <> t) = (\(z,y). y <> t) -/
theorem SELECT_LEMMA {α β : Type} :
    ∀ (t : β),
      SELECT (fun f : α × β → Prop => ∀ s s', f (s', s) ↔ s ≠ t) = (fun (_, y) => y ≠ t) := by
  intro t
  have h := Classical.epsilon_spec (⟨(fun p : α × β => p.2 ≠ t), by intros; rfl⟩ :
    ∃ f : α × β → Prop, ∀ s s', f (s',s) ↔ s ≠ t)
  funext p
  exact propext (h p.2 p.1)

/- HOL4: (@f.
       !s s''.
         f (s'',s) <=>
         VFREE_IN (Var s' ty) s'' /\ VFREE_IN s tm') =
    (\(x,y). VFREE_IN (Var s' ty) x /\ VFREE_IN y tm') -/
theorem SELECT_LEMMA2 :
    ∀ s' ty tm',
      SELECT (fun f : term × term → Prop =>
        ∀ s s'', f (s'', s) ↔ VFREE_IN (Var s' ty) s'' ∧ VFREE_IN s tm') =
        (fun (x, y) => VFREE_IN (Var s' ty) x ∧ VFREE_IN y tm') := by
  intro s' ty tm'
  have h := Classical.epsilon_spec (⟨(fun p : term × term =>
    VFREE_IN (Var s' ty) p.1 ∧ VFREE_IN p.2 tm'), by intros; rfl⟩ :
    ∃ f : term × term → Prop, ∀ s s'', f (s'',s) ↔
      VFREE_IN (Var s' ty) s'' ∧ VFREE_IN s tm')
  funext p
  exact propext (h p.2 p.1)

/- HOL4: !x. is_var x = ?v ty. x = Var v ty -/
theorem is_var_thm :
    ∀ x, is_var x = ∃ v ty, x = Var v ty := by
  intro x; cases x <;> simp [is_var]

/- HOL4: (!tm. holSyntax$VSUBST [] tm = tm) -/
theorem VSUBST_EMPTY :
    (∀ tm, overloading_holSyntax.VSUBST [] tm = tm) := by
  exact overloading_holSyntaxExtra.VSUBST_NIL

/- HOL4: !x. VFREE_IN (Var name oty) x /\ TERM defs x ==>
        ?ty. (oty = ty) /\ TYPE defs ty -/
theorem VFREE_IN_TYPE :
    ∀ name oty defs,
      ∀ x, VFREE_IN (Var name oty) x ∧ TERM defs x →
            ∃ ty, (oty = ty) ∧ TYPE defs ty := by
  rintro name oty defs x ⟨hf,ht⟩
  exact ⟨oty,rfl,term_ok_VFREE_IN _ _ _ ⟨hf,ht⟩⟩

/- HOL4: VFREE_IN (Var name oty) h0 /\ TERM defs h0 /\ STATE defs s ==>
    ?ty1. MEM (Var name ty1) (frees h0) /\ (oty = ty1) /\ TYPE defs ty1 -/
theorem VFREE_IN_IMP_MEM :
    ∀ name oty h0 defs s,
      VFREE_IN (Var name oty) h0 ∧ TERM defs h0 ∧ STATE defs s →
        ∃ ty1, MEM (Var name ty1) (frees h0) ∧ (oty = ty1) ∧ TYPE defs ty1 := by
  rintro name oty h0 defs s ⟨hf,ht,_⟩
  refine ⟨oty,?_,rfl,term_ok_VFREE_IN _ _ _ ⟨hf,ht⟩⟩
  exact overloading_holKernel.vfree_in_IMP oty h0 h0 name ((overloading_holSyntaxExtra.vfree_in_thm name oty h0).mp hf)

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
end overloading_holKernelProof

namespace Aux.M15PartB
open HOL mlstring overloading_holSyntax overloading_holSyntaxExtra
  overloading_holKernel overloading_holKernelProof

theorem exists_mem_iff {α : Type} (p : α → Prop) (xs : List α) :
    EXISTS p xs ↔ ∃ x ∈ xs, p x := by
  induction xs with
  | nil => simp [EXISTS]
  | cons x xs ih => simp [EXISTS,ih]

theorem filtered_keys (i : List (term × term)) (v : term)
    (h : ∀ p ∈ i, is_var p.2) :
    ∀ p ∈ FILTER (fun p => p.2 ≠ v) i, is_var p.2 := by
  induction i with
  | nil => simp [FILTER]
  | cons p i ih =>
    by_cases hp : p.2 ≠ v <;> simp only [FILTER,if_pos hp,if_neg hp]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h q List.mem_cons_self
      · exact ih (fun q hq => h q (List.mem_cons_of_mem p hq)) q hq
    · exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

theorem vsubst_aux_eq : ∀ defs tm, TERM defs tm →
    ∀ i, (∀ p ∈ i, is_var p.2) → vsubst_aux i tm = VSUBST i tm := by
  intro defs tm
  induction tm with
  | Var n ty => intros; simp only [vsubst_aux,VSUBST,rev_assocd_thm]
  | Const => intros; rfl
  | Comb a b iha ihb =>
    intro ht i hi
    simp only [vsubst_aux,VSUBST,iha ht.1 i hi,ihb ht.2.1 i hi]
  | Abs v b ihv ihb =>
    intro ht i hi
    obtain ⟨n,ty,hv,hty,hb⟩ := ht
    subst v
    let j := FILTER (fun p : term × term => p.2 ≠ Var n ty) i
    have hj : ∀ p ∈ j, is_var p.2 := filtered_keys i _ hi
    by_cases he : j = []
    · have he' : FILTER (fun p : term × term => p.2 ≠ Var n ty) i = [] := he
      simp only [vsubst_aux,is_var,not_true_eq_false,if_false,he',if_true]
      have hs : VSUBST i (Abs (Var n ty) b) = Abs (Var n ty) b := by
        rw [(VSUBST_thm).2.2.2]
        change (if EXISTS _ j then _ else _) = _
        simp [he,he',EXISTS,VSUBST_EMPTY]
      exact hs.symm
    · have hc : EXISTS (fun p : term × term => vfree_in (Var n ty) p.1 ∧ vfree_in p.2 b) j =
          EXISTS (fun p : term × term => VFREE_IN (Var n ty) p.1 ∧ VFREE_IN p.2 b) j := by
        apply propext
        simp only [exists_mem_iff]
        apply exists_congr
        intro p
        constructor
        · rintro ⟨hm,h1,h2⟩
          have hp := hj p hm
          cases hkey : p.2 <;> simp only [hkey,is_var] at hp <;> try contradiction
          rename_i x u
          exact ⟨hm,(vfree_in_thm _ _ _).mpr h1,
            (vfree_in_thm x u b).mpr (by simpa [hkey] using h2)⟩
        · rintro ⟨hm,h1,h2⟩
          have hp := hj p hm
          cases hkey : p.2 <;> simp only [hkey,is_var] at hp <;> try contradiction
          rename_i x u
          exact ⟨hm,(vfree_in_thm _ _ _).mp h1,
            by simpa [hkey] using (vfree_in_thm x u b).mp (by simpa [hkey] using h2)⟩
      rw [vsubst_aux,(VSUBST_thm).2.2.2]
      simp only [is_var,not_true_eq_false,if_false]
      change (if j = [] then _ else _) = _
      rw [if_neg he]
      change (if EXISTS _ j then _ else _) = _
      rw [hc,ihb hb j hj]
      split
      · simp only [overloading_holSyntax.dest_var]
        congr 1
        apply ihb hb
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact True.intro
        · exact hj p hp
      · rfl

end Aux.M15PartB

namespace overloading_holKernelProof
open HOL mlstring overloading_holSyntax overloading_holKernel ml_monadBase
open overloading_holSyntaxExtra holSyntaxCyclicity

theorem vsubst_aux_thm :
    ∀ defs s,
      ∀ t tm theta, EVERY (fun (t1, t2) => TERM defs t1 ∧ TERM defs t2 ∧
                         (term_type t1 = term_type t2) ∧ is_var t2) theta ∧
        TERM defs tm ∧ STATE defs s ∧
        (vsubst_aux theta tm = t) →
        TERM defs t ∧
        (t = VSUBST theta tm) := by
  rintro defs s t tm theta ⟨hi,ht,hs,rfl⟩
  have hentry : ∀ p ∈ theta, TERM defs p.1 ∧ TERM defs p.2 ∧
      term_type p.1 = term_type p.2 ∧ is_var p.2 :=
    (Aux.M15PartB.every_iff _ _).mp hi
  have he := Aux.M15PartB.vsubst_aux_eq defs tm ht theta
    (fun p hp => (hentry p hp).2.2.2)
  refine ⟨?_,he⟩
  rw [he]
  apply term_ok_VSUBST _ _ _ ⟨ht,?_⟩
  intro x y hm
  have hp := hentry (y,x) hm
  cases hx : x <;> simp only [hx,is_var] at hp <;> try exact False.elim hp.2.2.2
  case Var n ty =>
    refine ⟨n,ty,rfl,?_,hp.1⟩
    obtain ⟨u,hu⟩ := term_ok_welltyped _ _ hp.1
    have hety := (term_type_thm defs y ⟨hs.2.1,hp.1⟩).1.trans
      (Aux.M15PartB.typed_typeof hu)
    have htarget : u = ty := by simpa [hx,term_type] using hety.symm.trans hp.2.2.1
    simpa [htarget] using hu

/- HOL4: !f s xs. (forall f xs s = (res,s')) ==>
    (!x. ?r. f x s = (r,s)) ==>
    (s' = s) /\ ((res = M_success T) ==> EVERY (\x. FST (f x s) = M_success T) xs) -/
theorem forall_thm {α σ ε : Type} :
    ∀ (res : exc Prop ε) (s' : σ),
      ∀ (f : α → ml_monadBase.M σ Prop ε) s xs, («forall» f xs s = (res, s')) →
        (∀ x, ∃ r, f x s = (r, s)) →
        (s' = s) ∧ ((res = M_success True) → EVERY (fun x => Prod.fst (f x s) = M_success True) xs) := by
  intro res s' f s xs
  induction xs generalizing res s' with
  | nil =>
    intro he _
    simp only [«forall»,st_ex_return,Prod.mk.injEq] at he
    exact ⟨he.2.symm,fun _ => True.intro⟩
  | cons x xs ih =>
    intro he hf
    obtain ⟨r,hr⟩ := hf x
    simp only [«forall»,st_ex_bind,hr] at he
    cases r with
    | M_failure e =>
      cases he
      exact ⟨rfl,by simp⟩
    | M_success b =>
      by_cases hb : b
      · simp only [if_pos hb] at he
        obtain ⟨hs,ht⟩ := ih res s' he hf
        refine ⟨hs,fun h => ⟨?_,ht h⟩⟩
        simpa [hr,hb]
      · simp only [if_neg hb,st_ex_return,Prod.mk.injEq] at he
        refine ⟨he.2.symm,?_⟩
        intro h
        have hn : (False : Prop) = True := by simpa using he.1.trans h
        exact False.elim (hn.mpr True.intro)

/- HOL4: !xs x. ?r. assoc x xs s = (r,s) -/
theorem assoc_state {α β : Type} :
    ∀ s, ∀ (xs : List (α × β)) x, ∃ r, assoc x xs s = (r, s) := by
  intro s xs x
  induction xs with
  | nil => exact ⟨_,rfl⟩
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    by_cases h : x = a
    · exact ⟨M_success b,by simp [assoc,h,overloading_holKernel.instMonadM,st_ex_return]⟩
    · simpa [assoc,h] using ih

/- HOL4: !tm. ?r. type_of tm s = (r,s) -/
theorem type_of_state :
    ∀ s, ∀ tm, ∃ r, type_of tm s = (r, s) := by
  have hm (n : mlstring) (args : List type) (s : hol_refs) :
      ∃ r, mk_type (n,args) s = (r,s) := by
    obtain ⟨r,hr⟩ := assoc_state s s.the_type_constants n
    have ha : get_type_arity n s = (r,s) := by
      simpa [get_type_arity,overloading_holKernel.instMonadM,st_ex_bind,get_the_type_constants] using hr
    simp only [mk_type,overloading_holKernel.instMonadM,st_ex_bind,«try»,otherwise,ha]
    cases r <;> simp only [raise_Fail,st_ex_return]
    · split <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  intro s tm
  fun_induction type_of tm <;> try simp only [overloading_holKernel.instMonadM]
  all_goals try exact ⟨_,rfl⟩
  case case3 f a ih =>
    obtain ⟨r,hr⟩ := ih
    cases r with
    | M_failure e => exact ⟨M_failure e,by simp [st_ex_bind,hr]⟩
    | M_success ty =>
      simp only [st_ex_bind,hr]
      cases ty <;> simp only [overloading_holKernel.dest_type,
        overloading_holKernel.instMonadM,st_ex_return,raise_Fail]
      · exact ⟨_,rfl⟩
      · rename_i n ts
        cases ts with
        | nil => exact ⟨_,rfl⟩
        | cons u ts => cases ts <;> exact ⟨_,rfl⟩
  case case4 n ty t ih =>
    obtain ⟨r,hr⟩ := ih
    cases r with
    | M_failure e => exact ⟨M_failure e,by simp [st_ex_bind,hr]⟩
    | M_success u => simpa [st_ex_bind,hr,mk_fun_ty] using hm (mlit "fun") [ty,u] s

/- HOL4: !tms tm. EVERY (TERM defs) tms ∧ TERM defs tm ∧ STATE defs s ⇒
    TERM defs (variant tms tm) -/
theorem variant_thm :
    ∀ defs s,
      ∀ tms tm, EVERY (TERM defs) tms ∧ TERM defs tm ∧ STATE defs s →
        TERM defs (variant tms tm) := by
  intro defs s tms tm
  fun_induction variant tms tm <;> simp_all [TERM, term_ok]

/- HOL4: EVERY (\(t1,t2). TERM defs t1 /\ TERM defs t2) theta /\
    TERM defs tm /\ STATE defs s /\
    (vsubst theta tm s = (res, s')) ==>
    (s' = s) /\ !t. (res = M_success t) ==> TERM defs t /\
    (t = VSUBST  theta tm) /\
    (EVERY (\(p_1,p_2). ?x ty. (p_2 = Var x ty) /\
                               (p_1) has_type ty) theta) -/
theorem vsubst_thm :
    ∀ defs theta tm s res s',
      EVERY (fun (t1, t2) => TERM defs t1 ∧ TERM defs t2) theta ∧
        TERM defs tm ∧ STATE defs s ∧
        (vsubst theta tm s = (res, s')) →
        (s' = s) ∧ ∀ t, (res = M_success t) → TERM defs t ∧
        (t = VSUBST  theta tm) ∧
        (EVERY (fun (p_1, p_2) => ∃ x ty, (p_2 = Var x ty) ∧
                                   has_type p_1 ty) theta) := by
  rintro defs theta tm s res s' ⟨hi,ht,hs,he⟩
  by_cases hn : theta = []
  · subst theta
    simp only [vsubst,if_pos rfl,overloading_holKernel.instMonadM,st_ex_return] at he
    cases he
    refine ⟨rfl,?_⟩
    intro t he; cases he
    exact ⟨ht,(VSUBST_EMPTY tm).symm,True.intro⟩
  · let f : term × term → M Prop := fun p =>
      st_ex_bind (type_of p.1) fun u =>
        st_ex_bind (dest_var p.2) fun v => st_ex_return (u = v.2)
    have hf : ∀ p, ∃ r, f p s = (r,s) := by
      rintro ⟨a,x⟩
      obtain ⟨r,hr⟩ := type_of_state s a
      cases r <;> cases x <;>
        simp [f,overloading_holKernel.instMonadM,st_ex_bind,hr,
          overloading_holKernel.dest_var,st_ex_return,raise_Fail]
    cases hcheck : «forall» f theta s with
    | mk r u =>
      obtain ⟨hu,hchecked⟩ := forall_thm r u f s theta hcheck hf
      subst u
      simp only [vsubst,if_neg hn,overloading_holKernel.instMonadM] at he
      change st_ex_bind («forall» f theta) _ s = _ at he
      simp only [st_ex_bind,hcheck] at he
      cases r with
      | M_failure e => cases he; exact ⟨rfl,by simp⟩
      | M_success b =>
        simp only [st_ex_bind] at he
        split at he
        · rename_i hb
          have hb' : b = True := propext ⟨fun _ => True.intro,fun _ => hb⟩
          have hchecks := hchecked (congrArg M_success hb')
          have hgood : EVERY (fun (a,x) => TERM defs a ∧ TERM defs x ∧
              term_type a = term_type x ∧ is_var x) theta := by
            apply (Aux.M15PartB.every_iff _ _).mpr
            rintro ⟨a,x⟩ hp
            have hax := (Aux.M15PartB.every_iff _ _).mp hi (a,x) hp
            have hchk := (Aux.M15PartB.every_iff _ _).mp hchecks (a,x) hp
            simp only [f,overloading_holKernel.instMonadM,st_ex_bind,
              type_of_thm defs s a ⟨hax.1,hs⟩] at hchk
            cases x <;> simp only [overloading_holKernel.dest_var,
              overloading_holKernel.instMonadM,st_ex_bind,st_ex_return,raise_Fail,
              exc.M_success.injEq] at hchk
            all_goals try (solve | cases hchk)
            · exact ⟨hax.1,hax.2,hchk.mpr True.intro,True.intro⟩
          have hv := vsubst_aux_thm defs s (vsubst_aux theta tm) tm theta ⟨hgood,ht,hs,rfl⟩
          simp only [st_ex_return] at he
          cases he
          refine ⟨rfl,?_⟩
          intro t he; cases he
          refine ⟨hv.1,hv.2,?_⟩
          apply (Aux.M15PartB.every_iff _ _).mpr
          rintro ⟨a,x⟩ hp
          have ha := (Aux.M15PartB.every_iff _ _).mp hgood (a,x) hp
          obtain ⟨n,ty,rfl⟩ := (is_var_thm x).mp ha.2.2.2
          refine ⟨n,ty,rfl,?_⟩
          have htyped := (type_of_has_type defs a s _ s
            ⟨hs,ha.1,type_of_thm defs s a ⟨ha.1,hs⟩⟩).1
          simpa [ha.2.2.1,term_type] using htyped
        · simp only [raise_Fail] at he
          cases he
          exact ⟨rfl,by simp⟩

/- HOL4: inst_aux [] theta (Var v ty) state =
      (M_success (Var v (type_subst theta ty)),state) -/
theorem inst_aux_Var :
    ∀ theta v ty state,
      inst_aux [] theta (Var v ty) state =
          (M_success (Var v (overloading_holKernel.type_subst theta ty)), state) := by
  intros
  simp [inst_aux,rev_assocd,overloading_holKernel.instMonadM,st_ex_return]

/- HOL4: !xs ys x. MEM x (subtract xs ys) <=> MEM x xs /\ ~MEM x ys -/
theorem MEM_subtract {α : Type} :
    ∀ (xs ys : List α) x, MEM x (subtract xs ys) ↔ MEM x xs ∧ ¬MEM x ys := by
  intros; exact Iff.of_eq (overloading_holKernel.MEM_subtract _ _ _)

/- HOL4: !tm y. TERM defs tm /\ MEM y (frees tm) ==>
          ?v ty. (y = Var v ty) /\ TYPE defs ty -/
theorem MEM_frees :
    ∀ defs,
      ∀ tm y, TERM defs tm ∧ MEM y (frees tm) →
          ∃ v ty, (y = Var v ty) ∧ TYPE defs ty := by
  intro defs tm
  induction tm with
  | Var n ty =>
    rintro y ⟨ht,hy⟩
    have he : y = Var n ty := List.mem_singleton.mp hy
    exact ⟨n,ty,he,ht⟩
  | Const n ty => rintro y ⟨_,hy⟩; cases hy
  | Comb f a ihf iha =>
    rintro y ⟨ht,hy⟩
    rcases (overloading_holSyntaxExtra.MEM_union _ _ _).mp hy with hf | ha
    · exact ihf y ⟨ht.1,hf⟩
    · exact iha y ⟨ht.2.1,ha⟩
  | Abs v b ihv ihb =>
    rintro y ⟨ht,hy⟩
    have hb : TERM defs b := by
      obtain ⟨n,ty,hv,_,hb⟩ := ht
      exact hb
    exact ihb y ⟨hb,(MEM_subtract _ _ _).mp hy |>.1⟩

/- HOL4: !tms y. EVERY (TERM defs) tms /\ MEM y (freesl tms) ==>
  ?v ty. (y = Var v ty) /\ TYPE defs ty -/
theorem MEM_freesl :
    ∀ defs,
      ∀ tms y, EVERY (TERM defs) tms ∧ MEM y (freesl tms) →
      ∃ v ty, (y = Var v ty) ∧ TYPE defs ty := by
  intro defs tms
  induction tms with
  | nil => rintro y ⟨_,hy⟩; cases hy
  | cons tm tms ih =>
    rintro y ⟨ht,hy⟩
    change MEM y (overloading_holSyntaxExtra.union (frees tm) (freesl tms)) at hy
    rcases (overloading_holSyntaxExtra.MEM_union _ _ _).mp hy with h | h
    · exact MEM_frees defs tm y ⟨ht.1,h⟩
    · exact ih y ⟨ht.2,h⟩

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
end overloading_holKernelProof

namespace Aux.M15PartB
open HOL mlstring overloading_holSyntax overloading_holSyntaxExtra
  overloading_holKernel overloading_holKernelProof ml_monadBase holSyntaxLib

def inst_result : holSyntaxLib.result term → exc term hol_exn
  | .Result t => M_success t
  | .Clash v => M_failure (hol_exn.Clash v)

theorem inst_aux_core (defs : List update) (tm : term) (ht : TERM defs tm) :
    ∀ env theta s, inst_aux env theta tm s = (inst_result (INST_CORE env theta tm),s) := by
  induction tm using (_root_.measure my_term_size).wf.induction with
  | h tm ih =>
    intro env theta s
    cases tm with
    | Var n ty =>
      simp only [inst_aux, INST_CORE, (overloading_holKernelProof.type_subst defs theta ty).1,
        rev_assocd_thm]
      split <;> rfl
    | Const n ty =>
      simp only [inst_aux, INST_CORE, (overloading_holKernelProof.type_subst defs theta ty).1]
      rfl
    | Comb f x =>
      have hf := ih f (by change my_term_size f < my_term_size (Comb f x); simp only [my_term_size]; omega) ht.1 env theta s
      have hx := ih x (by change my_term_size x < my_term_size (Comb f x); simp only [my_term_size]; omega) ht.2.1 env theta s
      rw [inst_aux,INST_CORE]
      simp only [overloading_holKernel.instMonadM,st_ex_bind,hf,hx]
      cases hc : INST_CORE env theta f <;> cases hd : INST_CORE env theta x <;>
        simp [hc,hd,inst_result,IS_CLASH,RESULT,st_ex_return,st_ex_bind,hx]
    | Abs v t =>
      obtain ⟨n,ty,rfl,hty,ht⟩ := ht
      have hsmall : my_term_size t < my_term_size (Abs (Var n ty) t) := by
        simp only [my_term_size]; omega
      have hbody := ih t hsmall ht
      have htyeq := (overloading_holKernelProof.type_subst defs theta ty).1
      have hvar : inst_aux [] theta (Var n ty) s =
          (M_success (Var n (TYPE_SUBST theta ty)),s) := by
        rw [inst_aux_Var,htyeq]
      have hnil := INST_CORE_NIL_IS_RESULT theta t (term_ok_welltyped _ _ ht)
      cases hc : INST_CORE [] theta t with
      | Clash w => simp [hc,IS_RESULT] at hnil
      | Result temp =>
        have htemp : welltyped temp := by
          have hw := INST_WELLTYPED t theta (term_ok_welltyped _ _ ht)
          simpa [overloading_holSyntax.INST,hc,RESULT] using hw
        have hv := variant_inst_thm temp n (TYPE_SUBST theta ty) htemp
        let k := VARIANT temp (explode n) (TYPE_SUBST theta ty)
        have hreneq : vsubst_aux [(Var k ty,Var n ty)] t =
            VSUBST [(Var k ty,Var n ty)] t :=
          vsubst_aux_eq defs t ht _ (by intro p hp; cases List.mem_singleton.mp hp; trivial)
        have hren : TERM defs (vsubst_aux [(Var k ty,Var n ty)] t) := by
          rw [hreneq]
          apply term_ok_VSUBST _ _ _ ⟨ht,?_⟩
          intro a b hm
          cases List.mem_singleton.mp hm
          exact ⟨n,ty,rfl,has_type.var,hty⟩
        have hrenlt : my_term_size (vsubst_aux [(Var k ty,Var n ty)] t) <
            my_term_size (Abs (Var n ty) t) := by
          rw [overloading_holKernel.Aux.subst_size _ _ (by simp [my_term_size])]
          exact hsmall
        have hr := ih _ hrenlt hren
        rw [inst_aux,INST_CORE]
        simp only [overloading_holKernel.instMonadM,st_ex_bind,hvar,
          overloading_holSyntax.dest_var]
        simp only [handle_Clash,st_ex_bind]
        rw [hbody ((Var n ty,Var n (TYPE_SUBST theta ty))::env) theta s]
        cases hb : INST_CORE ((Var n ty,Var n (TYPE_SUBST theta ty))::env) theta t with
        | Result b => simp [hb,inst_result,handle_Clash,st_ex_return,IS_RESULT,RESULT]
        | Clash w =>
          simp only [hb,inst_result,handle_Clash,IS_RESULT,CLASH,if_false]
          by_cases hw : w ≠ Var n (TYPE_SUBST theta ty)
          · simp [hw,raise_Clash]
          · simp only [hw,if_false,hbody [] theta s,hc,inst_result,st_ex_bind,hv]
            simp only [overloading_holKernel.dest_var,overloading_holKernel.instMonadM,
              st_ex_return,st_ex_bind]
            rw [hr _ theta s]
            rw [hreneq]
            cases hh : INST_CORE ((Var k ty,Var k (TYPE_SUBST theta ty))::env)
                theta (VSUBST [(Var k ty,Var n ty)] t) <;>
              simp [k,hh,inst_result,st_ex_return,IS_RESULT,RESULT]

end Aux.M15PartB

namespace overloading_holKernelProof
open HOL mlstring overloading_holSyntax overloading_holKernel ml_monadBase
open overloading_holSyntaxExtra holSyntaxCyclicity

theorem inst_aux_thm :
    ∀ defs,
      ∀ env theta tm s s' res,
          EVERY (fun (t1, t2) => TYPE defs t1 ∧ TYPE defs t2) theta ∧
          EVERY (fun (t1, t2) => TERM defs t1 ∧ TERM defs t2) env ∧
          TERM defs tm ∧ STATE defs s ∧
          (inst_aux env theta tm s = (res, s')) →
          (s' = s) ∧
          match res with
          | M_success t => (INST_CORE env theta tm = holSyntaxLib.Result t)
          | M_failure (Clash v) => (INST_CORE env theta tm = holSyntaxLib.Clash v)
          | _ => False := by
  rintro defs env theta tm s s' res ⟨_,_,ht,_,he⟩
  rw [Aux.M15PartB.inst_aux_core defs tm ht env theta s] at he
  cases hc : INST_CORE env theta tm <;>
    simp only [hc,Aux.M15PartB.inst_result,Prod.mk.injEq] at he <;>
    rcases he with ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

/- HOL4: EVERY (\(t1,t2). TYPE defs t1 /\ TYPE defs t2) theta /\
    TERM defs tm /\ STATE defs s /\
    (inst theta tm s = (res, s')) ==>
    (s' = s) /\ !t. (res = M_success t) ==>
    (t = INST theta (tm)) -/
theorem inst_lemma :
    ∀ defs theta tm s res s',
      EVERY (fun (t1, t2) => TYPE defs t1 ∧ TYPE defs t2) theta ∧
        TERM defs tm ∧ STATE defs s ∧
        (inst theta tm s = (res, s')) →
        (s' = s) ∧ ∀ t, (res = M_success t) →
        (t = overloading_holSyntax.INST theta (tm)) := by
  rintro defs theta tm s res s' ⟨hi,ht,hs,he⟩
  by_cases hn : theta = []
  · subst theta
    simp only [inst,if_pos rfl,overloading_holKernel.instMonadM,st_ex_return] at he
    cases he
    refine ⟨rfl,?_⟩
    intro t he; cases he
    exact (INST_nil tm (term_ok_welltyped _ _ ht)).symm
  · simp only [inst,if_neg hn] at he
    obtain ⟨hstate,hcore⟩ := inst_aux_thm defs [] theta tm s s' res ⟨hi,True.intro,ht,hs,he⟩
    refine ⟨hstate,?_⟩
    intro t he; subst res
    simp only [overloading_holSyntax.INST,hcore,holSyntaxLib.RESULT]

/- HOL4: EVERY (\(t1,t2). TYPE defs t1 /\ TYPE defs t2) theta /\
    TERM defs tm /\ STATE defs s /\
    (inst theta tm s = (res, s')) ==>
    (s' = s) /\ (res = M_success (INST theta tm)) /\ TERM defs (INST theta tm) -/
theorem inst_thm :
    ∀ defs theta tm s res s',
      EVERY (fun (t1, t2) => TYPE defs t1 ∧ TYPE defs t2) theta ∧
        TERM defs tm ∧ STATE defs s ∧
        (inst theta tm s = (res, s')) →
        (s' = s) ∧ (res = M_success (overloading_holSyntax.INST theta tm)) ∧ TERM defs (overloading_holSyntax.INST theta tm) := by
  rintro defs theta tm s res s' ⟨hi,ht,hs,he⟩
  have hresult := INST_CORE_NIL_IS_RESULT theta tm (term_ok_welltyped _ _ ht)
  have hvalid : TERM defs (overloading_holSyntax.INST theta tm) := by
    apply term_ok_INST _ _ _ ⟨ht,?_⟩
    apply (Aux.M15PartB.every_iff _ _).mpr
    intro ty hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact ((Aux.M15PartB.every_iff _ _).mp hi p hp).1
  obtain ⟨hst,hval⟩ := inst_lemma defs theta tm s res s' ⟨hi,ht,hs,he⟩
  refine ⟨hst,?_,hvalid⟩
  cases res with
  | M_success t => rw [hval t rfl]
  | M_failure ex =>
    by_cases hn : theta = []
    · simp [inst,hn,overloading_holKernel.instMonadM,st_ex_return] at he
    · simp only [inst,if_neg hn] at he
      have hc := (inst_aux_thm defs [] theta tm s s' (M_failure ex)
        ⟨hi,True.intro,ht,hs,he⟩).2
      cases ex with
      | Fail msg => exact False.elim hc
      | Clash v => simp [hc,holSyntaxLib.IS_RESULT] at hresult

/- HOL4: !rhs vars.
       freesin vars rhs /\ TERM defs rhs /\ VFREE_IN (Var x ty) (rhs) ==>
       MEM (Var x ty) vars -/
theorem freesin_IMP :
    ∀ defs x ty,
      ∀ rhs vars,
           freesin vars rhs ∧ TERM defs rhs ∧ VFREE_IN (Var x ty) (rhs) →
           MEM (Var x ty) vars := by
  intro defs x ty rhs
  induction rhs with
  | Var n t =>
    rintro vars ⟨hf,_,hv⟩
    have he : Var x ty = Var n t := by simpa [VFREE_IN, eq_comm] using hv
    simpa [he] using hf
  | Const n t => rintro vars ⟨_,_,hv⟩; cases hv
  | Comb f a ihf iha =>
    rintro vars ⟨hf,ht,hv⟩
    rcases hv with h | h
    · exact ihf vars ⟨hf.1,ht.1,h⟩
    · exact iha vars ⟨hf.2,ht.2.1,h⟩
  | Abs v b ihv ihb =>
    rintro vars ⟨hf,ht,hv⟩
    obtain ⟨n,t,he,hn,hb⟩ := ht
    cases he
    have h := ihb (Var n t :: vars) ⟨hf,hb,hv.2⟩
    exact (List.mem_cons.mp h).resolve_left (by intro he; exact hv.1 (by simpa using he.symm))

/- HOL4: !xs. ALL_DISTINCT (holSyntaxExtra$union xs ys) = ALL_DISTINCT ys -/
theorem ALL_DISTINCT_union {α : Type} :
    ∀ (ys : List α),
      ∀ xs, ALL_DISTINCT (overloading_holSyntaxExtra.union xs ys) = ALL_DISTINCT ys := by
  intro ys xs
  have hi (x : α) (ts : List α) :
      ALL_DISTINCT (overloading_holSyntaxExtra.insert x ts) = ALL_DISTINCT ts := by
    by_cases h : x ∈ ts <;> simp [overloading_holSyntaxExtra.insert,MEM,h,ALL_DISTINCT]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ALL_DISTINCT (overloading_holSyntaxExtra.insert x
      (overloading_holSyntaxExtra.union xs ys)) = ALL_DISTINCT ys
    rw [hi,ih]

/- HOL4: !h. ALL_DISTINCT (tyvars (h:type)) -/
theorem ALL_DISTINCT_tyvars_ALT :
    ∀ h, ALL_DISTINCT (overloading_holKernel.tyvars (h : type)) := by
  intro ty
  rw [Aux.M15PartB.kernel_tyvars_eq]
  exact overloading_holSyntaxExtra.tyvars_ALL_DISTINCT ty

/- HOL4: !P. ALL_DISTINCT (type_vars_in_term P) -/
theorem ALL_DISTINCT_type_vars_in_term :
    ∀ P, ALL_DISTINCT (type_vars_in_term P) := by
  intro p
  induction p <;> simp_all [type_vars_in_term,ALL_DISTINCT_tyvars_ALT,ALL_DISTINCT_union]

/- HOL4: !rhs v. (MEM v (type_vars_in_term rhs) = MEM v (tvars rhs)) -/
theorem MEM_type_vars_in_term :
    ∀ rhs v, (MEM v (type_vars_in_term rhs) = MEM v (tvars rhs)) := by
  intro rhs
  have h : type_vars_in_term rhs = tvars rhs := by
    induction rhs <;> simp_all [type_vars_in_term,tvars,Aux.M15PartB.kernel_tyvars_eq,
      Aux.M15PartB.union_list_union]
  intro v; rw [h]

/- HOL4: (sort $<= (MAP explode (type_vars_in_term P)) = STRING_SORT (MAP explode (tvars P))) -/
theorem sort_type_vars_in_term :
    ∀ P,
      (mllist.sort HOL.string_le (MAP explode (type_vars_in_term P)) = holSyntaxLib.STRING_SORT (MAP explode (tvars P))) := by
  intro P
  have he : type_vars_in_term P = tvars P := by
    induction P <;> simp_all [type_vars_in_term,tvars,Aux.M15PartB.kernel_tyvars_eq,
      Aux.M15PartB.union_list_union]
  rw [he]
  have ht : transitive HOL.string_le := by
    intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (Aux.PD_string_lt_trans _ _ _ hab hbc)
  have htotal : total HOL.string_le := by
    intro a b
    rcases Aux.PD_string_lt_tri a b with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hp : ∀ xs, SORTED HOL.string_le xs → xs.Pairwise HOL.string_le := by
    intro xs
    induction xs with
    | nil => intro _; exact .nil
    | cons a xs ih =>
      cases xs with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons b xs =>
        rintro ⟨hab,hs⟩
        have hb := ih hs
        apply List.pairwise_cons.mpr
        refine ⟨?_,hb⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hab
        · exact ht a b c hab ((List.pairwise_cons.mp hb).1 c hc)
  have hd := (ALL_DISTINCT_MAP_explode _).mpr (tvars_ALL_DISTINCT P)
  have hperm := (Aux.PERM_iff _ _).mp (holSyntaxLib.PERM_STRING_SORT _ hd)
  have hs := holSyntaxLib.STRING_SORT_SORTED (MAP explode (tvars P))
  have hs' : SORTED HOL.string_le (holSyntaxLib.STRING_SORT (MAP explode (tvars P))) := by
    generalize holSyntaxLib.STRING_SORT (MAP explode (tvars P)) = xs at *
    clear hperm hd
    induction xs with
    | nil => trivial
    | cons a xs ih =>
      cases xs with
      | nil => trivial
      | cons b xs => exact ⟨Or.inr hs.1,ih hs.2⟩
  apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba => ?_)
    (hp _ (mllist.sort_SORTED _ _ ⟨ht,htotal⟩)) (hp _ hs')
    ((Aux.sort_perm _ _).trans hperm)
  rcases hab with rfl | hab
  · rfl
  rcases hba with rfl | hba
  · rfl
  · exact False.elim (Aux.PD_string_lt_asym _ _ hab hba)

/- HOL4: THM defs th /\ STATE defs s /\ (dest_thm th = (asl, c)) ==>
    EVERY (TERM defs) asl /\ TERM defs c -/
theorem dest_thm_thm :
    ∀ defs th s asl c,
      THM defs th ∧ STATE defs s ∧ (dest_thm th = (asl, c)) →
        EVERY (TERM defs) asl ∧ TERM defs c := by
  rintro defs th s asl c ⟨ht,_,he⟩
  cases th
  cases he
  have h := THM_term_ok_bool _ _ _ ht
  constructor
  · have hall := h.2
    clear h ht
    induction asl with
    | nil => trivial
    | cons a as ih => exact ⟨hall.1.1,ih hall.2⟩
  · exact h.1.1

/- HOL4: THM defs th /\ STATE defs s /\ (hyp th = asl) ==>
    EVERY (TERM defs) asl -/
theorem hyp_thm :
    ∀ defs th s asl,
      THM defs th ∧ STATE defs s ∧ (hyp th = asl) →
        EVERY (TERM defs) asl := by
  rintro defs th s asl ⟨ht,hs,he⟩
  cases th
  cases he
  exact (dest_thm_thm _ _ _ _ _ ⟨ht,hs,rfl⟩).1

/- HOL4: THM defs th /\ STATE defs s /\ (concl th = c) ==>
    TERM defs c -/
theorem concl_thm :
    ∀ defs th s c,
      THM defs th ∧ STATE defs s ∧ (concl th = c) →
        TERM defs c := by
  rintro defs th s c ⟨ht,hs,he⟩
  cases th
  cases he
  exact (dest_thm_thm _ _ _ _ _ ⟨ht,hs,rfl⟩).2

/- HOL4: TERM defs tm /\ STATE defs s /\ (REFL tm s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem REFL_thm :
    ∀ defs tm s res s',
      TERM defs tm ∧ STATE defs s ∧ (REFL tm s = (res, s')) →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  rintro defs tm s res s' ⟨ht,hs,he⟩
  simp only [REFL,overloading_holKernel.instMonadM,st_ex_bind,
    Aux.M15PartB.mk_eq_result defs tm tm s ht ht hs rfl,st_ex_return] at he
  cases he
  refine ⟨rfl,?_⟩
  intro th he; cases he
  exact proves.REFL (extends_theory_ok _ _ hs.2.1 init_theory_ok) ht

/- HOL4: THM defs th1 /\ THM defs th2 /\ STATE defs s /\
    (TRANS th1 th2 s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem TRANS_thm :
    ∀ defs th1 th2 s res s',
      THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
        (TRANS th1 th2 s = (res, s')) →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  intro defs th1 th2 s res s'
  fun_cases TRANS th1 th2 <;> rintro ⟨h1,h2,hs,he⟩
  all_goals try simp only [TRANS] at he
  all_goals try split at he
  all_goals try (solve | simp only [raise_Fail] at he; cases he; constructor <;> simp)
  rename_i hguard
  rcases hguard with ⟨rfl,rfl,hac⟩
  have ht1 := (THM_thm _ _ _ h1).2
  have ht2 := (THM_thm _ _ _ h2).2
  have hty1 := TERM_Eq_x defs s _ _ ⟨hs,ht1.1⟩
  have hty2 := TERM_Eq_x defs s _ _ ⟨hs,ht2.1⟩
  have hac' := (aconv_thm defs s _ _ () ⟨hs,ht1.2.1,ht2.1.2.1⟩) ▸ hac
  rw [← hty1] at h1
  rw [← hty2] at h2
  have hp := trans_equation _ _ _ _ _ _ _ h2 h1 hac'
  have htp := (THM_thm _ _ _ hp).2
  have hxy := ((term_ok_equation _ _ _ (CONTEXT_std_sig defs hs.2.1)).mp htp).2.2
  have htx : TERM defs _ := htp.1.2.1
  have hty : TERM defs _ := htp.2.1
  have hxy' : term_type _ = term_type _ :=
    ((term_type_thm defs _ ⟨hs.2.1,htx⟩).1.trans
      (hxy.symm.trans (term_type_thm defs _ ⟨hs.2.1,hty⟩).1.symm))
  simp only [overloading_holKernel.instMonadM,st_ex_bind,
    Aux.M15PartB.mk_eq_result defs _ _ s htx hty hs hxy',st_ex_return] at he
  cases he
  refine ⟨rfl,?_⟩
  intro th he; cases he
  exact hp

/- HOL4: (SYM th s = (res, s')) /\
  THM defs th /\
  STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem SYM_thm :
    ∀ th s res s' defs,
      (SYM th s = (res, s')) ∧
      THM defs th ∧
      STATE defs s →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  intro th s res s' defs
  fun_cases SYM th <;> rintro ⟨he,hth,hs⟩
  all_goals try simp only [SYM] at he
  all_goals try split at he
  all_goals simp only [overloading_holKernel.instMonadM,raise_Fail,st_ex_return] at he
  all_goals cases he
  all_goals try (solve | constructor <;> simp)
  refine ⟨rfl,?_⟩
  intro th he; cases he
  have ht := (THM_thm _ _ _ hth).2
  have hty := TERM_Eq_x defs s _ _ ⟨hs,ht.1⟩
  rw [← hty] at hth ⊢
  exact sym _ _ _ _ hth

/- HOL4: THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
   (PROVE_HYP th1 th2 s = (res, s')) ⇒
   (s' = s) ∧ ∀th. (res = M_success th) ⇒ THM defs th -/
theorem PROVE_HYP_thm {ε : Type} :
    ∀ defs th1 th2 s (res : exc thm ε) s',
      THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
       (PROVE_HYP th1 th2 s = (res, s')) →
       (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  rintro defs ⟨h,p⟩ ⟨k,q⟩ s res s' ⟨h1,h2,_,he⟩
  cases he
  refine ⟨rfl,?_⟩
  intro th he; cases he
  exact proveHyp _ _ _ _ _ ⟨h1,h2⟩

/- HOL4: ∀ls s r s'.
      EVERY (TERM defs) ls ∧ STATE defs s ∧
      (map type_of ls s = (M_success r,s')) ⇒
      (s' = s) ∧
      (r = MAP term_type ls) -/
theorem map_type_of :
    ∀ defs,
      ∀ ls s r s',
          EVERY (TERM defs) ls ∧ STATE defs s ∧
          (map type_of ls s = (M_success r, s')) →
          (s' = s) ∧
          (r = MAP term_type ls) := by
  intro defs ls
  induction ls with
  | nil => rintro s r s' ⟨_,_,he⟩; cases he; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rintro s r s' ⟨ht,hs,he⟩
    simp only [map,st_ex_bind,type_of_thm defs s x ⟨ht.1,hs⟩] at he
    cases hm : map type_of xs s with
    | mk rr u =>
      cases rr <;> simp only [hm,st_ex_return] at he
      case M_failure e => cases he
      case M_success ys =>
        cases he
        obtain ⟨hu,hy⟩ := ih s ys s' ⟨ht.2,hs,hm⟩
        exact ⟨hu,by simp [MAP,hy]⟩

/- HOL4: ∀ls s r s'.
      (map type_of ls s = (r,s')) ⇒
      (s' = s) -/
theorem map_type_of_state :
    ∀ ls s r s',
        (map type_of ls s = (r, s')) →
        (s' = s) := by
  intro ls
  induction ls with
  | nil => intro s r s' he; cases he; rfl
  | cons x xs ih =>
    intro s r s' he
    obtain ⟨rx,hx⟩ := type_of_state s x
    simp only [map,st_ex_bind,hx] at he
    cases rx with
    | M_failure e => cases he; rfl
    | M_success y =>
      cases hm : map type_of xs s with
      | mk rr u =>
        have hu := ih s rr u hm
        cases rr <;> simp only [hm,st_ex_return] at he <;> cases he <;> exact hu

/- HOL4: ∀ls a. hypset_ok a ⇒ hypset_ok (list_to_hypset ls a) -/
theorem hypset_ok_list_to_hypset :
    ∀ ls a, hypset_ok a → hypset_ok (list_to_hypset ls a) := by
  intro ls
  induction ls with
  | nil => intro a h; exact h
  | cons x xs ih =>
    intro a h
    exact ih _ (hypset_ok_term_union [x] a ⟨hypset_ok_sing x,h⟩)

/- HOL4: ∀ls a. MEM x (list_to_hypset ls a) ⇒ MEM x ls ∨ MEM x a -/
theorem MEM_list_to_hypset_imp :
    ∀ x, ∀ ls a, MEM x (list_to_hypset ls a) → MEM x ls ∨ MEM x a := by
  intro x ls
  induction ls with
  | nil => intro a h; exact Or.inr h
  | cons y ys ih =>
    intro a h
    rcases ih _ h with hy | ha
    · exact Or.inl (List.mem_cons_of_mem y hy)
    · rcases MEM_term_union_imp [y] a x ha with hx | hx
      · exact Or.inl (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx)))
      · exact Or.inr hx

/- HOL4: THM defs th ∧ EVERY (TERM defs) h ∧ TERM defs c ∧ STATE defs s ∧
   (ALPHA_THM th (h,c) s = (res,s')) ⇒
   (s' = s) ∧ ∀th. (res = M_success th) ⇒ THM defs th -/
theorem ALPHA_THM_thm :
    ∀ defs th h c s res s',
      THM defs th ∧ EVERY (TERM defs) h ∧ TERM defs c ∧ STATE defs s ∧
       (ALPHA_THM th (h, c) s = (res, s')) →
       (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  rintro defs ⟨h0,c0⟩ h c s res s' ⟨hth,hh,hc,hs,he⟩
  let k := list_to_hypset h []
  have hk : EVERY (TERM defs) k := by
    apply (Aux.M15PartB.every_iff _ _).mpr
    intro t hm
    rcases MEM_list_to_hypset_imp t h [] hm with hm | hm
    · exact (Aux.M15PartB.every_iff _ _).mp hh t hm
    · cases hm
  simp only [ALPHA_THM] at he
  split at he
  · rename_i hg
    simp only [overloading_holKernel.instMonadM,st_ex_bind,
      Aux.M15PartB.bool_ty_result defs s hs] at he
    cases hm : map type_of k s with
    | mk r t =>
      have hstate := map_type_of_state k s r t hm
      subst t
      dsimp only [k] at hm
      simp only [hm] at he
      cases r with
      | M_failure e => cases he; exact ⟨rfl,by simp⟩
      | M_success tys =>
        have htys := (map_type_of defs k s tys s ⟨hk,hs,hm⟩).2
        simp only [st_ex_bind,overloading_holKernel.instMonadM] at he
        split at he
        · rename_i hbool
          simp only [st_ex_return] at he
          cases he
          refine ⟨rfl,?_⟩
          intro th he; cases he
          apply proves_ACONV _ k c h0 c0
          refine ⟨hth,term_ok_welltyped _ _ hc,?_,hypset_ok_list_to_hypset h [] True.intro,?_,?_⟩
          · exact (aconv_thm defs s c0 c () ⟨hs,(THM_thm _ _ _ hth).2,hc⟩) ▸ hg.1
          · apply (Aux.M15PartB.every_iff _ _).mpr
            intro x hx
            have hxt := (Aux.M15PartB.every_iff _ _).mp (THM_thm _ _ _ hth).1 x hx
            have hp := (Aux.M15PartB.every_iff _ _).mp hg.2 x hx
            have heq : EXISTS (aconv x) k = EXISTS (ACONV x) k := by
              have hpoint : ∀ ts, EVERY (TERM defs) ts → EXISTS (aconv x) ts = EXISTS (ACONV x) ts := by
                intro ts
                induction ts with
                | nil => intro _; rfl
                | cons y ys ih =>
                  intro ht
                  simp only [EXISTS,aconv_thm defs s x y () ⟨hs,hxt,ht.1⟩,ih ht.2]
              exact hpoint k hk
            exact heq ▸ hp
          · apply (Aux.M15PartB.every_iff _ _).mpr
            intro x hx
            have hxt := (Aux.M15PartB.every_iff _ _).mp hk x hx
            have hty : term_type x = overloading_holSyntax.Bool := by
              apply (Aux.M15PartB.every_iff _ _).mp hbool
              rw [htys]
              exact List.mem_map.mpr ⟨x,hx,rfl⟩
            obtain ⟨ty,hxtyped⟩ := term_ok_welltyped _ _ hxt
            have heq := (term_type_thm defs x ⟨hs.2.1,hxt⟩).1.trans (Aux.M15PartB.typed_typeof hxtyped)
            exact ⟨hxt,by simpa [← heq,hty] using hxtyped⟩
        · simp only [raise_Fail] at he
          cases he
          exact ⟨rfl,by simp⟩
  · simp only [raise_Fail] at he
    cases he
    exact ⟨rfl,by simp⟩

/- HOL4: THM defs th1 /\ THM defs th2 /\ STATE defs s /\
    (MK_COMB (th1,th2) s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem MK_COMB_thm :
    ∀ defs th1 th2 s res s',
      THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
        (MK_COMB (th1, th2) s = (res, s')) →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  intro defs th1 th2 s res s'
  rintro ⟨h1,h2,hs,he⟩
  generalize hpair : (th1,th2) = pair at he
  fun_cases MK_COMB pair
  all_goals try simp only [MK_COMB] at he
  all_goals try split at he
  all_goals try (solve | simp only [raise_Fail] at he; cases he; constructor <;> simp)
  obtain ⟨hp1,hp2⟩ := Prod.mk.inj hpair
  subst th1
  subst th2
  all_goals try split at he
  all_goals try (solve | simp only [raise_Fail] at he; cases he; constructor <;> simp)
  rename_i hg
  simp only [not_or,not_not] at hg
  rcases hg with ⟨rfl,rfl⟩
  have ht1 := (THM_thm _ _ _ h1).2
  have ht2 := (THM_thm _ _ _ h2).2
  have he1 := TERM_Eq_x defs s _ _ ⟨hs,ht1.1⟩
  have he2 := TERM_Eq_x defs s _ _ ⟨hs,ht2.1⟩
  rw [← he1] at h1
  rw [← he2] at h2
  cases hx : mk_comb (_,_) s with
  | mk rx sx =>
    obtain ⟨hsx,_,hox⟩ := mk_comb_thm _ _ s rx sx defs ⟨hx,ht1.1.2.1,ht2.1.2.1,hs⟩
    subst sx
    simp only [overloading_holKernel.instMonadM,st_ex_bind,hx] at he
    cases rx with
    | M_failure e => cases he; exact ⟨rfl,by simp⟩
    | M_success x =>
      obtain ⟨htx,rfl⟩ := hox x rfl
      cases hy : mk_comb (_,_) s with
      | mk ry sy =>
        obtain ⟨hsy,_,hoy⟩ := mk_comb_thm _ _ s ry sy defs ⟨hy,ht1.2.1,ht2.2.1,hs⟩
        subst sy
        simp only [hy] at he
        cases ry with
        | M_failure e => cases he; exact ⟨rfl,by simp⟩
        | M_success y =>
          obtain ⟨hty,rfl⟩ := hoy y rfl
          have hp := proves.MK_COMB h1 h2 (term_ok_welltyped _ _ htx)
          have ht := (THM_thm _ _ _ hp).2
          have htypes := ((term_ok_equation _ _ _ (CONTEXT_std_sig defs hs.2.1)).mp ht).2.2
          have htypes' := (term_type_thm defs _ ⟨hs.2.1,htx⟩).1.trans
            (htypes.symm.trans (term_type_thm defs _ ⟨hs.2.1,hty⟩).1.symm)
          simp only [Aux.M15PartB.mk_eq_result defs _ _ s htx hty hs htypes',st_ex_return] at he
          cases he
          refine ⟨rfl,?_⟩
          intro th he; cases he
          exact hp

/- HOL4: (ABS tm th1 s = (res, s')) /\
  TERM defs tm /\
  THM defs th1 /\
  STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem ABS_thm :
    ∀ tm th1 s res s' defs,
      (ABS tm th1 s = (res, s')) ∧
      TERM defs tm ∧
      THM defs th1 ∧
      STATE defs s →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  intro tm th1 s res s' defs
  fun_cases ABS tm th1 <;> rintro ⟨he,hv,hth,hs⟩
  all_goals try simp only [ABS] at he
  all_goals try split at he
  all_goals try split at he
  all_goals try (solve | simp only [raise_Fail] at he; cases he; constructor <;> simp)
  rename_i hn hfree
  have heqname : _ = mlit "=" := Classical.byContradiction hn
  subst heqname
  have ht := (THM_thm _ _ _ hth).2
  have hty := TERM_Eq_x defs s _ _ ⟨hs,ht.1⟩
  rw [← hty] at hth
  cases tm <;> simp only [mk_abs,is_var,if_true,if_false,
    overloading_holKernel.instMonadM,st_ex_bind,st_ex_return] at he
  all_goals try (solve | simp only [raise_Fail] at he; cases he; constructor <;> simp)
  rename_i n ty
  have hequiv : vfree_in (Var n ty) = VFREE_IN (Var n ty) := by
    funext t
    exact propext (overloading_holSyntaxExtra.vfree_in_thm n ty t).symm
  rw [hequiv] at hfree
  have hp := proves.ABS (th := thyof defs) hfree hv hth
  have htp := (THM_thm _ _ _ hp).2
  have htypes := ((term_ok_equation _ _ _ (CONTEXT_std_sig defs hs.2.1)).mp htp).2.2
  have htx := htp.1.2.1
  have hty := htp.2.1
  have htypes' := (term_type_thm defs _ ⟨hs.2.1,htx⟩).1.trans
    (htypes.symm.trans (term_type_thm defs _ ⟨hs.2.1,hty⟩).1.symm)
  simp only [Aux.M15PartB.mk_eq_result defs _ _ s htx hty hs htypes',st_ex_return] at he
  cases he
  refine ⟨rfl,?_⟩
  intro th he; cases he
  exact hp

/- HOL4: (BETA tm s = (res, s')) /\
  TERM defs tm /\
  STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem BETA_thm :
    ∀ tm s res s' defs,
      (BETA tm s = (res, s')) ∧
      TERM defs tm ∧
      STATE defs s →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  intro tm s res s' defs
  fun_cases BETA tm <;> rintro ⟨he,ht,hs⟩
  all_goals try simp only [BETA] at he
  all_goals try split at he
  all_goals try (solve | simp only [raise_Fail] at he; cases he; constructor <;> simp)
  obtain ⟨n,ty,hv,hty,hb⟩ := ht.1
  cases hv
  have hr := Aux.M15PartB.mk_eq_result defs _ _ s ht hb hs (by simp [term_type])
  simp only [overloading_holKernel.instMonadM,st_ex_bind,hr,st_ex_return] at he
  cases he
  refine ⟨rfl,?_⟩
  intro th he; cases he
  exact proves.BETA (extends_theory_ok _ _ hs.2.1 init_theory_ok) hty hb

/- HOL4: (ASSUME tm s = (res, s')) /\
  TERM defs tm /\
  STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem ASSUME_thm :
    ∀ tm s res s' defs,
      (ASSUME tm s = (res, s')) ∧
      TERM defs tm ∧
      STATE defs s →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  rintro tm s res s' defs ⟨he,ht,hs⟩
  simp only [ASSUME,overloading_holKernel.instMonadM,st_ex_bind,
    type_of_thm defs s tm ⟨ht,hs⟩,Aux.M15PartB.bool_ty_result defs s hs] at he
  split at he
  · rename_i hty
    simp only [st_ex_return] at he
    cases he
    refine ⟨rfl,?_⟩
    intro th he; cases he
    apply proves.ASSUME (extends_theory_ok _ _ hs.2.1 init_theory_ok) _ ht
    obtain ⟨ty,h⟩ := term_ok_welltyped _ _ ht
    have hh := (term_type_thm defs tm ⟨hs.2.1,ht⟩).1.trans (Aux.M15PartB.typed_typeof h)
    simpa [← hh,hty] using h
  · simp only [raise_Fail] at he
    cases he
    exact ⟨rfl,by simp⟩

/- HOL4: THM defs th1 /\ THM defs th2 /\ STATE defs s /\
    (EQ_MP th1 th2 s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem EQ_MP_thm :
    ∀ defs th1 th2 s res s',
      THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
        (EQ_MP th1 th2 s = (res, s')) →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  intro defs th1 th2 s res s'
  fun_cases EQ_MP th1 th2 <;> rintro ⟨h1,h2,hs,he⟩
  all_goals try simp only [EQ_MP] at he
  all_goals try split at he
  all_goals simp only [overloading_holKernel.instMonadM,raise_Fail,st_ex_return] at he
  all_goals cases he
  all_goals try (solve | constructor <;> simp)
  refine ⟨rfl,?_⟩
  intro th he; cases he
  have ht1 := (THM_thm _ _ _ h1).2
  have ht2 := (THM_thm _ _ _ h2).2
  rename_i hguard
  rcases hguard with ⟨rfl,hac⟩
  have hty := TERM_Eq_x defs s _ _ ⟨hs,ht1.1⟩
  rw [← hty] at h1
  apply proves.EQ_MP h1 h2
  exact (aconv_thm defs s _ _ () ⟨hs,ht1.1.2.1,ht2⟩) ▸ hac

/- HOL4: THM defs th1 /\ THM defs th2 /\ STATE defs s /\
    (DEDUCT_ANTISYM_RULE th1 th2 s = (res, s')) ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem DEDUCT_ANTISYM_RULE_thm :
    ∀ defs th1 th2 s res s',
      THM defs th1 ∧ THM defs th2 ∧ STATE defs s ∧
        (DEDUCT_ANTISYM_RULE th1 th2 s = (res, s')) →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  rintro defs ⟨h,p⟩ ⟨k,q⟩ s res s' ⟨hp,hq,hs,he⟩
  have ht1 := (THM_thm _ _ _ hp).2
  have ht2 := (THM_thm _ _ _ hq).2
  have heq : term_type p = term_type q := by
    rw [(term_type_thm defs p ⟨hs.2.1,ht1⟩).1,
      (term_type_thm defs q ⟨hs.2.1,ht2⟩).1]
    exact (THM_term_ok_bool _ _ _ hp).1.2.trans (THM_term_ok_bool _ _ _ hq).1.2.symm
  simp only [DEDUCT_ANTISYM_RULE,overloading_holKernel.instMonadM,st_ex_bind,
    Aux.M15PartB.mk_eq_result defs p q s ht1 ht2 hs heq,st_ex_return] at he
  cases he
  refine ⟨rfl,?_⟩
  intro th he; cases he
  exact proves.DEDUCT_ANTISYM hp hq

/- HOL4: ∀f l s g defs res s'.
      (image f l s = (res,s')) ∧ STATE defs s ⇒
      EVERY (λx. ∀s. STATE defs s ⇒
                     ((f x s = (M_success (g x),s)))) l ⇒
      (s' = s) ∧ (res = M_success (term_image g l)) -/
theorem image_lemma_2120 {ε : Type} :
    ∀ (f : term → ml_monadBase.M hol_refs term ε) l s g defs res s',
        (image f l s = (res, s')) ∧ STATE defs s →
        EVERY (fun x => ∀ s, STATE defs s →
                       ((f x s = (M_success (g x), s)))) l →
        (s' = s) ∧ (res = M_success (term_image g l)) := by
  intro f l
  induction l with
  | nil =>
    rintro s g defs res s' ⟨he,_⟩ _
    cases he
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rintro s g defs res s' ⟨he,hs⟩ hf
    have hx := hf.1 s hs
    cases ht : image f xs s with
    | mk r t =>
      obtain ⟨hstate,hr⟩ := ih s g defs r t ⟨ht,hs⟩ hf.2
      subst t
      subst r
      simp only [image,st_ex_bind,hx,ht,st_ex_return] at he
      cases he
      exact ⟨rfl,rfl⟩

/- HOL4: EVERY (\(t1,t2). TYPE defs t1 /\ TYPE defs t2) theta /\
    THM defs th1 /\ STATE defs s /\
    (INST_TYPE theta th1 s = (res, s')) ==>
    (s' = s) /\ ?th. (res = M_success th) /\ THM defs th -/
theorem INST_TYPE_thm :
    ∀ defs theta th1 s res s',
      EVERY (fun (t1, t2) => TYPE defs t1 ∧ TYPE defs t2) theta ∧
        THM defs th1 ∧ STATE defs s ∧
        (INST_TYPE theta th1 s = (res, s')) →
        (s' = s) ∧ ∃ th, (res = M_success th) ∧ THM defs th := by
  rintro defs theta ⟨h,p⟩ s res s' ⟨hi,hth,hs,he⟩
  have ht := THM_thm _ _ _ hth
  have hf : ∀ x s, TERM defs x → STATE defs s →
      inst theta x s = (M_success (overloading_holSyntax.INST theta x),s) := by
    intro x t hx hstate
    cases hh : inst theta x t with
    | mk r u =>
      obtain ⟨hu,hr,_⟩ := inst_thm defs theta x t r u ⟨hi,hx,hstate,hh⟩
      subst u
      subst r
      rfl
  have hall : EVERY (fun x => ∀ t, STATE defs t →
      inst theta x t = (M_success (overloading_holSyntax.INST theta x),t)) h := by
    apply (Aux.M15PartB.every_iff _ _).mpr
    intro x hx t hstate
    exact hf x t ((Aux.M15PartB.every_iff _ _).mp ht.1 x hx) hstate
  cases hh : image (inst theta) h s with
  | mk r t =>
    obtain ⟨hts,hr⟩ := image_lemma_2120 _ h s (overloading_holSyntax.INST theta) defs r t ⟨hh,hs⟩ hall
    subst t
    subst r
    simp only [INST_TYPE,overloading_holKernel.instMonadM,st_ex_bind,hh,hf p s ht.2 hs,st_ex_return] at he
    cases he
    refine ⟨rfl,_,rfl,?_⟩
    apply proves.INST_TYPE (th := thyof defs) _ hth
    apply (Aux.M15PartB.every_iff _ _).mpr
    intro ty hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact ((Aux.M15PartB.every_iff _ _).mp hi q hq).1

/- HOL4: ∀f l s g defs res s'.
      (image f l s = (res,s')) ∧ STATE defs s ⇒
      EVERY (λx. ∀s. STATE defs s ⇒
                     ∃r s'. ((f x s = (r,s))) ∧
                            (∀t. (r = M_success t) ⇒ (t = g x))) l ⇒
      (s' = s) ∧ ∀ts. (res = M_success ts) ⇒ (ts = term_image g l) -/
theorem image_lemma_2175 {ε γ : Type} [Nonempty γ] :
    ∀ (f : term → ml_monadBase.M hol_refs term ε) l s g defs res s',
        (image f l s = (res, s')) ∧ STATE defs s →
        EVERY (fun x => ∀ s, STATE defs s →
                       ∃ r, ∃ s' : γ, ((f x s = (r, s))) ∧
                              (∀ t, (r = M_success t) → (t = g x))) l →
        (s' = s) ∧ ∀ ts, (res = M_success ts) → (ts = term_image g l) := by
  intro f l
  induction l with
  | nil =>
    rintro s g defs res s' ⟨he,_⟩ _
    cases he
    exact ⟨rfl,fun ts h => (exc.M_success.inj h).symm⟩
  | cons x xs ih =>
    rintro s g defs res s' ⟨he,hs⟩ hf
    obtain ⟨r,_,hx,hgx⟩ := hf.1 s hs
    simp only [image,st_ex_bind,hx] at he
    cases r with
    | M_failure e =>
      cases he
      exact ⟨rfl,by simp⟩
    | M_success y =>
      have hy := hgx y rfl
      subst y
      cases ht : image f xs s with
      | mk r t =>
        obtain ⟨hstate,hr⟩ := ih s g defs r t ⟨ht,hs⟩ hf.2
        subst t
        simp only [ht] at he
        cases r with
        | M_failure e =>
          cases he
          exact ⟨rfl,by simp⟩
        | M_success ys =>
          have hy := hr ys rfl
          subst ys
          simp only [st_ex_return] at he
          cases he
          exact ⟨rfl,fun ts h => (exc.M_success.inj h).symm⟩

/- HOL4: (INST theta th1 s = (res, s')) /\
  EVERY (\(t1,t2). TERM defs t1 /\ TERM defs t2) theta /\
  THM defs th1 /\ STATE defs s ==>
    (s' = s) /\ !th. (res = M_success th) ==> THM defs th -/
theorem INST_thm :
    ∀ theta th1 s res s' defs,
      (overloading_holKernel.INST theta th1 s = (res, s')) ∧
      EVERY (fun (t1, t2) => TERM defs t1 ∧ TERM defs t2) theta ∧
      THM defs th1 ∧ STATE defs s →
        (s' = s) ∧ ∀ th, (res = M_success th) → THM defs th := by
  rintro theta ⟨h,p⟩ s res s' defs ⟨he,hi,hth,hs⟩
  have ht := THM_thm _ _ _ hth
  have hall : EVERY (fun x => ∀ t, STATE defs t →
      ∃ r, ∃ _u : Unit, vsubst theta x t = (r,t) ∧
        ∀ y, r = M_success y → y = VSUBST theta x) h := by
    apply (Aux.M15PartB.every_iff _ _).mpr
    intro x hx t hstate
    cases hh : vsubst theta x t with
    | mk r u =>
      obtain ⟨hu,hval⟩ := vsubst_thm defs theta x t r u
        ⟨hi,(Aux.M15PartB.every_iff _ _).mp ht.1 x hx,hstate,hh⟩
      subst u
      exact ⟨r,(),rfl,fun y hy => (hval y hy).2.1⟩
  cases hh : image (vsubst theta) h s with
  | mk r t =>
    obtain ⟨hstate,hval⟩ := image_lemma_2175 (γ := Unit) _ h s (VSUBST theta) defs r t ⟨hh,hs⟩ hall
    subst t
    simp only [overloading_holKernel.INST,overloading_holKernel.instMonadM,st_ex_bind,hh] at he
    cases r with
    | M_failure e => cases he; exact ⟨rfl,by simp⟩
    | M_success k =>
      have hk := hval k rfl
      subst k
      cases hc : vsubst theta p s with
      | mk rc u =>
        obtain ⟨hu,hvalc⟩ := vsubst_thm defs theta p s rc u ⟨hi,ht.2,hs,hc⟩
        subst u
        simp only [hc] at he
        cases rc with
        | M_failure e => cases he; exact ⟨rfl,by simp⟩
        | M_success q =>
          obtain ⟨_,rfl,hgood⟩ := hvalc q rfl
          simp only [st_ex_return] at he
          cases he
          refine ⟨rfl,?_⟩
          intro th he; cases he
          apply proves.INST (th := thyof defs) _ hth
          intro x y hm
          obtain ⟨n,ty,heq,hty⟩ := (Aux.M15PartB.every_iff _ _).mp hgood (y,x) hm
          exact ⟨n,ty,heq,hty,((Aux.M15PartB.every_iff _ _).mp hi (y,x) hm).1⟩

/- HOL4: !xs ys. ALL_DISTINCT (xs ++ ys) ==> DISJOINT (set xs) (set ys) -/
theorem ALL_DISTINCT_DISJOINT {α : Type} :
    ∀ (xs ys : List α), ALL_DISTINCT (xs ++ ys) → DISJOINT (LIST_TO_SET xs) (LIST_TO_SET ys) := by
  intro xs ys h
  have hd := List.nodup_append.mp ((Aux.M15PartB.distinct_iff _).mp h)
  funext x
  apply propext
  constructor
  · intro hx; exact False.elim (hd.2.2 x hx.1 x hx.2 rfl)
  · intro hx; exact False.elim hx

/- HOL4: STATE (d::defs) s /\ TYPE defs ty ==> TYPE (d::defs) ty -/
theorem TYPE_CONS_EXTEND :
    ∀ d defs s ty, STATE (d :: defs) s ∧ TYPE defs ty → TYPE (d :: defs) ty := by
  rintro d defs s ty ⟨hs,ht⟩
  have he := extends_trans _ _ _ ⟨hs.2.1,init_ctxt_extends⟩
  have hx := extends_NIL_APPEND_extends [d] defs he
  exact type_ok_extend _ _ _ ⟨(extends_sub _ _ hx).2.1,ht⟩

/- HOL4: STATE (ds++defs) s /\ TYPE defs ty ==> TYPE (ds++defs) ty -/
theorem TYPE_APPEND_EXTEND :
    ∀ ds defs s ty, STATE (ds ++ defs) s ∧ TYPE defs ty → TYPE (ds ++ defs) ty := by
  rintro ds defs s ty ⟨hs,ht⟩
  have he := extends_trans _ _ _ ⟨hs.2.1,init_ctxt_extends⟩
  have hx := extends_NIL_APPEND_extends ds defs he
  exact type_ok_extend _ _ _ ⟨(extends_sub _ _ hx).2.1,ht⟩

/- HOL4: STATE (d::defs) s /\ TERM defs tm ==> TERM (d::defs) tm -/
theorem TERM_CONS_EXTEND :
    ∀ d defs s tm, STATE (d :: defs) s ∧ TERM defs tm → TERM (d :: defs) tm := by
  rintro d defs s tm ⟨hs,ht⟩
  have he := extends_trans _ _ _ ⟨hs.2.1,init_ctxt_extends⟩
  have hx := extends_NIL_APPEND_extends [d] defs he
  exact term_ok_extend _ _ _ _ _ ⟨(extends_sub _ _ hx).2.1,(extends_sub _ _ hx).1,ht⟩

/- HOL4: STATE (ds++defs) s /\ TERM defs tm ==> TERM (ds++defs) tm -/
theorem TERM_APPEND_EXTEND :
    ∀ ds defs s tm, STATE (ds ++ defs) s ∧ TERM defs tm → TERM (ds ++ defs) tm := by
  rintro ds defs s tm ⟨hs,ht⟩
  have he := extends_trans _ _ _ ⟨hs.2.1,init_ctxt_extends⟩
  have hx := extends_NIL_APPEND_extends ds defs he
  exact term_ok_extend _ _ _ _ _ ⟨(extends_sub _ _ hx).2.1,(extends_sub _ _ hx).1,ht⟩

/- HOL4: ∀ls acc. (first_dup ls acc = NONE) ⇒ ALL_DISTINCT ls ∧ (∀x. MEM x ls ⇒ ¬MEM x acc) -/
theorem first_dup_thm {α : Type} :
    ∀ (ls acc : List α), (first_dup ls acc = none) → ALL_DISTINCT ls ∧ (∀ x, MEM x ls → ¬MEM x acc) := by
  intro ls
  induction ls with
  | nil => intro acc _; exact ⟨True.intro,by simp [MEM]⟩
  | cons x xs ih =>
    intro acc he
    simp only [first_dup] at he
    split at he
    · contradiction
    · rename_i hn
      obtain ⟨hd,hdis⟩ := ih _ he
      refine ⟨⟨?_,hd⟩,?_⟩
      · intro hx; exact hdis x hx List.mem_cons_self
      · intro y hy ha
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hn ha
        · exact hdis y hy (List.mem_cons_of_mem x ha)

/- HOL4: ∀ls acc. (first_dup ls acc = SOME x) ⇒ ¬ALL_DISTINCT (ls++acc) -/
theorem first_dup_SOME {α : Type} :
    ∀ (x : α), ∀ ls acc, (first_dup ls acc = some x) → ¬ALL_DISTINCT (ls ++ acc) := by
  intro x ls
  induction ls with
  | nil => intro acc he; cases he
  | cons a ls ih =>
    intro acc he hd
    have hn := (Aux.M15PartB.distinct_iff _).mp hd
    simp only [List.cons_append,List.nodup_cons] at hn
    simp only [first_dup] at he
    split at he
    · rename_i ha
      exact hn.1 (List.mem_append_right _ ha)
    · apply ih (a::acc) he
      apply (Aux.M15PartB.distinct_iff _).mpr
      have ht := List.nodup_append.mp hn.2
      apply List.nodup_append.mpr
      refine ⟨ht.1, List.nodup_cons.mpr ⟨?_,ht.2.1⟩, ?_⟩
      · intro ha; exact hn.1 (List.mem_append_right _ ha)
      · intro u hu v hv heq
        rcases List.mem_cons.mp hv with rfl | hv
        · subst u; exact hn.1 (List.mem_append_left _ hu)
        · exact ht.2.2 u hu v hv heq

/- HOL4: ∀ls s res s'. (add_constants ls s = (res,s')) ⇒
      (∀u. (res = M_success u) ∧ ALL_DISTINCT (MAP FST s.the_term_constants) ⇒
           ALL_DISTINCT (MAP FST ls ++ MAP FST s.the_term_constants) ∧
           (s' = s with the_term_constants := ls++s.the_term_constants)) ∧
      (∀msg. (res = M_failure msg) ⇒ (s' = s) ∧ (¬ALL_DISTINCT (MAP FST ls ++ MAP FST s.the_term_constants))) -/
theorem add_constants_thm :
    ∀ ls s res s', (add_constants ls s = (res, s')) →
        (∀ u, (res = M_success u) ∧ ALL_DISTINCT (MAP Prod.fst s.the_term_constants) →
             ALL_DISTINCT (MAP Prod.fst ls ++ MAP Prod.fst s.the_term_constants) ∧
             (s' = { s with the_term_constants := ls ++ s.the_term_constants })) ∧
        (∀ msg, (res = M_failure msg) → (s' = s) ∧ (¬ALL_DISTINCT (MAP Prod.fst ls ++ MAP Prod.fst s.the_term_constants))) := by
  intro ls s res s' he
  simp only [add_constants,overloading_holKernel.instMonadM,st_ex_bind,get_the_term_constants] at he
  cases hd : first_dup (MAP Prod.fst ls) (MAP Prod.fst s.the_term_constants) with
  | some n =>
    simp only [hd,raise_Fail] at he
    cases he
    exact ⟨by simp,fun msg _ => ⟨rfl,first_dup_SOME n _ _ hd⟩⟩
  | none =>
    simp only [hd,set_the_term_constants] at he
    cases he
    refine ⟨?_,by simp⟩
    rintro u ⟨_,hs⟩
    refine ⟨?_,rfl⟩
    obtain ⟨hls,hcross⟩ := first_dup_thm _ _ hd
    apply (Aux.M15PartB.distinct_iff _).mpr
    apply List.nodup_append.mpr
    refine ⟨(Aux.M15PartB.distinct_iff _).mp hls,(Aux.M15PartB.distinct_iff _).mp hs,?_⟩
    intro x hx y hy heq
    exact hcross x hx (heq ▸ hy)

/- HOL4: ∀ls s res s'. (check_overloads ls s = (res,s')) ⇒
     ((res = M_success ()) ⇒
          (∀name ty. MEM (name,ty) ls ==> ?ty'. MEM (NewConst name ty') s.the_context /\ is_instance ty' ty /\ (ALOOKUP (s.the_term_constants) name = SOME ty') /\ ~is_reserved_name name) ∧
          (s' = s)) ∧
     (∀msg. (res = M_failure msg) ⇒ (s' = s)) -/
theorem check_overloads_thm :
    ∀ ls s res s', (check_overloads ls s = (res, s')) →
       ((res = M_success ()) →
            (∀ name ty, MEM (name, ty) ls → ∃ ty',
               MEM (NewConst name ty') s.the_context ∧ is_instance ty' ty ∧
               ALOOKUP s.the_term_constants name = some ty' ∧ ¬is_reserved_name name) ∧
            (s' = s)) ∧
       (∀ msg, (res = M_failure msg) → (s' = s)) := by
  intro ls s res s' he
  letI instCheck : Monad M := overloading_holKernel.instMonadM
  let f : (mlstring × type) → M Prop := fun (n,t) => (do
    let err : String → M Prop := fun msg =>
      failwith (strcat (strcat (mlit "check_overloads: ") n) (mlit msg))
    match ALOOKUP s.the_term_constants n with
    | none => err " must be declared."
    | some u =>
      match instance_subst [(t,u)] [] [] with
      | none => err " definition is not an instance of its declared type."
      | some _ =>
        let ctxt ← get_the_context
        if ¬ EXISTS (fun x => NewConst n u = x) ctxt then
          err " was introduced with definition, not declaration."
        else if is_reserved_name n then err " is a reserved name."
        else return True : M Prop)
  change st_ex_bind («forall» f ls) (fun _ => st_ex_return ()) s = (res,s') at he
  have hf : ∀ p, ∃ r, f p s = (r,s) := by
    rintro ⟨n,t⟩
    dsimp only [f,instCheck,overloading_holKernel.instMonadM]
    cases hl : ALOOKUP s.the_term_constants n with
    | none => exact ⟨_,rfl⟩
    | some u =>
      simp only at *
      cases hi : instance_subst [(t,u)] [] [] with
      | none => exact ⟨_,rfl⟩
      | some sub =>
        simp only [st_ex_bind,get_the_context]
        by_cases hx : EXISTS (fun x => NewConst n u = x) s.the_context
        · by_cases hn : is_reserved_name n <;> simp [hx,hn,st_ex_return,raise_Fail]
        · simp [hx,raise_Fail]
  have hok (n : mlstring) (t : type) (h : (f (n,t) s).1 = M_success True) :
      ∃ u, MEM (NewConst n u) s.the_context ∧ is_instance u t ∧
        ALOOKUP s.the_term_constants n = some u ∧ ¬is_reserved_name n := by
    dsimp only [f,instCheck,overloading_holKernel.instMonadM,st_ex_bind,get_the_context] at h
    cases hl : ALOOKUP s.the_term_constants n with
    | none => simp [hl,raise_Fail] at h
    | some u =>
      simp only [hl] at h
      cases hi : instance_subst [(t,u)] [] [] with
      | none => simp [hi,raise_Fail] at h
      | some sub =>
        simp only [hi,st_ex_bind,get_the_context] at h
        by_cases hx : EXISTS (fun x => NewConst n u = x) s.the_context
        · by_cases hn : is_reserved_name n
          · simp [hx,hn,raise_Fail] at h
          · obtain ⟨x,hm,hx'⟩ := EXISTS_IMP _ _ hx
            cases hx'
            exact ⟨u,hm,⟨sub.1,instance_subst_soundness u t sub.1 sub.2 hi⟩,rfl,hn⟩
        · simp [hx,raise_Fail] at h
  have hft : ∀ p b, (f p s).1 = M_success b → b = True := by
    rintro ⟨n,t⟩ b hb
    dsimp only [f,instCheck,overloading_holKernel.instMonadM] at hb
    cases hl : ALOOKUP s.the_term_constants n with
    | none => simp [hl,raise_Fail] at hb
    | some u =>
      simp only [hl] at hb
      cases hi : instance_subst [(t,u)] [] [] with
      | none => simp [hi,raise_Fail] at hb
      | some sub =>
        simp only [hi,st_ex_bind,get_the_context] at hb
        split at hb
        · simp [raise_Fail] at hb
        · split at hb
          · simp [raise_Fail] at hb
          · simpa [st_ex_return] using hb.symm
  have hall : ∀ xs b, «forall» f xs s = (M_success b,s) →
      b = True ∧ EVERY (fun x => (f x s).1 = M_success True) xs := by
    intro xs
    induction xs with
    | nil =>
      intro b hh
      simp only [«forall»,st_ex_return,Prod.mk.injEq,exc.M_success.injEq] at hh
      exact ⟨hh.1.symm,True.intro⟩
    | cons x xs ih =>
      intro b hh
      obtain ⟨r,hr⟩ := hf x
      simp only [«forall»,st_ex_bind,hr] at hh
      cases r with
      | M_failure ex => cases hh
      | M_success p =>
        have hp := hft x p (congrArg Prod.fst hr)
        cases hp
        simp only [if_pos True.intro] at hh
        obtain ⟨hb,ht⟩ := ih b hh
        exact ⟨hb,⟨by simpa [hr],ht⟩⟩
  cases hh : «forall» f ls s with
  | mk r t =>
    have hstate := (forall_thm r t f s ls hh hf).1
    subst t
    cases r with
    | M_failure ex =>
      simp only [st_ex_bind,hh] at he
      cases he
      exact ⟨by simp,fun _ _ => rfl⟩
    | M_success b =>
      simp only [st_ex_bind,hh,st_ex_return] at he
      cases he
      refine ⟨fun _ => ⟨?_,rfl⟩,by simp⟩
      intro n ty hm
      exact hok n ty ((Aux.M15PartB.every_iff _ _).mp (hall ls b hh).2 (n,ty) hm)

/- HOL4: holKernel$tyvars = holSyntax$tyvars -/
theorem tyvars_EQ_thm :
    overloading_holKernel.tyvars = overloading_holSyntax.tyvars := by
  funext ty; exact Aux.M15PartB.kernel_tyvars_eq ty

/- HOL4: !r l. LIST_REL (\x y. x = f y) l r ==> (MAP f r = l) -/
theorem LIST_REL_MAP_EQ {α β : Type} :
    ∀ (f : α → β), ∀ r l, LIST_REL (fun x y => x = f y) l r → (MAP f r = l) := by
  intro f r
  induction r with
  | nil => intro l h; cases l <;> simp_all [LIST_REL]
  | cons x xs ih =>
    intro l h
    cases l with
    | nil => exact False.elim h
    | cons y ys => simp only [MAP, List.map_cons, h.1, ih ys h.2]

/- HOL4: (LIST_REL (λx y. P x) xs ys ⇔ (LENGTH xs = LENGTH ys) ∧ EVERY P xs) ∧
  (LIST_REL (λx y. Q y) xs ys ⇔ (LENGTH xs = LENGTH ys) ∧ EVERY Q ys) -/
theorem LIST_REL_EVERY {α β : Type} :
    ∀ (P : α → Prop) (Q : β → Prop) xs ys,
      (LIST_REL (fun x y => P x) xs ys ↔ (LENGTH xs = LENGTH ys) ∧ EVERY P xs) ∧
      (LIST_REL (fun x y => Q y) xs ys ↔ (LENGTH xs = LENGTH ys) ∧ EVERY Q ys) := by
  intro P Q xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [LIST_REL,LENGTH,EVERY]
  | cons x xs ih =>
    intro ys; cases ys with
    | nil => simp [LIST_REL,LENGTH]
    | cons y ys =>
      obtain ⟨hp,hq⟩ := ih ys
      simp only [LIST_REL,LENGTH,List.length_cons,Nat.add_right_cancel_iff,EVERY]
      rw [hp,hq]
      simp [LENGTH,and_left_comm,and_assoc]

/- HOL4: THM defs th /\ STATE defs s ==>
    case new_specification th s of
    | (M_failure exn, s') => (s' = s)
    | (M_success th, s') => (?d. THM (d::defs) th /\
                              STATE (d::defs) s' /\
                              !th. THM defs th ==> THM (d::defs) th) -/
end overloading_holKernelProof

namespace Aux.M15PartB
open HOL mlstring overloading_holSyntax overloading_holSyntaxExtra
  overloading_holKernel overloading_holKernelProof ml_monadBase

theorem map_state_rel {α β σ ε : Type} (f : α → ml_monadBase.M σ β ε)
    (P : α → Prop) (R : α → β → Prop) (xs : List α) (s : σ)
    (hp : EVERY P xs)
    (hf : ∀ x, P x → ∃ r, f x s = (r,s) ∧ ∀ y, r = M_success y → R x y) :
    ∃ r, map f xs s = (r,s) ∧ ∀ ys, r = M_success ys → LIST_REL R xs ys := by
  induction xs with
  | nil => exact ⟨_,rfl,by intro ys h; cases h; trivial⟩
  | cons x xs ih =>
    obtain ⟨r,hr,hx⟩ := hf x hp.1
    obtain ⟨rs,hrs,ht⟩ := ih hp.2
    cases r with
    | M_failure e => exact ⟨M_failure e,by simp [map,st_ex_bind,hr],by simp⟩
    | M_success y =>
      cases rs with
      | M_failure e => exact ⟨M_failure e,by simp [map,st_ex_bind,hr,hrs],by simp⟩
      | M_success ys =>
        refine ⟨M_success (y::ys),by simp [map,st_ex_bind,hr,hrs,st_ex_return],?_⟩
        intro zs h; cases h
        exact ⟨hx y rfl,ht ys rfl⟩

def read_spec_entry (badClosed badVars : mlstring → mlstring) (e : term) :
    overloading_holKernel.M ((mlstring × type) × term) :=
  st_ex_bind (dest_eq e) fun (l,r) =>
    st_ex_bind (dest_var l) fun (s,t) =>
      if ¬ freesin [] r then failwith (badClosed s)
      else if ¬ subset (type_vars_in_term r) (overloading_holKernel.tyvars t) then
        failwith (badVars s)
      else st_ex_return ((s,t),r)

def spec_valid (defs : List update) (a : (mlstring × type) × term) : Prop :=
  has_type a.2 a.1.2 ∧ CLOSED a.2 ∧
    (∀ v, MEM v (tvars a.2) → MEM v (overloading_holKernel.tyvars (typeof a.2))) ∧
    TERM defs a.2 ∧ TYPE defs a.1.2

theorem read_spec_entry_thm (defs : List update) (e : term) (s : hol_refs)
    (he : TERM defs e) (hs : STATE defs s) (badClosed badVars : mlstring → mlstring) :
    ∃ r, read_spec_entry badClosed badVars e s = (r,s) ∧
      ∀ a, r = M_success a →
        e = equation (Var a.1.1 a.1.2) a.2 ∧ spec_valid defs a := by
  cases hh : dest_eq e s with
  | mk r t =>
    obtain ⟨rfl,hparts⟩ := dest_eq_thm e s r t defs ⟨hh,he,hs⟩
    simp only [read_spec_entry,overloading_holKernel.instMonadM,st_ex_bind,hh]
    cases r with
    | M_failure ex => exact ⟨_,rfl,by simp⟩
    | M_success p =>
      rcases p with ⟨l,r⟩
      obtain ⟨hl,hr,rfl⟩ := hparts l r rfl
      cases l <;> simp only [overloading_holKernel.dest_var,
        overloading_holKernel.instMonadM,st_ex_bind,raise_Fail,st_ex_return]
      all_goals try exact ⟨_,rfl,by simp⟩
      rename_i n ty
      by_cases hc : freesin [] r
      · simp only [hc,not_true_eq_false,if_false]
        by_cases hv : subset (type_vars_in_term r) (overloading_holKernel.tyvars ty)
        · simp only [hv,not_true_eq_false,if_false,st_ex_return]
          refine ⟨_,rfl,?_⟩
          intro a ha; cases ha
          have hty := ((term_ok_equation _ _ _ (CONTEXT_std_sig defs hs.2.1)).mp he).2.2
          change typeof r = ty at hty
          have htyped : has_type r ty := by
            obtain ⟨u,hu⟩ := term_ok_welltyped _ _ hr
            have ht := (typed_typeof hu).symm.trans hty
            exact ht ▸ hu
          refine ⟨rfl,htyped,?_,?_,hr,hl⟩
          · intro x t hx
            exact List.not_mem_nil (freesin_IMP defs x t r [] ⟨hc,hr,hx⟩)
          · intro v hm
            have hm' : MEM v (type_vars_in_term r) := by rwa [MEM_type_vars_in_term]
            have hv' := (every_iff _ _).mp hv v hm'
            simpa [hty] using hv'
        · exact ⟨M_failure (Fail (badVars n)),by simp [hv,raise_Fail],by simp⟩
      · exact ⟨M_failure (Fail (badClosed n)),by simp [hc,raise_Fail],by simp⟩

theorem spec_entries (defs : List update) (xs : List term) (ys : List ((mlstring × type) × term))
    (h : LIST_REL (fun e a => e = equation (Var a.1.1 a.1.2) a.2 ∧ spec_valid defs a) xs ys) :
    xs = ys.map (fun a => equation (Var a.1.1 a.1.2) a.2) ∧ EVERY (spec_valid defs) ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL,EVERY]
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨he,hv⟩ := h.1
      obtain ⟨hes,hvs⟩ := ih ys h.2
      exact ⟨by simp [he,hes],hv,hvs⟩

theorem spec_types (defs : List update) (es : List ((mlstring × type) × term))
    (hv : EVERY (spec_valid defs) es) :
    es.map Prod.fst = (es.map fun a => (a.1.1,a.2)).map (fun a => (a.1,typeof a.2)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  have h := (every_iff _ _).mp hv a ha
  simp only [Function.comp_def,typed_typeof h.1]

theorem spec_updates (defs : List update) (eqs : List term) (p : term)
    (es : List ((mlstring × type) × term)) (ov : Prop) (hs : CONTEXT defs)
    (hp : proves (thyof defs,eqs) p)
    (he : eqs = es.map (fun a => equation (Var a.1.1 a.1.2) a.2))
    (hv : EVERY (spec_valid defs) es)
    (hf : freesin ((es.map Prod.fst).map mk_var) p)
    (hok : constspec_ok ov (es.map fun a => (a.1.1,a.2)) p defs) :
    updates (ConstSpec ov (es.map fun a => (a.1.1,a.2)) p) defs := by
  have htypes := spec_types defs es hv
  apply updates.new_specification
  · have hmap : MAP (fun a => equation (Var a.1 (typeof a.2)) a.2)
        (es.map fun a => (a.1.1,a.2)) = eqs := by
      rw [he]
      simp only [MAP,List.map_map]
      apply List.map_congr_left
      intro a ha
      simp only [Function.comp_def,typed_typeof ((every_iff _ _).mp hv a ha).1]
    rw [hmap]
    exact hp
  · apply (every_iff _ _).mpr
    intro t ht
    obtain ⟨⟨n,r⟩,hm,rfl⟩ := List.mem_map.mp ht
    obtain ⟨a,ha,hpair⟩ := List.mem_map.mp hm
    cases hpair
    have h := (every_iff _ _).mp hv a ha
    exact ⟨h.2.1,by simpa only [kernel_tyvars_eq] using h.2.2.1⟩
  · intro x ty hx
    rw [show MAP (fun a => (a.1,typeof a.2)) (es.map fun a => (a.1.1,a.2)) =
      es.map Prod.fst from htypes.symm]
    have hm := freesin_IMP defs x ty p _ ⟨hf,(proves_term_ok _ _ hp).2.1.1,hx⟩
    obtain ⟨⟨n,u⟩,hmember,hident⟩ := List.mem_map.mp hm
    have hpair : (n,u) = (x,ty) := Prod.ext (term.Var.inj hident).1 (term.Var.inj hident).2
    exact hpair ▸ hmember
  · exact hok

theorem spec_conclusion (defs : List update) (es : List ((mlstring × type) × term))
    (p : term) (ov : Prop) (hs : CONTEXT defs) (hp : TERM defs p)
    (hv : EVERY (spec_valid defs) es)
    (hu : updates (ConstSpec ov (es.map fun a => (a.1.1,a.2)) p) defs) :
    THM (ConstSpec ov (es.map fun a => (a.1.1,a.2)) p :: defs)
      (Sequent [] (vsubst_aux ((es.map Prod.fst).map fun a => (Const a.1 a.2,Var a.1 a.2)) p)) := by
  have hc : CONTEXT (ConstSpec ov (es.map fun a => (a.1.1,a.2)) p :: defs) :=
    RTC.step _ _ _ ⟨_,rfl,hu⟩ hs
  rw [show vsubst_aux ((es.map Prod.fst).map fun a => (Const a.1 a.2,Var a.1 a.2)) p =
      VSUBST ((es.map Prod.fst).map fun a => (Const a.1 a.2,Var a.1 a.2)) p from
    vsubst_aux_eq defs p hp _ (by
      intro a ha
      obtain ⟨⟨n,t⟩,_,rfl⟩ := List.mem_map.mp ha
      trivial)]
  apply proves.axioms (extends_theory_ok _ _ hc init_theory_ok)
  change _ ∈ VSUBST _ p :: axiom_list defs
  apply List.mem_cons.mpr
  left
  congr 1
  simp only [MAP,List.map_map]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_def,typed_typeof ((every_iff _ _).mp hv a ha).1]

end Aux.M15PartB

namespace overloading_holKernelProof
open HOL mlstring overloading_holSyntax overloading_holKernel ml_monadBase
open overloading_holSyntaxExtra holSyntaxCyclicity

theorem new_specification_thm :
    ∀ defs th s,
      THM defs th ∧ STATE defs s →
        match new_specification th s with
        | (M_failure exn, s') => (s' = s)
        | (M_success th, s') => (∃ d, THM (d :: defs) th ∧
                                  STATE (d :: defs) s' ∧
                                  ∀ th, THM defs th → THM (d :: defs) th) := by
  rintro defs ⟨eqs,p⟩ s ⟨hp,hs⟩
  let badClosed := fun n => strcat (strcat (mlit "new_specification: witness for ") n) (mlit " not closed")
  let badVars := fun n => strcat (strcat (mlit "new_specification: type variables for ") n)
    (mlit " not contained in the type")
  let f := Aux.M15PartB.read_spec_entry badClosed badVars
  obtain ⟨r,hr,hrel⟩ := Aux.M15PartB.map_state_rel f (TERM defs)
    (fun e a => e = equation (Var a.1.1 a.1.2) a.2 ∧ Aux.M15PartB.spec_valid defs a)
    eqs s (THM_thm defs eqs p hp).1
    (fun e he => Aux.M15PartB.read_spec_entry_thm defs e s he hs badClosed badVars)
  simp only [new_specification,overloading_holKernel.instMonadM]
  change (match st_ex_bind (map f eqs) _ s with
    | (M_failure _,t) => t = s
    | (M_success th,t) => ∃ d, THM (d::defs) th ∧ STATE (d::defs) t ∧
        ∀ th, THM defs th → THM (d::defs) th)
  simp only [st_ex_bind,hr]
  cases r with
  | M_failure ex => rfl
  | M_success es =>
    obtain ⟨he,hv⟩ := Aux.M15PartB.spec_entries defs eqs es (hrel es rfl)
    by_cases hf : freesin ((es.map Prod.fst).map mk_var) p
    · simp only [hf,not_true_eq_false,if_false]
      have hd := (STATE_ALL_DISTINCT defs s hs).2
      cases hh : add_constants (es.map Prod.fst) s with
      | mk r t =>
        have hac := add_constants_thm (es.map Prod.fst) s r t hh
        simp only [st_ex_bind,hh]
        cases r with
        | M_failure ex => exact (hac.2 ex rfl).1
        | M_success u =>
          cases u
          obtain ⟨hnew,rfl⟩ := hac.1 () ⟨rfl,hd⟩
          have hn := List.nodup_append.mp ((Aux.M15PartB.distinct_iff _).mp hnew)
          have hok : constspec_ok False (es.map fun a => (a.1.1,a.2)) p defs := by
            simp only [constspec_ok,if_false]
            refine ⟨?_,?_⟩
            · apply (Aux.M15PartB.distinct_iff _).mpr
              simpa only [MAP,List.map_map,Function.comp_def] using hn.1
            · intro n hm hdom
              have hm' : n ∈ MAP Prod.fst (es.map Prod.fst) := by
                simpa only [MAP,List.map_map,Function.comp_def] using hm
              change (FLOOKUP (alist_to_fmap (const_list defs)) n).isSome at hdom
              rw [Aux.M15PartB.lookup_alist,← hs.2.2.2.1] at hdom
              cases hl : ALOOKUP s.the_term_constants n with
              | none => simp [hl] at hdom
              | some ty =>
                have hm := (Aux.M15PartB.alookup_mem _ n ty hd).mp hl
                exact hn.2.2 n hm' n (List.mem_map.mpr ⟨(n,ty),hm,rfl⟩) rfl
          let d := ConstSpec False (es.map fun a => (a.1.1,a.2)) p
          have hu : updates d defs := Aux.M15PartB.spec_updates defs eqs p es False hs.2.1 hp he hv hf hok
          have hcontext : CONTEXT (d::defs) := RTC.step _ _ _ ⟨d,rfl,hu⟩ hs.2.1
          have htypes := Aux.M15PartB.spec_types defs es hv
          simp only [add_def,get_the_context,set_the_context,st_ex_bind,st_ex_return]
          refine ⟨d,Aux.M15PartB.spec_conclusion defs es p False hs.2.1
            (THM_thm defs eqs p hp).2 hv hu,?_,?_⟩
          · rcases hs with ⟨hctx,hct,htys,htms,haxs⟩
            simp only [STATE]
            refine ⟨by simp [d,hctx],hcontext,?_,?_,?_⟩
            · simpa [d,type_list,types_of_upd,FLAT,MAP] using htys
            · simpa [d,const_list,consts_of_upd,FLAT,MAP,← htypes] using
                congrArg (fun xs => es.map Prod.fst ++ xs) htms
            · simpa [d,axexts,axexts_of_upd,FLAT,MAP] using haxs
          · intro th hth
            cases th with
            | Sequent h c => exact updates_proves _ _ hu h c hth
    · simp only [hf,not_false_eq_true,if_true,raise_Fail]

/- HOL4: good_constspec_names (d::ctxt) =
  (good_constspec_names [d] ∧ good_constspec_names ctxt) -/
theorem good_constspec_names_CONS :
    ∀ d ctxt,
      good_constspec_names (d :: ctxt) =
      (good_constspec_names [d] ∧ good_constspec_names ctxt) := by
  intros
  apply propext
  simp only [good_constspec_names,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    exact ⟨fun o l p he => h o l p (.inl he),fun o l p he => h o l p (.inr he)⟩
  · rintro ⟨hd,hc⟩ o l p (he | he)
    · exact hd o l p he
    · exact hc o l p he

/- HOL4: ctxt extends init_ctxt ⇒
  good_constspec_names ctxt -/
theorem extends_IMP_good_constspec_names :
    ∀ ctxt,
      overloading_holSyntax.extends ctxt init_ctxt →
      good_constspec_names ctxt := by
  intro ctxt hc o l p hm
  rw [Aux.M15PartB.every_iff]
  intro t ht
  obtain ⟨⟨n,t⟩,hpair,rfl⟩ := List.mem_map.mp ht
  exact extends_update_ok_ConstSpec' ctxt o l p n t
    ⟨extends_trans _ _ _ ⟨hc,init_ctxt_extends⟩,hm,hpair⟩

/- HOL4: ∀x y P.
  (∀ty ty'. x = INL ty ∧ y = INL ty' ⇒ P) ∧
  (∀c ty d ty'. x = INR (Const c ty) ∧ y = INR (Const d ty') ⇒ P) ∧
  (∀v3 v8. x = INL v3 ∧ y = INR v8 ⇒ P) ∧
  (∀v11 v12 v1. x = INR (Var v11 v12) ∧ y = v1 ⇒ P) ∧
  (∀v13 v14 v27. x = INR (Const v13 v14) ∧ y = INL v27 ⇒ P) ∧
  (∀v13 v14 v31 v32. x = INR (Const v13 v14) ∧ y = INR (Var v31 v32) ⇒ P) ∧
  (∀v13 v14 v35 v36. x = INR (Const v13 v14) ∧ y = INR (Comb v35 v36) ⇒ P) ∧
  (∀v13 v14 v37 v38. x = INR (Const v13 v14) ∧ y = INR (Abs v37 v38) ⇒ P) ∧
  (∀v15 v16 v1. x = INR (Comb v15 v16) ∧ y = v1 ⇒ P) ∧
  (∀v17 v18 v1. x = INR (Abs v17 v18) ∧ y = v1 ⇒ P) ⇒ P -/
theorem unify_LR_cases :
    ∀ (x y : Node) (P : Prop),
    (∀ ty ty', x = Sum.inl ty ∧ y = Sum.inl ty' → P) ∧
    (∀ c ty d ty', x = Sum.inr (Const c ty) ∧ y = Sum.inr (Const d ty') → P) ∧
    (∀ v3 v8, x = Sum.inl v3 ∧ y = Sum.inr v8 → P) ∧
    (∀ v11 v12 v1, x = Sum.inr (Var v11 v12) ∧ y = v1 → P) ∧
    (∀ v13 v14 v27, x = Sum.inr (Const v13 v14) ∧ y = Sum.inl v27 → P) ∧
    (∀ v13 v14 v31 v32, x = Sum.inr (Const v13 v14) ∧ y = Sum.inr (Var v31 v32) → P) ∧
    (∀ v13 v14 v35 v36, x = Sum.inr (Const v13 v14) ∧ y = Sum.inr (Comb v35 v36) → P) ∧
    (∀ v13 v14 v37 v38, x = Sum.inr (Const v13 v14) ∧ y = Sum.inr (Abs v37 v38) → P) ∧
    (∀ v15 v16 v1, x = Sum.inr (Comb v15 v16) ∧ y = v1 → P) ∧
    (∀ v17 v18 v1, x = Sum.inr (Abs v17 v18) ∧ y = v1 → P) → P := by
  intro x y P h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  cases x with
  | inl a => cases y with
    | inl b => exact h1 a b ⟨rfl,rfl⟩
    | inr b => exact h3 a b ⟨rfl,rfl⟩
  | inr a => cases a with
    | Var n t => exact h4 n t y ⟨rfl,rfl⟩
    | Comb f a => exact h9 f a y ⟨rfl,rfl⟩
    | Abs v b => exact h10 v b y ⟨rfl,rfl⟩
    | Const c t => cases y with
      | inl b => exact h5 c t b ⟨rfl,rfl⟩
      | inr b => cases b with
        | Var n u => exact h6 c t n u ⟨rfl,rfl⟩
        | Const d u => exact h2 c t d u ⟨rfl,rfl⟩
        | Comb f a => exact h7 c t f a ⟨rfl,rfl⟩
        | Abs v b => exact h8 c t v b ⟨rfl,rfl⟩

/- HOL4: ∀tys1 tys2 tys3.
  EVERY (λ(x,y). TYPE ctxt x ∧ TYPE ctxt y) tys1 ∧
  EVERY (λ(x,y). TYPE ctxt x ∧ TYPE ctxt y) tys2 ∧
  (unify_types tys1 tys2 = SOME tys3) ⇒
  EVERY (λ(x,y). TYPE ctxt x ∧ TYPE ctxt y) tys3 -/
theorem unify_types_ok :
    ∀ ctxt,
      ∀ tys1 tys2 tys3,
      EVERY (fun (x, y) => TYPE ctxt x ∧ TYPE ctxt y) tys1 ∧
      EVERY (fun (x, y) => TYPE ctxt x ∧ TYPE ctxt y) tys2 ∧
      (unify_types tys1 tys2 = some tys3) →
      EVERY (fun (x, y) => TYPE ctxt x ∧ TYPE ctxt y) tys3 := by
  intro ctxt
  have hsub (i : Subst) (t : type)
      (hi : EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) i)
      (ht : TYPE ctxt t) : TYPE ctxt (TYPE_SUBST i t) := by
    apply type_ok_TYPE_SUBST _ _ _ ⟨ht,?_⟩
    apply (Aux.M15PartB.every_iff _ _).mpr
    intro u hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact ((Aux.M15PartB.every_iff _ _).mp hi p hp).1
  intro l s
  fun_induction unify_types l s with
  | case1 s =>
    rintro z ⟨_,hs,he⟩
    cases he
    exact hs
  | case2 a b ys l s hg ih =>
    rintro z ⟨hl,hs,he⟩
    exact ih z ⟨hl.2,hs,he⟩
  | case3 a xs b ys l s hg hn ih =>
    rintro z ⟨hl,hs,he⟩
    apply ih z ⟨?_,hs,he⟩
    have hz : EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) (ZIP (xs,ys)) := by
      have hxt := hl.1.1
      have hyt := hl.1.2
      simp only [TYPE, type_ok] at hxt hyt
      have hx := hxt.2
      have hy := hyt.2
      clear he ih hl hs hg hn hxt hyt
      induction xs generalizing ys with
      | nil => simp [ZIP,EVERY]
      | cons x xs ih =>
        cases ys with
        | nil => simp [ZIP,EVERY]
        | cons y ys =>
          simp only [ZIP, EVERY]
          exact ⟨⟨hx.1,hy.1⟩,ih ys hx.2 hy.2⟩
    apply (Aux.M15PartB.every_iff _ _).mpr
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (Aux.M15PartB.every_iff _ _).mp hz p hp
    · exact (Aux.M15PartB.every_iff _ _).mp hl.2 p hp
  | case4 => rintro z ⟨_,_,he⟩; cases he
  | case5 a xs b l s ih =>
    rintro z ⟨hl,hs,he⟩
    exact ih z ⟨⟨⟨hl.1.2,hl.1.1⟩,hl.2⟩,hs,he⟩
  | case6 a l s ih =>
    rintro z ⟨hl,hs,he⟩
    exact ih z ⟨hl.2,hs,he⟩
  | case7 => rintro z ⟨_,_,he⟩; cases he
  | case8 a t l s hn ho f ih =>
    rintro z ⟨hl,hs,he⟩
    simp only [List.map_subtype, List.unattach_attach] at ih
    have hi : EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) [(t,Tyvar a)] :=
      ⟨⟨hl.1.2,by simp [TYPE, type_ok]⟩,True.intro⟩
    apply ih z ⟨?_,?_,he⟩
    · apply (Aux.M15PartB.every_iff _ _).mpr
      intro p hp
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp hp
      have ht := (Aux.M15PartB.every_iff _ _).mp hl.2 (x,y) hm
      exact ⟨hsub _ _ hi ht.1,hsub _ _ hi ht.2⟩
    · refine ⟨⟨hl.1.2,hl.1.1⟩,?_⟩
      apply (Aux.M15PartB.every_iff _ _).mpr
      intro p hp
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp hp
      have ht := (Aux.M15PartB.every_iff _ _).mp hs (x,y) hm
      exact ⟨hsub _ _ hi ht.1,ht.2⟩

/- HOL4: ∀ctxt ty n n0 subst chr.
    TYPE ctxt ty ∧ EVERY (λ(x,y). TYPE ctxt x ∧ TYPE ctxt y) subst ⇒
    EVERY (λ(x,y). TYPE ctxt x ∧ TYPE ctxt y) (SND(normalise_tyvars_subst ty n n0 subst chr)) -/
theorem normalise_tyvars_subst_type_ok :
    ∀ ctxt ty n n0 subst chr,
      TYPE ctxt ty ∧ EVERY (fun (x, y) => TYPE ctxt x ∧ TYPE ctxt y) subst →
      EVERY (fun (x, y) => TYPE ctxt x ∧ TYPE ctxt y) (Prod.snd (normalise_tyvars_subst ty n n0 subst chr)) := by
  intro ctxt ty
  induction ty using Aux.M14PartA.tyInd with
  | var v =>
    rintro n n0 subst c ⟨_,hs⟩
    rw [normalise_tyvars_subst]
    split
    · exact ⟨⟨by simp [TYPE, type_ok],by simp [TYPE, type_ok]⟩,hs⟩
    · exact hs
  | app name tys ih =>
    rintro n n0 subst c ⟨ht,hs⟩
    rw [normalise_tyvars_subst]
    simp only [TYPE, type_ok] at ht
    have hall : ∀ t ∈ tys, TYPE ctxt t := (Aux.M15PartB.every_iff _ _).mp ht.2
    have hfold : ∀ (ts : List {t // t ∈ tys}) (z : Nat × Subst),
        EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) z.2 →
        EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y)
          (ts.foldl (fun z t => normalise_tyvars_subst t.val z.1 n0 z.2 c) z).2 := by
      intro ts
      induction ts with
      | nil => intro z hz; exact hz
      | cons t ts hi =>
        intro z hz
        exact hi _ (ih t.val t.property z.1 n0 z.2 c ⟨hall _ t.property,hz⟩)
    exact hfold _ (n,subst) hs

/- HOL4: TYPE ctxt ty1 ∧ TYPE ctxt ty2 ∧
  (unify ty1 ty2 = SOME (u1,u2)) ⇒
  EVERY (λ(x,y). TYPE ctxt x ∧ TYPE ctxt y) u1 ∧
  EVERY (λ(x,y). TYPE ctxt x ∧ TYPE ctxt y) u2 -/
theorem unify_type_ok :
    ∀ ctxt ty1 ty2 u1 u2,
      TYPE ctxt ty1 ∧ TYPE ctxt ty2 ∧
      (unify ty1 ty2 = some (u1, u2)) →
      EVERY (fun (x, y) => TYPE ctxt x ∧ TYPE ctxt y) u1 ∧
      EVERY (fun (x, y) => TYPE ctxt x ∧ TYPE ctxt y) u2 := by
  rintro ctxt ty1 ty2 u1 u2 ⟨h1,h2,he⟩
  have hsub (i : Subst) (t : type)
      (hi : EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) i)
      (ht : TYPE ctxt t) : TYPE ctxt (TYPE_SUBST i t) := by
    apply type_ok_TYPE_SUBST _ _ _ ⟨ht,?_⟩
    apply (Aux.M15PartB.every_iff _ _).mpr
    intro u hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact ((Aux.M15PartB.every_iff _ _).mp hi p hp).1
  have hn (t : type) (c : char) (ht : TYPE ctxt t) :
      TYPE ctxt (normalise_tyvars_rec t c).1 ∧
      EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) (normalise_tyvars_rec t c).2 := by
    have hs := normalise_tyvars_subst_type_ok ctxt t
      (MAX_LIST (MAP strlen (overloading_holSyntax.tyvars t)) + 1)
      (MAX_LIST (MAP strlen (overloading_holSyntax.tyvars t)) + 1) [] c ⟨ht,True.intro⟩
    exact ⟨hsub _ t hs ht,hs⟩
  let x := normalise_tyvars_rec ty1 (chr 'a')
  let y := normalise_tyvars_rec ty2 (chr 'b')
  have hx := hn ty1 (chr 'a') h1
  have hy := hn ty2 (chr 'b') h2
  change (unify_types [(x.1,y.1)] []).map (fun s =>
    (x.2.map (Prod.map (TYPE_SUBST s) id) ++ s,
     y.2.map (Prod.map (TYPE_SUBST s) id) ++ s)) = some (u1,u2) at he
  cases hh : unify_types [(x.1,y.1)] [] with
  | none => simp [hh] at he
  | some sigma =>
    simp only [hh,Option.map_some,Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨he1,he2⟩ := he
    subst u1
    subst u2
    have hs := unify_types_ok ctxt [(x.1,y.1)] [] sigma
      ⟨⟨⟨hx.1,hy.1⟩,True.intro⟩,True.intro,hh⟩
    have hm (l : Subst) (hl : EVERY (fun (a,b) => TYPE ctxt a ∧ TYPE ctxt b) l) :
        EVERY (fun (a,b) => TYPE ctxt a ∧ TYPE ctxt b)
          (l.map (Prod.map (TYPE_SUBST sigma) id) ++ sigma) := by
      apply (Aux.M15PartB.every_iff _ _).mpr
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hp
        have ht := (Aux.M15PartB.every_iff _ _).mp hl (a,b) hab
        exact ⟨hsub _ _ hs ht.1,ht.2⟩
      · exact (Aux.M15PartB.every_iff _ _).mp hs p hp
    exact ⟨hm _ hx.2,hm _ hy.2⟩

end overloading_holKernelProof

namespace Aux.M15PartB
open HOL mlstring overloading_holSyntax overloading_holSyntaxExtra
open overloading_holKernel overloading_holKernelProof holSyntaxCyclicity ml_monadBase

theorem unify_nodes_ok (ctxt : List update) (q p : Node) (a b : Subst)
    (hq : TYPE_OR_TERM ctxt q) (hp : TYPE_OR_TERM ctxt p)
    (hu : unify_LR q p = some (a,b)) :
    EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) a ∧
    EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) b := by
  cases q with
  | inl t =>
    cases p with
    | inl u => exact unify_type_ok ctxt t u a b ⟨hq,hp,hu⟩
    | inr u => cases hu
  | inr t =>
    cases p with
    | inl u => cases t <;> cases hu
    | inr u =>
      cases t <;> cases u <;> try cases hu
      rename_i c t d u
      simp only [unify_LR] at hu
      split at hu
      · obtain ⟨_,_,ht,_⟩ := hq
        obtain ⟨_,_,hu',_⟩ := hp
        exact unify_type_ok ctxt t u a b ⟨ht,hu',hu⟩
      · cases hu

theorem continue_ok (ctxt : List update) (q p : Node) (s : Subst)
    (hq : TYPE_OR_TERM ctxt q) (hp : TYPE_OR_TERM ctxt p)
    (hc : composable_one q p = Continue s) :
    EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) s := by
  unfold composable_one at hc
  cases hu : unify_LR q p with
  | none => simp [hu] at hc
  | some ab =>
    rcases ab with ⟨a,b⟩
    simp only [hu] at hc
    have hh := unify_nodes_ok ctxt q p a b hq hp hu
    split at hc
    · cases hc
    · split at hc
      · cases hc
      · split at hc
        · cases hc; exact hh.2
        · cases hc; trivial

theorem lr_subst_result (ctxt : List update) (i : Subst) (p : Node) (s : hol_refs)
    (hi : EVERY (fun (x,y) => TYPE ctxt x ∧ TYPE ctxt y) i)
    (hp : TYPE_OR_TERM ctxt p) (hs : STATE ctxt s) :
    lr_type_subst i p s = (M_success (LR_TYPE_SUBST i p),s) ∧
    TYPE_OR_TERM ctxt (LR_TYPE_SUBST i p) := by
  have htypes : EVERY (type_ok (ctxt_tysof ctxt)) (i.map Prod.fst) := by
    apply (every_iff _ _).mpr
    intro u hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    exact ((every_iff _ _).mp hi z hz).1
  cases p with
  | inl t =>
    constructor
    · simp [lr_type_subst,overloading_holKernel.instMonadM,st_ex_return,
        LR_TYPE_SUBST,SUM_MAP,overloading_holKernelProof.type_subst]
      exact (overloading_holKernelProof.type_subst ctxt i t).1
    · exact type_ok_TYPE_SUBST _ _ _ ⟨hp,htypes⟩
  | inr t =>
    have he : inst i t s = (M_success (overloading_holSyntax.INST i t),s) := by
      cases he : inst i t s with
      | mk r s' =>
        obtain ⟨rfl,hr,_⟩ := inst_thm ctxt i t s r s' ⟨hi,hp,hs,he⟩
        rw [hr]
    constructor
    · simp [lr_type_subst,overloading_holKernel.instMonadM,st_ex_bind,st_ex_return,
        LR_TYPE_SUBST,SUM_MAP,he]
    · exact term_ok_INST _ _ _ ⟨hp,htypes⟩

end Aux.M15PartB

namespace overloading_holKernelProof
open HOL mlstring overloading_holSyntax overloading_holSyntaxExtra
open overloading_holKernel holSyntaxCyclicity ml_monadBase

/- HOL4: ∀q xs step ctxt s.
   TYPE_OR_TERM ctxt q ∧ STATE ctxt s ∧
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) xs
   ⇒
   case composable_step_compute q xs step s of
     (M_failure res, s') => (s' = s)
   | (M_success res, s') => (res = composable_step q xs step) ∧ (s' = s) -/
theorem composable_step_compute_thm :
    ∀ q xs step ctxt s,
     TYPE_OR_TERM ctxt q ∧ STATE ctxt s ∧
     EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) xs →
     match composable_step_compute q xs step s with
     | (M_failure res, s') => (s' = s)
     | (M_success res, s') => (res = composable_step q xs step) ∧ (s' = s) := by
  intro q xs
  induction xs with
  | nil => intros; exact ⟨rfl,rfl⟩
  | cons p xs ih =>
    rintro step ctxt s ⟨hq,hs,hxs⟩
    cases hc : composable_one q p.1 with
    | Ignore =>
      simpa only [composable_step_compute,composable_step,hc] using ih step ctxt s ⟨hq,hs,hxs.2⟩
    | Uncomposable =>
      simp [composable_step_compute,composable_step,hc,overloading_holKernel.instMonadM,st_ex_return]
    | Continue i =>
      have hi := Aux.M15PartB.continue_ok ctxt q p.1 i hq hxs.1.1 hc
      have hr := (Aux.M15PartB.lr_subst_result ctxt i p.2 s hi hxs.1.2 hs).1
      simpa only [composable_step_compute,composable_step,hc,
        overloading_holKernel.instMonadM,st_ex_bind,hr] using
        ih (LR_TYPE_SUBST i p.2 :: step) ctxt s ⟨hq,hs,hxs.2⟩

/- HOL4: ∀q xs step ctxt s.
   TYPE_OR_TERM ctxt q ∧ STATE ctxt s ∧
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) xs ∧
   EVERY (TYPE_OR_TERM ctxt) step ∧
   (composable_step_compute q xs step s = (M_success(INL res), s')) ⇒
   EVERY (TYPE_OR_TERM ctxt) res -/
theorem composable_step_compute_inv :
    ∀ res s',
      ∀ q xs step ctxt s,
       TYPE_OR_TERM ctxt q ∧ STATE ctxt s ∧
       EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) xs ∧
       EVERY (TYPE_OR_TERM ctxt) step ∧
       (composable_step_compute q xs step s = (M_success (Sum.inl res), s')) →
       EVERY (TYPE_OR_TERM ctxt) res := by
  intro res s' q xs
  induction xs generalizing res s' with
  | nil =>
    rintro step ctxt s ⟨_,_,_,hst,he⟩
    simp only [composable_step_compute,overloading_holKernel.instMonadM,st_ex_return,
      Prod.mk.injEq,exc.M_success.injEq,Sum.inl.injEq] at he
    cases he.1
    exact hst
  | cons p xs ih =>
    rintro step ctxt s ⟨hq,hs,hxs,hst,he⟩
    cases hc : composable_one q p.1 with
    | Ignore =>
      exact ih res s' step ctxt s ⟨hq,hs,hxs.2,hst,by
        simpa only [composable_step_compute,hc] using he⟩
    | Uncomposable =>
      simp [composable_step_compute,hc,overloading_holKernel.instMonadM,st_ex_return] at he
    | Continue i =>
      have hi := Aux.M15PartB.continue_ok ctxt q p.1 i hq hxs.1.1 hc
      obtain ⟨hr,ht⟩ := Aux.M15PartB.lr_subst_result ctxt i p.2 s hi hxs.1.2 hs
      apply ih res s' (LR_TYPE_SUBST i p.2 :: step) ctxt s ⟨hq,hs,hxs.2,⟨ht,hst⟩,?_⟩
      simpa only [composable_step_compute,hc,overloading_holKernel.instMonadM,
        st_ex_bind,hr] using he

/- HOL4: ∀dep ext extd s ctxt.
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) dep ∧
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) ext ∧
   STATE ctxt s ⇒
   case dep_step_compute dep ext extd s of
     (M_success res, s') => (res = dep_step dep ext extd) ∧ (s' = s)
   | (M_failure res, s') => s' = s -/
theorem dep_step_compute_thm :
    ∀ dep ext extd s ctxt,
     EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) dep ∧
     EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) ext ∧
     STATE ctxt s →
     match dep_step_compute dep ext extd s with
     | (M_success res, s') => (res = dep_step dep ext extd) ∧ (s' = s)
     | (M_failure res, s') => s' = s := by
  intro dep ext
  induction ext with
  | nil => intros; exact ⟨rfl,rfl⟩
  | cons p ext ih =>
    rcases p with ⟨p,q⟩
    rintro acc s ctxt ⟨hd,he,hs⟩
    have hc := composable_step_compute_thm q dep [] ctxt s ⟨he.1.2,hs,hd⟩
    cases hh : composable_step_compute q dep [] s with
    | mk r s' =>
      cases r with
      | M_failure e =>
        simp only [hh] at hc
        cases hc
        simpa only [dep_step_compute,overloading_holKernel.instMonadM,st_ex_bind,hh]
      | M_success r =>
        simp only [hh] at hc
        obtain ⟨hr,hst⟩ := hc
        subst s'
        simp only [dep_step_compute,overloading_holKernel.instMonadM,st_ex_bind,hh,
          st_ex_return,dep_step,← hr]
        cases r with
        | inr x => exact ⟨rfl,rfl⟩
        | inl xs =>
          dsimp only
          by_cases hcy : FILTER (Function.uncurry is_instance_LR_compute)
              (xs.map (fun x => (p,x))) = []
          · simpa only [hcy,if_pos] using ih _ s ctxt ⟨hd,he.2,hs⟩
          · simp only [hcy,if_neg,st_ex_return]
            exact ⟨rfl,rfl⟩

/- HOL4: ∀dep ext extd s ctxt res s'.
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) dep ∧
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) ext ∧
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) extd ∧
   STATE ctxt s ∧
   (dep_step_compute dep ext extd s = (M_success(INL res), s')) ⇒
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) res -/
theorem dep_step_compute_type_ok :
    ∀ dep ext extd s ctxt res s',
     EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) dep ∧
     EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) ext ∧
     EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) extd ∧
     STATE ctxt s ∧
     (dep_step_compute dep ext extd s = (M_success (Sum.inl res), s')) →
     EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) res := by
  intro dep ext
  induction ext with
  | nil =>
    rintro acc s ctxt res s' ⟨_,_,ha,_,he⟩
    simp only [dep_step_compute,overloading_holKernel.instMonadM,st_ex_return,
      Prod.mk.injEq,exc.M_success.injEq,Sum.inl.injEq] at he
    cases he.1
    exact ha
  | cons p ext ih =>
    rcases p with ⟨p,q⟩
    rintro acc s ctxt res s' ⟨hd,he,ha,hs,hr⟩
    have hc := composable_step_compute_thm q dep [] ctxt s ⟨he.1.2,hs,hd⟩
    cases hh : composable_step_compute q dep [] s with
    | mk r t =>
      cases r with
      | M_failure e =>
        simp [dep_step_compute,overloading_holKernel.instMonadM,st_ex_bind,hh] at hr
      | M_success r =>
        simp only [hh] at hc
        obtain ⟨_,hst⟩ := hc
        subst t
        cases r with
        | inr x =>
          simp [dep_step_compute,overloading_holKernel.instMonadM,st_ex_bind,
            st_ex_return,hh] at hr
        | inl xs =>
          have hx := composable_step_compute_inv xs s q dep [] ctxt s
            ⟨he.1.2,hs,hd,True.intro,hh⟩
          simp only [dep_step_compute,overloading_holKernel.instMonadM,st_ex_bind,hh] at hr
          split at hr
          · apply ih _ s ctxt res s' ⟨hd,he.2,?_,hs,hr⟩
            apply (Aux.M15PartB.every_iff _ _).mpr
            intro z hz
            rcases List.mem_append.mp hz with hz | hz
            · exact (Aux.M15PartB.every_iff _ _).mp ha z hz
            · obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hz
              exact ⟨he.1.1,(Aux.M15PartB.every_iff _ _).mp hx x hx'⟩
          · simp [st_ex_return] at hr

/- HOL4: ∀dep n xs s ctxt.
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) dep ∧
   EVERY (λ(x,y). TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) xs ∧
   STATE ctxt s ⇒
   case dep_steps_compute dep n xs s of
     (M_success res, s') => (res = dep_steps dep n xs) ∧ (s' = s)
   | (M_failure res, s') => s' = s -/
theorem dep_steps_compute_thm :
    ∀ dep n xs s ctxt,
     EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) dep ∧
     EVERY (fun (x, y) => TYPE_OR_TERM ctxt x ∧ TYPE_OR_TERM ctxt y) xs ∧
     STATE ctxt s →
     match dep_steps_compute dep n xs s with
     | (M_success res, s') => (res = dep_steps dep n xs) ∧ (s' = s)
     | (M_failure res, s') => s' = s := by
  intro dep n
  induction n with
  | zero =>
    intro xs s ctxt h
    cases xs <;> exact ⟨rfl,rfl⟩
  | succ n ih =>
    intro xs s ctxt h
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs =>
      have hc := dep_step_compute_thm dep (x::xs) [] s ctxt ⟨h.1,h.2.1,h.2.2⟩
      cases hh : dep_step_compute dep (x::xs) [] s with
      | mk r t =>
        cases r with
        | M_failure e =>
          simp only [hh] at hc
          subst t
          simpa only [dep_steps_compute,overloading_holKernel.instMonadM,st_ex_bind,hh]
        | M_success r =>
          simp only [hh] at hc
          obtain ⟨hr,hst⟩ := hc
          subst t
          simp only [dep_steps_compute,overloading_holKernel.instMonadM,st_ex_bind,
            st_ex_return,hh,dep_steps,← hr]
          cases r with
          | inr e => exact ⟨rfl,rfl⟩
          | inl ys =>
            have hy := dep_step_compute_type_ok dep (x::xs) [] s ctxt ys s
              ⟨h.1,h.2.1,True.intro,h.2.2,hh⟩
            exact ih ys s ctxt ⟨h.1,hy,h.2.2⟩

/- HOL4: ctxt extends [] ∧ MEM (ConstSpec ov cl prop) ctxt ∧ MEM (name,trm) cl
  ⇒
  ∃ty. (ALOOKUP (const_list ctxt) name = SOME ty) ∧ is_instance ty (typeof trm) -/
theorem MEM_ConstSpec_ALOOKUP_const_list :
    ∀ ctxt ov cl prop name trm,
      overloading_holSyntax.extends ctxt [] ∧ MEM (ConstSpec ov cl prop) ctxt ∧ MEM (name, trm) cl →
      ∃ ty, (ALOOKUP (const_list ctxt) name = some ty) ∧ is_instance ty (typeof trm) := by
  intro ctxt ov cl prop name trm
  induction ctxt with
  | nil => rintro ⟨_,hm,_⟩; cases hm
  | cons u ctxt ih =>
    rintro ⟨hc,hmem,hm⟩
    have hh := (extends_NIL_CONS_extends u ctxt).mp hc
    have hx := extends_NIL_APPEND_extends [u] ctxt hc
    have lift (ty : type) (hl : ALOOKUP (const_list ctxt) name = some ty) :
        ALOOKUP (const_list (u::ctxt)) name = some ty := by
      rw [← Aux.M15PartB.lookup_alist] at hl ⊢
      exact FLOOKUP_tmsof_extends name ty ctxt (u::ctxt) hx hl
    rcases List.mem_cons.mp hmem with rfl | hmem
    · cases hh.1 with
      | new_specification hp he hf hok =>
        by_cases hov : ov
        · simp only [constspec_ok,if_pos hov] at hok
          obtain ⟨ty,_,hi,hl,_⟩ := hok.2.2 name trm hm
          exact ⟨ty,lift ty hl,hi⟩
        · refine ⟨typeof trm,?_,is_instance_refl _⟩
          apply Aux.M15PartB.update_const_lookup _ (ConstSpec ov cl prop) _ _ hc List.mem_cons_self
          simp only [consts_of_upd,if_neg hov,MAP]
          exact List.mem_map.mpr ⟨(name,trm),hm,rfl⟩
    · obtain ⟨ty,hl,hi⟩ := ih ⟨hh.2,hmem,hm⟩
      exact ⟨ty,lift ty hl,hi⟩

/- HOL4: ctxt extends [] ∧ MEM (TypeDefn name pred abs rep) ctxt ⇒
  type_ok (tysof ctxt)
          (Tyapp name
             (MAP Tyvar
                (MAP implode (STRING_SORT (MAP explode (tvars pred)))))) -/
theorem MEM_TypeDefn_type_ok :
    ∀ ctxt name pred abs rep,
      overloading_holSyntax.extends ctxt [] ∧ MEM (TypeDefn name pred abs rep) ctxt →
      type_ok (ctxt_tysof ctxt)
              (Tyapp name
                 (MAP Tyvar
                    (MAP implode (holSyntaxLib.STRING_SORT (MAP explode (tvars pred)))))) := by
  rintro ctxt name pred abs rep ⟨hc,hm⟩
  have hl := Aux.M15PartB.update_type_lookup ctxt (TypeDefn name pred abs rep)
    name (LENGTH (tvars pred)) hc hm (by simp [types_of_upd])
  have hlen := holSyntaxLib.LENGTH_STRING_SORT (MAP explode (tvars pred))
    ((ALL_DISTINCT_MAP_explode _).mpr (tvars_ALL_DISTINCT pred))
  rw [type_ok]
  refine ⟨?_,?_⟩
  · rw [Aux.M15PartB.lookup_alist]
    simpa only [MAP,List.length_map,LENGTH] using hl.trans
      (congrArg some (by simpa only [MAP,List.length_map,LENGTH] using hlen.symm))
  · rw [Aux.M15PartB.every_iff]
    intro ty ht
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp ht
    simp [type_ok]

/- HOL4: ctxt extends [] ∧ MEM (NewType name arity) ctxt ⇒
  (ALOOKUP (type_list ctxt) name = SOME arity) -/
theorem MEM_NewType_type_ok :
    ∀ ctxt name arity,
      overloading_holSyntax.extends ctxt [] ∧ MEM (NewType name arity) ctxt →
      (ALOOKUP (type_list ctxt) name = some arity) := by
  rintro ctxt name arity ⟨hc,hm⟩
  exact Aux.M15PartB.update_type_lookup ctxt (NewType name arity) name arity hc hm
    (by simp [types_of_upd])

/- HOL4: ctxt extends [] ∧ MEM (TypeDefn name pred abs rep) ctxt ⇒
  (ALOOKUP (type_list ctxt) name = SOME(LENGTH(tvars pred))) -/
theorem MEM_TypeDefn_type_ok' :
    ∀ ctxt name pred abs rep,
      overloading_holSyntax.extends ctxt [] ∧ MEM (TypeDefn name pred abs rep) ctxt →
      (ALOOKUP (type_list ctxt) name = some (LENGTH (tvars pred))) := by
  rintro ctxt name pred abs rep ⟨hc,hm⟩
  exact Aux.M15PartB.update_type_lookup ctxt (TypeDefn name pred abs rep) name _ hc hm
    (by simp [types_of_upd])

/- HOL4: ctxt extends [] ∧ MEM (TypeDefn name pred abs rep) ctxt ⇒
  (ALOOKUP (const_list ctxt) abs = SOME(Fun (domain (typeof pred))
                                        (Tyapp name
                                         (MAP Tyvar
                                          (MAP implode (STRING_SORT (MAP explode (tvars pred)))))))) -/
theorem MEM_TypeDefn_ALOOKUP_abs :
    ∀ ctxt name pred abs rep,
      overloading_holSyntax.extends ctxt [] ∧ MEM (TypeDefn name pred abs rep) ctxt →
      (ALOOKUP (const_list ctxt) abs = some (Fun (domain (typeof pred))
                                            (Tyapp name
                                             (MAP Tyvar
                                              (MAP implode (holSyntaxLib.STRING_SORT (MAP explode (tvars pred)))))))) := by
  rintro ctxt name pred abs rep ⟨hc,hm⟩
  exact Aux.M15PartB.update_const_lookup ctxt (TypeDefn name pred abs rep) abs _ hc hm
    (by simp [consts_of_upd])

/- HOL4: ctxt extends [] ∧ MEM (TypeDefn name pred abs rep) ctxt ⇒
  (ALOOKUP (const_list ctxt) rep = SOME(Fun (Tyapp name
                                         (MAP Tyvar
                                          (MAP implode (STRING_SORT (MAP explode (tvars pred))))))
                                         (domain (typeof pred)))) -/
theorem MEM_TypeDefn_ALOOKUP_rep :
    ∀ ctxt name pred abs rep,
      overloading_holSyntax.extends ctxt [] ∧ MEM (TypeDefn name pred abs rep) ctxt →
      (ALOOKUP (const_list ctxt) rep = some (Fun (Tyapp name
                                             (MAP Tyvar
                                              (MAP implode (holSyntaxLib.STRING_SORT (MAP explode (tvars pred))))))
                                             (domain (typeof pred)))) := by
  rintro ctxt name pred abs rep ⟨hc,hm⟩
  exact Aux.M15PartB.update_const_lookup ctxt (TypeDefn name pred abs rep) rep _ hc hm
    (by simp [consts_of_upd])

/- HOL4: STATE defs r ∧
  LIST_REL
          (λe ((s,ty),t).
               (e = Var s ty === t) ∧ t has_type ty ∧ CLOSED t ∧
               (∀v. MEM v (tvars t) ⇒ MEM v (tyvars (typeof t))) ∧
               term_ok (sigof defs) t ∧ type_ok (tysof defs) ty) l a ∧
  (∀name ty.
          MEM (name,ty) (MAP FST a) ⇒
          ∃ty'.
            MEM (NewConst name ty') r.the_context ∧ is_instance ty' ty ∧
            (ALOOKUP r.the_term_constants name = SOME ty') ∧
            ¬is_reserved_name name) ∧
  dependency
          (ConstSpec T (MAP (λ((s,ty),r). (s,r)) a) t::r.the_context) p_1 p_2 ⇒
  TYPE_OR_TERM defs p_1 ∧ TYPE_OR_TERM defs p_2 -/
theorem dependency_ok :
    ∀ defs r l a t p_1 p_2,
      STATE defs r ∧
      LIST_REL
              (fun e ((s, ty), t) =>
                   (e = equation (Var s ty) t) ∧ has_type t ty ∧ CLOSED t ∧
                   (∀ v, MEM v (tvars t) → MEM v (overloading_holKernel.tyvars (typeof t))) ∧
                   term_ok (ctxt_sigof defs) t ∧ type_ok (ctxt_tysof defs) ty) l a ∧
      (∀ name ty,
              MEM (name, ty) (MAP Prod.fst a) →
              ∃ ty',
                MEM (NewConst name ty') r.the_context ∧ is_instance ty' ty ∧
                (ALOOKUP r.the_term_constants name = some ty') ∧
                ¬is_reserved_name name) ∧
      dependency
              (ConstSpec True (MAP (fun ((s, ty), r) => (s, r)) a) t :: r.the_context) p_1 p_2 →
      TYPE_OR_TERM defs p_1 ∧ TYPE_OR_TERM defs p_2 := by
  rintro defs r l a t p q ⟨hs,hl,hn,hd⟩
  have he : overloading_holSyntax.extends defs [] :=
    extends_trans _ _ _ ⟨hs.2.1,init_ctxt_extends⟩
  have hstd := CONTEXT_std_sig defs hs.2.1
  have old : ∀ p q, dependency defs p q → TYPE_OR_TERM defs p ∧ TYPE_OR_TERM defs q := by
    intro p q h
    cases h with
    | cc hm hc ht hx =>
      have hok := extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨he,hm,hc⟩
      obtain ⟨ty,hlook,hi⟩ := MEM_ConstSpec_ALOOKUP_const_list _ _ _ _ _ _ ⟨he,hm,hc⟩
      rw [Aux.M15PartB.typed_typeof ht] at hok hi
      exact ⟨⟨ty,by simpa only [tmsof,ctxt_sigof,ctxt_tmsof,Aux.M15PartB.lookup_alist] using hlook,hok.2,hi⟩,
        allCInsts_term_ok _ _ _ ⟨hx,hok.1⟩⟩
    | ct hm hc ht hx =>
      have hok := extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨he,hm,hc⟩
      obtain ⟨ty,hlook,hi⟩ := MEM_ConstSpec_ALOOKUP_const_list _ _ _ _ _ _ ⟨he,hm,hc⟩
      have htype := hok.2
      rw [Aux.M15PartB.typed_typeof ht] at htype hi
      exact ⟨⟨ty,by simpa only [tmsof,ctxt_sigof,ctxt_tmsof,Aux.M15PartB.lookup_alist] using hlook,htype,hi⟩,
        allTypes_type_ok _ _ _ ⟨hx,hok.1⟩⟩
    | tt hm hx =>
      exact ⟨MEM_TypeDefn_type_ok _ _ _ _ _ ⟨he,hm⟩,
        allTypes_type_ok _ _ _ ⟨hx,extends_update_ok_TypeDefn _ _ _ _ _ ⟨he,hm⟩⟩⟩
    | tc hm hx =>
      exact ⟨MEM_TypeDefn_type_ok _ _ _ _ _ ⟨he,hm⟩,
        allCInsts_term_ok _ _ _ ⟨hx,extends_update_ok_TypeDefn _ _ _ _ _ ⟨he,hm⟩⟩⟩
    | nc hx hm =>
      have hok := extends_update_ok_NewConst _ _ _ ⟨he,hm⟩
      exact ⟨hok.1,allTypes'_type_ok _ _ _ ⟨hx,hok.2⟩⟩
    | @nt n k x hm hx =>
      refine ⟨?_,by simp [TYPE_OR_TERM,TYPE,type_ok]⟩
      change type_ok (ctxt_tysof defs) (Tyapp n (MAP Tyvar (tyNames k)))
      rw [type_ok]
      constructor
      · rw [Aux.M15PartB.lookup_alist,MEM_NewType_type_ok _ _ _ ⟨he,hm⟩]
        congr 1
        simp only [MAP,List.length_map,LENGTH,tyNames]
        clear hm hx
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [GENLIST]
          have hsnoc (xs : List mlstring) (x : mlstring) : (HOL.SNOC x xs).length = xs.length + 1 := by
            induction xs with
            | nil => rfl
            | cons y ys hy => simpa only [HOL.SNOC,List.length_cons] using congrArg Nat.succ hy
          rw [hsnoc,← ih]
      · rw [Aux.M15PartB.every_iff]
        intro z hz
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
        simp [type_ok]
    | @ar n pred abs rep u v x z hm hf hu hv hx hz =>
      subst u
      subst v
      have ha := MEM_TypeDefn_type_ok _ _ _ _ _ ⟨he,hm⟩
      have hr := extends_update_ok_TypeDefn' _ _ _ _ _ ⟨he,hstd,hm⟩
      constructor
      · rcases hz with rfl | rfl
        · exact ⟨_,by simpa only [tmsof,ctxt_sigof,ctxt_tmsof,Aux.M15PartB.lookup_alist,absType] using
            MEM_TypeDefn_ALOOKUP_abs _ _ _ _ _ ⟨he,hm⟩,
            TYPE_Fun _ _ _ ⟨hs.2.1,hr,ha⟩,is_instance_refl _⟩
        · exact ⟨_,by simpa only [tmsof,ctxt_sigof,ctxt_tmsof,Aux.M15PartB.lookup_alist,absType] using
            MEM_TypeDefn_ALOOKUP_rep _ _ _ _ _ ⟨he,hm⟩,
            TYPE_Fun _ _ _ ⟨hs.2.1,ha,hr⟩,is_instance_refl _⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact allTypes'_type_ok _ _ _ ⟨hx,hr⟩
  rw [← hs.1] at hd
  have hall : ∀ z ∈ a, has_type z.2 z.1.2 ∧
        term_ok (ctxt_sigof defs) z.2 ∧ type_ok (ctxt_tysof defs) z.1.2 := by
      clear hn hd
      induction l generalizing a with
      | nil => cases a <;> simp_all [LIST_REL]
      | cons e l ih =>
        cases a with
        | nil => cases hl
        | cons z a =>
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨hl.1.2.1,hl.1.2.2.2.2.1,hl.1.2.2.2.2.2⟩
          · exact ih a hl.2 w hw
  rcases Aux.M14PartA.depSplit hd with hd | hd
  · exact old _ _ hd
  · have entry : ∀ name d ty,
        (name,d) ∈ MAP (fun ((s,ty),r) => (s,r)) a → has_type d ty →
        TERM defs (Const name ty) ∧ TERM defs d := by
      intro name d ty hm ht
      obtain ⟨⟨⟨n,u⟩,b⟩,hmem,hpair⟩ := List.mem_map.mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
      have hok := hall _ hmem
      have hty := (Aux.M15PartB.typed_typeof hok.1).symm.trans
        (Aux.M15PartB.typed_typeof ht)
      subst ty
      obtain ⟨ty',_,hi,hlook,_⟩ := hn n u (List.mem_map.mpr ⟨((n,u),b),hmem,rfl⟩)
      refine ⟨⟨ty',?_,hok.2.2,hi⟩,hok.2.1⟩
      simpa only [tmsof,ctxt_sigof,ctxt_tmsof,Aux.M15PartB.lookup_alist,← hs.2.2.2.1] using hlook
    cases hd with
    | cc hm hc ht hx =>
      cases List.mem_singleton.mp hm
      have hok := entry _ _ _ hc ht
      exact ⟨hok.1,allCInsts_term_ok _ _ _ ⟨hx,hok.2⟩⟩
    | ct hm hc ht hx =>
      cases List.mem_singleton.mp hm
      have hok := entry _ _ _ hc ht
      exact ⟨hok.1,allTypes_type_ok _ _ _ ⟨hx,hok.2⟩⟩
    | tt hm _ | tc hm _ | nc _ hm | nt hm _ | ar hm _ _ _ _ _ =>
      simp only [List.mem_singleton] at hm
      cases hm

/- HOL4: THM defs th /\ STATE defs s ==>
    case new_overloading_specification th s of
    | (M_failure exn, s') => (s' = s)
    | (M_success th, s') => (?d. THM (d::defs) th /\
                              STATE (d::defs) s' /\
                              !th. THM defs th ==> THM (d::defs) th) -/
theorem new_overloading_specification_thm :
    ∀ defs th s,
      THM defs th ∧ STATE defs s →
        match new_overloading_specification th s with
        | (M_failure exn, s') => (s' = s)
        | (M_success th, s') => (∃ d, THM (d :: defs) th ∧
                                  STATE (d :: defs) s' ∧
                                  ∀ th, THM defs th → THM (d :: defs) th) := by
  rintro defs ⟨eqs,p⟩ s ⟨hp,hs⟩
  let badClosed := fun n => strcat (strcat (mlit "new_overloading_specification: witness for ") n) (mlit " not closed")
  let badVars := fun n => strcat (strcat (mlit "new_overloading_specification: type variables for ") n)
    (mlit " not contained in the type")
  let f := Aux.M15PartB.read_spec_entry badClosed badVars
  obtain ⟨r,hr,hrel⟩ := Aux.M15PartB.map_state_rel f (TERM defs)
    (fun e a => e = equation (Var a.1.1 a.1.2) a.2 ∧ Aux.M15PartB.spec_valid defs a)
    eqs s (THM_thm defs eqs p hp).1
    (fun e he => Aux.M15PartB.read_spec_entry_thm defs e s he hs badClosed badVars)
  simp only [new_overloading_specification,overloading_holKernel.instMonadM]
  change (match st_ex_bind (map f eqs) _ s with
    | (M_failure _,t) => t = s
    | (M_success th,t) => ∃ d, THM (d::defs) th ∧ STATE (d::defs) t ∧
        ∀ th, THM defs th → THM (d::defs) th)
  simp only [st_ex_bind,hr]
  cases r with
  | M_failure ex => rfl
  | M_success es =>
    have hentries := hrel es rfl
    obtain ⟨he,hv⟩ := Aux.M15PartB.spec_entries defs eqs es hentries
    by_cases hf : freesin ((es.map Prod.fst).map mk_var) p
    · simp only [hf,not_true_eq_false,if_false]
      cases hh : check_overloads (es.map Prod.fst) s with
      | mk r t =>
        have hac := check_overloads_thm (es.map Prod.fst) s r t hh
        simp only [st_ex_bind,hh]
        cases r with
        | M_failure ex => exact hac.2 ex rfl
        | M_success u =>
          cases u
          obtain ⟨hchecks,hstate⟩ := hac.1 rfl
          subst t
          let d := ConstSpec True (es.map fun a => (a.1.1,a.2)) p
          let dep := dependency_compute (d::defs)
          have hdep : EVERY (fun (x,y) => TYPE_OR_TERM defs x ∧ TYPE_OR_TERM defs y) dep := by
            apply (Aux.M15PartB.every_iff _ _).mpr
            rintro ⟨x,y⟩ hm
            apply dependency_ok defs s eqs es p x y ⟨hs,hentries,hchecks,?_⟩
            simpa only [← hs.1] using DEPENDENCY_IMP2 x y (d::defs) hm
          simp only [get_the_context,st_ex_bind,← hs.1]
          by_cases ho : orth_ctxt_compute (d::defs)
          · dsimp only [d] at ho
            simp only [ho,not_true_eq_false,if_false]
            cases hj : dep_steps_compute dep 32767 dep s with
            | mk r t =>
              have hc := dep_steps_compute_thm dep 32767 dep s defs ⟨hdep,hdep,hs⟩
              simp only [hj] at hc
              change (match st_ex_bind (dep_steps_compute dep 32767 dep) _ s with
                | (M_failure _,t) => t = s
                | (M_success th,t) => ∃ d, THM (d::defs) th ∧ STATE (d::defs) t ∧
                    ∀ th, THM defs th → THM (d::defs) th)
              simp only [st_ex_bind,hj]
              cases r with
              | M_failure ex => exact hc
              | M_success result =>
                obtain ⟨hresult,hstate⟩ := hc
                subst t
                cases result with
                | Maybe_cyclic => rfl
                | Cyclic_step _ => rfl
                | Non_comp_step _ => rfl
                | Acyclic k =>
                  have hgood : good_constspec_names (d::defs) := by
                    rw [good_constspec_names_CONS]
                    refine ⟨?_,extends_IMP_good_constspec_names defs hs.2.1⟩
                    intro o l q hm
                    have hm' := List.mem_singleton.mp hm
                    dsimp only [d] at hm'
                    cases hm'
                    apply (Aux.M15PartB.every_iff _ _).mpr
                    intro t ht
                    obtain ⟨⟨n,r⟩,hm,rfl⟩ := List.mem_map.mp ht
                    obtain ⟨a,ha,hpair⟩ := List.mem_map.mp hm
                    cases hpair
                    simpa only [Aux.M15PartB.kernel_tyvars_eq] using
                      ((Aux.M15PartB.every_iff _ _).mp hv a ha).2.2.1
                  have hterm := dep_steps_acyclic_sound'' (d::defs) 32766 k ⟨hresult.symm,hgood⟩
                  have hok : constspec_ok True (es.map fun a => (a.1.1,a.2)) p defs := by
                    simp only [constspec_ok,if_true]
                    refine ⟨?_,(orth_ctxt_compute_eq _).mpr ho,?_⟩
                    · intro B hb
                      obtain ⟨m,hm,hmin⟩ := hterm B hb
                      exact ⟨m,hm,fun b h => hmin b (TC.base _ _ h)⟩
                    · intro n r hm
                      obtain ⟨a,ha,hpair⟩ := List.mem_map.mp hm
                      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
                      have va := (Aux.M15PartB.every_iff _ _).mp hv a ha
                      obtain ⟨u,hn,hi,hl,hreserved⟩ := hchecks a.1.1 a.1.2
                        (List.mem_map.mpr ⟨a,ha,rfl⟩)
                      refine ⟨u,?_,?_,?_,hreserved⟩
                      · simpa only [← hs.1] using hn
                      · simpa only [Aux.M15PartB.typed_typeof va.1] using hi
                      · simpa only [hs.2.2.2.1] using hl
                  have hu : updates d defs := Aux.M15PartB.spec_updates defs eqs p es True
                    hs.2.1 hp he hv hf hok
                  have hcontext : CONTEXT (d::defs) := RTC.step _ _ _ ⟨d,rfl,hu⟩ hs.2.1
                  simp only [add_def,get_the_context,set_the_context,st_ex_bind,st_ex_return]
                  refine ⟨d,Aux.M15PartB.spec_conclusion defs es p True hs.2.1
                    (THM_thm defs eqs p hp).2 hv hu,?_,?_⟩
                  · rcases hs with ⟨hctx,hct,htys,htms,haxs⟩
                    simp only [STATE]
                    refine ⟨by simp [d,hctx],hcontext,?_,?_,?_⟩
                    · simpa [d,type_list,types_of_upd,FLAT,MAP] using htys
                    · simpa [d,const_list,consts_of_upd,FLAT,MAP] using htms
                    · simpa [d,axexts,axexts_of_upd,FLAT,MAP] using haxs
                  · intro th hth
                    cases th with
                    | Sequent h c => exact updates_proves _ _ hu h c hth
          · dsimp only [d] at ho
            simp only [ho,not_false_eq_true,if_true,raise_Fail]
    · simp only [hf,not_false_eq_true,if_true,raise_Fail]

/- HOL4: TERM defs tm /\ STATE defs s ==>
    case new_basic_definition tm s of
    | (M_failure exn, s') => (s' = s)
    | (M_success th, s') => (?d. THM (d::defs) th /\
                               STATE (d::defs) s' /\
                               !th. THM defs th ==> THM (d::defs) th) -/
theorem new_basic_definition_thm :
    ∀ defs tm s,
      TERM defs tm ∧ STATE defs s →
        match new_basic_definition tm s with
        | (M_failure exn, s') => (s' = s)
        | (M_success th, s') => (∃ d, THM (d :: defs) th ∧
                                   STATE (d :: defs) s' ∧
                                   ∀ th, THM defs th → THM (d :: defs) th) := by
  rintro defs tm s ⟨ht,hs⟩
  cases hh : ASSUME tm s with
  | mk r t =>
    obtain ⟨hst,hth⟩ := ASSUME_thm tm s r t defs ⟨hh,ht,hs⟩
    subst t
    cases r with
    | M_failure ex =>
      simp [new_basic_definition,overloading_holKernel.instMonadM,st_ex_bind,hh]
    | M_success th =>
      simpa only [new_basic_definition,overloading_holKernel.instMonadM,st_ex_bind,hh] using
        new_specification_thm defs th s ⟨hth th rfl,hs⟩

/- HOL4: THM defs th /\ STATE defs s ==>
    case new_basic_type_definition (tyname, absname, repname, th) s of
    | (M_failure exn, s') => (s' = s)
    | (M_success (th1,th2), s') =>
      (?ds. THM (ds++defs) th1 /\ THM (ds++defs) th2 /\
            STATE (ds++defs) s' /\
            !th. THM defs th ==> THM (ds++defs) th) -/
end overloading_holKernelProof

namespace Aux.M15PartB
open HOL mlstring overloading_holSyntax overloading_holSyntaxExtra overloading_holKernel
open overloading_holKernelProof ml_monadBase

theorem kernel_can_assoc {α β : Type} (xs : List (α × β)) (n : α) (s : hol_refs) :
    can (fun n => assoc n xs) n s = (M_success (n ∈ xs.map Prod.fst),s) := by
  induction xs with
  | nil => simp [can_thm,assoc,raise_Fail]
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    by_cases ha : n = a
    · simp [can_thm,assoc,ha,overloading_holKernel.instMonadM,st_ex_return]
    · simpa only [can_thm,assoc,ha,if_false,List.map_cons,List.mem_cons,
        false_or] using ih

theorem kernel_can_type (n : mlstring) (s : hol_refs) :
    can get_type_arity n s = (M_success (n ∈ s.the_type_constants.map Prod.fst),s) := by
  simpa only [can_thm,get_type_arity,overloading_holKernel.instMonadM,st_ex_bind,
    get_the_type_constants] using kernel_can_assoc s.the_type_constants n s

theorem kernel_can_const (n : mlstring) (s : hol_refs) :
    can get_const_type n s = (M_success (n ∈ s.the_term_constants.map Prod.fst),s) := by
  simpa only [can_thm,get_const_type,overloading_holKernel.instMonadM,st_ex_bind,
    get_the_term_constants] using kernel_can_assoc s.the_term_constants n s

theorem kernel_mk_type_lookup (n : mlstring) (ts : List type) (s : hol_refs)
    (h : ALOOKUP s.the_type_constants n = some ts.length) :
    mk_type (n,ts) s = (M_success (Tyapp n ts),s) := by
  have ha := assoc_lookup _ _ _ h s
  simp [mk_type,«try»,otherwise,get_type_arity,get_the_type_constants,
    overloading_holKernel.instMonadM,st_ex_bind,st_ex_return,ha]

theorem kernel_mk_const_lookup (n : mlstring) (ty : type) (s : hol_refs)
    (h : ALOOKUP s.the_term_constants n = some ty) :
    mk_const (n,[]) s = (M_success (Const n ty),s) := by
  have ha := assoc_lookup _ _ _ h s
  simp [mk_const,«try»,otherwise,get_const_type,get_the_term_constants,
    overloading_holKernel.instMonadM,st_ex_bind,st_ex_return,ha,type_subst_EMPTY]

theorem kernel_mk_comb_result (defs : List update) (f a : term) (s : hol_refs)
    (hf : TERM defs f) (ha : TERM defs a) (hs : STATE defs s)
    (ht : welltyped (Comb f a)) : mk_comb (f,a) s = (M_success (Comb f a),s) := by
  obtain ⟨ty,h⟩ := ht
  cases h with
  | comb htf hta =>
    have htf' := (term_type_thm defs f ⟨hs.2.1,hf⟩).1.trans (typed_typeof htf)
    have hta' := (term_type_thm defs a ⟨hs.2.1,ha⟩).1.trans (typed_typeof hta)
    simp [mk_comb,overloading_holKernel.instMonadM,st_ex_bind,st_ex_return,
      type_of_thm defs s f ⟨hf,hs⟩,type_of_thm defs s a ⟨ha,hs⟩,htf',hta',Fun]

theorem kernel_comb_run {defs : List update} {f a : term} {s : hol_refs}
    (hs : STATE defs s) (ht : TERM defs (Comb f a)) :
    mk_comb (f,a) s = (M_success (Comb f a),s) :=
  kernel_mk_comb_result defs f a s ht.1 ht.2.1 hs ht.2.2

theorem kernel_eq_run {defs : List update} {x y : term} {s : hol_refs}
    (hs : STATE defs s) (ht : TERM defs (equation x y)) :
    mk_eq (x,y) s = (M_success (equation x y),s) := by
  obtain ⟨hx,hy,he⟩ := (term_ok_equation _ _ _ (CONTEXT_std_sig defs hs.2.1)).mp ht
  apply mk_eq_result defs x y s hx hy hs
  rw [(term_type_thm defs x ⟨hs.2.1,hx⟩).1,
    (term_type_thm defs y ⟨hs.2.1,hy⟩).1]
  exact he.symm

theorem kernel_not_dom {α β : Type} (xs : List (α × β)) (n : α)
    (hn : n ∉ xs.map Prod.fst) : n ∉ FDOM (alist_to_fmap xs) := by
  intro hd
  obtain ⟨v,hv⟩ := (misc.FDOM_FLOOKUP n _).mp hd
  rw [lookup_alist] at hv
  exact hn (List.mem_map.mpr ⟨(n,v),Aux.ALOOKUP_some_mem _ _ _ hv,rfl⟩)

theorem kernel_tvars_term (p : term) : type_vars_in_term p = tvars p := by
  induction p <;> simp_all [type_vars_in_term,tvars,kernel_tyvars_eq,union_list_union]

end Aux.M15PartB

namespace overloading_holKernelProof
open HOL mlstring overloading_holSyntax overloading_holSyntaxExtra overloading_holKernel
open holSyntaxCyclicity ml_monadBase

theorem new_basic_type_definition_thm :
    ∀ defs th s tyname absname repname,
      THM defs th ∧ STATE defs s →
        match new_basic_type_definition (tyname, absname, repname, th) s with
        | (M_failure exn, s') => (s' = s)
        | (M_success (th1, th2), s') =>
          (∃ ds, THM (ds ++ defs) th1 ∧ THM (ds ++ defs) th2 ∧
                STATE (ds ++ defs) s' ∧
                ∀ th, THM defs th → THM (ds ++ defs) th) := by
  rintro defs ⟨h,c⟩ s n u v ⟨hth,hs⟩
  simp only [new_basic_type_definition,overloading_holKernel.instMonadM,st_ex_bind,
    Aux.M15PartB.kernel_can_type,Aux.M15PartB.kernel_can_const]
  by_cases hn : n ∈ s.the_type_constants.map Prod.fst
  · simp only [hn,if_true,raise_Fail]
  · simp only [hn,if_false]
    by_cases huv : u ∈ s.the_term_constants.map Prod.fst ∨ v ∈ s.the_term_constants.map Prod.fst
    · simp only [huv,if_true,raise_Fail]
    · simp only [huv,if_false]
      by_cases heq : u = v
      · simp only [heq,if_true,raise_Fail]
      · simp only [heq,if_false]
        by_cases hh : h ≠ []
        · simp [hh,raise_Fail]
        · have hnil : h = [] := Classical.not_not.mp hh
          subst h
          simp only [ne_eq,not_true_eq_false,if_false]
          cases c with
          | Var a ty => simp [«try»,dest_comb,otherwise,raise_Fail,st_ex_bind]
          | Const a ty => simp [«try»,dest_comb,otherwise,raise_Fail,st_ex_bind]
          | Abs a b => simp [«try»,dest_comb,otherwise,raise_Fail,st_ex_bind]
          | Comb p x =>
            simp only [«try»,dest_comb,overloading_holKernel.instMonadM,otherwise,
              st_ex_return,st_ex_bind]
            by_cases hf : freesin [] p
            · simp only [hf,not_true_eq_false,if_false]
              have hpc : TERM defs p := (THM_thm defs [] (Comb p x) hth).2.1
              have hxc : TERM defs x := (THM_thm defs [] (Comb p x) hth).2.2.1
              have ht : has_type (Comb p x) overloading_holSyntax.Bool :=
                (sequent_has_type_bool (thyof defs) [] (Comb p x) hth).1
              have hclosed : CLOSED p := by
                intro a ty ha
                exact List.not_mem_nil (freesin_IMP defs a ty p [] ⟨hf,hpc,ha⟩)
              have hdomn : n ∉ FDOM (ctxt_tysof defs) := by
                apply Aux.M15PartB.kernel_not_dom
                simpa only [← hs.2.2.1] using hn
              have hdomu : u ∉ FDOM (ctxt_tmsof defs) := by
                apply Aux.M15PartB.kernel_not_dom
                simpa only [← hs.2.2.2.1] using (not_or.mp huv).1
              have hdomv : v ∉ FDOM (ctxt_tmsof defs) := by
                apply Aux.M15PartB.kernel_not_dom
                simpa only [← hs.2.2.2.1] using (not_or.mp huv).2
              have hupdate : updates (TypeDefn n p u v) defs :=
                updates.new_type_definition hth hclosed hdomn hdomu hdomv heq
              have hcontext : CONTEXT (TypeDefn n p u v::defs) :=
                RTC.step _ _ _ ⟨_,rfl,hupdate⟩ hs.2.1
              have hrt : term_type x = domain (typeof p) := by
                cases ht with
                | comb hp hx =>
                  rw [Aux.M15PartB.typed_typeof hp]
                  simpa only [domain,Fun] using
                    (term_type_thm defs x ⟨hs.2.1,hxc⟩).1.trans (Aux.M15PartB.typed_typeof hx)
              let ts := (mllist.sort string_le ((type_vars_in_term p).map explode)).map (Tyvar ∘ implode)
              have hts : ts = MAP Tyvar (MAP implode
                  (holSyntaxLib.STRING_SORT (MAP explode (tvars p)))) := by
                simp only [ts,sort_type_vars_in_term,MAP,List.map_map]
              have htslen : ts.length = (tvars p).length := by
                simp only [ts,List.length_map,mllist.sort_LENGTH,Aux.M15PartB.kernel_tvars_term]
              let at' := Tyapp n ts
              let rt := domain (typeof p)
              let s1 : hol_refs := {s with the_type_constants := (n,ts.length)::s.the_type_constants}
              let s2 : hol_refs := {s1 with
                the_term_constants := [(u,Fun rt at'),(v,Fun at' rt)] ++ s.the_term_constants,
                the_context := TypeDefn n p u v::s.the_context}
              have hs2 : STATE (TypeDefn n p u v::defs) s2 := by
                rcases hs with ⟨hc,hct,hty,htm,hax⟩
                refine ⟨by simp [s2,s1,hc],hcontext,?_,?_,?_⟩
                · simp [s2,s1,type_list,MAP,FLAT,types_of_upd,hty,htslen]
                · simp [s2,s1,const_list,MAP,FLAT,consts_of_upd,htm,rt,at',hts]
                · simp [s2,s1,axexts,MAP,FLAT,axexts_of_upd,hax]
              let abs := Const u (Fun rt at')
              let rep := Const v (Fun at' rt)
              let a := Var (mlit "a") at'
              let r := Var (mlit "r") rt
              let eq1 := equation (Comb abs (Comb rep a)) a
              let eq2 := equation (Comb rep (Comb abs r)) r
              let eq3 := equation (Comb p r) eq2
              have hth1 : THM (TypeDefn n p u v::defs) (Sequent [] eq1) := by
                apply proves.axioms (extends_theory_ok _ _ hcontext init_theory_ok)
                change _ ∈ conexts_of_upd (TypeDefn n p u v) ++ axiom_list defs
                simp [conexts_of_upd,eq1,abs,rep,a,at',rt,hts]
              have hth3 : THM (TypeDefn n p u v::defs) (Sequent [] eq3) := by
                apply proves.axioms (extends_theory_ok _ _ hcontext init_theory_ok)
                change _ ∈ conexts_of_upd (TypeDefn n p u v) ++ axiom_list defs
                simp [conexts_of_upd,eq3,eq2,abs,rep,r,at',rt,hts]
              have heq1 := (THM_thm _ _ _ hth1).2
              have heq3 := (THM_thm _ _ _ hth3).2
              have hx1 := (term_ok_equation _ _ _ (CONTEXT_std_sig _ hcontext)).mp heq1
              have hy3 := (term_ok_equation _ _ _ (CONTEXT_std_sig _ hcontext)).mp heq3
              have hy2 := (term_ok_equation _ _ _ (CONTEXT_std_sig _ hcontext)).mp hy3.2.1
              have hrep : mk_const (v,[]) s2 = (M_success rep,s2) := by
                apply Aux.M15PartB.kernel_mk_const_lookup
                simp [s2,ALOOKUP,heq]
              have habs : mk_const (u,[]) s2 = (M_success abs,s2) := by
                apply Aux.M15PartB.kernel_mk_const_lookup
                simp [s2,ALOOKUP]
              have hc1 := Aux.M15PartB.kernel_comb_run hs2 hx1.1.2.1
              have hc2 := Aux.M15PartB.kernel_comb_run hs2 hx1.1
              have hc3 := Aux.M15PartB.kernel_comb_run hs2 hy2.1.2.1
              have hc4 := Aux.M15PartB.kernel_comb_run hs2 hy2.1
              have hc5 := Aux.M15PartB.kernel_comb_run hs2 hy3.1
              have he1 := Aux.M15PartB.kernel_eq_run hs2 heq1
              have he2 := Aux.M15PartB.kernel_eq_run hs2 hy3.2.1
              have he3 := Aux.M15PartB.kernel_eq_run hs2 heq3
              have hmk1 : mk_type (n,ts) s1 = (M_success at',s1) := by
                apply Aux.M15PartB.kernel_mk_type_lookup
                simp [s1,ALOOKUP]
              have hfun : ALOOKUP s1.the_type_constants (mlit "fun") = some 2 := by
                have h := (CONTEXT_std_sig _ hcontext).1
                change FLOOKUP (alist_to_fmap (type_list (TypeDefn n p u v::defs))) _ = _ at h
                rw [Aux.M15PartB.lookup_alist,← hs2.2.2.1] at h
                exact h
              have hmk2 : mk_fun_ty at' rt s1 = (M_success (Fun at' rt),s1) :=
                Aux.M15PartB.kernel_mk_type_lookup _ _ _ hfun
              have hmk3 : mk_fun_ty rt at' s1 = (M_success (Fun rt at'),s1) :=
                Aux.M15PartB.kernel_mk_type_lookup _ _ _ hfun
              have hdup : first_dup [u,v] (s1.the_term_constants.map Prod.fst) = none := by
                simp [first_dup,s1,(not_or.mp huv).1,(not_or.mp huv).2,Ne.symm heq]
              dsimp only [rt] at hmk2 hmk3
              simp only [type_of_thm defs s x ⟨hxc,hs⟩,hrt,st_ex_bind,
                add_type,overloading_holKernel.instMonadM,Aux.M15PartB.kernel_can_type,
                hn,if_false,get_the_type_constants,set_the_type_constants]
              change match st_ex_bind (mk_type (n,ts)) _ s1 with
                | (M_failure _,s') => s' = s
                | (M_success (th1,th2),s') => ∃ ds, THM (ds++defs) th1 ∧
                    THM (ds++defs) th2 ∧ STATE (ds++defs) s' ∧
                    ∀ th, THM defs th → THM (ds++defs) th
              simp only [hmk1,st_ex_bind,hmk2,hmk3,add_constants,
                overloading_holKernel.instMonadM,get_the_term_constants,List.map_cons,
                List.map_nil,hdup,
                set_the_term_constants,add_def,get_the_context,set_the_context]
              change match st_ex_bind (mk_const (v,[])) _ s2 with
                | (M_failure _,s') => s' = s
                | (M_success (th1,th2),s') => ∃ ds, THM (ds++defs) th1 ∧
                    THM (ds++defs) th2 ∧ STATE (ds++defs) s' ∧
                    ∀ th, THM defs th → THM (ds++defs) th
              dsimp only [abs,rep,a,r,rt,eq1,eq2,eq3] at hrep habs hc1 hc2 hc3 hc4 hc5 he1 he2 he3
              simp only [hrep,habs,st_ex_bind,mk_var,hc1,hc2,hc3,hc4,hc5,he1,he2,he3,
                st_ex_return]
              refine ⟨[TypeDefn n p u v],hth1,hth3,hs2,?_⟩
              intro th hth
              cases th with
              | Sequent h c => exact updates_proves _ _ hupdate h c hth
            · simp only [hf,not_false_eq_true,if_true,raise_Fail]

/- HOL4: STATE defs s ⇒
    case new_type (name,arity) s of
    | (M_failure exn, s') => (s' = s)
    | (M_success (), s') => (?d. STATE (d::defs) s' /\
                               !th. THM defs th ==> THM (d::defs) th) -/
theorem new_type_thm :
    ∀ defs s name arity,
      STATE defs s →
        match new_type (name, arity) s with
        | (M_failure exn, s') => (s' = s)
        | (M_success (), s') => (∃ d, STATE (d :: defs) s' ∧
                                   ∀ th, THM defs th → THM (d :: defs) th) := by
  intro defs s name arity hs
  cases hh : get_type_arity name s with
  | mk r t =>
    obtain ⟨hst,_,hfail⟩ := get_type_arity_thm name s r t hh
    subst t
    cases r with
    | M_success a =>
      simp [new_type,add_type,overloading_holKernel.instMonadM,st_ex_bind,can_thm,hh,raise_Fail]
    | M_failure ex =>
      have hd : ALL_DISTINCT (MAP Prod.fst s.the_type_constants) := by
        rw [hs.2.2.1]
        exact (CONTEXT_ALL_DISTINCT defs hs.2.1).1
      have hdom : name ∉ FDOM (ctxt_tysof defs) := by
        intro h
        change (FLOOKUP (alist_to_fmap (type_list defs)) name).isSome at h
        rw [Aux.M15PartB.lookup_alist,← hs.2.2.1] at h
        cases hl : ALOOKUP s.the_type_constants name with
        | none => simp [hl] at h
        | some n =>
          exact hfail ex rfl n ((Aux.M15PartB.alookup_mem _ name n hd).mp hl)
      have hu : updates (NewType name arity) defs := .new_type hdom
      have hcontext : CONTEXT (NewType name arity :: defs) :=
        RTC.step _ _ _ ⟨NewType name arity,rfl,hu⟩ hs.2.1
      simp only [new_type,add_type,overloading_holKernel.instMonadM,st_ex_bind,can_thm,hh,
        if_false,get_the_type_constants,set_the_type_constants,add_def,get_the_context,set_the_context]
      refine ⟨NewType name arity,?_,?_⟩
      · rcases hs with ⟨hctx,hct,htys,htms,haxs⟩
        simp [STATE,hctx,htys,htms,haxs,type_list,const_list,axexts,
          types_of_upd,consts_of_upd,axexts_of_upd,FLAT,MAP] at *
        exact hcontext
      · intro th hth
        cases th with
        | Sequent h p => exact updates_proves _ _ hu h p hth

/- HOL4: STATE defs s ∧ TYPE defs ty ⇒
    case new_constant (name,ty) s of
    | (M_failure exn, s') => (s' = s)
    | (M_success (), s') => (?d. STATE (d::defs) s' /\
                           !th. THM defs th ==> THM (d::defs) th) -/
theorem new_constant_thm :
    ∀ defs s ty name,
      STATE defs s ∧ TYPE defs ty →
        match new_constant (name, ty) s with
        | (M_failure exn, s') => (s' = s)
        | (M_success (), s') => (∃ d, STATE (d :: defs) s' ∧
                               ∀ th, THM defs th → THM (d :: defs) th) := by
  rintro defs s ty name ⟨hs,ht⟩
  have hd : ALL_DISTINCT (MAP Prod.fst s.the_term_constants) := by
    rw [hs.2.2.2.1]
    exact (CONTEXT_ALL_DISTINCT defs hs.2.1).2
  cases hh : add_constants [(name,ty)] s with
  | mk r t =>
    have hc := add_constants_thm [(name,ty)] s r t hh
    cases r with
    | M_failure ex =>
      have hst := (hc.2 ex rfl).1
      subst t
      simp [new_constant,overloading_holKernel.instMonadM,st_ex_bind,hh]
    | M_success u =>
      cases u
      obtain ⟨hnew,hst⟩ := hc.1 () ⟨rfl,hd⟩
      subst t
      have hn : name ∉ MAP Prod.fst s.the_term_constants := hnew.1
      have hdom : name ∉ FDOM (ctxt_tmsof defs) := by
        intro h
        change (FLOOKUP (alist_to_fmap (const_list defs)) name).isSome at h
        rw [Aux.M15PartB.lookup_alist,← hs.2.2.2.1] at h
        cases hl : ALOOKUP s.the_term_constants name with
        | none => simp [hl] at h
        | some t =>
          have hm := (Aux.M15PartB.alookup_mem _ name t hd).mp hl
          exact hn (List.mem_map.mpr ⟨(name,t),hm,rfl⟩)
      have hu : updates (NewConst name ty) defs := .new_constant hdom ht
      have hcontext : CONTEXT (NewConst name ty :: defs) :=
        RTC.step _ _ _ ⟨NewConst name ty,rfl,hu⟩ hs.2.1
      simp only [new_constant,overloading_holKernel.instMonadM,st_ex_bind,hh,
        add_def,get_the_context,set_the_context]
      refine ⟨NewConst name ty,?_,?_⟩
      · rcases hs with ⟨hctx,hct,htys,htms,haxs⟩
        simp [STATE,hctx,hcontext,htys,htms,haxs,type_list,const_list,axexts,
          types_of_upd,consts_of_upd,axexts_of_upd,FLAT,MAP] at *
        exact hcontext
      · intro th hth
        cases th with
        | Sequent h p => exact updates_proves _ _ hu h p hth

/- HOL4: STATE defs s ∧ TERM defs p ⇒
    case new_axiom p s of
    | (M_failure exn, s') => (s' = s)
    | (M_success th, s') => (?d. THM (d::defs) th ∧ STATE (d::defs) s' /\
                               !th. THM defs th ==> THM (d::defs) th) -/
theorem new_axiom_thm :
    ∀ defs s p,
      STATE defs s ∧ TERM defs p →
        match new_axiom p s with
        | (M_failure exn, s') => (s' = s)
        | (M_success th, s') => (∃ d, THM (d :: defs) th ∧ STATE (d :: defs) s' ∧
                                   ∀ th, THM defs th → THM (d :: defs) th) := by
  rintro defs s p ⟨hs,ht⟩
  simp only [new_axiom,overloading_holKernel.instMonadM,st_ex_bind,
    type_of_thm defs s p ⟨ht,hs⟩,Aux.M15PartB.bool_ty_result defs s hs]
  by_cases hty : term_type p = overloading_holSyntax.Bool
  · simp only [hty,ite_true]
    have hp : has_type p overloading_holSyntax.Bool := by
      obtain ⟨ty,hp⟩ := term_ok_welltyped _ _ ht
      have he := (term_type_thm defs p ⟨hs.2.1,ht⟩).1.trans (Aux.M15PartB.typed_typeof hp)
      simpa [← he,hty] using hp
    have hu : updates (NewAxiom p) defs := .new_axiom hp ht
    have hcontext : CONTEXT (NewAxiom p :: defs) :=
      RTC.step _ _ _ ⟨NewAxiom p,rfl,hu⟩ hs.2.1
    simp only [get_the_axioms,set_the_axioms,add_def,st_ex_bind,
      get_the_context,set_the_context,st_ex_return]
    refine ⟨NewAxiom p,?_,?_,?_⟩
    · apply proves.axioms (extends_theory_ok _ _ hcontext init_theory_ok)
      change p ∈ (p :: FLAT (List.map axioms_of_upd defs))
      exact List.mem_cons_self
    · rcases hs with ⟨hctx,hct,htys,htms,haxs⟩
      simp [STATE,hctx,htys,htms,haxs,type_list,const_list,axexts,
        types_of_upd,consts_of_upd,axexts_of_upd,FLAT,MAP,lift_tm] at *
      exact hcontext
    · intro th hth
      cases th with
      | Sequent h c => exact updates_proves _ _ hu h c hth
  · simp [hty,raise_Fail]

/- HOL4: !f xs s.
   (!x s. f x s <> (M_failure (Clash tm),refs)) ==>
   map f xs s <> (M_failure (Clash tm),refs) -/
theorem map_not_clash_thm {α β σ : Type} :
    ∀ tm (refs : σ),
      ∀ (f : α → ml_monadBase.M σ β hol_exn) xs s,
       (∀ x s, f x s ≠ (M_failure (Clash tm), refs)) →
       map f xs s ≠ (M_failure (Clash tm), refs) := by
  intro tm refs f xs
  induction xs with
  | nil => intros; simp [map,st_ex_return]
  | cons x xs ih =>
    intro s hf
    simp only [map]
    apply Aux.M15PartB.bind_ne_clash
    · exact hf x
    · intro a t
      apply Aux.M15PartB.bind_ne_clash
      · exact fun s => ih s hf
      · intros; simp [st_ex_return]

/- HOL4: !f l s.
    (!x s. f x s <> (M_failure (Clash tm),refs)) ==>
    forall f l s <> (M_failure (Clash tm),refs) -/
theorem forall_clash_thm {α σ : Type} :
    ∀ tm (refs : σ),
      ∀ (f : α → ml_monadBase.M σ Prop hol_exn) l s,
        (∀ x s, f x s ≠ (M_failure (Clash tm), refs)) →
        «forall» f l s ≠ (M_failure (Clash tm), refs) := by
  intro tm refs f l
  induction l with
  | nil => intros; simp [«forall»,st_ex_return]
  | cons x xs ih =>
    intro s hf
    simp only [«forall»]
    apply Aux.M15PartB.bind_ne_clash
    · exact hf x
    · intro b t
      split
      · exact ih t hf
      · simp [st_ex_return]

/- HOL4: !f l s.
    (!x s. f x s <> (M_failure (Clash tm),refs)) ==>
    image f l s <> (M_failure (Clash tm),refs) -/
theorem image_clash_thm {σ : Type} :
    ∀ tm (refs : σ),
      ∀ (f : term → ml_monadBase.M σ term hol_exn) l s,
        (∀ x s, f x s ≠ (M_failure (Clash tm), refs)) →
        image f l s ≠ (M_failure (Clash tm), refs) := by
  intro tm refs f l
  induction l with
  | nil => intros; simp [image,st_ex_return]
  | cons x xs ih =>
    intro s hf
    simp only [image]
    apply Aux.M15PartB.bind_ne_clash
    · exact hf x
    · intro a t
      apply Aux.M15PartB.bind_ne_clash
      · exact fun s => ih s hf
      · intros; simp [st_ex_return]

/- HOL4: dest_type x y ≠ (M_failure (Clash tm),refs) -/
theorem dest_type_not_clash :
    ∀ x y tm refs, dest_type x y ≠ (M_failure (Clash tm), refs) := by
  intro x y tm refs
  cases x <;> simp [overloading_holKernel.dest_type,overloading_holKernel.instMonadM,st_ex_return,raise_Fail]

/- HOL4: mk_fun_ty t a r ≠ (M_failure(Clash tm),refs) -/
theorem mk_fun_ty_not_clash :
    ∀ t a r tm refs, mk_fun_ty t a r ≠ (M_failure (Clash tm), refs) := by
  intro t a r tm refs
  exact Aux.M15PartB.mk_type_ne_clash _ _ _ _

/- HOL4: ∀x y. type_of x y ≠ (M_failure (Clash tm),refs) -/
theorem type_of_not_clash :
    ∀ tm refs, ∀ x y, type_of x y ≠ (M_failure (Clash tm), refs) := by
  intro tm refs x
  induction x with
  | Var n ty => intros; simp [type_of,overloading_holKernel.instMonadM,st_ex_return]
  | Const n ty => intros; simp [type_of,overloading_holKernel.instMonadM,st_ex_return]
  | Comb a b iha ihb =>
    intro s
    simp only [type_of,overloading_holKernel.instMonadM]
    apply Aux.M15PartB.bind_ne_clash
    · exact iha
    · intro ty s
      apply Aux.M15PartB.bind_ne_clash
      · exact fun s => dest_type_not_clash ty s tm refs
      · rintro ⟨n,ts⟩ s
        cases ts with
        | nil => simp [raise_Fail]
        | cons a ts => cases ts <;> simp [raise_Fail,st_ex_return]
  | Abs a b iha ihb =>
    intro s
    cases a <;> simp only [type_of,overloading_holKernel.instMonadM]
    · apply Aux.M15PartB.bind_ne_clash
      · exact ihb
      · exact fun ty s => mk_fun_ty_not_clash _ ty s tm refs
    all_goals simp [raise_Fail]

/- HOL4: mk_abs x y ≠ (M_failure (Clash tm),refs) -/
theorem mk_abs_not_clash :
    ∀ x y tm refs, mk_abs x y ≠ (M_failure (Clash tm), refs) := by
  intro x y tm refs
  unfold mk_abs
  split <;> simp [overloading_holKernel.instMonadM,st_ex_return,raise_Fail]

/- HOL4: mk_comb x y ≠ (M_failure (Clash tm),refs) -/
theorem mk_comb_not_clash :
    ∀ x y tm refs, mk_comb x y ≠ (M_failure (Clash tm), refs) := by
  intro x y tm refs
  simp only [mk_comb,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => type_of_not_clash tm refs _ s
  · intro ty s
    apply Aux.M15PartB.bind_ne_clash
    · exact fun s => type_of_not_clash tm refs _ s
    · intro u t
      split <;> (try split) <;> simp [st_ex_return,raise_Fail]

/- HOL4: mk_eq x y ≠ (M_failure(Clash tm),refs) -/
theorem mk_eq_not_clash :
    ∀ x y tm refs, mk_eq x y ≠ (M_failure (Clash tm), refs) := by
  intro x y tm refs
  apply Aux.M15PartB.otherwise_ne_clash
  intro s; simp [raise_Fail]

/- HOL4: ABS x y z ≠ (M_failure (Clash tm),refs) -/
theorem ABS_not_clash :
    ∀ x y z tm refs, ABS x y z ≠ (M_failure (Clash tm), refs) := by
  intro x y z tm refs
  unfold overloading_holKernel.ABS
  split <;> (try split) <;> (try split) <;>
    try simp only [overloading_holKernel.instMonadM]
  all_goals try (simp [raise_Fail])
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => mk_abs_not_clash _ s tm refs
  · intro a s
    apply Aux.M15PartB.bind_ne_clash
    · exact fun s => mk_abs_not_clash _ s tm refs
    · intro b s
      apply Aux.M15PartB.bind_ne_clash
      · exact fun s => mk_eq_not_clash _ s tm refs
      · intros; simp [st_ex_return]

/- HOL4: MK_COMB (a,b) c <> (M_failure (Clash tm), refs) -/
theorem MK_COMB_not_clash :
    ∀ a b c tm refs, MK_COMB (a, b) c ≠ (M_failure (Clash tm), refs) := by
  intro a b c tm refs
  fun_cases MK_COMB (a,b)
  all_goals try simp only [MK_COMB]
  all_goals try simp only [overloading_holKernel.instMonadM]
  all_goals try (simp [raise_Fail])
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => mk_comb_not_clash _ s tm refs
  · intro a s
    apply Aux.M15PartB.bind_ne_clash
    · exact fun s => mk_comb_not_clash _ s tm refs
    · intro b s
      apply Aux.M15PartB.bind_ne_clash
      · exact fun s => mk_eq_not_clash _ s tm refs
      · intros; simp [st_ex_return]

/- HOL4: !a b. mk_type a b <> (M_failure (Clash tm), refs) -/
theorem mk_type_not_clash :
    ∀ tm refs, ∀ a b, mk_type a b ≠ (M_failure (Clash tm), refs) := by
  intro tm refs a b
  exact Aux.M15PartB.mk_type_ne_clash a b tm refs

/- HOL4: !a b. ASSUME a b <> (M_failure (Clash tm), refs) -/
theorem ASSUME_not_clash :
    ∀ tm refs, ∀ a b, ASSUME a b ≠ (M_failure (Clash tm), refs) := by
  intro tm refs a b
  simp only [ASSUME,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => type_of_not_clash tm refs _ s
  · intro ty s
    apply Aux.M15PartB.bind_ne_clash
    · exact fun s => mk_type_not_clash tm refs _ s
    · intro bt t
      split <;> simp [st_ex_return,raise_Fail]

/- HOL4: BETA a b <> (M_failure (Clash tm),refs) -/
theorem BETA_not_clash :
    ∀ a b tm refs, BETA a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  unfold BETA
  split <;> (try split) <;> try simp only [overloading_holKernel.instMonadM]
  all_goals try (simp [raise_Fail])
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => mk_eq_not_clash _ s tm refs
  · intros; simp [st_ex_return]

/- HOL4: mk_const (a,b) c <> (M_failure (Clash tm),refs) -/
theorem mk_const_not_clash :
    ∀ a b c tm refs, mk_const (a, b) c ≠ (M_failure (Clash tm), refs) := by
  intro a b c tm refs
  simp only [mk_const,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · intro s
    apply Aux.M15PartB.otherwise_ne_clash
    intro t; simp [raise_Fail]
  · intros; simp [st_ex_return]

/- HOL4: !a b c. assoc a b c <> (M_failure (Clash tm),refs) -/
theorem assoc_not_clash {α β : Type} :
    ∀ tm refs,
      ∀ (a : α) (b : List (α × β)) c, assoc a b c ≠ (M_failure (Clash tm), refs) := by
  intro tm refs a bs
  induction bs with
  | nil => intros; simp [assoc,raise_Fail]
  | cons p bs ih =>
    rcases p with ⟨x,y⟩
    intro s
    by_cases h : a = x <;> simp [assoc,h,overloading_holKernel.instMonadM,st_ex_return,ih]

/- HOL4: get_const_type a b <> (M_failure (Clash tm),refs) -/
theorem get_const_type_not_clash :
    ∀ a b tm refs, get_const_type a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  simpa [get_const_type,overloading_holKernel.instMonadM,st_ex_bind,get_the_term_constants] using
    assoc_not_clash tm refs a b.the_term_constants b

/- HOL4: DEDUCT_ANTISYM_RULE a b c <> (M_failure (Clash tm),refs) -/
theorem DEDUCT_ANTISYM_RULE_not_clash :
    ∀ a b c tm refs, DEDUCT_ANTISYM_RULE a b c ≠ (M_failure (Clash tm), refs) := by
  intro a b c tm refs
  cases a; cases b
  simp only [DEDUCT_ANTISYM_RULE,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => mk_eq_not_clash _ s tm refs
  · intros; simp [st_ex_return]

/- HOL4: SYM a b <> (M_failure (Clash tm),refs) -/
theorem SYM_not_clash :
    ∀ a b tm refs, SYM a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  unfold SYM
  split <;> (try split) <;> simp [overloading_holKernel.instMonadM,st_ex_return,raise_Fail]

/- HOL4: dest_comb a b <> (M_failure (Clash tm),refs) -/
theorem dest_comb_not_clash :
    ∀ a b tm refs, dest_comb a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  cases a <;> simp [overloading_holKernel.dest_comb,overloading_holKernel.instMonadM,st_ex_return,raise_Fail]

/- HOL4: dest_eq a b <> (M_failure (Clash tm),refs) -/
theorem dest_eq_not_clash :
    ∀ a b tm refs, dest_eq a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  unfold overloading_holKernel.dest_eq
  split <;> (try split) <;> simp [overloading_holKernel.instMonadM,st_ex_return,raise_Fail]

/- HOL4: EQ_MP a b c <> (M_failure (Clash tm),refs) -/
theorem EQ_MP_not_clash :
    ∀ a b c tm refs, EQ_MP a b c ≠ (M_failure (Clash tm), refs) := by
  intro a b c tm refs
  unfold EQ_MP
  split <;> (try split) <;> simp [overloading_holKernel.instMonadM,st_ex_return,raise_Fail]

/- HOL4: PROVE_HYP a b c <> (M_failure (Clash tm),refs) -/
theorem PROVE_HYP_not_clash {σ : Type} :
    ∀ a b (c : σ) tm refs, PROVE_HYP a b c ≠ (M_failure (Clash tm), refs) := by
  intro a b c tm refs
  cases a; cases b
  simp [PROVE_HYP,st_ex_return]

/- HOL4: REFL a b <> (M_failure (Clash tm),refs) -/
theorem REFL_not_clash :
    ∀ a b tm refs, REFL a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  simp only [REFL,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => mk_eq_not_clash _ s tm refs
  · intros; simp [st_ex_return]

/- HOL4: TRANS a b c <> (M_failure (Clash tm),refs) -/
theorem TRANS_not_clash :
    ∀ a b c tm refs, TRANS a b c ≠ (M_failure (Clash tm), refs) := by
  intro a b c tm refs
  unfold TRANS
  split <;> (try split) <;> try simp only [overloading_holKernel.instMonadM]
  all_goals try (simp [raise_Fail])
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => mk_eq_not_clash _ s tm refs
  · intros; simp [st_ex_return]

/- HOL4: !a b c d. ALPHA_THM a (b, c) d <> (M_failure (Clash tm),refs) -/
theorem ALPHA_THM_not_clash :
    ∀ tm refs, ∀ a b c d, ALPHA_THM a (b, c) d ≠ (M_failure (Clash tm), refs) := by
  intro tm refs a b c d
  cases a
  simp only [ALPHA_THM,overloading_holKernel.instMonadM]
  split
  · apply Aux.M15PartB.bind_ne_clash
    · exact fun s => mk_type_not_clash tm refs _ s
    · intro ty s
      apply Aux.M15PartB.bind_ne_clash
      · intro s; exact map_not_clash_thm tm refs type_of _ s (fun x s => type_of_not_clash tm refs x s)
      · intro ts s
        split <;> simp [st_ex_return,raise_Fail]
  · simp [raise_Fail]

/- HOL4: add_constants a b <> (M_failure (Clash tm),refs) -/
theorem add_constants_not_clash :
    ∀ a b tm refs, add_constants a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  simp only [add_constants,overloading_holKernel.instMonadM,st_ex_bind,get_the_term_constants]
  cases first_dup (a.map Prod.fst) (b.the_term_constants.map Prod.fst) <;>
    simp [set_the_term_constants,raise_Fail]

/- HOL4: add_def a b <> (M_failure (Clash tm),refs) -/
theorem add_def_not_clash :
    ∀ a b tm refs, add_def a b ≠ (M_failure (Clash tm), refs) := by
  intros; simp [add_def,st_ex_bind,get_the_context,set_the_context]

/- HOL4: dest_var a b <> (M_failure (Clash tm),refs) -/
theorem dest_var_not_clash :
    ∀ a b tm refs, dest_var a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  cases a <;> simp [overloading_holKernel.dest_var,overloading_holKernel.instMonadM,st_ex_return,raise_Fail]

/- HOL4: new_specification a b <> (M_failure (Clash tm),refs) -/
theorem new_specification_not_clash :
    ∀ a b tm refs, new_specification a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  cases a
  simp only [new_specification,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · intro s
    apply map_not_clash_thm
    intro x s
    apply Aux.M15PartB.bind_ne_clash
    · exact fun s => dest_eq_not_clash _ s tm refs
    · rintro ⟨l,r⟩ s
      apply Aux.M15PartB.bind_ne_clash
      · exact fun s => dest_var_not_clash _ s tm refs
      · rintro ⟨n,t⟩ s
        split <;> (try split) <;> simp [st_ex_return,raise_Fail]
  · intro es s
    split
    · simp [raise_Fail]
    · apply Aux.M15PartB.bind_ne_clash
      · exact fun s => add_constants_not_clash _ s tm refs
      · intro _ s
        apply Aux.M15PartB.bind_ne_clash
        · exact fun s => add_def_not_clash _ s tm refs
        · intros; simp [st_ex_return]

/- HOL4: new_basic_definition a b <> (M_failure (Clash tm),refs) -/
theorem new_basic_definition_not_clash :
    ∀ a b tm refs, new_basic_definition a b ≠ (M_failure (Clash tm), refs) := by
  intro a b tm refs
  simp only [new_basic_definition,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => ASSUME_not_clash tm refs _ s
  · exact fun x s => new_specification_not_clash x s tm refs

/- HOL4: add_type (a,b) c <> (M_failure (Clash tm),refs) -/
theorem add_type_not_clash :
    ∀ a b c tm refs, add_type (a, b) c ≠ (M_failure (Clash tm), refs) := by
  intro a b c tm refs
  simp only [add_type,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · intro s
    rw [can_thm]
    cases get_type_arity a s with
    | mk r s => cases r <;> simp
  · intro ok s
    split
    · simp [raise_Fail]
    · simp [st_ex_bind,get_the_type_constants,set_the_type_constants]

/- HOL4: new_basic_type_definition (a, b, c, d) e <> (M_failure (Clash tm),refs) -/
theorem new_basic_type_definition_not_clash :
    ∀ a b c d e tm refs,
      new_basic_type_definition (a, b, c, d) e ≠ (M_failure (Clash tm), refs) := by
  intro a b c d e tm refs
  have hc {α β : Type} (f : α → M β) (x : α) (s : hol_refs) :
      can f x s ≠ (M_failure (Clash tm),refs) := by
    rw [can_thm]
    cases f x s with
    | mk r s => cases r <;> simp
  cases d
  simp only [new_basic_type_definition,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · exact hc _ _
  · intro b1 s
    apply Aux.M15PartB.bind_ne_clash
    · exact hc _ _
    · intro b2 s
      apply Aux.M15PartB.bind_ne_clash
      · exact hc _ _
      · intro b3 s
        split <;> (try split) <;> (try split) <;> (try split)
        all_goals try simp [raise_Fail]
        apply Aux.M15PartB.bind_ne_clash
        · apply Aux.M15PartB.otherwise_ne_clash
          intros; simp [raise_Fail]
        · rintro ⟨p,x⟩ s
          split <;> try (simp [raise_Fail]; done)
          · apply Aux.M15PartB.bind_ne_clash
            · exact fun s => type_of_not_clash tm refs _ s
            · intro rt s
              apply Aux.M15PartB.bind_ne_clash
              · exact fun s => add_type_not_clash _ _ s tm refs
              · intro _ s
                apply Aux.M15PartB.bind_ne_clash
                · exact fun s => mk_type_not_clash tm refs _ s
                · intro at' s
                  apply Aux.M15PartB.bind_ne_clash
                  · exact fun s => mk_fun_ty_not_clash _ _ s tm refs
                  · intro repty s
                    apply Aux.M15PartB.bind_ne_clash
                    · exact fun s => mk_fun_ty_not_clash _ _ s tm refs
                    · intro absty s
                      apply Aux.M15PartB.bind_ne_clash
                      · exact fun s => add_constants_not_clash _ s tm refs
                      · intro _ s
                        apply Aux.M15PartB.bind_ne_clash
                        · exact fun s => add_def_not_clash _ s tm refs
                        · intro _ s
                          apply Aux.M15PartB.bind_ne_clash
                          · exact fun s => mk_const_not_clash _ _ s tm refs
                          · intro rep s
                            apply Aux.M15PartB.bind_ne_clash
                            · exact fun s => mk_const_not_clash _ _ s tm refs
                            · intro abs s
                              apply Aux.M15PartB.bind_ne_clash
                              · exact fun s => mk_comb_not_clash _ s tm refs
                              · intro x1 s
                                apply Aux.M15PartB.bind_ne_clash
                                · exact fun s => mk_comb_not_clash _ s tm refs
                                · intro x2 s
                                  apply Aux.M15PartB.bind_ne_clash
                                  · exact fun s => mk_eq_not_clash _ s tm refs
                                  · intro eq1 s
                                    apply Aux.M15PartB.bind_ne_clash
                                    · exact fun s => mk_comb_not_clash _ s tm refs
                                    · intro y1 s
                                      apply Aux.M15PartB.bind_ne_clash
                                      · exact fun s => mk_comb_not_clash _ s tm refs
                                      · intro y2 s
                                        apply Aux.M15PartB.bind_ne_clash
                                        · exact fun s => mk_comb_not_clash _ s tm refs
                                        · intro y3 s
                                          apply Aux.M15PartB.bind_ne_clash
                                          · exact fun s => mk_eq_not_clash _ s tm refs
                                          · intro eq2 s
                                            apply Aux.M15PartB.bind_ne_clash
                                            · exact fun s => mk_eq_not_clash _ s tm refs
                                            · intros; simp [st_ex_return]

/- HOL4: vsubst x y s <> (M_failure (Clash tm),refs) -/
theorem vsubst_not_clash :
    ∀ x y s tm refs, vsubst x y s ≠ (M_failure (Clash tm), refs) := by
  intro x y s tm refs
  simp only [vsubst,overloading_holKernel.instMonadM]
  split
  · simp [st_ex_return]
  · apply Aux.M15PartB.bind_ne_clash
    · intros; simp [st_ex_return]
    · intro _ s
      apply Aux.M15PartB.bind_ne_clash
      · intro s
        apply forall_clash_thm
        rintro ⟨a,b⟩ s
        apply Aux.M15PartB.bind_ne_clash
        · exact fun s => type_of_not_clash tm refs _ s
        · intro ty s
          apply Aux.M15PartB.bind_ne_clash
          · exact fun s => dest_var_not_clash _ s tm refs
          · intros; simp [st_ex_return]
      · intro ok s
        split <;> simp [st_ex_return,raise_Fail]

/- HOL4: INST theta x s <> (M_failure (Clash tm),refs) -/
theorem INST_not_clash :
    ∀ theta x s tm refs,
      overloading_holKernel.INST theta x s ≠ (M_failure (Clash tm), refs) := by
  intro theta x s tm refs
  cases x
  simp only [overloading_holKernel.INST,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · intro s
    apply image_clash_thm
    exact fun x s => vsubst_not_clash theta x s tm refs
  · intro k s
    apply Aux.M15PartB.bind_ne_clash
    · exact fun s => vsubst_not_clash theta _ s tm refs
    · intros; simp [st_ex_return]

/- HOL4: new_axiom ax s ≠ (M_failure (Clash tm), t) -/
theorem new_axiom_not_clash :
    ∀ ax s tm t, new_axiom ax s ≠ (M_failure (Clash tm), t) := by
  intro ax s tm t
  simp only [new_axiom,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => type_of_not_clash tm t _ s
  · intro ty s
    apply Aux.M15PartB.bind_ne_clash
    · exact fun s => mk_type_not_clash tm t _ s
    · intro bt s
      split
      · simp [st_ex_bind,get_the_axioms,set_the_axioms,add_def,
          get_the_context,set_the_context,st_ex_return]
      · simp [raise_Fail]

/- HOL4: new_constant (a,b) s ≠ (M_failure (Clash tm), t) -/
theorem new_constant_not_clash :
    ∀ a b s tm t, new_constant (a, b) s ≠ (M_failure (Clash tm), t) := by
  intro a b s tm t
  simp only [new_constant,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => add_constants_not_clash _ s tm t
  · exact fun _ s => add_def_not_clash _ s tm t

/- HOL4: new_type (a,b) s ≠ (M_failure (Clash tm), t) -/
theorem new_type_not_clash :
    ∀ a b s tm t, new_type (a, b) s ≠ (M_failure (Clash tm), t) := by
  intro a b s tm t
  simp only [new_type,overloading_holKernel.instMonadM]
  apply Aux.M15PartB.bind_ne_clash
  · exact fun s => add_type_not_clash _ _ s tm t
  · exact fun _ s => add_def_not_clash _ s tm t

/- HOL4: dest_abs x s ≠ (M_failure (Clash tm), t) -/
theorem dest_abs_not_clash :
    ∀ x s tm t, dest_abs x s ≠ (M_failure (Clash tm), t) := by
  intro x s tm t
  cases x <;> simp [overloading_holKernel.dest_abs,overloading_holKernel.instMonadM,st_ex_return,raise_Fail]

end overloading_holKernelProof
