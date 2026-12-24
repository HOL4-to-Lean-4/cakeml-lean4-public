import CakeML.Candle.Overloading.Semantics.HolSemantics
open Classical
noncomputable section
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics
namespace Aux.M14PartC

theorem tyInd {p : type → Prop} (t : type)
    (var : ∀ x, p (Tyvar x)) (app : ∀ n ts, (∀ u ∈ ts, p u) → p (Tyapp n ts)) : p t := by
  match t with
  | Tyvar x => exact var x
  | Tyapp n ts =>
    apply app
    intro u hu
    exact tyInd u var app
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hu
  simp
  omega

theorem every {α : Type} (P : α → Prop) (l : List α) : EVERY P l ↔ ∀ x ∈ l, P x := by
  induction l <;> simp_all [EVERY]

theorem flatList {α : Type} (l : List (List α)) : FLAT l = l.flatten := by
  induction l <;> simp_all [FLAT]

theorem emptyMem {α : Type} (x : α) : x ∈ (EMPTY : set α) ↔ False := Iff.rfl

theorem nonbuiltinMem (x : type) : x ∈ nonbuiltin_types ↔ ¬ is_builtin_type x := Iff.rfl

theorem flatMapVars (ts : List type) (x : mlstring) :
    x ∈ FLAT (ts.map tyvars) ↔ ∃ u ∈ ts, x ∈ tyvars u := by
  simp [flatList]
  grind

theorem varNonbuiltin (x : type) (n : mlstring) : (x = Tyvar n → x ∈ nonbuiltin_types) ↔ True := by
  simp only [iff_true]
  rintro rfl
  exact fun h => h

attribute [local simp] flatMapVars

theorem varsApp (n : mlstring) (ts : List type) (x : mlstring) :
    x ∈ tyvars (Tyapp n ts) ↔ ∃ u ∈ ts, x ∈ tyvars u := by
  change LIST_TO_SET _ x ↔ _
  rw [tyvars_Tyapp]
  simp [LIST_TO_SET,FLAT,MAP]

theorem disj {α : Type} (s t : set α) : DISJOINT s t ↔ ∀ x, s x → ¬ t x := by
  constructor
  · intro h x m r
    have k : INTER s t x := ⟨m,r⟩
    rw [show INTER s t = EMPTY from h] at k
    exact k
  · intro h
    funext x
    exact propext ⟨fun m => h x m.1 m.2,fun m => False.elim m⟩

theorem distinct {α : Type} (l : List α) : ALL_DISTINCT l ↔ l.Nodup := by
  induction l <;> simp_all [ALL_DISTINCT]

theorem freshBinder (t : term) (w : welltyped t) (S : set mlstring) (fin : FINITE S) :
    ∃ u, ACONV t u ∧ welltyped u ∧ ALL_DISTINCT (bv_names u) ∧
      DISJOINT (LIST_TO_SET (bv_names u)) (fun x => ∃ ty, VFREE_IN (Var x ty) u) ∧
      DISJOINT (LIST_TO_SET (bv_names u)) S := by
  have cover : ∀ T : set mlstring, FINITE T → ∃ l : List mlstring, ∀ x, T x → x ∈ l := by
    intro T h
    induction h with
    | empty => exact ⟨[],fun _ m => m.elim⟩
    | insert e _ _ ih =>
      obtain ⟨l,k⟩ := ih
      exact ⟨e::l,fun x m => List.mem_cons.mpr (Or.imp_right (k x) m)⟩
  have names : ∀ (n : Nat) (l : List mlstring), ∃ a : List mlstring, a.length = n ∧ ALL_DISTINCT a ∧
      ∀ x ∈ a, x ∉ l := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[],rfl,trivial,by simp⟩
    | succ n ih =>
      intro l
      have ne : ∃ x, x ∉ l := by
        apply Classical.byContradiction
        intro h
        apply INFINITE_mlstring
        have e : (UNIV : set mlstring) = LIST_TO_SET l := by
          funext x
          exact propext ⟨fun _ => Classical.byContradiction fun m => h ⟨x,m⟩,fun _ => trivial⟩
        rw [e]
        clear h e
        induction l with
        | nil =>
          rw [show LIST_TO_SET ([] : List mlstring) = EMPTY by funext x; simp [LIST_TO_SET,EMPTY]]
          exact FINITE.empty
        | cons x l i =>
          rw [show LIST_TO_SET (x::l) = INSERT x (LIST_TO_SET l) by funext y; simp [LIST_TO_SET,INSERT]]
          exact .insert _ _ i
      obtain ⟨x,h⟩ := ne
      obtain ⟨a,k,d,r⟩ := ih (x::l)
      refine ⟨x::a,by simp [k],⟨fun m => r x m (.head _),d⟩,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|m
      · exact h
      · exact fun q => r y m (.tail _ q)
  obtain ⟨a,ha⟩ := cover _ fin
  obtain ⟨b,hb⟩ := cover _ (FINITE_VFREE_IN t)
  obtain ⟨l,e,d,n⟩ := names (bv_names t).length (bv_names t ++ b ++ a)
  have h := rename_bvars_ACONV l t ⟨Nat.le_of_eq e.symm,d,(disj _ _).mpr (by
    intro x m r
    apply n x m
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (Or.imp_right (hb x) r)))),w⟩
  refine ⟨_,h,rename_bvars_welltyped _ _ _ w,?_⟩
  rw [bv_names_rename_bvars l [] t (Nat.le_of_eq e.symm),show TAKE (LENGTH (bv_names t)) l = l by simp [LENGTH,TAKE,← e]]
  refine ⟨d,(disj _ _).mpr ?_,(disj _ _).mpr ?_⟩
  · rintro x m ⟨y,r⟩
    exact n x m (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (hb x ⟨y,(VFREE_IN_ACONV _ _ _ _ h).mpr r⟩)))))
  · exact fun x m r => n x m (List.mem_append.mpr (.inr (ha x r)))

end Aux.M14PartC
open Aux.M14PartC
namespace overloading_holSemanticsExtra
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics

/- HOL4: Definition equal_on_def:
  equal_on (sig:sig) i i' ⇔
  fleq (total_fragment sig,i) (total_fragment sig, i') -/
def equal_on {U : Type} (s : sig) (i j : Delta U × valuation U) :=
  fleq (total_fragment s,i) (total_fragment s,j)

/- HOL4: !env tt.
     RACONV env tt /\ welltyped(FST tt) /\ welltyped(SND tt)
     /\ (!x y. MEM (x,y) env ==> ?n ty n' ty'. x = Var n ty /\ y = Var n' ty')
     ==> consts_of_term (FST tt) = consts_of_term (SND tt) -/
theorem consts_of_term_RACONV : ∀ env tt,
    RACONV env tt ∧ welltyped tt.1 ∧ welltyped tt.2 ∧
    (∀ x y, (x,y) ∈ env → ∃ n ty n' ty', x = Var n ty ∧ y = Var n' ty') →
    consts_of_term tt.1 = consts_of_term tt.2 := by
  rintro env tt ⟨h,w,z,e⟩
  induction h with
  | var h =>
    rfl
  | const => rfl
  | comb _ _ i j =>
    obtain ⟨a,b,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp w
    obtain ⟨c,d,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp z
    simp only [consts_of_term, i a c e, j b d e]
  | abs he _ i =>
    obtain ⟨_,_,rfl,a⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp w
    obtain ⟨_,_,rfl,b⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp z
    simp only [typeof] at he
    subst_vars
    have q := i a b (by
      intro x y h
      rcases List.mem_cons.mp h with h|h
      · cases h
        exact ⟨_,_,_,_,rfl,rfl⟩
      · exact e x y h)
    dsimp at q
    simp only [consts_of_term,q]

/- HOL4: ACONV a1 a2 /\ welltyped a1 /\ welltyped a2 ==> consts_of_term a1 = consts_of_term a2 -/
theorem consts_of_term_ACONV (a1 a2 : term) :
    ACONV a1 a2 ∧ welltyped a1 ∧ welltyped a2 → consts_of_term a1 = consts_of_term a2 := by
  exact fun ⟨h,a,b⟩ => consts_of_term_RACONV [] (a1,a2) ⟨h,a,b,by simp⟩

/- HOL4: !env tt.
     RACONV env tt /\ welltyped(FST tt) /\ welltyped(SND tt)
     /\ (!x y. MEM (x,y) env ==> ?n ty n'. x = Var n ty /\ y = Var n' ty)
     ==> allTypes (FST tt) = allTypes (SND tt) -/
theorem allTypes_RACONV : ∀ env tt,
    RACONV env tt ∧ welltyped tt.1 ∧ welltyped tt.2 ∧
    (∀ x y, (x,y) ∈ env → ∃ n ty n', x = Var n ty ∧ y = Var n' ty) →
    allTypes tt.1 = allTypes tt.2 := by
  rintro env tt ⟨h,w,z,e⟩
  induction h with
  | var h =>
    have E := ALPHAVARS_TYPE _ _ _ ⟨h, ?_, w, z⟩
    · simp only [typeof] at E
      simp [allTypes,E]
    · clear h
      induction ‹List (term × term)› with
      | nil => trivial
      | cons p l ih =>
        obtain ⟨x,y⟩ := p
        obtain ⟨_,_,_,rfl,rfl⟩ := e x y (.head _)
        exact ⟨⟨⟨_,.var⟩,⟨_,.var⟩,rfl⟩,ih (fun _ _ h => e _ _ (.tail _ h))⟩
  | const => rfl
  | comb _ _ i j =>
    obtain ⟨a,b,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp w
    obtain ⟨c,d,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp z
    simp only [allTypes, i a c e, j b d e]
  | abs he _ i =>
    obtain ⟨_,_,rfl,a⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp w
    obtain ⟨_,_,rfl,b⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp z
    simp only [typeof] at he
    subst_vars
    have q := i a b (by
      intro x y h
      rcases List.mem_cons.mp h with h|h
      · cases h
        exact ⟨_,_,_,rfl,rfl⟩
      · exact e x y h)
    dsimp at q
    simp only [allTypes,q]

/- HOL4: !t1 t2.
     ACONV t1 t2 /\ welltyped t1 /\ welltyped t2
     ==> allTypes t1 = allTypes t2 -/
theorem allTypes_ACONV : ∀ t1 t2,
    ACONV t1 t2 ∧ welltyped t1 ∧ welltyped t2 → allTypes t1 = allTypes t2 := by
  exact fun x y ⟨h,a,b⟩ => allTypes_RACONV [] (x,y) ⟨h,a,b,by simp⟩

/- HOL4: !t1 t2 frag sigma. ACONV t1 t2 /\ welltyped t1 /\ welltyped t2 ==>
    (t1 ∈ terms_of_frag_uninst frag sigma <=> t2 ∈ terms_of_frag_uninst frag sigma) -/
theorem terms_of_frag_uninst_ACONV : ∀ t1 t2 frag sigma,
    ACONV t1 t2 ∧ welltyped t1 ∧ welltyped t2 →
    (t1 ∈ terms_of_frag_uninst frag sigma ↔ t2 ∈ terms_of_frag_uninst frag sigma) := by
  intro x y f s h
  change terms_of_frag_uninst _ _ _ ↔ terms_of_frag_uninst _ _ _
  simp [terms_of_frag_uninst,consts_of_term_ACONV _ _ h,allTypes_ACONV _ _ h,h.2.1,h.2.2]

/- HOL4: is_set_theory ^mem ⇒
    ∀sig frag δ γ v s t.
    is_sig_fragment sig frag ∧
    is_frag_interpretation frag δ γ ∧
    valuates_frag frag δ v sigma ∧
    s ∈ terms_of_frag_uninst frag sigma ∧ t ∈ terms_of_frag_uninst frag sigma ∧
    term_ok sig (s === t)
    ⇒ termsem_ext δ γ v sigma (s === t) = Boolean (termsem_ext δ γ v sigma s = termsem_ext δ γ v sigma t) -/
theorem termsem_ext_equation {U : Type} [Nonempty U] (mem : U → U → Prop) (sigma : SigmaTy) :
    is_set_theory mem → ∀ sg frag δ γ v s t,
    is_sig_fragment sg frag ∧ is_frag_interpretation mem frag δ γ ∧
    valuates_frag mem frag δ v sigma ∧ s ∈ terms_of_frag_uninst frag sigma ∧
    t ∈ terms_of_frag_uninst frag sigma ∧ term_ok sg (equation s t) →
    termsem_ext mem δ γ v sigma (equation s t) =
      boolean mem (termsem_ext mem δ γ v sigma s = termsem_ext mem δ γ v sigma t) := by
  rintro hs sg f d g v a b ⟨k,i,u,p,q,w⟩
  have val : ∀ t, t ∈ terms_of_frag_uninst f sigma →
      mem (termsem_ext mem d g v sigma t) (ext_type_frag_builtins mem d (TYPE_SUBSTf sigma (typeof t))) := by
    intro t m
    refine termsem_in_type_ext2 mem _ _ _ _ _ _ _ ⟨hs,k,i,m,?_⟩
    intro x t' r
    apply u
    exact term_frag_uninst_in_type_frag sigma f (Var x t') () sg
      ⟨k,subterm_in_term_frag_uninst _ _ _ _ _ ⟨k,m,VFREE_IN_subterm _ _ r⟩⟩
  have eq := ((EQUATION_HAS_TYPE_BOOL a b).mp ((welltyped_equation _ _).mp (term_ok_welltyped _ _ w))).2.2
  have ha := val a p
  have hb := val b q
  rw [← eq] at hb
  let T := TYPE_SUBSTf sigma (typeof a)
  have hT : TYPE_SUBSTf sigma (Fun (typeof a) (Fun (typeof a) overloading_holSyntax.Bool)) =
      Fun T (Fun T overloading_holSyntax.Bool) := by simp [T,Fun,TYPE_SUBSTf,overloading_holSyntax.Bool]
  have bi : (mlit "=",Fun T (Fun T overloading_holSyntax.Bool)) ∈ builtin_consts := ⟨rfl,T,rfl⟩
  simp only [equation,overloading_holSyntax.Equal,termsem_ext,termsem_ext0,termsem0,hT,
    ext_term_frag_builtins0,if_pos bi]
  rw [apply_abstract mem hs]
  case a => exact ⟨ha,abstract_in_funspace mem hs _ _ _ (fun _ _ => boolean_in_boolset mem hs _)⟩
  exact apply_abstract mem hs _ _ _ _ ⟨hb,boolean_in_boolset mem hs _⟩

/- HOL4: valuates_frag frag (ext_type_frag_builtins δ) v sigma = valuates_frag frag δ v sigma -/
theorem valuates_frag_builtins {U : Type} [Nonempty U] (mem : U → U → Prop) {α β : Type} [Nonempty α] [Nonempty β]
    (frag : set type × α) (δ : Delta U) (v : β × type → U) (sigma : SigmaTy) :
    valuates_frag mem frag (ext_type_frag_builtins mem δ) v sigma ↔
    valuates_frag mem frag δ v sigma := by
  unfold valuates_frag valuates_frag0
  simp only [show ∀ t, ext_type_frag_builtins0 mem (ext_type_frag_builtins mem δ) t =
      ext_type_frag_builtins0 mem δ t from fun t => ext_type_frag_idem mem t δ]

/- HOL4: !a. welltyped a ==> set(allTypes'(typeof a)) ⊆ set(allTypes a) -/
theorem allTypes_typeof : ∀ a, welltyped a →
    SUBSET (LIST_TO_SET (allTypes' (typeof a))) (LIST_TO_SET (allTypes a)) := by
  rintro a ⟨t,h⟩ x hx
  rw [WELLTYPED_LEMMA _ _ h] at hx
  exact allTypes_no_tyvars2 _ _ _ ⟨h,hx⟩

/- HOL4: !frag sig a b. is_sig_fragment sig frag /\ welltyped (a === b) ==> (a === b ∈ terms_of_frag frag <=> a ∈ terms_of_frag frag /\ b ∈ terms_of_frag frag) -/
theorem terms_of_frag_equation : ∀ frag sg a b,
    is_sig_fragment sg frag ∧ welltyped (equation a b) →
    (equation a b ∈ terms_of_frag frag ↔ a ∈ terms_of_frag frag ∧ b ∈ terms_of_frag frag) := by
  rintro f sg a b ⟨hf,w⟩
  have wc := ((WELLTYPED_CLAUSES.2.2.1 _ _).mp w).1
  constructor
  · intro h
    obtain ⟨p,q⟩ := terms_of_frag_combE _ _ _ sg ⟨hf,h⟩
    exact ⟨(terms_of_frag_combE _ _ _ sg ⟨hf,p⟩).2,q⟩
  · rintro ⟨p,q⟩
    refine terms_of_frag_combI _ _ _ sg ⟨hf,terms_of_frag_combI _ _ _ sg ⟨hf,?_,p,wc⟩,q,w⟩
    refine ⟨?_,?_,_,.const⟩
    · rintro z ⟨hz,hn⟩
      change z = _ at hz
      subst z
      exact False.elim (hn ⟨rfl,_,rfl⟩)
    · intro t ht
      apply p.2.1 t
      apply allTypes_typeof _ p.2.2 t
      simpa [LIST_TO_SET,overloading_holSyntax.Equal,allTypes,Fun,overloading_holSyntax.Bool,allTypes'] using ht

/- HOL4: !frag sig sigma a b. is_sig_fragment sig frag /\ welltyped (a === b)
   ==> (a === b ∈ terms_of_frag_uninst frag sigma <=> a ∈ terms_of_frag_uninst frag sigma /\ b ∈ terms_of_frag_uninst frag sigma) -/
theorem terms_of_frag_uninst_equation : ∀ frag sg sigma a b,
    is_sig_fragment sg frag ∧ welltyped (equation a b) →
    (equation a b ∈ terms_of_frag_uninst frag sigma ↔
      a ∈ terms_of_frag_uninst frag sigma ∧ b ∈ terms_of_frag_uninst frag sigma) := by
  rintro f sg s a b ⟨hf,w⟩
  have wc := ((WELLTYPED_CLAUSES.2.2.1 _ _).mp w).1
  constructor
  · intro h
    obtain ⟨p,q⟩ := terms_of_frag_uninst_combE _ _ _ sg s ⟨hf,h⟩
    exact ⟨(terms_of_frag_uninst_combE _ _ _ sg s ⟨hf,p⟩).2,q⟩
  · rintro ⟨p,q⟩
    refine terms_of_frag_uninst_combI _ _ _ sg s ⟨hf,terms_of_frag_uninst_combI _ _ _ sg s ⟨hf,?_,p,wc⟩,q,w⟩
    refine ⟨?_,?_,_,.const⟩
    · rintro _ ⟨⟨z,rfl,hz⟩,hn⟩
      change z = _ at hz
      subst z
      apply False.elim ∘ hn
      exact ⟨rfl,TYPE_SUBSTf s (typeof a),by simp [Fun,TYPE_SUBSTf,overloading_holSyntax.Bool]⟩
    · intro t ht
      obtain ⟨_,m,h⟩ := List.mem_flatMap.mp ht
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      refine p.2.1 t (List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨v,allTypes_typeof _ p.2.2 v ?_,rfl⟩,h⟩)
      simpa [LIST_TO_SET,overloading_holSyntax.Equal,allTypes,Fun,overloading_holSyntax.Bool,allTypes'] using mv

/- HOL4: !l a. EVERY (\(x,y). typeof x = typeof y) l /\ welltyped a
    ==> typeof (VSUBST l a) = typeof a -/
theorem typeof_VSUBST : ∀ l a, EVERY (fun (x,y) => typeof x = typeof y) l ∧ welltyped a →
    typeof (VSUBST l a) = typeof a := by
  intro l a
  induction a generalizing l with
  | Var x t =>
    rintro ⟨h,_⟩
    rw [VSUBST_thm.1]
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨u,v⟩ := p
      rw [REV_ASSOCD]
      split
      · rename_i he; exact h.1.trans (congrArg typeof he)
      · exact ih h.2
  | Const => simp [VSUBST_thm.2.1]
  | Comb a b ih _ =>
    rintro ⟨h,w⟩
    simp only [VSUBST_thm.2.2.1,typeof,ih _ ⟨h,((WELLTYPED_CLAUSES.2.2.1 _ _).mp w).1⟩]
  | Abs v t _ ih =>
    rintro ⟨h,w⟩
    obtain ⟨x,u,rfl,a⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp w
    have k : EVERY (fun (x,y) => typeof x = typeof y)
        (FILTER (fun (_,s) => s ≠ Var x u) l) := by
      induction l with
      | nil => trivial
      | cons p l i =>
        obtain ⟨b,c⟩ := p
        simp only [FILTER]
        split
        · exact ⟨h.1,i h.2⟩
        · exact i h.2
    rw [VSUBST_thm.2.2.2]
    simp only [dest_var]
    split
    · simp only [variant_vsubst_thm,typeof]
      congr 1
      exact ih _ ⟨⟨rfl,k⟩,a⟩
    · simp only [typeof,ih _ ⟨k,a⟩]

/- HOL4: !sigma ty. tyvars ty = [] ==> TYPE_SUBST sigma ty = ty -/
theorem TYPE_SUBST_tyvars : ∀ sigma ty, tyvars ty = [] → TYPE_SUBST sigma ty = ty := by
  intro s t h
  apply (TYPE_SUBST_eq_id _ _).mpr
  simp [h,MEM]

/- HOL4: !sigma ty. EVERY (λty. tyvars ty = []) (MAP FST sigma)
    ==> TYPE_SUBST sigma (TYPE_SUBST sigma ty) = TYPE_SUBST sigma ty -/
theorem TYPE_SUBST_2 : ∀ sigma ty, EVERY (fun ty => tyvars ty = []) (MAP Prod.fst sigma) →
    TYPE_SUBST sigma (TYPE_SUBST sigma ty) = TYPE_SUBST sigma ty := by
  intro s t h
  induction t using tyInd with
  | var n =>
    simp only [TYPE_SUBST]
    suffices REV_ASSOCD (Tyvar n) s (Tyvar n) = Tyvar n ∨
        tyvars (REV_ASSOCD (Tyvar n) s (Tyvar n)) = [] by
      rcases this with e|e
      · rw [e,TYPE_SUBST,e]
      · exact TYPE_SUBST_tyvars _ _ e
    induction s with
    | nil => exact .inl rfl
    | cons p l ih =>
      rw [REV_ASSOCD]
      split
      · exact .inr h.1
      · exact ih h.2
  | app n ts ih =>
    simp only [TYPE_SUBST,MAP,List.map_map]
    congr 1
    exact List.map_congr_left ih

/- HOL4: !t x ty tm. ~VFREE_IN (Var x ty) t ==> VSUBST [(tm,Var x ty)] t = t -/
theorem fresh_vsubst : ∀ t x ty tm, ¬ VFREE_IN (Var x ty) t → VSUBST [(tm,Var x ty)] t = t := by
  intro t x ty tm
  induction t with
  | Var => simp [VSUBST_thm.1,REV_ASSOCD,VFREE_IN,eq_comm]; grind
  | Const => simp [VSUBST_thm.2.1]
  | Comb a b i j =>
    simp only [VFREE_IN,not_or,VSUBST_thm.2.2.1]
    exact fun h => by rw [i h.1,j h.2]
  | Abs v t _ ih =>
    intro h
    rw [VSUBST_thm.2.2.2]
    by_cases e : Var x ty = v
    · simp [e,FILTER,EXISTS,VSUBST_NIL]
    · have n : ¬ VFREE_IN (Var x ty) t := fun m => h ⟨Ne.symm e,m⟩
      simp [FILTER,e,EXISTS,n,ih n]

/- HOL4: !l x y. ALOOKUP l x = SOME y <=> (?l1 l2.
    l = l1 ++ (x,y)::l2 /\ ALOOKUP l1 x = NONE) -/
theorem ALOOKUP_SOME_EQ {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (l : List (α × β)) x y, ALOOKUP l x = some y ↔
      ∃ l1 l2, l = l1 ++ ((x,y) :: l2) ∧ ALOOKUP l1 x = none := by
  intro l x y
  constructor
  · induction l with
    | nil => simp [ALOOKUP]
    | cons p l ih =>
      obtain ⟨k,v⟩ := p
      rw [ALOOKUP]
      split
      · intro h
        cases h
        subst k
        exact ⟨[],l,rfl,rfl⟩
      · intro h
        obtain ⟨a,b,rfl,e⟩ := ih h
        exact ⟨(k,v)::a,b,rfl,by simp_all [ALOOKUP]⟩
  · rintro ⟨a,b,rfl,h⟩
    induction a with
    | nil => simp [ALOOKUP]
    | cons p a ih =>
      obtain ⟨k,v⟩ := p
      by_cases e : k = x <;> simp_all [ALOOKUP]

/- HOL4: !tm ilist v. welltyped tm ==> VSUBST (ilist ++ [(Var x ty,Var x ty)]) tm = VSUBST ilist tm -/
theorem VSUBST_id_lemma {α : Type} [Nonempty α] (x : mlstring) (ty : type) :
    ∀ tm ilist (_v : α), welltyped tm →
    VSUBST (ilist ++ [(Var x ty,Var x ty)]) tm = VSUBST ilist tm := by
  intro t l v w
  induction t generalizing l with
  | Var n u =>
    simp only [VSUBST_thm.1]
    clear w
    induction l with
    | nil => simp [REV_ASSOCD]
    | cons p l ih => simp [REV_ASSOCD,ih]
  | Const => simp [VSUBST_thm.2.1]
  | Comb a b i j =>
    obtain ⟨wa,wb,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp w
    rw [VSUBST_thm.2.2.1,VSUBST_thm.2.2.1,i l wa,j l wb]
  | Abs b t _ ih =>
    obtain ⟨n,u,rfl,wt⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp w
    let P : term × term → Prop := fun (_,s) => s ≠ Var n u
    let Q : term × term → Prop := fun (s',s) => VFREE_IN (Var n u) s' ∧ VFREE_IN s t
    let z := Var x ty
    have e : FILTER P (l ++ [(z,z)]) = if z = Var n u then FILTER P l else FILTER P l ++ [(z,z)] := by
      induction l with
      | nil => by_cases h : z = Var n u <;> simp [P,FILTER,h]
      | cons p l i => simp only [List.cons_append,FILTER,i]; split <;> split <;> rfl
    rw [VSUBST_thm.2.2.2,VSUBST_thm.2.2.2]
    dsimp only
    unfold P z at e
    rw [e]
    split
    · rfl
    · rename_i ne
      have a : ∀ l, EXISTS Q (l ++ [(z,z)]) = EXISTS Q l := by
        intro l
        induction l with
        | nil => simp [Q,z,EXISTS,VFREE_IN,ne]
        | cons p l i => simp only [List.cons_append,EXISTS,i]
      unfold Q z at a
      rw [a,ih _ wt]
      split
      · exact congrArg _ (ih (_ :: FILTER P l) wt)
      · rfl

/- HOL4: !env env2 env3 t1 t2 t3. RACONV env2 (t1,t2) /\ RACONV env3 (t2,t3) /\
   MAP FST env2 = MAP FST env /\ MAP SND env2 = MAP FST env3 /\
   MAP SND env3 = MAP SND env /\ LENGTH env = LENGTH env2
   ==>
   RACONV env (t1,t3) -/
theorem RACONV_TRANS_matchable : ∀ env env2 env3 t1 t2 t3,
    RACONV env2 (t1,t2) ∧ RACONV env3 (t2,t3) ∧ MAP Prod.fst env2 = MAP Prod.fst env ∧
    MAP Prod.snd env2 = MAP Prod.fst env3 ∧ MAP Prod.snd env3 = MAP Prod.snd env ∧
    LENGTH env = LENGTH env2 → RACONV env (t1,t3) := by
  rintro e a b x y z ⟨p,q,h,k,l,m⟩
  have zip : ∀ d : List (term × term), ZIP (MAP Prod.fst d, MAP Prod.snd d) = d := by
    intro d
    induction d <;> simp_all [MAP,ZIP]
  have r := RACONV_TRANS a (x,y) p (MAP Prod.snd e) z
    ⟨by simpa [LENGTH,MAP] using m,by rw [k,← l,zip]; exact q⟩
  rw [h,zip] at r
  exact r

/- HOL4: !env vs t1 t2 t3. RACONV (ZIP (MAP FST env, vs)) (t1,t2)
   /\ RACONV (ZIP (vs, MAP SND env)) (t2,t3) /\
   LENGTH env = LENGTH vs
   ==>
   RACONV env (t1,t3) -/
theorem RACONV_TRANS_matchable2 : ∀ env vs t1 t2 t3,
    RACONV (ZIP (MAP Prod.fst env,vs)) (t1,t2) ∧
    RACONV (ZIP (vs,MAP Prod.snd env)) (t2,t3) ∧ LENGTH env = LENGTH vs →
    RACONV env (t1,t3) := by
  rintro e v x y z ⟨p,q,h⟩
  have aux : ∀ a b : List term, LENGTH a = LENGTH b →
      MAP Prod.fst (ZIP (a,b)) = a ∧ MAP Prod.snd (ZIP (a,b)) = b ∧ LENGTH (ZIP (a,b)) = LENGTH a := by
    intro a
    induction a with
    | nil => intro b; cases b <;> simp [LENGTH,MAP,ZIP]
    | cons x a ih =>
      intro b
      cases b with
      | nil => simp [LENGTH]
      | cons y b =>
        simp only [LENGTH,List.length_cons,Nat.succ.injEq]
        intro i
        simpa [LENGTH,MAP,ZIP] using ih b i
  have i := aux (MAP Prod.fst e) v (by simpa [LENGTH,MAP] using h)
  have j := aux v (MAP Prod.snd e) (by simpa [LENGTH,MAP] using h.symm)
  exact RACONV_TRANS_matchable _ _ _ _ _ _ ⟨p,q,i.1,i.2.1.trans j.1.symm,j.2.1,by simp [i.2.2,LENGTH,MAP]⟩

/- HOL4: !x ty v tm. ~VFREE_IN (Var x ty) tm /\ welltyped tm ==> VSUBST [(v,Var x ty)] tm = tm -/
theorem VSUBST_id (x : mlstring) (ty : type) : ∀ tm, welltyped tm →
    VSUBST [(Var x ty,Var x ty)] tm = tm := by
  intro t h
  exact (VSUBST_id_lemma (α := Unit) x ty t [] () h).trans (VSUBST_NIL t)

/- HOL4: !x ty v tm. ~VFREE_IN (Var x ty) tm /\ welltyped tm ==> VSUBST [(v,Var x ty)] tm = tm -/
theorem NOT_VFREE_IN_VSUBST : ∀ x ty v tm,
    ¬ VFREE_IN (Var x ty) tm ∧ welltyped tm → VSUBST [(v,Var x ty)] tm = tm := by
  exact fun x ty v t h => fresh_vsubst t x ty v h.1

/- HOL4: ∀env tp. RACONV env tp ⇒
      ∀δ γ sigma v1 v2.
        (∀x1 ty1 x2 ty2.
          ALPHAVARS env (Var x1 ty1,Var x2 ty2)
          /\ VFREE_IN (Var x1 ty1) (FST tp) /\ VFREE_IN (Var x2 ty2) (SND tp) ⇒
            (termsem δ γ v1 sigma (Var x1 ty1) =
             termsem δ γ v2 sigma (Var x2 ty2))) ∧
        EVERY (λ(x,y). welltyped x ∧ welltyped y ∧ typeof x = typeof y) env ∧
        welltyped (FST tp) ∧ welltyped (SND tp)
        ⇒
        termsem δ γ v1 sigma (FST tp) = termsem δ γ v2 sigma (SND tp) -/
theorem termsem_raconv {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ env tp, RACONV env tp → ∀ δ γ sigma v1 v2,
    (∀ x1 ty1 x2 ty2, ALPHAVARS env (Var x1 ty1,Var x2 ty2) ∧
      VFREE_IN (Var x1 ty1) tp.1 ∧ VFREE_IN (Var x2 ty2) tp.2 →
      termsem mem δ γ v1 sigma (Var x1 ty1) = termsem mem δ γ v2 sigma (Var x2 ty2)) ∧
    EVERY (fun (x,y) => welltyped x ∧ welltyped y ∧ typeof x = typeof y) env ∧
    welltyped tp.1 ∧ welltyped tp.2 →
    termsem mem δ γ v1 sigma tp.1 = termsem mem δ γ v2 sigma tp.2 := by
  intro e p h
  induction h with
  | var h =>
    rintro d g s v w ⟨f,_⟩
    exact f _ _ _ _ ⟨h,rfl,rfl⟩
  | const => intros; rfl
  | comb _ _ i j =>
    rintro d g s v w ⟨f,e,a,b⟩
    obtain ⟨a1,a2,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp a
    obtain ⟨b1,b2,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp b
    have l := i d g s v w ⟨fun _ _ _ _ ⟨h,u,z⟩ => f _ _ _ _ ⟨h,.inl u,.inl z⟩,e,a1,b1⟩
    have r := j d g s v w ⟨fun _ _ _ _ ⟨h,u,z⟩ => f _ _ _ _ ⟨h,.inr u,.inr z⟩,e,a2,b2⟩
    simp only [termsem,termsem0] at l r ⊢
    rw [l,r]
  | abs he h ih =>
    rintro d g s v w ⟨f,e,a,b⟩
    obtain ⟨x,t,rfl,wa⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp a
    obtain ⟨y,u,rfl,wb⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp b
    simp only [typeof] at he
    subst u
    have q := RACONV_TYPE _ _ h ⟨⟨⟨⟨_,.var⟩,⟨_,.var⟩,rfl⟩,e⟩,wa,wb⟩
    dsimp at q
    simp only [termsem,termsem0,q]
    congr 1
    funext m
    refine ih _ _ _ _ _ ⟨?_,⟨⟨⟨_,.var⟩,⟨_,.var⟩,rfl⟩,e⟩,wa,wb⟩
    rintro i j k l ⟨z,r,p⟩
    rcases z with z|⟨n,n',z⟩
    · cases z
      simp [termsem,termsem0,UPDATE]
    · have a1 : (x,t) ≠ (i,j) := by intro eq; cases eq; exact n rfl
      have a2 : (y,t) ≠ (k,l) := by intro eq; cases eq; exact n' rfl
      simp only [termsem,termsem0,UPDATE,if_neg a1,if_neg a2]
      exact f i j k l ⟨z,⟨n,r⟩,⟨n',p⟩⟩

/- HOL4: ∀δ γ v t1 t2. ACONV t1 t2 ∧ welltyped t1 ∧ welltyped t2 ⇒
                 termsem δ γ v sigma t1 = termsem δ γ v sigma t2 -/
theorem termsem_aconv {U : Type} [Nonempty U] (mem : U → U → Prop) (sigma : SigmaTy) : ∀ δ γ v t1 t2,
    ACONV t1 t2 ∧ welltyped t1 ∧ welltyped t2 →
    termsem mem δ γ v sigma t1 = termsem mem δ γ v sigma t2 := by
  rintro d g v a b ⟨p,w,z⟩
  refine termsem_raconv mem [] (a,b) p d g sigma v v ⟨?_,trivial,w,z⟩
  rintro x t y u ⟨h,_⟩
  change Var x t = Var y u at h
  cases h
  rfl

/- HOL4: ∀δ γ t v1 v2.
      welltyped t ∧
      (∀x ty. VFREE_IN (Var x ty) t ⇒ v1 (x,ty) = v2 (x,ty))
      ⇒ termsem δ γ v1 sigma t = termsem δ γ v2 sigma t -/
theorem termsem_frees {U : Type} [Nonempty U] (mem : U → U → Prop) (sigma : SigmaTy) : ∀ δ γ t (v1 v2 : valuation U),
    welltyped t ∧ (∀ x ty, VFREE_IN (Var x ty) t → v1 (x,ty) = v2 (x,ty)) →
    termsem mem δ γ v1 sigma t = termsem mem δ γ v2 sigma t := by
  rintro d g t v v' ⟨w,e⟩
  refine termsem_raconv mem [] (t,t) (ACONV_REFL t) d g sigma v v' ⟨?_,trivial,w,w⟩
  rintro x a y b ⟨h,m,_⟩
  change Var x a = Var y b at h
  cases h
  exact e x a m

/- HOL4: !ty sigma sigma2.
    TYPE_SUBSTf sigma (TYPE_SUBST sigma2 ty) =
    TYPE_SUBSTf (λx. TYPE_SUBSTf sigma (REV_ASSOCD (Tyvar x) sigma2 (Tyvar x))) ty -/
theorem TYPE_SUBSTf_TYPE_SUBST_compose : ∀ ty sigma sigma2,
    TYPE_SUBSTf sigma (TYPE_SUBST sigma2 ty) =
    TYPE_SUBSTf (fun x => TYPE_SUBSTf sigma (REV_ASSOCD (Tyvar x) sigma2 (Tyvar x))) ty := by
  intro t s l
  induction t using tyInd with
  | var => simp [TYPE_SUBST,TYPE_SUBSTf]
  | app n ts ih =>
    simp only [TYPE_SUBST,TYPE_SUBSTf,MAP,List.map_map]
    congr 1
    exact List.map_congr_left ih

/- HOL4: ∀δ γ sig sigma tm tyin tmenv.
      welltyped tm ∧ term_ok sig tm ∧
      ALL_DISTINCT (bv_names tm) ∧
      DISJOINT (set (bv_names tm)) {x | ∃ty. VFREE_IN (Var x ty) tm}
      ⇒
      ∀v.
        termsem δ γ v sigma (simple_inst tyin tm) =
        termsem δ
          γ
          ((λ(x,ty). v (x, TYPE_SUBST tyin ty)))
          (λx. TYPE_SUBSTf sigma (REV_ASSOCD (Tyvar x) tyin (Tyvar x)))
          tm -/
theorem termsem_simple_inst {U : Type} [Nonempty U] (mem : U → U → Prop) {α : Type} [Nonempty α] :
    ∀ δ γ sg sigma tm tyin (_tmenv : α),
    welltyped tm ∧ term_ok sg tm ∧ ALL_DISTINCT (bv_names tm) ∧
    DISJOINT (LIST_TO_SET (bv_names tm)) (fun x => ∃ ty, VFREE_IN (Var x ty) tm) →
    ∀ v, termsem mem δ γ v sigma (simple_inst tyin tm) =
      termsem mem δ γ (fun (x,ty) => v (x,TYPE_SUBST tyin ty))
        (fun x => TYPE_SUBSTf sigma (REV_ASSOCD (Tyvar x) tyin (Tyvar x))) tm := by
  rintro d g sg s t l _ ⟨w,ok,k,n⟩
  rw [distinct] at k
  rw [disj] at n
  induction t with
  | Var => intro v; rfl
  | Const => intro v; simp [simple_inst,termsem,termsem0,TYPE_SUBSTf_TYPE_SUBST_compose]
  | Comb a b i j =>
    obtain ⟨wa,wb,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp w
    obtain ⟨ka,kb,_⟩ := List.nodup_append.mp k
    intro v
    have l1 := i wa ok.1 ka (fun x m ⟨ty,r⟩ => n x (List.mem_append.mpr (.inl m)) ⟨ty,.inl r⟩) v
    have l2 := j wb ok.2.1 kb (fun x m ⟨ty,r⟩ => n x (List.mem_append.mpr (.inr m)) ⟨ty,.inr r⟩) v
    simp only [simple_inst,termsem,termsem0] at l1 l2 ⊢
    rw [l1,l2]
  | Abs b t _ ih =>
    obtain ⟨x,y,rfl,_,ok⟩ := ok
    obtain ⟨_,_,p,wt⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp w
    cases p
    obtain ⟨kx,kt⟩ := List.nodup_cons.mp k
    have ht := ih wt ok kt (by
      rintro a m ⟨u,h⟩
      have ne : x ≠ a := by intro e; subst a; exact kx m
      exact n a (.tail _ m) ⟨u,by simp [VFREE_IN,ne,h]⟩)
    intro v
    simp only [termsem,simple_inst,termsem0,WELLTYPED_LEMMA _ _ (simple_inst_has_type t l wt),
      TYPE_SUBSTf_TYPE_SUBST_compose]
    congr 1
    funext z
    refine (ht _).trans (termsem_frees mem _ _ _ _ _ _ ⟨wt,?_⟩)
    intro a u m
    by_cases h : x = a
    · subst a
      have e : y = u := by
        apply Classical.byContradiction
        intro ne
        exact n x (.head _) ⟨u,by simp [VFREE_IN,ne,m]⟩
      simp [UPDATE,e]
    · simp [UPDATE,h]

/- HOL4: ∀δ γ sig sigma tm tyin.
      term_ok sig tm ⇒
      ∀v.
        termsem δ γ v sigma (INST tyin tm) =
        termsem δ γ
          ((λ(x,ty). v (x, TYPE_SUBST tyin ty)))
          (λx. TYPE_SUBSTf sigma (REV_ASSOCD (Tyvar x) tyin (Tyvar x)))
          tm -/
theorem termsem_INST {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ δ γ sg sigma tm tyin, term_ok sg tm →
    ∀ v, termsem mem δ γ v sigma (INST tyin tm) =
      termsem mem δ γ (fun (x,ty) => v (x,TYPE_SUBST tyin ty))
        (fun x => TYPE_SUBSTf sigma (REV_ASSOCD (Tyvar x) tyin (Tyvar x))) tm := by
  intro d g sg s t l ok v
  have w := term_ok_welltyped _ _ ok
  obtain ⟨u,h,wu,k,n,_⟩ := freshBinder t w EMPTY .empty
  refine (termsem_aconv mem s d g v _ _ ⟨ACONV_INST _ _ _ ⟨w,wu,h⟩,INST_WELLTYPED _ _ w,
    INST_WELLTYPED _ _ wu⟩).trans ?_
  rw [INST_simple_inst _ _ ⟨k,n,wu⟩]
  exact (termsem_simple_inst mem d g sg s u l () ⟨wu,term_ok_aconv _ _ _ ⟨h,ok,wu⟩,k,n⟩ v).trans
    (termsem_aconv mem _ _ _ _ _ _ ⟨h,w,wu⟩).symm

/- HOL4: !f a b sig sigma. is_sig_fragment sig f /\ a === b ∈ terms_of_frag_uninst f sigma
           /\ welltyped(a === b)==>
   a ∈ terms_of_frag_uninst f sigma /\ b ∈ terms_of_frag_uninst f sigma -/
theorem terms_of_frag_uninst_equationE : ∀ f a b sg sigma,
    is_sig_fragment sg f ∧ equation a b ∈ terms_of_frag_uninst f sigma ∧ welltyped (equation a b) →
    a ∈ terms_of_frag_uninst f sigma ∧ b ∈ terms_of_frag_uninst f sigma := by
  exact fun f a b sg s ⟨i,h,w⟩ => (terms_of_frag_uninst_equation f sg s a b ⟨i,w⟩).mp h

/- HOL4: !t frag sigma. t ∈ terms_of_frag_uninst frag sigma ==> welltyped t -/
theorem terms_of_frag_uninst_welltyped : ∀ t frag sigma,
    t ∈ terms_of_frag_uninst frag sigma → welltyped t := by
  exact fun _ _ _ h => h.2.2

/- HOL4: !x y. MEM x (allTypes' y)
   ==> x ∈ nonbuiltin_types -/
attribute [local simp] emptyMem varNonbuiltin

theorem allTypes'_nonbuiltin : ∀ x y, x ∈ allTypes' y → x ∈ nonbuiltin_types := by
  intro x y
  induction y using tyInd with
  | var n => simp [allTypes',nonbuiltin_types,is_builtin_type]
  | app n ts ih =>
    rw [allTypes']
    split
    · simp only [List.mem_flatten,List.mem_map]
      rintro ⟨_,⟨t,m,rfl⟩,h⟩
      exact ih t m h
    · split
      · simp
      · intro m
        obtain rfl := List.mem_singleton.mp m
        change ¬ is_builtin_type _
        simp_all [is_builtin_type]

/- HOL4: ∀ty. (∀ty. tyvars (sigma ty) = []) ==> tyvars (TYPE_SUBSTf sigma ty) = [] -/
theorem ground_TYPE_SUBSTf (sigma : SigmaTy) :
    ∀ ty, (∀ t, tyvars (sigma t) = []) → tyvars (TYPE_SUBSTf sigma ty) = [] := by
  intro t h
  induction t using tyInd with
  | var n => rw [TYPE_SUBSTf,h]
  | app n ts ih =>
    rw [TYPE_SUBSTf,List.eq_nil_iff_forall_not_mem]
    intro x hx
    obtain ⟨_,m,a⟩ := (varsApp _ _ _).mp hx
    obtain ⟨u,b,rfl⟩ := List.mem_map.mp m
    simp [ih u b] at a

/- HOL4: !tm q r. term_ok sig tm /\ (q,r) ∈ consts_of_term tm ==> type_ok (tysof sig) r -/
theorem consts_of_term_ok (sg : sig) : ∀ tm q r,
    term_ok sg tm ∧ (q,r) ∈ consts_of_term tm → type_ok (tysof sg) r := by
  intro t
  induction t with
  | Var => simp [consts_of_term,EMPTY]
  | Const n s =>
    intro q r H
    have eq : (q,r) = (n,s) := H.2
    cases eq
    obtain ⟨_,_,w,_⟩ := H.1
    exact w
  | Comb a b i j =>
    rintro q r ⟨⟨u,v,_⟩,h⟩
    rcases h with h|h
    · exact i q r ⟨u,h⟩
    · exact j q r ⟨v,h⟩
  | Abs a b i j =>
    rintro q r ⟨⟨x,s,rfl,_,v⟩,h⟩
    rcases h with h|h
    · exact False.elim h
    · exact j q r ⟨v,h⟩

/- HOL4: !tm q r sig. term_ok sig tm /\ (q,r) ∈ consts_of_term tm ==> term_ok sig (Const q r) -/
theorem consts_of_term_term_ok : ∀ tm q r sg,
    term_ok sg tm ∧ (q,r) ∈ consts_of_term tm → term_ok sg (Const q r) := by
  intro t q r sg
  revert q r
  induction t with
  | Var => simp [consts_of_term,EMPTY]
  | Const n s =>
    intro q r H
    have eq : (q,r) = (n,s) := H.2
    cases eq
    exact H.1
  | Comb a b i j =>
    rintro q r ⟨⟨u,v,_⟩,h⟩
    rcases h with h|h
    · exact i q r ⟨u,h⟩
    · exact j q r ⟨v,h⟩
  | Abs a b i j =>
    rintro q r ⟨⟨x,s,rfl,_,v⟩,h⟩
    rcases h with h|h
    · exact False.elim h
    · exact j q r ⟨v,h⟩

/- HOL4: !ty sigma sigma'. (!tv. MEM tv (tyvars ty) ==> REV_ASSOCD (Tyvar tv) sigma' (Tyvar tv) = sigma tv) ==>
  TYPE_SUBSTf sigma ty = TYPE_SUBST sigma' ty -/
theorem TYPE_SUBSTf_lemma : ∀ ty (sigma : SigmaTy) sigma',
    (∀ tv, tv ∈ tyvars ty → REV_ASSOCD (Tyvar tv) sigma' (Tyvar tv) = sigma tv) →
    TYPE_SUBSTf sigma ty = TYPE_SUBST sigma' ty := by
  intro t s l
  induction t using tyInd with
  | var n => exact fun h => by rw [TYPE_SUBSTf,TYPE_SUBST,h n (by simp [tyvars])]
  | app n ts ih =>
    intro h
    rw [TYPE_SUBSTf,TYPE_SUBST]
    congr 1
    exact List.map_congr_left fun t m => ih t m fun x hx => h x ((varsApp _ _ _).mpr ⟨t,m,hx⟩)

/- HOL4: !ty sigma. ?sigma'. TYPE_SUBSTf sigma ty = TYPE_SUBST sigma' ty -/
theorem TYPE_SUBSTf_TYPE_SUBST : ∀ ty sigma, is_instance ty (TYPE_SUBSTf sigma ty) := by
  intro t s
  refine ⟨(tyvars t).map (fun x => (s x,Tyvar x)), TYPE_SUBSTf_lemma _ _ _ ?_⟩
  generalize tyvars t = l
  intro x h
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : y = x
    · simp [e,REV_ASSOCD]
    · simp [REV_ASSOCD,e,ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))]

/- HOL4: ∀s sigma ty.
      type_ok s ty ∧
      (∀ty. type_ok s (sigma ty))
    ⇒ type_ok s (TYPE_SUBSTf sigma ty) -/
theorem type_ok_TYPE_SUBSTf : ∀ s (sigma : SigmaTy) ty,
    type_ok s ty ∧ (∀ t, type_ok s (sigma t)) → type_ok s (TYPE_SUBSTf sigma ty) := by
  intro s f t
  induction t using tyInd with
  | var n => exact fun h => by rw [TYPE_SUBSTf]; exact h.2 n
  | app n ts ih =>
    simp only [type_ok,every,TYPE_SUBSTf,LENGTH,List.length_map,List.forall_mem_map]
    exact fun ⟨⟨a,b⟩,c⟩ => ⟨a,fun x m => ih x m ⟨b x m,c⟩⟩

/- HOL4: EVERY (λx. tyvars x = []) tys ==> (FOLDR (λx y. LIST_UNION (tyvars x) y) [] tys = []) -/
theorem FOLDR_LIST_UNION_empty (tys : List type) :
    EVERY (fun x => tyvars x = []) tys → FOLDR (fun x y => LIST_UNION (tyvars x) y) [] tys = [] := by
  induction tys with
  | nil => exact fun _ => rfl
  | cons x xs ih => exact fun h => (LIST_UNION_EQ_NIL _ _).mpr ⟨h.1,ih h.2⟩

/- HOL4: (FOLDR (λx y. LIST_UNION (tyvars x) y) [] tys = []) ==> EVERY (λx. tyvars x = []) tys -/
theorem FOLDR_LIST_UNION_empty' (tys : List type) :
    FOLDR (fun x y => LIST_UNION (tyvars x) y) [] tys = [] → EVERY (fun x => tyvars x = []) tys := by
  induction tys with
  | nil => exact fun _ => trivial
  | cons x xs ih =>
    intro h
    obtain ⟨a,b⟩ := (LIST_UNION_EQ_NIL (tyvars x) (FOLDR (fun t l => LIST_UNION (tyvars t) l) [] xs)).mp h
    exact ⟨a,ih b⟩

/- HOL4: LENGTH l = 2 ⇔ ∃e1 e2. l = [e1; e2] -/
theorem LIST_LENGTH_2 {α : Type} [Nonempty α] (l : List α) :
    LENGTH l = 2 ↔ ∃ e1 e2, l = [e1,e2] := by
  match l with
  | [] | [_] | [_,_] | _::_::_::_ => simp [LENGTH]

/- HOL4: !ty x. MEM x (allTypes' ty) /\ tyvars ty = [] ==> tyvars x = [] -/
theorem allTypes'_no_tyvars : ∀ ty x, x ∈ allTypes' ty ∧ tyvars ty = [] → tyvars x = [] := by
  rintro t x ⟨h,e⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y m
  have z := MEM_tyvars_allTypes' _ _ _ ⟨m,h⟩
  simp [MEM,e] at z

/- HOL4: ∀sigma y x. MEM x (allTypes' (TYPE_SUBSTf sigma y)) /\ (!ty. tyvars (sigma ty) = []) ==> tyvars x = [] -/
theorem allTypes'_TYPE_SUBSTf_no_tyvars : ∀ sigma y x,
    x ∈ allTypes' (TYPE_SUBSTf sigma y) ∧ (∀ ty, tyvars (sigma ty) = []) → tyvars x = [] := by
  exact fun s y x ⟨h,g⟩ => allTypes'_no_tyvars _ _ ⟨h,ground_TYPE_SUBSTf s y g⟩

/- HOL4: !tm. term_ok sig tm /\ (∀ty. tyvars (sigma ty) = []) /\ (∀ty. type_ok (tysof sig) (sigma ty))
   ==> tm ∈ terms_of_frag_uninst (total_fragment sig) sigma -/
theorem terms_of_frag_uninst_term_ok (sg : sig) (sigma : SigmaTy) : ∀ tm,
    term_ok sg tm ∧ (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (tysof sg) (sigma ty)) →
    tm ∈ terms_of_frag_uninst (total_fragment sg) sigma := by
  rintro t ⟨w,h,k⟩
  refine ⟨?_,?_,term_ok_welltyped _ _ w⟩
  · rintro _ ⟨⟨⟨n,a⟩,rfl,m⟩,z⟩
    have ok := type_ok_TYPE_SUBSTf _ sigma a ⟨consts_of_term_ok _ _ _ _ ⟨w,m⟩,k⟩
    obtain ⟨u,l,_,r,rfl⟩ := consts_of_term_term_ok _ _ _ _ ⟨w,m⟩
    obtain ⟨s,e⟩ := TYPE_SUBSTf_TYPE_SUBST (TYPE_SUBST r u) sigma
    refine ⟨⟨⟨ground_TYPE_SUBSTf sigma _ h,ok⟩,u,l,ok,_,e.trans (TYPE_SUBST_compose r u s)⟩,z⟩
  · intro x m
    obtain ⟨_,a,b⟩ := List.mem_flatMap.mp m
    obtain ⟨u,r,rfl⟩ := List.mem_map.mp a
    exact ⟨⟨allTypes'_TYPE_SUBSTf_no_tyvars _ _ _ ⟨b,h⟩,
      allTypes'_type_ok _ _ _ ⟨b,type_ok_TYPE_SUBSTf _ _ _ ⟨allTypes_type_ok _ _ _ ⟨r,w⟩,k⟩⟩⟩,
      allTypes'_nonbuiltin _ _ b⟩

/- HOL4: ∀tm ilist.
      welltyped tm ∧
      DISJOINT (set (bv_names tm)) {y | ∃ty u. VFREE_IN (Var y ty) u ∧ MEM u (MAP FST ilist)} ∧
      (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty)
      ⇒
      ∀δ γ v sigma.
        termsem δ γ v sigma (simple_subst ilist tm) =
        termsem δ γ
                (v =++ MAP ((dest_var ## termsem δ γ v sigma) o (λ(s',s). (s,s')))
                           (REVERSE ilist))
                sigma tm -/
theorem termsem_simple_subst {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ tm (ilist : List (term × term)),
    welltyped tm ∧ DISJOINT (LIST_TO_SET (bv_names tm))
      (fun y => ∃ ty u, VFREE_IN (Var y ty) u ∧ u ∈ MAP Prod.fst ilist) ∧
    (∀ s s', (s',s) ∈ ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty) →
    ∀ δ γ v sigma, termsem mem δ γ v sigma (simple_subst ilist tm) =
      termsem mem δ γ (misc.UPDATE_LIST v
        (MAP (fun (s',s) => (dest_var s,termsem mem δ γ v sigma s')) (REVERSE ilist))) sigma tm := by
  intro t l
  induction t generalizing l with
  | Var x y =>
    rintro ⟨_,_,k⟩ d g v s
    simp only [simple_subst,termsem,termsem0]
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨a,b⟩ := p
      obtain ⟨u,t,rfl,_⟩ := k b a (.head _)
      specialize ih ((disj _ _).mpr (by simp [LIST_TO_SET,bv_names])) (fun _ _ h => k _ _ (.tail _ h))
      simp only [REV_ASSOCD,REVERSE,MAP,List.reverse_cons,List.map_append,List.map_cons,
        List.map_nil,misc.UPDATE_LIST,FOLDL,List.foldl_append,List.foldl_cons,List.foldl_nil,C,UNCURRY,
        dest_var,UPDATE,Prod.mk.injEq,term.Var.injEq] at ih ⊢
      split
      · rfl
      · exact ih
  | Const => intros; rfl
  | Comb a b i j =>
    rintro ⟨w,n,k⟩ d g v s
    obtain ⟨wa,wb,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp w
    rw [disj] at n
    have ha := i l ⟨wa,(disj _ _).mpr (fun x m => n x (List.mem_append.mpr (.inl m))),k⟩ d g v s
    have hb := j l ⟨wb,(disj _ _).mpr (fun x m => n x (List.mem_append.mpr (.inr m))),k⟩ d g v s
    simp only [termsem,termsem0,simple_subst] at ha hb ⊢
    rw [ha,hb]
  | Abs b t _ ih =>
    rintro ⟨w,n,k⟩ d g v s
    obtain ⟨x,y,rfl,wt⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp w
    rw [disj] at n
    let P := fun p : term × term => p.2 ≠ Var x y
    have sub : ∀ p, p ∈ FILTER P l → p ∈ l := by
      clear n k
      intro p
      induction l with
      | nil => simp [FILTER]
      | cons b l i => rw [FILTER]; split <;> simp_all only [List.mem_cons] <;> grind
    have k' := fun a b m => k a b (sub (b,a) m)
    have n' : DISJOINT (LIST_TO_SET (bv_names t))
        (fun y => ∃ ty u, VFREE_IN (Var y ty) u ∧ u ∈ MAP Prod.fst (FILTER P l)) := by
      rw [disj]
      rintro a m ⟨r,u,h,z⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp z
      exact n a (.tail _ m) ⟨r,_,h,List.mem_map.mpr ⟨_,sub _ hp,rfl⟩⟩
    have he : typeof (simple_subst (FILTER P l) t) = typeof t := by
      obtain ⟨r,h⟩ := wt
      refine (WELLTYPED_LEMMA _ _ (simple_subst_has_type _ _ h _ ?_)).trans (WELLTYPED_LEMMA _ _ h).symm
      rw [every]
      rintro ⟨u,a⟩ m
      obtain ⟨_,_,rfl,p⟩ := k' a u m
      exact p
    simp only [termsem,termsem0,simple_subst]
    unfold P at he
    rw [he]
    congr 1
    funext z
    refine (ih _ ⟨wt,n',k'⟩ _ _ _ _).trans ?_
    apply congrArg (fun v => termsem mem d g v s t)
    clear he ih sub n' k'
    induction l with
    | nil => rfl
    | cons p l i =>
      obtain ⟨u,a⟩ := p
      obtain ⟨r,q,rfl,hu⟩ := k a u (.head _)
      specialize i (fun _ _ h => k _ _ (.tail _ h))
        (fun b m ⟨ty,u,h,e⟩ => n b m ⟨ty,u,h,.tail _ e⟩)
      have h : termsem mem d g (UPDATE (x,y) z v) s u = termsem mem d g v s u := by
        refine termsem_frees mem s _ _ _ _ _ ⟨⟨_,hu⟩,?_⟩
        intro b c p
        apply if_neg
        intro e
        cases e
        exact n x (.head _) ⟨_,_,p,.head _⟩
      simp only [FILTER,P,term.Var.injEq,ne_eq] at i ⊢
      split
      all_goals
        simp only [REVERSE,MAP,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
          misc.UPDATE_LIST,FOLDL,List.foldl_append,List.foldl_cons,List.foldl_nil,C,UNCURRY,dest_var,h] at i ⊢
        rw [i]
        funext p
        simp only [UPDATE]
        grind

/- HOL4: ∀tm ilist.
      welltyped tm ∧
      (∀s s'. MEM (s',s) ilist ⇒ ∃x ty. s = Var x ty ∧ s' has_type ty) ⇒
      ∀δ γ v sigma.
       termsem δ γ v sigma (VSUBST ilist tm) =
        termsem δ γ
                (v =++ MAP ((dest_var ## termsem δ γ v sigma) o (λ(s',s). (s,s')))
                           (REVERSE ilist))
                sigma tm -/
theorem termsem_VSUBST {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ tm (ilist : List (term × term)),
    welltyped tm ∧ (∀ s s', (s',s) ∈ ilist → ∃ x ty, s = Var x ty ∧ has_type s' ty) →
    ∀ δ γ v sigma, termsem mem δ γ v sigma (VSUBST ilist tm) =
      termsem mem δ γ (misc.UPDATE_LIST v
        (MAP (fun (s',s) => (dest_var s,termsem mem δ γ v sigma s')) (REVERSE ilist))) sigma tm := by
  rintro t l ⟨w,k⟩ d g v s
  obtain ⟨u,h,wu,_,_,n⟩ := freshBinder t w _ (FINITE_VFREE_IN_list (MAP Prod.fst l))
  refine (termsem_aconv mem s d g v _ _ ⟨ACONV_VSUBST _ _ _ ⟨w,wu,k,h⟩,VSUBST_WELLTYPED _ () _ ⟨w,k⟩,
    VSUBST_WELLTYPED _ () _ ⟨wu,k⟩⟩).trans ?_
  rw [VSUBST_simple_subst u l ⟨n,fun a b m => by obtain ⟨x,y,e,_⟩ := k a b m; exact ⟨x,y,e⟩,wu⟩]
  exact (termsem_simple_subst mem u l ⟨wu,n,k⟩ d g v s).trans (termsem_aconv mem _ _ _ _ _ _ ⟨h,w,wu⟩).symm

/- HOL4: ∀δ γ tyenv tmenv tyenv' tmenv'.
     tyenv ⊑ tyenv' ∧ tmenv ⊑ tmenv' ∧
     is_frag_interpretation (total_fragment (tyenv',tmenv')) δ γ ⇒
     is_frag_interpretation (total_fragment (tyenv,tmenv)) δ γ -/
theorem is_interpretation_reduce {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ δ γ tyenv tmenv tyenv' tmenv',
    SUBMAP tyenv tyenv' ∧ SUBMAP tmenv tmenv' ∧
    is_frag_interpretation mem (total_fragment (tyenv',tmenv')) δ γ →
    is_frag_interpretation mem (total_fragment (tyenv,tmenv)) δ γ := by
  rintro d g t c t' c' ⟨i,j,u,v⟩
  constructor
  · rintro a ⟨⟨h,k⟩,m⟩
    exact u a ⟨⟨h,type_ok_extend _ _ _ ⟨i,k⟩⟩,m⟩
  · rintro n a ⟨⟨⟨h,k⟩,w⟩,m⟩
    exact v n a ⟨⟨⟨h,type_ok_extend _ _ _ ⟨i,k⟩⟩,term_ok_extend _ _ _ _ _ ⟨i,j,w⟩⟩,m⟩

/- HOL4: !tyfrag ty δ. is_set_theory ^mem ==> ty ∈ builtin_closure tyfrag
   /\ tyfrag ⊆ nonbuiltin_types
   /\ (∀ty. ty ∈ tyfrag ⇒ inhabited (δ ty))
   ==> inhabited (ext_type_frag_builtins δ ty) -/
theorem inhabited_ext {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ tyfrag ty (δ : Delta U),
    is_set_theory mem → builtin_closure tyfrag ty ∧ SUBSET tyfrag nonbuiltin_types ∧
    (∀ t, t ∈ tyfrag → inhabited mem (δ t)) → inhabited mem (ext_type_frag_builtins mem δ ty) := by
  rintro f t d hs ⟨h,n,i⟩
  induction h with
  | inj m =>
    have k := n _ m
    have a := i _ m
    change ¬ is_builtin_type _ at k
    rename_i t
    match t with
    | Tyvar _ => exact a
    | Tyapp x l =>
      match l with
      | [] | [_] | [_,_] | _::_::_::_ =>
        simp [is_builtin_type] at k
        simpa [ext_type_frag_builtins,ext_type_frag_builtins0,k] using a
  | bool =>
    simpa [ext_type_frag_builtins,overloading_holSyntax.Bool,ext_type_frag_builtins0] using
      (show inhabited mem (two mem) from ⟨_,boolean_in_boolset mem hs True⟩)
  | fn _ _ a b =>
    simpa only [ext_type_frag_builtins,Fun,ext_type_frag_builtins0,if_true] using
      funspace_inhabited mem hs _ _ ⟨a,b⟩

/- HOL4: !frag sig δ γ ty. is_set_theory ^mem ==>
    is_frag_interpretation frag δ γ
    /\ is_sig_fragment sig frag
    /\ ty ∈ ground_types sig
    ==> ?v:'U valuation. valuates_frag frag δ v (K ty) -/
theorem exists_valuation {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ frag sg δ γ ty, is_set_theory mem →
    is_frag_interpretation mem frag δ γ ∧ is_sig_fragment sg frag ∧ ty ∈ ground_types sg →
    ∃ v : valuation U, valuates_frag mem frag δ v (K ty) := by
  rintro f sg d g t hs ⟨i,k,_⟩
  refine ⟨fun p => Classical.epsilon (fun x => mem x (ext_type_frag_builtins mem d (TYPE_SUBSTf (K t) p.2))),?_⟩
  intro x u h
  exact Classical.epsilon_spec (inhabited_ext mem f.1 _ d hs ⟨h,k.2.1,i.1⟩)

/- HOL4: !frag sig δ γ sigma. is_set_theory ^mem ==>
    is_frag_interpretation frag δ γ
    /\ is_sig_fragment sig frag
    /\ (!ty. sigma ty ∈ ground_types sig)
    ==> ?v:'U valuation. valuates_frag frag δ v sigma -/
theorem exists_sigma_valuation {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ frag sg δ γ (sigma : SigmaTy), is_set_theory mem →
    is_frag_interpretation mem frag δ γ ∧ is_sig_fragment sg frag ∧ (∀ ty, sigma ty ∈ ground_types sg) →
    ∃ v : valuation U, valuates_frag mem frag δ v sigma := by
  rintro f sg d g t hs ⟨i,k,_⟩
  refine ⟨fun p => Classical.epsilon (fun x => mem x (ext_type_frag_builtins mem d (TYPE_SUBSTf t p.2))),?_⟩
  intro x u h
  exact Classical.epsilon_spec (inhabited_ext mem f.1 _ d hs ⟨h,k.2.1,i.1⟩)

/- HOL4: !frag sig δ γ. is_set_theory ^mem ==>
    is_frag_interpretation frag δ γ
    /\ is_sig_fragment sig frag
    ==> ?v:'U valuation. valuates_frag frag δ v (K Bool) -/
theorem exists_valuation_bool {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ frag sg δ γ, is_set_theory mem →
    is_frag_interpretation mem frag δ γ ∧ is_sig_fragment sg frag →
    ∃ v : valuation U, valuates_frag mem frag δ v (K overloading_holSyntax.Bool) := by
  rintro f sg d g hs ⟨i,k⟩
  refine ⟨fun p => Classical.epsilon (fun x => mem x (ext_type_frag_builtins mem d (TYPE_SUBSTf (K overloading_holSyntax.Bool) p.2))),?_⟩
  intro x u h
  exact Classical.epsilon_spec (inhabited_ext mem f.1 _ d hs ⟨h,k.2.1,i.1⟩)

/- HOL4: is_set_theory ^mem ⇒
    ∀δ γ tyenv tmenv tyenv' tmenv' h c.
      is_std_sig (tyenv,tmenv) ∧
      tyenv ⊑ tyenv' ∧
      tmenv ⊑ tmenv' ∧
      EVERY (term_ok (tyenv,tmenv)) (c::h) ∧
      is_frag_interpretation (total_fragment(tyenv',tmenv')) δ γ ∧
      satisfies_t (tyenv',tmenv') δ γ (h,c) ⇒
      satisfies_t (tyenv,tmenv) δ γ (h,c) -/
theorem satisfies_reduce {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem →
    ∀ δ γ tyenv tmenv tyenv' tmenv' h c,
    is_std_sig (tyenv,tmenv) ∧ SUBMAP tyenv tyenv' ∧ SUBMAP tmenv tmenv' ∧
    EVERY (term_ok (tyenv,tmenv)) (c :: h) ∧
    is_frag_interpretation mem (total_fragment (tyenv',tmenv')) δ γ ∧
    satisfies_t mem (tyenv',tmenv') δ γ (h,c) → satisfies_t mem (tyenv,tmenv) δ γ (h,c) := by
  rintro hs d g t c t' c' h a ⟨std,i,j,ok,I,S⟩ s h1 h2 _ _ v hv _ _ eq
  let f := total_fragment (t,c)
  let f' := total_fragment (t',c')
  have h2' : ∀ x, type_ok t' (s x) := fun x => type_ok_extend _ _ _ ⟨i,h2 x⟩
  obtain ⟨v',u⟩ := exists_sigma_valuation mem f' _ d g s hs
    ⟨I,total_fragment_is_fragment (t',c'),fun x => ⟨h1 x,h2' x⟩⟩
  let V : valuation U := fun p => if TYPE_SUBSTf s p.2 ∈ types_of_frag f then v p else v' p
  have val : valuates_frag mem f' d V s := by
    intro x y m
    unfold V
    split
    · exact hv _ _ (by assumption)
    · exact u x y m
  have gr : ∀ b, term_ok (t,c) b → b ∈ ground_terms_uninst (t',c') s := by
    intro b w
    obtain ⟨y,m⟩ := term_ok_welltyped _ _ w
    refine ⟨y,m,ground_TYPE_SUBSTf s y h1,type_ok_TYPE_SUBSTf _ _ _ ⟨?_,h2'⟩⟩
    rw [← WELLTYPED_LEMMA _ _ m]
    exact type_ok_extend _ _ _ ⟨i,term_ok_type_ok _ _ ⟨std,w⟩⟩
  have fr := fun b w => terms_of_frag_uninst_term_ok (t',c') s b
    ⟨term_ok_extend _ _ _ _ _ ⟨i,j,w⟩,h1,h2'⟩
  have same : ∀ b, term_ok (t,c) b → termsem mem d g v s b = termsem mem d g V s b := by
    intro b w
    refine termsem_frees mem s _ _ _ _ _ ⟨term_ok_welltyped _ _ w,?_⟩
    intro x y m
    refine (if_pos ?_).symm
    exact term_frag_uninst_in_type_frag s f (Var x y) () (t,c)
      ⟨total_fragment_is_fragment _,subterm_in_term_frag_uninst _ _ _ _ _
        ⟨total_fragment_is_fragment _,terms_of_frag_uninst_term_ok _ _ _ ⟨w,h1,h2⟩,VFREE_IN_subterm _ _ m⟩⟩
  have oh := (every _ _).mp ok.2
  refine (same a ok.1).trans (S s h1 h2' ((every _ _).mpr fun b m => gr b (oh b m)) (gr a ok.1) V val
    (fr a ok.1) ((every _ _).mpr fun b m => fr b (oh b m)) ?_)
  exact (every _ _).mpr fun b m => (same b (oh b m)).symm.trans ((every _ _).mp eq b m)

/- HOL4: is_set_theory ^mem ⇒
    ∀δ γ tyenv tmenv axs tyenv' tmenv' axs'.
     is_std_sig (tyenv,tmenv) ∧
     tyenv ⊑ tyenv' ∧ tmenv ⊑ tmenv' ∧ (axs ⊆ axs') ∧
     models δ γ ((tyenv',tmenv'),axs') ∧
     (∀p. p ∈ axs ⇒ (term_ok (tyenv,tmenv)) p)
     ⇒
     models δ γ ((tyenv,tmenv),axs) -/
theorem models_reduce {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem →
    ∀ δ γ tyenv tmenv axs tyenv' tmenv' axs',
    is_std_sig (tyenv,tmenv) ∧ SUBMAP tyenv tyenv' ∧ SUBMAP tmenv tmenv' ∧ SUBSET axs axs' ∧
    models mem δ γ ((tyenv',tmenv'),axs') ∧ (∀ p, p ∈ axs → term_ok (tyenv,tmenv) p) →
    models mem δ γ ((tyenv,tmenv),axs) := by
  rintro hs d g t c a t' c' a' ⟨std,i,j,k,⟨I,S⟩,ok⟩
  refine ⟨is_interpretation_reduce mem _ _ _ _ _ _ ⟨i,j,I⟩,?_⟩
  intro p h
  refine satisfies_reduce mem hs _ _ _ _ _ _ _ _ ⟨std,i,j,⟨ok p h,trivial⟩,?_,S p (k _ h)⟩
  have E := is_frag_interpretation_ext mem _ _ _ _ _ ⟨total_fragment_is_fragment (t',c'),hs,I⟩
  exact ⟨fun x m => E.1 x (.inj m),fun n u m => E.2 n u (.inl m)⟩

end overloading_holSemanticsExtra
