import CakeML.Candle.Overloading.Syntax.HolAxiomsSyntax
import CakeML.Candle.Overloading.Semantics.HolBool
import CakeML.Candle.Overloading.Semantics.HolSoundness
open Classical
noncomputable section
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics
namespace Aux.M14PartC
theorem mpMem {α β : Type} (f : α → Option β) (l : List α) (b : β) :
    b ∈ mapPartial f l ↔ ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp [mapPartial]
  | cons a l ih =>
    cases e : f a <;> simp [mapPartial,e,ih] <;> grind

theorem mpOne {α β : Type} {f : α → Option β} {l : List α} {b : β}
    (h : mapPartial f l = [b]) : ∃ a ∈ l, f a = some b :=
  (mpMem _ _ _).mp (by simp [h])

theorem filterMem {α : Type} (f : α → Prop) (l : List α) (a : α) :
    a ∈ FILTER f l ↔ a ∈ l ∧ f a := by
  induction l with
  | nil => simp [FILTER]
  | cons b l ih => rw [FILTER]; split <;> simp [ih] <;> grind

theorem unionMem {α : Type} (l r : List α) (x : α) :
    x ∈ LIST_UNION l r ↔ x ∈ l ∨ x ∈ r := by
  change LIST_TO_SET _ x ↔ _
  rw [MEM_LIST_UNION]
  rfl

theorem varSub (s : SigmaTy) (t : type) :
    tyvars (TYPE_SUBSTf s t) = [] ↔ ∀ x, x ∈ tyvars t → tyvars (s x) = [] := by
  induction t using tyInd with
  | var => simp [TYPE_SUBSTf,tyvars]
  | app n l ih =>
    rw [TYPE_SUBSTf]
    constructor
    · intro h x m
      obtain ⟨u,r,z⟩ := (varsApp _ _ _).mp m
      apply (ih u r).mp _ x z
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y a
      have p := (varsApp n (l.map (TYPE_SUBSTf s)) y).mpr ⟨_,List.mem_map.mpr ⟨_,r,rfl⟩,a⟩
      simp [h] at p
    · intro h
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x m
      obtain ⟨_,r,z⟩ := (varsApp _ _ _).mp m
      obtain ⟨u,ru,rfl⟩ := List.mem_map.mp r
      rw [(ih u ru).mpr (fun y p => h y ((varsApp _ _ _).mpr ⟨u,ru,p⟩))] at z
      contradiction

theorem subGround (s : Subst) (t : type) :
    tyvars (TYPE_SUBST s t) = [] ↔ ∀ x, x ∈ tyvars t → tyvars (TYPE_SUBST s (Tyvar x)) = [] := by
  have e := overloading_holSemanticsExtra.TYPE_SUBSTf_lemma t (fun x => TYPE_SUBST s (Tyvar x)) s
    (by intro x _; simp only [TYPE_SUBST])
  rw [← e,varSub]

theorem nonbuiltExt {U : Type} [Nonempty U] (mem : U → U → Prop) (t : type) (d : Delta U)
    (h : t ∈ nonbuiltin_types) : ext_type_frag_builtins mem d t = d t := by
  change ¬ is_builtin_type _ at h
  match t with
  | Tyvar _ => rfl
  | Tyapp x l =>
    match l with
    | [] | [_] | [_,_] | _::_::_::_ =>
      simp [is_builtin_type] at h
      simp [ext_type_frag_builtins,ext_type_frag_builtins0,h]

end Aux.M14PartC
open Aux.M14PartC
namespace overloading_holExtension
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics
open overloading_holBoolSyntax (mk_bool_ctxt)
open overloading_holAxiomsSyntax (mk_eta_ctxt mk_select_ctxt mk_infinity_ctxt)

/- HOL4: Definition type_matches_def:
  type_matches ty defn =
  case defn of
  | TypeDefn name pred abs rep =>
      (let tyvars = MAP implode (STRING_SORT (MAP explode (tvars pred)))
       in
         case ty of
           Tyvar x => NONE (* shouldn't happen --- we only interpret ground types *)
         | Tyapp name2 tyargs =>
           if name = name2 /\ is_instance (Tyapp name (MAP Tyvar tyvars)) ty then
             SOME(pred,name,tyvars)
           else
             NONE)
  | _ => NONE -/
def type_matches (t : type) (d : update) : Option (term × mlstring × List mlstring) :=
  match d,t with
  | TypeDefn n p _ _, Tyapp m _ =>
    let vs := MAP implode (STRING_SORT (MAP explode (tvars p)))
    if n = m ∧ is_instance (Tyapp n (MAP Tyvar vs)) t then some (p,n,vs) else none
  | _,_ => none
/- HOL4: Definition defn_matches_def:
  defn_matches name ty defn =
  case defn of
  | ConstSpec ov eqs prop =>
      FILTER (λ(name0,trm). name = name0 /\ is_instance (typeof trm) ty) eqs
  | _ => [] -/
def defn_matches (n : mlstring) (t : type) : update → List (mlstring × term)
  | ConstSpec _ l _ => FILTER (fun (m,x) => n = m ∧ is_instance (typeof x) t) l
  | _ => []
/- HOL4: Definition rep_matches_def:
  rep_matches name ty defn =
  case defn of
  | TypeDefn tyname pred abs rep =>
      (let tvs = MAP implode (STRING_SORT (MAP explode (tvars pred)));
           rep_type = domain (typeof pred);
           abs_type = Tyapp tyname (MAP Tyvar tvs)
       in
         if name = rep /\ is_instance (Fun abs_type rep_type) ty then
           SOME(rep,abs_type,rep_type)
         else
           NONE)
  | _ => NONE -/
def rep_matches (n : mlstring) (t : type) : update → Option (mlstring × type × type)
  | TypeDefn m p _ r =>
    let a := absType m p
    let b := domain (typeof p)
    if n = r ∧ is_instance (Fun a b) t then some (r,a,b) else none
  | _ => none
/- HOL4: Definition abs_matches_def:
  abs_matches name ty defn =
  case defn of
  | TypeDefn tyname pred abs rep =>
       (let tvs = MAP implode (STRING_SORT (MAP explode (tvars pred)));
           rep_type = domain (typeof pred);
           abs_type = Tyapp tyname (MAP Tyvar tvs)
        in
          if name = abs /\ is_instance (Fun rep_type abs_type) ty then
            SOME(abs,abs_type,rep_type)
          else
            NONE)
  | _ => NONE -/
def abs_matches (n : mlstring) (t : type) : update → Option (mlstring × type × type)
  | TypeDefn m p x _ =>
    let a := absType m p
    let b := domain (typeof p)
    if n = x ∧ is_instance (Fun b a) t then some (x,a,b) else none
  | _ => none
/- HOL4: Definition abs_or_rep_matches_def:
  abs_or_rep_matches name ty defn =
  case abs_matches name ty defn of
    NONE =>
    (case rep_matches name ty defn of
       NONE => NONE
     | SOME(rep,abs_type,rep_type) =>
       SOME(F,rep,abs_type,rep_type))
  | SOME(abs,abs_type,rep_type) =>
    SOME(T,abs,abs_type,rep_type) -/
def abs_or_rep_matches (n : mlstring) (t : type) (d : update) : Option (Prop × mlstring × type × type) :=
  match abs_matches n t d with
  | some a => some (True,a)
  | none => (rep_matches n t d).map fun r => (False,r)

variable {U : Type}
abbrev Arg (U A : Type) := (U → U → Prop) × U × List update × A
abbrev Args (U : Type) := Sum (Arg U type) (Arg U CI)
/- HOL4: Definition subst_clos_term_rel_def:
 subst_clos_term_rel (a1:('U -> 'U -> bool) # 'U # update list # type +
    ('U -> 'U -> bool) # 'U # update list # mlstring # type)
                     (a2:('U -> 'U -> bool) # 'U # update list # type +
    ('U -> 'U -> bool) # 'U # update list # mlstring # type) =
 let
   ctxt1 = sum_CASE a1 (FST o SND o SND) (FST o SND o SND);
   ctxt2 = sum_CASE a2 (FST o SND o SND) (FST o SND o SND);
   mem1 = sum_CASE a1 FST FST;
   mem2 = sum_CASE a2 FST FST;
   ind1 = sum_CASE a1 (FST o SND) (FST o SND);
   ind2 = sum_CASE a2 (FST o SND) (FST o SND);
 in
   if ctxt1 = ctxt2 /\ mem1 = mem2 /\ ind1 = ind2 /\ terminating(subst_clos(dependency ctxt2))
   then
     case (a1,a2) of
     | (INL(_,_,_,typ1),INL(_,_,_,typ2)) => (subst_clos (dependency ctxt2))⁺ (INL typ2) (INL typ1)
     | (INL(_,_,_,typ1),INR(_,_,_,c2,typ2)) => (subst_clos (dependency ctxt2))⁺ (INR(Const c2 typ2)) (INL typ1)
     | (INR(_,_,_,c1,typ1),INL(_,_,_,typ2)) => (subst_clos (dependency ctxt2))⁺ (INL typ2) (INR(Const c1 typ1))
     | (INR(_,_,_,c1,typ1),INR(_,_,_,c2,typ2)) => (subst_clos (dependency ctxt2))⁺ (INR(Const c2 typ2)) (INR(Const c1 typ1))
   else F -/
def subst_clos_term_rel (a b : Args U) :=
  let unpack : Args U → ((U → U → Prop) × U × List update) × Node := fun
    | .inl (m,i,c,t) => ((m,i,c),.inl t)
    | .inr (m,i,c,n,t) => ((m,i,c),.inr (Const n t))
  let R := subst_clos (dependency (unpack b).1.2.2)
  (unpack a).1 = (unpack b).1 ∧ terminating R ∧ TC R (unpack b).2 (unpack a).2
/- HOL4: Definition admissible_axiom_def:
 admissible_axiom ^mem ind upd ctxt1 =
   ((upd::ctxt1 = mk_eta_ctxt ctxt1) \/
    (?ctxt2. upd::ctxt1 = mk_select_ctxt(mk_bool_ctxt ctxt2)) \/
    (?ctxt2. (upd::ctxt1 = mk_infinity_ctxt(mk_select_ctxt(mk_bool_ctxt ctxt2))) /\
     is_infinite ^mem ind)) -/
def admissible_axiom (mem : U → U → Prop) (ind : U) (u : update) (c : List update) :=
  u::c = mk_eta_ctxt c ∨ (∃ d, u::c = mk_select_ctxt (mk_bool_ctxt d)) ∨
    (∃ d, u::c = mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt d)) ∧ is_infinite mem ind)
/- HOL4: Definition axioms_admissible_def:
 axioms_admissible mem ind ctxt =
 (!ctxt1 p ctxt2. ctxt = ctxt1 ++ NewAxiom p::ctxt2 ==> admissible_axiom mem ind (NewAxiom p) ctxt2) -/
def axioms_admissible (mem : U → U → Prop) (ind : U) (c : List update) :=
  ∀ a p b, c = a ++ NewAxiom p :: b → admissible_axiom mem ind (NewAxiom p) b
/- HOL4: Definition finite_hol_ctxt_def:
 finite_hol_ctxt = mk_select_ctxt(mk_bool_ctxt(mk_eta_ctxt(init_ctxt))) -/
def finite_hol_ctxt := mk_select_ctxt (mk_bool_ctxt (mk_eta_ctxt init_ctxt))
/- HOL4: Definition hol_ctxt_def:
 hol_ctxt = mk_infinity_ctxt(finite_hol_ctxt) -/
def hol_ctxt := mk_infinity_ctxt finite_hol_ctxt

/- HOL4: terminating (\x y. x = SUC y) -/
end overloading_holExtension
namespace Aux.M14PartC
open overloading_holExtension

theorem matchInfo {c : mlstring} {t : type} {u : update} {b : Prop} {n : mlstring} {a r : type}
    (h : abs_or_rep_matches c t u = some (b,n,a,r)) :
    ∃ m p x y, u = TypeDefn m p x y ∧ a = absType m p ∧ r = domain (typeof p) ∧
      n = c ∧ ((b = True ∧ c = x ∧ is_instance (Fun r a) t) ∨
        (b = False ∧ c = y ∧ is_instance (Fun a r) t)) := by
  cases u <;> simp only [abs_or_rep_matches,abs_matches,rep_matches,Option.map] at h
  all_goals try contradiction
  rename_i m p x y
  by_cases e : c = x ∧ is_instance (Fun (domain (typeof p)) (absType m p)) t
  · rw [if_pos e] at h
    cases h
    exact ⟨_,_,_,_,rfl,rfl,rfl,e.1.symm,.inl ⟨rfl,e⟩⟩
  · rw [if_neg e] at h
    by_cases k : c = y ∧ is_instance (Fun (absType m p) (domain (typeof p))) t
    · rw [if_pos k] at h
      cases h
      exact ⟨_,_,_,_,rfl,rfl,rfl,k.1.symm,.inr ⟨rfl,k⟩⟩
    · rw [if_neg k] at h
      contradiction

theorem groundConst {s : Subst} {t : term} {sg : sig} {n : mlstring} {a : type}
    (h : TYPE_SUBST s (typeof t) ∈ ground_types sg) (w : term_ok sg t)
    (e : ∀ x, x ∈ tvars t → x ∈ tyvars (typeof t)) (m : (n,a) ∈ consts_of_term t)
    (v : ∀ x, (n,a) ∈ consts_of_term t ∧ x ∈ tyvars a → x ∈ tvars t) :
    (n,TYPE_SUBST s a) ∈ ground_consts sg := by
  have sub := fun x r => e x (v x ⟨m,r⟩)
  have ok := type_ok_TYPE_SUBST_alt a s (tysof sg)
    ⟨overloading_holSemanticsExtra.consts_of_term_ok _ _ _ _ ⟨w,m⟩,
      fun x r => type_ok_TYPE_SUBST_imp _ _ _ h.2 x (sub x r)⟩
  refine ⟨⟨(subGround _ _).mpr (fun x r => (subGround _ _).mp h.1 x (sub x r)),ok⟩,?_⟩
  obtain ⟨ty,k,_,l,rfl⟩ := overloading_holSemanticsExtra.consts_of_term_term_ok _ _ _ _ ⟨w,m⟩
  exact ⟨ty,k,ok,_,TYPE_SUBST_compose l ty s⟩

theorem fragShift {U : Type} [Nonempty U] (mem : U → U → Prop) {f : Frag} {sg : sig}
    (h : is_sig_fragment sg f) (d : Delta U) (w : U) (n : mlstring) (t : type) (p : (n,t) ∈ f.2) :
    ext_type_frag_builtins mem (fun a => if a ∈ f.1 then d a else w) t = ext_type_frag_builtins mem d t := by
  apply ext_type_frag_mono_eq
  exact fun x m => if_pos (allTypes'_builtin_closure _ _ _ ⟨h.2.2.2.2 n t p,h.2.1,m⟩)

theorem funSplit (a b : type) : allTypes' (Fun a b) = allTypes' a ++ allTypes' b := by
  simp [Fun,allTypes']

theorem appStep (t : type) :
    (∃ a b, t = Fun a b) ∨ t = overloading_holSyntax.Bool ∨ allTypes' t = [t] := by
  cases t with
  | Tyvar => exact .inr (.inr (by rw [allTypes']))
  | Tyapp n l =>
    rw [allTypes']
    split
    · rename_i h
      obtain ⟨x,y,rfl⟩ := (overloading_holSemanticsExtra.LIST_LENGTH_2 l).mp h.2
      exact .inl ⟨x,y,by rw [h.1]⟩
    · split
      · rename_i h
        exact .inr (.inl (by rw [h.1,h.2]))
      · exact .inr (.inr rfl)

theorem substFun (s : Subst) (a b : type) : TYPE_SUBST s (Fun a b) = Fun (TYPE_SUBST s a) (TYPE_SUBST s b) := by
  simp [TYPE_SUBST,Fun,MAP]

theorem lookupUnique {α β γ : Type} (l : List α) (k : α → β) (f : α → γ) (x : α) (h : x ∈ l)
    (e : ∀ y ∈ l, k y = k x → y = x) : ALOOKUP (l.map (fun y => (k y,f y))) (k x) = some (f x) := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    simp only [List.map_cons,ALOOKUP]
    split
    · rename_i eq
      rw [e y (.head _) eq]
    · rename_i ne
      exact ih ((List.mem_cons.mp h).resolve_left (fun r => ne (congrArg k r.symm)))
        (fun y m => e y (.tail _ m))

theorem orthoMatch {c : List update} {n : mlstring} {t u : term} {l k : List (mlstring × term)}
    {b b' : Prop} {p q : term} (h : orth_ctxt c) (a : ConstSpec b l p ∈ c) (d : ConstSpec b' k q ∈ c)
    (x : (n,t) ∈ l) (y : (n,u) ∈ k) (r : type)
    (i : is_instance (typeof t) r) (j : is_instance (typeof u) r) : t = u := by
  apply Classical.byContradiction
  intro ne
  have z := h.1 _ _ _ _ _ _ _ _ _ _ a d x y (by simp [ne])
  exact (z.resolve_left (fun e => e rfl)) ⟨r,i,j⟩

theorem dropMatch {α β : Type} (P : α → List β) (l : List α) (x : α) (m : x ∈ l) (k : P x ≠ []) :
    ∃ y ∈ l, ∃ r, FILTER (fun z => [] ≠ z) (MAP P l) = P y :: r := by
  induction l with
  | nil => contradiction
  | cons a l i =>
    rw [show MAP P (a::l) = P a :: MAP P l from rfl,FILTER]
    split
    · exact ⟨a,.head _,_,rfl⟩
    · rename_i h
      obtain ⟨y,u,r,e⟩ := i ((List.mem_cons.mp m).resolve_left (by intro e; subst a; exact h (Ne.symm k)))
      exact ⟨y,.tail _ u,r,e⟩

theorem keysDisjoint {α : Type} (F : update → List (mlstring × α))
    (l r : List update) (u : update) (n : mlstring)
    (d : ALL_DISTINCT (MAP Prod.fst (FLAT (MAP F (l ++ u::r)))))
    (h : n ∈ MAP Prod.fst (F u)) :
    ∀ v ∈ l ++ r, n ∉ MAP Prod.fst (F v) := by
  have a : ∀ l r : List update, FLAT (MAP F (l ++ r)) = FLAT (MAP F l) ++ FLAT (MAP F r) := by
    intro l r
    induction l <;> simp_all [FLAT,MAP]
  have b : ∀ l v, v ∈ l → n ∈ MAP Prod.fst (F v) → n ∈ MAP Prod.fst (FLAT (MAP F l)) := by
    intro l v m p
    obtain ⟨z,e,rfl⟩ := List.mem_map.mp p
    exact List.mem_map.mpr ⟨z,by rw [flatList]; exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,e⟩,rfl⟩
  rw [distinct,a] at d
  simp only [MAP,List.map_cons,FLAT,List.map_append,List.nodup_append] at d
  intro v m p
  rcases List.mem_append.mp m with m|m
  · exact d.2.2 n (b _ _ m p) n (List.mem_append.mpr (.inl h)) rfl
  · exact d.2.1.2.2 n h n (b _ _ m p) rfl

theorem uniqueKey {α : Type} (F : update → List (mlstring × α))
    {c : List update} {u v : update} (n : mlstring)
    (d : ALL_DISTINCT (MAP Prod.fst (FLAT (MAP F c))))
    (m : u ∈ c) (p : v ∈ c) (h : n ∈ MAP Prod.fst (F u)) (k : n ∈ MAP Prod.fst (F v)) : v = u := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  by_cases e : v = u
  · exact e
  · exact False.elim (keysDisjoint _ l r u n d h v (by simpa [e] using p) k)

theorem freshType {c : List update} {n : mlstring} {p : term} {a r : mlstring}
    (e : «extends» c init_ctxt) (h : TypeDefn n p a r ∈ c) : n ≠ mlit "fun" ∧ n ≠ mlit "bool" := by
  have d := (extends_ALL_DISTINCT _ _ e).1 init_ALL_DISTINCT.2
  obtain ⟨l,rfl⟩ := extends_appends _ _ e
  constructor
  · intro eq
    subst n
    have q := uniqueKey types_of_upd (mlit "fun") d h
      (v := NewType (mlit "fun") 2) (by simp [init_ctxt]) (by simp [types_of_upd,MAP]) (by simp [types_of_upd,MAP])
    contradiction
  · intro eq
    subst n
    have q := uniqueKey types_of_upd (mlit "bool") d h
      (v := NewType (mlit "bool") 0) (by simp [init_ctxt]) (by simp [types_of_upd,MAP]) (by simp [types_of_upd,MAP])
    contradiction

theorem matchKey {n : mlstring} {t : type} {u : update} {z : Prop × mlstring × type × type}
    (h : abs_or_rep_matches n t u = some z) : n ∈ MAP Prod.fst (consts_of_upd u) := by
  obtain ⟨b,x,a,r⟩ := z
  obtain ⟨m,p,i,j,rfl,_,_,_,k⟩ := matchInfo h
  rcases k with k|k <;> simp [consts_of_upd,MAP,k.2.1]

theorem typeKey {n : mlstring} {l : List type} {u : update} {z : term × mlstring × List mlstring}
    (h : type_matches (Tyapp n l) u = some z) : n ∈ MAP Prod.fst (types_of_upd u) := by
  cases u <;> simp only [type_matches] at h <;> try contradiction
  split at h
  · rename_i e
    simp [MAP,types_of_upd,e.1]
  · contradiction

theorem depFun (c : List update) (e : «extends» c init_ctxt) (a b : type) :
    subst_clos (dependency c) (.inl (Fun a b)) (.inl a) ∧
    subst_clos (dependency c) (.inl (Fun a b)) (.inl b) := by
  obtain ⟨l,rfl⟩ := extends_appends _ _ e
  have h : NewType (mlit "fun") 2 ∈ l ++ init_ctxt := by simp [init_ctxt]
  let x := implode [chr 'a']
  let y := implode [chr 'a',chr 'a']
  have ne : y ≠ x := by simp [x,y]
  have names : tyNames 2 = [x,y] := rfl
  let s := [(a,Tyvar x),(b,Tyvar y)]
  have hs : Sum.inl (Fun a b) = LR_TYPE_SUBST s (.inl (Tyapp (mlit "fun") (MAP Tyvar (tyNames 2)))) := by
    simp [LR_TYPE_SUBST,SUM_MAP,Fun,names,s,TYPE_SUBST,MAP,REV_ASSOCD,Ne.symm ne]
  constructor
  · exact ⟨_,_,s,hs,by simp [LR_TYPE_SUBST,SUM_MAP,s,TYPE_SUBST,REV_ASSOCD],dependency.nt h (x := x) (by simp [names])⟩
  · exact ⟨_,_,s,hs,by simp [LR_TYPE_SUBST,SUM_MAP,s,TYPE_SUBST,REV_ASSOCD,Ne.symm ne],dependency.nt h (x := y) (by simp [names])⟩

end Aux.M14PartC
namespace overloading_holExtension
open overloading_holBoolSyntax (mk_bool_ctxt)
open overloading_holAxiomsSyntax (mk_eta_ctxt mk_select_ctxt mk_infinity_ctxt)

theorem terminating_descending_nats : terminating (fun x y : Nat => x = Nat.succ y) := by
  rintro B ⟨n,h⟩
  induction n with
  | zero => exact ⟨0,h,fun b e => by cases e⟩
  | succ n ih =>
    by_cases k : B n
    · exact ih k
    · exact ⟨n+1,h,fun b e => by cases e; exact k⟩

/- HOL4: terminating R ==> WF(Rᵀ) -/
theorem terminating_IMP_wellfounded_INV {α : Type} [Nonempty α] (R : α → α → Prop) :
    terminating R → WF (inv R) := by
  exact id

/- HOL4: terminating(Rᵀ) ==> WF(R) -/
theorem terminating_INV_IMP_wellfounded {α : Type} [Nonempty α] (R : α → α → Prop) :
    terminating (inv R) → WF R := by
  exact id

/- HOL4: mapPartial(abs_or_rep_matches c ty) ctxt = [(T,name0,abs_type,rep_type)] ==>
  name0 = c /\ is_instance (Fun rep_type abs_type) ty -/
theorem abs_matches_is_instance (c : mlstring) (ty : type) (ctxt : List update)
    (name0 : mlstring) (abs_type rep_type : type) :
    mapPartial (abs_or_rep_matches c ty) ctxt = [(True,name0,abs_type,rep_type)] →
    name0 = c ∧ is_instance (Fun rep_type abs_type) ty := by
  intro h
  obtain ⟨u,_,z⟩ := mpOne h
  obtain ⟨_,_,_,_,_,_,_,e,k⟩ := matchInfo z
  exact ⟨e,(k.resolve_right (fun r => Eq.mp r.1 trivial)).2.2⟩

/- HOL4: mapPartial(abs_or_rep_matches c ty) ctxt = [(F,name0,abs_type,rep_type)] ==>
  name0 = c /\ is_instance (Fun abs_type rep_type) ty -/
theorem rep_matches_is_instance (c : mlstring) (ty : type) (ctxt : List update)
    (name0 : mlstring) (abs_type rep_type : type) :
    mapPartial (abs_or_rep_matches c ty) ctxt = [(False,name0,abs_type,rep_type)] →
    name0 = c ∧ is_instance (Fun abs_type rep_type) ty := by
  intro h
  obtain ⟨u,_,z⟩ := mpOne h
  obtain ⟨_,_,_,_,_,_,_,e,k⟩ := matchInfo z
  exact ⟨e,(k.resolve_left (fun r => Eq.mpr r.1 trivial)).2.2⟩

/- HOL4: type_matches ty upd = SOME(pred,name,tvs) ==>
  (!x. ty <> Tyvar x) /\ tvs = MAP implode (STRING_SORT (MAP explode (tvars pred))) /\
  is_instance (Tyapp name (MAP Tyvar tvs)) ty -/
theorem type_matches_is_instance (ty : type) (upd : update) (pred : term) (name : mlstring)
    (tvs : List mlstring) :
    type_matches ty upd = some (pred,name,tvs) →
    (∀ x, ty ≠ Tyvar x) ∧ tvs = MAP implode (STRING_SORT (MAP explode (tvars pred))) ∧
    is_instance (Tyapp name (MAP Tyvar tvs)) ty := by
  cases upd <;> cases ty <;> simp [type_matches]
  rintro _ s h rfl rfl rfl
  exact ⟨rfl,s,by simpa [MAP] using h⟩

/- HOL4: mapPartial (type_matches ty) ctxt = [(pred,name,tvs)] ==>
  (!x. ty <> Tyvar x) /\ tvs = MAP implode (STRING_SORT (MAP explode (tvars pred))) /\
  is_instance (Tyapp name (MAP Tyvar tvs)) ty -/
theorem type_matches_is_instance' (ty : type) (ctxt : List update) (pred : term) (name : mlstring)
    (tvs : List mlstring) :
    mapPartial (type_matches ty) ctxt = [(pred,name,tvs)] →
    (∀ x, ty ≠ Tyvar x) ∧ tvs = MAP implode (STRING_SORT (MAP explode (tvars pred))) ∧
    is_instance (Tyapp name (MAP Tyvar tvs)) ty := by
  intro h
  obtain ⟨a,_,e⟩ := mpOne h
  exact type_matches_is_instance _ _ _ _ _ e

/- HOL4: defn_matches c ty defn = (name0,trm0)::l ==>
  name0 = c /\ is_instance (typeof trm0) ty -/
theorem defn_matches_is_instance (c : mlstring) (ty : type) (defn : update)
    (name0 : mlstring) (trm0 : term) (l : List (mlstring × term)) :
    defn_matches c ty defn = (name0,trm0) :: l → name0 = c ∧ is_instance (typeof trm0) ty := by
  intro h
  have m : (name0,trm0) ∈ defn_matches c ty defn := by simp [h]
  cases defn <;> simp [defn_matches,filterMem] at m
  exact ⟨m.2.1.symm,m.2.2⟩

/- HOL4: defn_matches c ty defn = (name0,trm0)::l /\ defn updates something ==>
  CLOSED trm0 ∧ (∀v. MEM v (tvars trm0) ⇒ MEM v (tyvars (typeof trm0))) /\
  welltyped trm0 /\ term_ok (sigof something) trm0 -/
theorem defn_matches_wf (c : mlstring) (ty : type) (defn : update) (name0 : mlstring)
    (trm0 : term) (l : List (mlstring × term)) (something : List update) :
    defn_matches c ty defn = (name0,trm0) :: l ∧ updates defn something →
    CLOSED trm0 ∧ (∀ v, v ∈ tvars trm0 → v ∈ tyvars (typeof trm0)) ∧
    welltyped trm0 ∧ term_ok (ctxt_sigof something) trm0 := by
  rintro ⟨h,u⟩
  have m : (name0,trm0) ∈ defn_matches c ty defn := by simp [h]
  cases u with
  | new_specification p e _ _ =>
    simp only [defn_matches,filterMem] at m
    have j := (every _ _).mp e trm0 (List.mem_map.mpr ⟨_,m.1,rfl⟩)
    have w := (every _ _).mp (proves_term_ok _ _ p).2.2 (equation (Var name0 (typeof trm0)) trm0)
      (List.mem_map.mpr ⟨_,m.1,rfl⟩)
    exact ⟨j.1,j.2,((EQUATION_HAS_TYPE_BOOL _ _).mp w.2).2.1,w.1.2.1⟩
  | _ => simp [defn_matches] at m

/- HOL4: !l1 l2.
   LENGTH l1 = LENGTH l2
   ==>
   MAP (λ(x,y). (y,x)) (ZIP(l1,l2)) =  ZIP(l2,l1) -/
theorem ZIP_swap {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (l1 : List α) (l2 : List β), LENGTH l1 = LENGTH l2 →
    MAP (fun (x,y) => (y,x)) (ZIP (l1,l2)) = ZIP (l2,l1) := by
  intro a
  induction a with
  | nil => intro b; cases b <;> simp [ZIP,MAP]
  | cons x a ih =>
    intro b
    cases b with
    | nil => simp [ZIP,MAP]
    | cons y b =>
      intro e
      have h := ih b (Nat.succ.inj e)
      simpa [MAP,ZIP] using h

/- HOL4: LENGTH l = 2 ⇔ ∃e1 e2. l = [e1; e2] -/
theorem LIST_LENGTH_2 {α : Type} [Nonempty α] (l : List α) :
    LENGTH l = 2 ↔ ∃ e1 e2, l = [e1,e2] := by
  exact overloading_holSemanticsExtra.LIST_LENGTH_2 l

/- HOL4: !ty ty0 ctxt.
  ctxt extends init_ctxt /\
  MEM ty0 (allTypes' ty) /\
  ty0 <> ty ==>
  (subst_clos (dependency ctxt))⁺ (INL ty) (INL ty0) -/
theorem allTypes'_subst_clos_dependency : ∀ ty ty0 ctxt,
    «extends» ctxt init_ctxt ∧ ty0 ∈ allTypes' ty ∧ ty0 ≠ ty →
    TC (subst_clos (dependency ctxt)) (.inl ty) (.inl ty0) := by
  intro t
  induction t using tyInd with
  | var => simp [allTypes']
  | app n l ih =>
    rintro x c ⟨e,m,k⟩
    rcases appStep (Tyapp n l) with ⟨a,b,z⟩|z|z
    · unfold Fun at z
      cases z
      rw [funSplit] at m
      have h := depFun c e a b
      rcases List.mem_append.mp m with p|p
      · by_cases eq : x = a
        · subst x; exact .base _ _ h.1
        · exact .step _ _ _ (.base _ _ h.1) (ih a (by simp) _ _ ⟨e,p,eq⟩)
      · by_cases eq : x = b
        · subst x; exact .base _ _ h.2
        · exact .step _ _ _ (.base _ _ h.2) (ih b (by simp) _ _ ⟨e,p,eq⟩)
    · simp [z,overloading_holSyntax.Bool,allTypes'] at m
    · simp [z,k] at m

/- HOL4: !trm c ty sig.
  (c,ty) ∈ consts_of_term trm /\
  (c,ty) ∈ nonbuiltin_constinsts /\
  term_ok sig trm
  ==>
  MEM (Const c ty) (allCInsts trm) -/
theorem consts_of_term_nonbuiltin_allCInsts : ∀ trm c ty sg,
    (c,ty) ∈ consts_of_term trm ∧ (c,ty) ∈ nonbuiltin_constinsts ∧ term_ok sg trm →
    Const c ty ∈ allCInsts trm := by
  intro t c a sg
  induction t with
  | Var => exact fun h => False.elim h.1
  | Const n u =>
    rintro ⟨h,k,_⟩
    have e : (c,a) = (n,u) := h
    cases e
    cases a with
    | Tyvar => simp [allCInsts]
    | Tyapp m l =>
      rw [allCInsts]
      split
      · rename_i h
        obtain ⟨ts,p,s,q⟩ := h
        simp [builtin_const,init_ctxt,FILTER] at p
        apply False.elim ∘ k
        change Tyapp m l = _ at q
        obtain ⟨rfl,rfl,rfl⟩ := p
        change Tyapp _ l = TYPE_SUBST s (Fun (Tyvar (mlit "A")) (Fun (Tyvar (mlit "A")) overloading_holSyntax.Bool)) at q
        exact ⟨rfl,TYPE_SUBST s (Tyvar (mlit "A")),by simp only [q,substFun,TYPE_SUBST_Bool]⟩
      · exact .head _
  | Comb a b i j =>
    rintro ⟨h,k,w⟩
    rcases h with h|h
    · exact List.mem_append.mpr (.inl (i ⟨h,k,w.1⟩))
    · exact List.mem_append.mpr (.inr (j ⟨h,k,w.2.1⟩))
  | Abs a b _ j =>
    rintro ⟨h,k,_,_,rfl,_,w⟩
    exact j ⟨h.resolve_left (fun z => z),k,w⟩

/- HOL4: !ty0 ty. MEM ty (allTypes' (TYPE_SUBST sigma ty0)) ==>
  ?ty1. MEM ty1 (allTypes' ty0) /\
        MEM ty (allTypes'(TYPE_SUBST sigma ty1)) -/
theorem MEM_allTypes'_TYPE_SUBST_decompose (sigma : Subst) : ∀ ty0 ty,
    ty ∈ allTypes' (TYPE_SUBST sigma ty0) →
    ∃ ty1, ty1 ∈ allTypes' ty0 ∧ ty ∈ allTypes' (TYPE_SUBST sigma ty1) := by
  intro t
  induction t using tyInd with
  | var n => exact fun x m => ⟨_,by simp [allTypes'],m⟩
  | app n l ih =>
    intro x h
    rcases appStep (Tyapp n l) with ⟨a,b,e⟩|e|e
    · unfold Fun at e
      cases e
      rw [substFun,funSplit] at h
      rw [funSplit]
      rcases List.mem_append.mp h with k|k
      · obtain ⟨u,r,z⟩ := ih a (by simp) _ k
        exact ⟨u,List.mem_append.mpr (.inl r),z⟩
      · obtain ⟨u,r,z⟩ := ih b (by simp) _ k
        exact ⟨u,List.mem_append.mpr (.inr r),z⟩
    · simp [e,overloading_holSyntax.Bool,allTypes',TYPE_SUBST,MAP] at h
    · exact ⟨_,by rw [e]; exact .head _,h⟩

/- HOL4: mapPartial(abs_or_rep_matches c ty) ctxt = [(b,name0,abs_type,rep_type)] /\
  ctxt extends init_ctxt
  ==>
  allTypes' abs_type = [abs_type] -/
theorem abs_or_rep_matches_abstype (c : mlstring) (ty : type) (ctxt : List update)
    (b : Prop) (name0 : mlstring) (abs_type rep_type : type) :
    mapPartial (abs_or_rep_matches c ty) ctxt = [(b,name0,abs_type,rep_type)] ∧
    «extends» ctxt init_ctxt → allTypes' abs_type = [abs_type] := by
  rintro ⟨h,e⟩
  obtain ⟨u,m,z⟩ := mpOne h
  obtain ⟨n,p,x,y,rfl,rfl,_⟩ := matchInfo z
  obtain ⟨a,d⟩ := freshType e m
  simp [absType,allTypes',a,d]

/- HOL4: ∀^mem. is_set_theory ^mem ==>
   (∀δ ty.
  (ty ∈ ground_types sig /\
  (∀ty'.
     (ty' ∈ ground_types sig ∧ ty' ∈ nonbuiltin_types) ⇒
     inhabited (δ ty'))) ==>
  inhabited(ext_type_frag_builtins δ ty)) -/
theorem ext_inhabited_frag_inhabited {U : Type} [Nonempty U] (sg : sig) :
    ∀ mem : U → U → Prop, is_set_theory mem → ∀ (δ : Delta U) ty,
    ty ∈ ground_types sg ∧
    (∀ ty', ty' ∈ ground_types sg ∧ ty' ∈ nonbuiltin_types → inhabited mem (δ ty')) →
    inhabited mem (ext_type_frag_builtins mem δ ty) := by
  rintro m hs d t ⟨h,k⟩
  exact overloading_holSemanticsExtra.inhabited_ext m _ _ d hs
    ⟨ground_types_builtin_closure t sg h,fun _ u => u.2,k⟩

/- HOL4: ∀^mem. is_set_theory ^mem ==>
   (∀δ ty.
  (ty ∈ ground_types sig /\
  (∀ty'.
     (ty' ∈ ground_types sig ∧ ty' ∈ nonbuiltin_types ∧ MEM ty' (allTypes' ty)) ⇒
     inhabited (δ ty'))) ==>
  inhabited(ext_type_frag_builtins δ ty)) -/
theorem ext_inhabited_frag_inhabited' {U : Type} [Nonempty U] (sg : sig) :
    ∀ mem : U → U → Prop, is_set_theory mem → ∀ (δ : Delta U) ty,
    ty ∈ ground_types sg ∧
    (∀ ty', ty' ∈ ground_types sg ∧ ty' ∈ nonbuiltin_types ∧ ty' ∈ allTypes' ty →
      inhabited mem (δ ty')) →
    inhabited mem (ext_type_frag_builtins mem δ ty) := by
  rintro m hs d t ⟨h,k⟩
  refine overloading_holSemanticsExtra.inhabited_ext m (LIST_TO_SET (allTypes' t)) _ d hs
    ⟨builtin_closure_allTypes _ _ (fun _ p => p),fun x p => overloading_holSemanticsExtra.allTypes'_nonbuiltin _ _ p,?_⟩
  intro x p
  exact k x ⟨⟨overloading_holSemanticsExtra.allTypes'_no_tyvars _ _ ⟨p,h.1⟩,
    allTypes'_type_ok _ _ _ ⟨p,h.2⟩⟩,overloading_holSemanticsExtra.allTypes'_nonbuiltin _ _ p,p⟩

/- HOL4: !ty. TYPE_SUBSTf Tyvar ty = ty -/
theorem TYPE_SUBSTf_I : ∀ ty, TYPE_SUBSTf Tyvar ty = ty := by
  intro t
  induction t using tyInd with
  | var => rw [TYPE_SUBSTf]
  | app n l ih =>
    rw [TYPE_SUBSTf]
    have e : List.map (TYPE_SUBSTf Tyvar) l = List.map id l := List.map_congr_left ih
    rw [e,List.map_id]

/- HOL4: TYPE_SUBST sigma ty =
  TYPE_SUBSTf (λx. (REV_ASSOCD (Tyvar x) sigma (Tyvar x))) ty -/
theorem TYPE_SUBST_eq_TYPE_SUBSTf (sigma : Subst) (ty : type) :
    TYPE_SUBST sigma ty = TYPE_SUBSTf (fun x => REV_ASSOCD (Tyvar x) sigma (Tyvar x)) ty := by
  exact (overloading_holSemanticsExtra.TYPE_SUBSTf_lemma _ _ _ (fun _ _ => rfl)).symm

/- HOL4: !ty.
  TYPE_SUBST sigma ty ∈ ground_types sig ==>
  set (MAP (TYPE_SUBST sigma) (allTypes' ty)) ⊆ ground_types sig -/
theorem TYPE_SUBST_allTypes'_ground_types (sigma : Subst) (sg : sig) : ∀ ty,
    TYPE_SUBST sigma ty ∈ ground_types sg →
    SUBSET (LIST_TO_SET (MAP (TYPE_SUBST sigma) (allTypes' ty))) (ground_types sg) := by
  intro t
  induction t using tyInd with
  | var n =>
    intro h x m
    simp [LIST_TO_SET,MAP,allTypes'] at m
    exact m.symm ▸ h
  | app n l ih =>
    intro h x m
    obtain ⟨u,r,rfl⟩ := List.mem_map.mp m
    rcases appStep (Tyapp n l) with ⟨a,b,e⟩|e|e
    · unfold Fun at e
      cases e
      rw [funSplit] at r
      rw [substFun] at h
      have g : ∀ y ∈ [a,b], TYPE_SUBST sigma y ∈ ground_types sg := by
        intro y z
        have k : TYPE_SUBST sigma y ∈ [TYPE_SUBST sigma a,TYPE_SUBST sigma b] := by
          simp at z; rcases z with rfl|rfl <;> simp
        exact ⟨List.eq_nil_iff_forall_not_mem.mpr (by
          intro v p
          have q := (varsApp (mlit "fun") _ v).mpr ⟨_,k,p⟩
          exact List.eq_nil_iff_forall_not_mem.mp h.1 _ q),
          by have v := h.2; rw [Fun,type_ok] at v; exact (every _ _).mp v.2 _ k⟩
      rcases List.mem_append.mp r with r|r
      · exact ih a (by simp) (g a (by simp)) _ (List.mem_map.mpr ⟨_,r,rfl⟩)
      · exact ih b (by simp) (g b (by simp)) _ (List.mem_map.mpr ⟨_,r,rfl⟩)
    · simp [e,overloading_holSyntax.Bool,allTypes'] at r
    · rw [e] at r
      obtain rfl := List.mem_singleton.mp r
      exact h

/- HOL4: !trm0 c' ty ty'. (c',ty) ∈ consts_of_term trm0 /\
  MEM ty' (tyvars ty)
  ==>
  MEM ty' (tvars trm0) -/
theorem consts_of_term_tyvars_tvars : ∀ trm0 c' ty ty',
    (c',ty) ∈ consts_of_term trm0 ∧ ty' ∈ tyvars ty → ty' ∈ tvars trm0 := by
  intro t c a y
  induction t with
  | Var => intro h; exact False.elim h.1
  | Const n u =>
    intro h
    have e : (c,a) = (n,u) := h.1
    cases e
    exact h.2
  | Comb a b i j | Abs a b i j =>
    rintro ⟨m,h⟩
    simp only [tvars,unionMem]
    rcases m with m|m
    · exact .inl (i ⟨m,h⟩)
    · exact .inr (j ⟨m,h⟩)

/- HOL4: ∀s tyin ty.
      type_ok s ty ∧
      (∀x. MEM x (tyvars ty) ⇒ type_ok s (TYPE_SUBST tyin (Tyvar x)))
    ⇒ type_ok s (TYPE_SUBST tyin ty) -/
theorem type_ok_TYPE_SUBST_strong : ∀ s tyin ty,
    type_ok s ty ∧ (∀ x, x ∈ tyvars ty → type_ok s (TYPE_SUBST tyin (Tyvar x))) →
    type_ok s (TYPE_SUBST tyin ty) := by
  exact fun s l t => type_ok_TYPE_SUBST_alt t l s

/- HOL4: (c,TYPE_SUBST sigma (typeof trm0)) ∈ ground_consts sig /\
  term_ok sig trm0 /\
  (∀v. MEM v (tvars trm0) ⇒ MEM v (tyvars (typeof trm0))) /\
  (c',ty) ∈ consts_of_term trm0 ==>
  (c',TYPE_SUBST sigma ty) ∈ ground_consts sig -/
theorem ground_consts_TYPE_SUBST_lemma (c : mlstring) (sigma : Subst) (trm0 : term)
    (sg : sig) (c' : mlstring) (ty : type) :
    (c,TYPE_SUBST sigma (typeof trm0)) ∈ ground_consts sg ∧ term_ok sg trm0 ∧
    (∀ v, v ∈ tvars trm0 → v ∈ tyvars (typeof trm0)) ∧ (c',ty) ∈ consts_of_term trm0 →
    (c',TYPE_SUBST sigma ty) ∈ ground_consts sg := by
  exact fun ⟨h,w,e,m⟩ => groundConst h.1 w e m (consts_of_term_tyvars_tvars _ _ _)

/- HOL4: TYPE_SUBST sigma (typeof trm0) ∈ ground_types sig /\
  term_ok sig trm0 /\
  (∀v. MEM v (tvars trm0) ⇒ MEM v (tyvars (typeof trm0))) /\
  (c',ty) ∈ consts_of_term trm0 ==>
  (c',TYPE_SUBST sigma ty) ∈ ground_consts sig -/
theorem ground_consts_TYPE_SUBST_lemma' (sigma : Subst) (trm0 : term) (sg : sig)
    (c' : mlstring) (ty : type) :
    TYPE_SUBST sigma (typeof trm0) ∈ ground_types sg ∧ term_ok sg trm0 ∧
    (∀ v, v ∈ tvars trm0 → v ∈ tyvars (typeof trm0)) ∧ (c',ty) ∈ consts_of_term trm0 →
    (c',TYPE_SUBST sigma ty) ∈ ground_consts sg := by
  exact fun ⟨h,w,e,m⟩ => groundConst h w e m (consts_of_term_tyvars_tvars _ _ _)

/- HOL4: !sig trm0 trm. trm0 subterm trm /\ term_ok sig trm ==> term_ok sig trm0 -/
theorem term_ok_subterm : ∀ sg trm0 trm,
    subterm trm0 trm ∧ term_ok sg trm → term_ok sg trm0 := by
  rintro sg a b ⟨h,w⟩
  induction h with
  | refl => exact w
  | step x y z k _ ih =>
    have u := ih w
    cases k with
    | comb1 => exact u.1
    | comb2 => exact u.2.1
    | abs_body => obtain ⟨_,_,_,_,v⟩ := u; exact v
    | abs_var => obtain ⟨_,_,rfl,v,_⟩ := u; exact v

/- HOL4: !sig trm0 trm. trm0 subterm trm /\ term_ok sig trm ==> set(allTypes trm0) ⊆ set(allTypes trm) -/
theorem subterm_allTypes : ∀ sg trm0 trm,
    subterm trm0 trm ∧ term_ok sg trm →
    SUBSET (LIST_TO_SET (allTypes trm0)) (LIST_TO_SET (allTypes trm)) := by
  rintro sg a b ⟨h,_⟩ x m
  induction h with
  | refl => exact m
  | step x y z k _ ih =>
    apply ih (by assumption)
    cases k with
    | comb1 | abs_var => exact List.mem_append.mpr (.inl m)
    | comb2 | abs_body => exact List.mem_append.mpr (.inr m)

/- HOL4: !trm0 c ty0 ty.
  MEM ty (allTypes' ty0) /\
  (c,ty0) ∈ consts_of_term trm0 ==>
  MEM ty (allTypes trm0) -/
theorem allTypes'_consts_of_term_IMP : ∀ trm0 c ty0 ty,
    ty ∈ allTypes' ty0 ∧ (c,ty0) ∈ consts_of_term trm0 → ty ∈ allTypes trm0 := by
  intro t c a y
  induction t with
  | Var => intro h; exact False.elim h.2
  | Const n u =>
    intro h
    have e : (c,a) = (n,u) := h.2
    cases e
    exact h.1
  | Comb a b i j | Abs a b i j =>
    rintro ⟨h,m⟩
    simp only [allTypes,List.mem_append]
    rcases m with m|m
    · exact .inl (i ⟨h,m⟩)
    · exact .inr (j ⟨h,m⟩)

/- HOL4: mapPartial(abs_or_rep_matches c ty) ctxt = [(b,name0,abs_type,rep_type)] /\
  ctxt extends init_ctxt
  ==>
  ext_type_frag_builtins σ (TYPE_SUBST sigma abs_type) = σ (TYPE_SUBST sigma abs_type) -/
theorem abs_or_rep_matches_ext_type_frag_builtins {U : Type} [Nonempty U] (mem : U → U → Prop)
    (c : mlstring) (ty : type) (ctxt : List update) (b : Prop) (name0 : mlstring)
    (abs_type rep_type : type) (σ : Delta U) (sigma : Subst) :
    mapPartial (abs_or_rep_matches c ty) ctxt = [(b,name0,abs_type,rep_type)] ∧
    «extends» ctxt init_ctxt →
    ext_type_frag_builtins mem σ (TYPE_SUBST sigma abs_type) = σ (TYPE_SUBST sigma abs_type) := by
  rintro ⟨h,e⟩
  obtain ⟨u,m,z⟩ := mpOne h
  obtain ⟨n,p,x,y,rfl,rfl,_⟩ := matchInfo z
  obtain ⟨a,d⟩ := freshType e m
  apply nonbuiltExt
  change ¬ is_builtin_type _
  simp [absType,TYPE_SUBST,is_builtin_type,a,d]

/- HOL4: mapPartial f (a++b) = mapPartial f a ++ mapPartial f b -/
theorem mapPartial_APPEND {α β : Type} [Nonempty α] [Nonempty β] (f : α → Option β)
    (a b : List α) : mapPartial f (a ++ b) = mapPartial f a ++ mapPartial f b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases e : f x <;> simp [mapPartial,e,ih]

/- HOL4: mapPartial(abs_or_rep_matches c ty) ctxt = [(F,name0,abs_type,rep_type)] /\
  ctxt extends init_ctxt
  ==>
  ?ctxt1 upd ctxt2.
    ctxt = ctxt1 ++ [upd] ++ ctxt2 /\
    mapPartial(abs_or_rep_matches c ty) ctxt1 = [] /\
    mapPartial(type_matches(domain ty)) ctxt1 = [] /\
    mapPartial(abs_or_rep_matches c ty) ctxt2 = [] /\
    mapPartial(type_matches(domain ty)) ctxt2 = [] /\
    abs_or_rep_matches c ty upd = SOME(F,name0,abs_type,rep_type) /\
    IS_SOME(type_matches (domain ty) upd) -/
theorem abs_or_rep_matches_type_matches (c : mlstring) (ty : type) (ctxt : List update)
    (name0 : mlstring) (abs_type rep_type : type) :
    mapPartial (abs_or_rep_matches c ty) ctxt = [(False,name0,abs_type,rep_type)] ∧
    «extends» ctxt init_ctxt →
    ∃ ctxt1 upd ctxt2, ctxt = ctxt1 ++ [upd] ++ ctxt2 ∧
      mapPartial (abs_or_rep_matches c ty) ctxt1 = [] ∧ mapPartial (type_matches (domain ty)) ctxt1 = [] ∧
      mapPartial (abs_or_rep_matches c ty) ctxt2 = [] ∧ mapPartial (type_matches (domain ty)) ctxt2 = [] ∧
      abs_or_rep_matches c ty upd = some (False,name0,abs_type,rep_type) ∧
      IS_SOME (type_matches (domain ty) upd) := by
  rintro ⟨h,e⟩
  obtain ⟨u,m,z⟩ := mpOne h
  obtain ⟨n,p,x,y,rfl,rfl,rfl,_,k⟩ := matchInfo z
  obtain ⟨_,_,s,rfl⟩ := k.resolve_left (fun r => Eq.mpr r.1 trivial)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  have d := (extends_ALL_DISTINCT _ _ e).1 init_ALL_DISTINCT.2
  have h' := keysDisjoint types_of_upd l r (TypeDefn n p x y) n d (by simp [MAP,types_of_upd])
  rw [mapPartial_APPEND,mapPartial,z] at h
  have q : mapPartial (abs_or_rep_matches c (TYPE_SUBST s (Fun (absType n p) (domain (typeof p))))) l = [] ∧
      mapPartial (abs_or_rep_matches c (TYPE_SUBST s (Fun (absType n p) (domain (typeof p))))) r = [] := by
    have j := congrArg List.length h
    simp at j
    rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff]
    omega
  have dom : domain (TYPE_SUBST s (Fun (absType n p) (domain (typeof p)))) = TYPE_SUBST s (absType n p) := by
    rw [substFun]; rfl
  refine ⟨l,_,r,by simp,q.1,?_,q.2,?_,z,?_⟩
  · rw [dom]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v a
    obtain ⟨u,b,w⟩ := (mpMem _ _ _).mp a
    rw [absType,TYPE_SUBST] at w
    exact h' u (List.mem_append.mpr (.inl b)) (typeKey w)
  · rw [dom]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v a
    obtain ⟨u,b,w⟩ := (mpMem _ _ _).mp a
    rw [absType,TYPE_SUBST] at w
    exact h' u (List.mem_append.mpr (.inr b)) (typeKey w)
  · rw [dom,absType,TYPE_SUBST]
    simp only [type_matches]
    rw [if_pos ⟨trivial,s,by rw [TYPE_SUBST]⟩]
    simp [IS_SOME]

/- HOL4: abs_or_rep_matches c ty upd = SOME(b,name0,abs_type,rep_type) /\
  type_matches ty' upd = SOME(pred,name1,tvs)
  ==>
  rep_type = domain(typeof pred) /\
  abs_type = Tyapp name1 (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))) -/
theorem abs_or_rep_matches_type_matches' (c : mlstring) (ty : type) (upd : update)
    (b : Prop) (name0 : mlstring) (abs_type rep_type ty' : type)
    (pred : term) (name1 : mlstring) (tvs : List mlstring) :
    abs_or_rep_matches c ty upd = some (b,name0,abs_type,rep_type) ∧
    type_matches ty' upd = some (pred,name1,tvs) →
    rep_type = domain (typeof pred) ∧
    abs_type = Tyapp name1 (MAP Tyvar (MAP implode (STRING_SORT (MAP explode (tvars pred))))) := by
  rintro ⟨h,k⟩
  obtain ⟨m,p,x,y,rfl,rfl,rfl,_⟩ := matchInfo h
  cases ty' <;> simp only [type_matches] at k
  · contradiction
  split at k <;> cases k
  exact ⟨rfl,rfl⟩

/- HOL4: ∀upd ctxt. upd extends ctxt ⇒
      term_ok (sigof ctxt) tm ⇒
      term_ok (sigof upd) tm -/
theorem term_ok_extends (tm : term) : ∀ upd ctxt,
    «extends» upd ctxt → term_ok (ctxt_sigof ctxt) tm → term_ok (ctxt_sigof upd) tm := by
  intro a b h
  exact extends_ind (fun c => term_ok (ctxt_sigof c) tm)
    (fun u c ⟨i,k⟩ => term_ok_updates tm u c i k) b a h

/- HOL4: term_ok (sigof sig2) trm /\
  sig1 ++ sig2 extends [] ==>
  term_ok (sigof(sig1 ++ sig2)) trm -/
theorem term_ok_extends_APPEND (sig1 sig2 : List update) (trm : term) :
    term_ok (ctxt_sigof sig2) trm ∧ «extends» (sig1 ++ sig2) [] →
    term_ok (ctxt_sigof (sig1 ++ sig2)) trm := by
  exact fun ⟨w,h⟩ => term_ok_extends _ _ _ (extends_NIL_APPEND_extends _ _ h) w

/- HOL4: !ty x sigma.
  tyvars (TYPE_SUBST sigma ty) = [] /\
  MEM x (allTypes' ty) ==>
  tyvars(TYPE_SUBST sigma x) = [] -/
theorem allTypes'_TYPE_SUBST_no_tyvars : ∀ ty x sigma,
    tyvars (TYPE_SUBST sigma ty) = [] ∧ x ∈ allTypes' ty → tyvars (TYPE_SUBST sigma x) = [] := by
  rintro t x s ⟨h,m⟩
  exact (subGround _ _).mpr fun u r => (subGround _ _).mp h u (MEM_tyvars_allTypes' _ _ _ ⟨r,m⟩)

/- HOL4: !ty trm x sigma.
  tyvars (TYPE_SUBST sigma (typeof trm)) = [] /\
  MEM x (allTypes' ty) /\
  (∀v. MEM v (tyvars ty) ⇒ MEM v (tyvars (typeof trm))) ==>
  tyvars(TYPE_SUBST sigma x) = [] -/
theorem allTypes'_TYPE_SUBST_no_tyvars' : ∀ ty trm x sigma,
    tyvars (TYPE_SUBST sigma (typeof trm)) = [] ∧ x ∈ allTypes' ty ∧
    (∀ v, v ∈ tyvars ty → v ∈ tyvars (typeof trm)) → tyvars (TYPE_SUBST sigma x) = [] := by
  rintro t a x s ⟨h,m,k⟩
  exact (subGround _ _).mpr fun u r => (subGround _ _).mp h u (k u (MEM_tyvars_allTypes' _ _ _ ⟨r,m⟩))

/- HOL4: !trm0 trm x sigma.
  tyvars (TYPE_SUBST sigma (typeof trm)) = [] /\
  MEM x (allTypes trm0) /\
  (∀v. MEM v (tvars trm0) ⇒ MEM v (tyvars (typeof trm)))
  ==>
  tyvars(TYPE_SUBST sigma x) = [] -/
theorem allTypes_TYPE_SUBST_no_tyvars : ∀ trm0 trm x sigma,
    tyvars (TYPE_SUBST sigma (typeof trm)) = [] ∧ x ∈ allTypes trm0 ∧
    (∀ v, v ∈ tvars trm0 → v ∈ tyvars (typeof trm)) → tyvars (TYPE_SUBST sigma x) = [] := by
  rintro t a x s ⟨h,m,k⟩
  exact (subGround _ _).mpr fun u r => (subGround _ _).mp h u (k u (MEM_tyvars_allTypes _ _ _ ⟨r,m⟩))

/- HOL4: !ty.
  TYPE_SUBST sigma ty ∈ ground_types sig ==>
  set (allTypes'(TYPE_SUBST sigma ty)) ⊆ ground_types sig -/
theorem TYPE_SUBST_allTypes'_ground_types' (sigma : Subst) (sg : sig) : ∀ ty,
    TYPE_SUBST sigma ty ∈ ground_types sg →
    SUBSET (LIST_TO_SET (allTypes' (TYPE_SUBST sigma ty))) (ground_types sg) := by
  intro t h x m
  exact ⟨overloading_holSemanticsExtra.allTypes'_no_tyvars _ _ ⟨m,h.1⟩,allTypes'_type_ok _ _ _ ⟨m,h.2⟩⟩

/- HOL4: !ty c sigma.
  (c,TYPE_SUBSTf sigma ty) ∈ nonbuiltin_constinsts ==>
  (c,ty) ∈ nonbuiltin_constinsts -/
theorem nonbuiltin_constinsts_TYPE_SUBSTf : ∀ ty c sigma,
    (c,TYPE_SUBSTf sigma ty) ∈ nonbuiltin_constinsts → (c,ty) ∈ nonbuiltin_constinsts := by
  rintro t c s n ⟨e,u,h⟩
  change t = _ at h
  subst t
  exact n ⟨e,TYPE_SUBSTf s u,by simp [Fun,TYPE_SUBSTf,overloading_holSyntax.Bool]⟩

/- HOL4: !ty ty'. MEM ty' (allTypes' ty) /\ ty ∈ builtin_closure tyfrag /\ tyfrag ⊆ nonbuiltin_types ==>
  ty' ∈ tyfrag -/
theorem allTypes'_builtin_closure_IMP (tyfrag : set type) : ∀ ty ty',
    ty' ∈ allTypes' ty ∧ builtin_closure tyfrag ty ∧ SUBSET tyfrag nonbuiltin_types → ty' ∈ tyfrag := by
  exact fun t u ⟨m,h,k⟩ => allTypes'_builtin_closure _ _ _ ⟨h,k,m⟩

/- HOL4: is_frag_interpretation (tyfrag,tmfrag) (λty'. if ty' ∈ tyfrag then σ' ty' else whatevz) γ /\
  is_sig_fragment sig (tyfrag,tmfrag)
  ==>
  is_frag_interpretation (tyfrag,tmfrag) σ' γ -/
theorem is_frag_intepretation_ifE {U : Type} [Nonempty U] (mem : U → U → Prop) (tyfrag : set type) (tmfrag : set CI)
    (σ' : Delta U) (whatevz : U) (γ : valuation U) (sg : sig) :
    is_frag_interpretation mem (tyfrag,tmfrag) (fun ty' => if ty' ∈ tyfrag then σ' ty' else whatevz) γ ∧
    is_sig_fragment sg (tyfrag,tmfrag) → is_frag_interpretation mem (tyfrag,tmfrag) σ' γ := by
  rintro ⟨⟨a,b⟩,h⟩
  constructor
  · intro t p
    simpa only [if_pos p] using a t p
  · intro n t p
    change mem (γ (n,t)) (ext_type_frag_builtins mem σ' t)
    rw [← fragShift mem h σ' whatevz n t p]
    exact b n t p

/- HOL4: !frag frag' σ γ.
  is_frag_interpretation frag' σ γ /\
  FST(frag) ⊆ FST(frag') /\ SND(frag) ⊆ SND(frag') ==>
  is_frag_interpretation frag σ γ -/
theorem is_frag_interpretation_mono {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ (frag frag' : Frag) σ γ,
    is_frag_interpretation mem frag' σ γ ∧ SUBSET frag.1 frag'.1 ∧ SUBSET frag.2 frag'.2 →
    is_frag_interpretation mem frag σ γ := by
  exact fun f g d v ⟨⟨a,b⟩,i,j⟩ => ⟨fun x m => a _ (i _ m),fun x y m => b _ _ (j _ m)⟩

/- HOL4: is_frag_interpretation (tyfrag,tmfrag) σ' (UNCURRY γ) /\ is_sig_fragment sig (tyfrag,tmfrag)
  ==>
  is_frag_interpretation (tyfrag,tmfrag) (λty'. if ty' ∈ tyfrag then σ' ty' else whatevz) (λ(c,ty'). if (c,ty') ∈ tmfrag then γ c ty' else whatevz' c ty') -/
theorem is_frag_intepretation_ifI {U : Type} [Nonempty U] (mem : U → U → Prop) (tyfrag : set type) (tmfrag : set CI)
    (σ' : Delta U) (γ : mlstring → type → U) (sg : sig) (whatevz : U) (whatevz' : mlstring → type → U) :
    is_frag_interpretation mem (tyfrag,tmfrag) σ' (UNCURRY γ) ∧ is_sig_fragment sg (tyfrag,tmfrag) →
    is_frag_interpretation mem (tyfrag,tmfrag) (fun ty' => if ty' ∈ tyfrag then σ' ty' else whatevz)
      (fun (c,ty') => if (c,ty') ∈ tmfrag then γ c ty' else whatevz' c ty') := by
  rintro ⟨⟨a,b⟩,h⟩
  constructor
  · intro t p
    simp only [if_pos p]
    exact a _ p
  · intro n t p
    simp only [if_pos p]
    change mem (γ n t) (ext_type_frag_builtins mem _ t)
    rw [fragShift mem h σ' whatevz n t p]
    exact b n t p

/- HOL4: ext_type_frag_builtins σ (Fun ty1 ty2) =
  Funspace (ext_type_frag_builtins σ ty1) (ext_type_frag_builtins σ ty2) -/
theorem ext_type_frag_builtins_Fun {U : Type} [Nonempty U] (mem : U → U → Prop) (σ : Delta U) (ty1 ty2 : type) :
    ext_type_frag_builtins mem σ (Fun ty1 ty2) =
    funspace mem (ext_type_frag_builtins mem σ ty1) (ext_type_frag_builtins mem σ ty2) := by
  simp [ext_type_frag_builtins,Fun,ext_type_frag_builtins0]

/- HOL4: ext_type_frag_builtins σ Bool = boolset -/
theorem ext_type_frag_builtins_Bool {U : Type} [Nonempty U] (mem : U → U → Prop) (σ : Delta U) :
    ext_type_frag_builtins mem σ overloading_holSyntax.Bool = two mem := by
  simp [ext_type_frag_builtins,overloading_holSyntax.Bool,ext_type_frag_builtins0]

/- HOL4: !thyh prop. thyh |- prop ==>
       (!tyenv tmenv axs tyenv' tmenv' hyps.
         (thyh = (((tyenv,tmenv),axs),hyps)) ∧ tyenv ⊑ tyenv' ∧ tmenv ⊑ tmenv' /\
          theory_ok ((tyenv',tmenv'),axs)
         ==>
        (((tyenv',tmenv'),axs),hyps) |- prop) -/
theorem proves_theory_mono : ∀ thyh prop, proves thyh prop → ∀ tyenv tmenv axs tyenv' tmenv' hyps,
    thyh = (((tyenv,tmenv),axs),hyps) ∧ SUBMAP tyenv tyenv' ∧ SUBMAP tmenv tmenv' ∧
    theory_ok ((tyenv',tmenv'),axs) → proves (((tyenv',tmenv'),axs),hyps) prop := by
  intro z p h
  induction h <;> rintro t c a u d l ⟨e,i,j,w⟩ <;> cases e
  case ABS k b _ ih => exact .ABS k (type_ok_extend _ _ _ ⟨i,b⟩) (ih _ _ _ _ _ _ ⟨rfl,i,j,w⟩)
  case ASSUME => exact .ASSUME w (by assumption) (term_ok_extend _ _ _ _ _ ⟨i,j,by assumption⟩)
  case BETA b k => exact .BETA w (type_ok_extend _ _ _ ⟨i,b⟩) (term_ok_extend _ _ _ _ _ ⟨i,j,k⟩)
  case DEDUCT_ANTISYM x y => exact .DEDUCT_ANTISYM (x _ _ _ _ _ _ ⟨rfl,i,j,w⟩) (y _ _ _ _ _ _ ⟨rfl,i,j,w⟩)
  case EQ_MP _ x y => exact .EQ_MP (x _ _ _ _ _ _ ⟨rfl,i,j,w⟩) (y _ _ _ _ _ _ ⟨rfl,i,j,w⟩) (by assumption)
  case INST k _ ih =>
    refine .INST ?_ (ih _ _ _ _ _ _ ⟨rfl,i,j,w⟩)
    intro x y m
    obtain ⟨_,_,rfl,b,h⟩ := k x y m
    exact ⟨_,_,rfl,b,term_ok_extend _ _ _ _ _ ⟨i,j,h⟩⟩
  case INST_TYPE k _ ih =>
    exact .INST_TYPE ((every _ _).mpr fun x m => type_ok_extend _ _ _ ⟨i,(every _ _).mp k x m⟩)
      (ih _ _ _ _ _ _ ⟨rfl,i,j,w⟩)
  case MK_COMB _ x y => exact .MK_COMB (x _ _ _ _ _ _ ⟨rfl,i,j,w⟩) (y _ _ _ _ _ _ ⟨rfl,i,j,w⟩) (by assumption)
  case REFL k => exact .REFL w (term_ok_extend _ _ _ _ _ ⟨i,j,k⟩)
  case axioms k => exact .axioms w k

/- HOL4: !trm x ty sigma frag sig.
  VFREE_IN (Var x ty) trm /\ is_sig_fragment sig frag /\
  trm ∈ terms_of_frag_uninst frag sigma ==>
  TYPE_SUBSTf sigma ty ∈ types_of_frag frag -/
theorem TYPE_SUBSTf_in_types_of_frag_I : ∀ trm x ty sigma frag sg,
    VFREE_IN (Var x ty) trm ∧ is_sig_fragment sg frag ∧ trm ∈ terms_of_frag_uninst frag sigma →
    TYPE_SUBSTf sigma ty ∈ types_of_frag frag := by
  rintro t x y s f sg ⟨m,h,w⟩
  exact term_frag_uninst_in_type_frag s f (Var x y) () sg ⟨h,
    subterm_in_term_frag_uninst _ _ _ _ _ ⟨h,w,VFREE_IN_subterm _ _ m⟩⟩

/- HOL4: !ty sigma.
  TYPE_SUBSTf sigma ty =
  TYPE_SUBST (MAP (λx. (sigma x, Tyvar x)) (tyvars ty)) ty -/
theorem TYPE_SUBSTf_eq_TYPE_SUBST : ∀ ty sigma,
    TYPE_SUBSTf sigma ty = TYPE_SUBST (MAP (fun x => (sigma x,Tyvar x)) (tyvars ty)) ty := by
  intro t s
  apply overloading_holSemanticsExtra.TYPE_SUBSTf_lemma
  generalize tyvars t = l
  intro x h
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : y = x
    · simp [MAP,e,REV_ASSOCD]
    · simp [MAP,REV_ASSOCD,e,ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))]

/- HOL4: ALOOKUP (MAP (λx. (Tyvar x,f x)) l) (Tyvar x) =
  ALOOKUP (MAP (λx. (x,f x)) l) x -/
theorem ALOOKUP_Tyvar {α : Type} [Nonempty α] (f : mlstring → α) (l : List mlstring) (x : mlstring) :
    ALOOKUP (MAP (fun y => (Tyvar y,f y)) l) (Tyvar x) = ALOOKUP (MAP (fun y => (y,f y)) l) x := by
  induction l <;> simp_all [ALOOKUP,MAP]

/- HOL4: !ty sigma sigma'. (TYPE_SUBSTf sigma ty = TYPE_SUBSTf sigma' ty) <=>
  (!x. MEM x (tyvars ty) ==> sigma x = sigma' x) -/
theorem TYPE_SUBSTf_eq_TYPE_SUBSTf : ∀ ty sigma sigma',
    TYPE_SUBSTf sigma ty = TYPE_SUBSTf sigma' ty ↔ ∀ x, x ∈ tyvars ty → sigma x = sigma' x := by
  intro t s r
  induction t using tyInd with
  | var => simp [TYPE_SUBSTf,tyvars]
  | app n l ih =>
    simp only [TYPE_SUBSTf,type.Tyapp.injEq,true_and]
    constructor
    · intro h x m
      obtain ⟨u,p,q⟩ := (varsApp _ _ _).mp m
      exact (ih u p).mp (List.map_inj_left.mp h u p) x q
    · intro h
      exact List.map_congr_left fun u p => (ih u p).mpr fun x q => h x ((varsApp _ _ _).mpr ⟨u,p,q⟩)

/- HOL4: ALOOKUP (MAP (λx. (x,f x)) l) y =
  if MEM y l then SOME(f y) else NONE -/
theorem ALOOKUP_MAPf {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (l : List α) (y : α) :
    ALOOKUP (MAP (fun x => (x,f x)) l) y = if y ∈ l then some (f y) else none := by
  induction l with
  | nil => simp [ALOOKUP,MAP]
  | cons a l i => by_cases e : a = y <;> simp_all [MAP,ALOOKUP,eq_comm]

/- HOL4: tyvars (TYPE_SUBSTf sigma ty) = []
  <=>
  !x. MEM x (tyvars ty) ==> tyvars (sigma x) = [] -/
theorem tyvars_TYPE_SUBSTf_eq_NIL (sigma : SigmaTy) (ty : type) :
    tyvars (TYPE_SUBSTf sigma ty) = [] ↔ ∀ x, x ∈ tyvars ty → tyvars (sigma x) = [] := by
  exact varSub _ _

/- HOL4: ty ∈ nonbuiltin_types ==>
  ext_type_frag_builtins σ ty = σ ty -/
theorem ext_type_frag_builtins_nonbuiltin {U : Type} [Nonempty U] (mem : U → U → Prop) (ty : type) (σ : Delta U) :
    ty ∈ nonbuiltin_types → ext_type_frag_builtins mem σ ty = σ ty := by
  exact nonbuiltExt _ _ _

/- HOL4: !σ γ v sigma sigma' tm.
  welltyped tm /\
  (!x. MEM x (tvars tm) ==> sigma x = sigma' x) ==>
  termsem σ γ v sigma tm = termsem σ γ v sigma' tm -/
theorem termsem_subst {U : Type} [Nonempty U] (mem : U → U → Prop) : ∀ σ γ v (sigma sigma' : SigmaTy) tm,
    welltyped tm ∧ (∀ x, x ∈ tvars tm → sigma x = sigma' x) →
    termsem mem σ γ v sigma tm = termsem mem σ γ v sigma' tm := by
  intro d g v s r t
  induction t generalizing v with
  | Var => intros; rfl
  | Const n t =>
    rintro ⟨_,h⟩
    simp only [termsem,termsem0,(TYPE_SUBSTf_eq_TYPE_SUBSTf t s r).mpr h]
  | Comb a b i j =>
    rintro ⟨w,h⟩
    obtain ⟨u,z,_⟩ := (WELLTYPED_CLAUSES.2.2.1 _ _).mp w
    have l := i v ⟨u,fun x m => h x ((unionMem _ _ _).mpr (.inl m))⟩
    have k := j v ⟨z,fun x m => h x ((unionMem _ _ _).mpr (.inr m))⟩
    simp only [termsem,termsem0] at l k ⊢
    rw [l,k]
  | Abs a b _ j =>
    rintro ⟨w,h⟩
    obtain ⟨x,t,rfl,z⟩ := (WELLTYPED_CLAUSES.2.2.2 _ _).mp w
    have k := fun y m => h y ((unionMem (tvars (Var x t)) (tvars b) y).mpr (.inr m))
    have p := tyvars_typeof_subset_tvars b _ ((WELLTYPED _).mp z)
    simp only [termsem,termsem0,(TYPE_SUBSTf_eq_TYPE_SUBSTf t s r).mpr
      (fun y m => h y ((unionMem _ _ _).mpr (.inl m))),
      (TYPE_SUBSTf_eq_TYPE_SUBSTf (typeof b) s r).mpr (fun y m => k y (p y m))]
    congr 1
    exact funext fun _ => j _ ⟨z,k⟩

/- HOL4: MEM (s,t) eqs /\
  orth_ctxt (ctxt1 ++ ConstSpec b eqs prop::ctxt2) ==>
  ALOOKUP (MAP (λx. (Var (FST x) (typeof (SND x)), f x)) eqs) (Var s (typeof t)) =
  SOME (f (s,t)) -/
theorem orth_ctxt_ALOOKUP_eqs {α : Type} [Nonempty α] (s : mlstring) (t : term)
    (eqs : List (mlstring × term)) (ctxt1 : List update) (b : Prop) (prop : term)
    (ctxt2 : List update) (f : mlstring × term → α) :
    (s,t) ∈ eqs ∧ orth_ctxt (ctxt1 ++ (ConstSpec b eqs prop :: ctxt2)) →
    ALOOKUP (MAP (fun x => (Var x.1 (typeof x.2),f x)) eqs) (Var s (typeof t)) = some (f (s,t)) := by
  rintro ⟨m,h⟩
  have p : ConstSpec b eqs prop ∈ ctxt1 ++ ConstSpec b eqs prop :: ctxt2 := by simp
  apply lookupUnique eqs (fun x => Var x.1 (typeof x.2)) f (s,t) m
  rintro ⟨n,u⟩ q e
  simp only [term.Var.injEq] at e
  obtain ⟨rfl,z⟩ := e
  have k := orthoMatch h p p q m (typeof t) (by rw [z]; exact is_instance_refl _) (is_instance_refl _)
  rw [k]

/- HOL4: MEM (s,t) eqs /\
  MEM (ConstSpec b eqs prop) ctxt /\
  orth_ctxt ctxt ==>
  ?l1 l2. FILTER (λy. [] ≠ y) (MAP (defn_matches s (TYPE_SUBSTf sigma (typeof t))) ctxt) =
          ((s,t)::l1)::l2 -/
theorem orth_ctxt_FILTER_ctxt (s : mlstring) (t : term) (eqs : List (mlstring × term))
    (b : Prop) (prop : term) (ctxt : List update) (sigma : SigmaTy) :
    (s,t) ∈ eqs ∧ ConstSpec b eqs prop ∈ ctxt ∧ orth_ctxt ctxt →
    ∃ l1 l2, FILTER (fun y => [] ≠ y) (MAP (defn_matches s (TYPE_SUBSTf sigma (typeof t))) ctxt) =
      ((s,t) :: l1) :: l2 := by
  rintro ⟨m,p,h⟩
  let a := TYPE_SUBSTf sigma (typeof t)
  have i := overloading_holSemanticsExtra.TYPE_SUBSTf_TYPE_SUBST (typeof t) sigma
  have q : (s,t) ∈ defn_matches s a (ConstSpec b eqs prop) :=
    (filterMem _ _ _).mpr ⟨m,rfl,i⟩
  obtain ⟨y,z,r,e⟩ := dropMatch (defn_matches s a) ctxt _ p (by intro k; rw [k] at q; contradiction)
  have ne : defn_matches s a y ≠ [] := by
    intro k
    have u : defn_matches s a y ∈ FILTER (fun x => [] ≠ x) (MAP (defn_matches s a) ctxt) := by rw [e]; simp
    exact ((filterMem _ _ _).mp u).2 k.symm
  obtain ⟨⟨n,u⟩,l,w⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨rfl,j⟩ := defn_matches_is_instance _ _ _ _ _ _ w
  have v : (n,u) ∈ defn_matches n a y := by rw [w]; simp
  cases y <;> simp only [defn_matches,filterMem,List.not_mem_nil] at v
  all_goals try contradiction
  have he := orthoMatch h p z m v.1 a i j
  exact ⟨l,r,by rw [e,w,he]⟩

/- HOL4: a <> b ==>
  defn_matches a ty (ConstDef b def) = [] -/
theorem defn_matches_ConstDef (a b : mlstring) (ty : type) (d : term) :
    a ≠ b → defn_matches a ty (ConstDef b d) = [] := by
  intro h
  simp [ConstDef,defn_matches,FILTER,h]

/- HOL4: defn_matches a ty (NewAxiom p) = [] -/
theorem defn_matches_NewAxiom (a : mlstring) (ty : type) (p : term) :
    defn_matches a ty (NewAxiom p) = [] := by
  rfl

/- HOL4: defn_matches a ty (NewConst c ty') = [] -/
theorem defn_matches_NewConst (a : mlstring) (ty : type) (c : mlstring) (ty' : type) :
    defn_matches a ty (NewConst c ty') = [] := by
  rfl

/- HOL4: ctxt extends [] /\
  MEM (NewConst c ty) ctxt ==>
  mapPartial (abs_or_rep_matches c ty') ctxt = [] -/
theorem NewConst_no_abs_rep (ctxt : List update) (c : mlstring) (ty ty' : type) :
    «extends» ctxt [] ∧ NewConst c ty ∈ ctxt → mapPartial (abs_or_rep_matches c ty') ctxt = [] := by
  rintro ⟨e,p⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x m
  obtain ⟨u,r,h⟩ := (mpMem _ _ _).mp m
  have d := (extends_ALL_DISTINCT _ _ e).2 trivial
  have k := uniqueKey consts_of_upd c d p r (by simp [consts_of_upd,MAP]) (matchKey h)
  subst u
  simp [abs_or_rep_matches,abs_matches,rep_matches] at h

/- HOL4: ctxt extends [] /\
  MEM (NewType name arity) ctxt ==>
  mapPartial (type_matches (Tyapp name tyargs)) ctxt = [] -/
theorem NewType_no_type_match (ctxt : List update) (name : mlstring) (arity : Nat) (tyargs : List type) :
    «extends» ctxt [] ∧ NewType name arity ∈ ctxt → mapPartial (type_matches (Tyapp name tyargs)) ctxt = [] := by
  rintro ⟨e,p⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x m
  obtain ⟨u,r,h⟩ := (mpMem _ _ _).mp m
  have d := (extends_ALL_DISTINCT _ _ e).1 trivial
  have k := uniqueKey types_of_upd name d p r (by simp [types_of_upd,MAP]) (typeKey h)
  subst u
  simp [type_matches] at h

/- HOL4: is_set_theory ^mem ∧
  is_frag_interpretation (total_fragment sig) δ γ ∧
  (∀ty. tyvars (sigma ty) = []) ∧
  (∀ty. type_ok (tysof sig) (sigma ty))
  ==>
  ?v. valuates_frag (total_fragment sig) δ (v: mlstring # type -> 'U) sigma -/
theorem exists_valuation {U : Type} [Nonempty U] (mem : U → U → Prop) (sg : sig) (δ : Delta U) (γ : valuation U) (sigma : SigmaTy) :
    is_set_theory mem ∧ is_frag_interpretation mem (total_fragment sg) δ γ ∧
    (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (tysof sg) (sigma ty)) →
    ∃ v : valuation U, valuates_frag mem (total_fragment sg) δ v sigma := by
  rintro ⟨m,i,h,k⟩
  exact overloading_holSemanticsExtra.exists_sigma_valuation mem _ sg δ γ sigma m
    ⟨i,total_fragment_is_fragment _,fun x => ⟨h x,k x⟩⟩

/- HOL4: ctxt1 extends ctxt2 /\
  P ctxt2 /\
  (!upd ctxt1.
    ctxt1 extends ctxt2 /\ upd updates ctxt1 /\
    P ctxt1 ==> P(upd::ctxt1)) ==>
  P ctxt1 -/
theorem extends_init_ind (ctxt1 ctxt2 : List update) (P : List update → Prop) :
    «extends» ctxt1 ctxt2 ∧ P ctxt2 ∧
    (∀ upd c, «extends» c ctxt2 ∧ updates upd c ∧ P c → P (upd :: c)) → P ctxt1 := by
  rintro ⟨h,k,i⟩
  induction h with
  | refl => exact k
  | step x y z r e ih =>
    obtain ⟨u,rfl,v⟩ := r
    exact i u y ⟨e,v,ih k i⟩

/- HOL4: axioms_admissible mem ind (ctxt1 ++ NewAxiom p::ctxt2) ==> admissible_axiom mem ind (NewAxiom p) ctxt2 -/
theorem axioms_admissibleE {α : Type} [Nonempty α] (mem : α → α → Prop) (ind : α)
    (ctxt1 : List update) (p : term) (ctxt2 : List update) :
    axioms_admissible mem ind (ctxt1 ++ (NewAxiom p :: ctxt2)) →
    admissible_axiom mem ind (NewAxiom p) ctxt2 := by
  exact fun h => h ctxt1 p ctxt2 rfl

/- HOL4: is_set_theory ^mem ⇒
    ∀ctxt. ctxt extends init_ctxt
            /\ (!p. ~MEM (NewAxiom p) ctxt)
    ⇒
        axioms_admissible ^mem One ctxt -/
theorem min_hol_admissible_axioms {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem → ∀ ctxt,
    «extends» ctxt init_ctxt ∧ (∀ p, ¬ NewAxiom p ∈ ctxt) →
    axioms_admissible mem (one mem) ctxt := by
  rintro _ c ⟨_,h⟩ l p r rfl
  exact False.elim (h p (by simp))

/- HOL4: mk_eta_ctxt init_ctxt extends init_ctxt -/
theorem mk_eta_ctxt_extends_init : «extends» (mk_eta_ctxt init_ctxt) init_ctxt := by
  exact overloading_holAxiomsSyntax.eta_extends _ is_std_sig_init

/- HOL4: is_set_theory ^mem ⇒
    ∀ctxt. ctxt extends mk_eta_ctxt(init_ctxt)
            /\ (!p. MEM (NewAxiom p) ctxt ==> MEM (NewAxiom p) (mk_eta_ctxt(init_ctxt)))
    ⇒
        axioms_admissible ^mem One ctxt -/
end overloading_holExtension
namespace Aux.M14PartC
open overloading_holExtension
open overloading_holBoolSyntax (mk_bool_ctxt)
open overloading_holAxiomsSyntax (mk_eta_ctxt mk_select_ctxt mk_infinity_ctxt)

theorem domKeys {α β : Type} (l : List (α × β)) (x : α) :
    x ∈ FDOM (alist_to_fmap l) ↔ x ∈ l.map Prod.fst := by
  change ((alist_to_fmap l).look x).isSome = true ↔ _
  induction l with
  | nil => simp [alist_to_fmap,FEMPTY]
  | cons p l i =>
    by_cases e : x = p.1 <;> simp_all [alist_to_fmap,FUPDATE]

theorem boolAfterEta : «extends» (mk_bool_ctxt (mk_eta_ctxt init_ctxt)) (mk_eta_ctxt init_ctxt) := by
  refine overloading_holBoolSyntax.bool_extends _
    ⟨extends_theory_ok _ _ mk_eta_ctxt_extends_init init_theory_ok,(disj _ _).mpr ?_⟩
  rintro x m ⟨s,rfl,h⟩
  have q := (domKeys _ _).mp m
  simp [mk_eta_ctxt,init_ctxt,const_list,FLAT,MAP,consts_of_upd,mlit,strlit] at q
  simp [INSERT,EMPTY,q] at h
  revert h
  decide

theorem selectAfterBool : «extends» finite_hol_ctxt (mk_bool_ctxt (mk_eta_ctxt init_ctxt)) := by
  have b := overloading_holBoolSyntax.bool_has_bool_sig _
    (is_std_sig_extends _ _ mk_eta_ctxt_extends_init is_std_sig_init)
  refine overloading_holAxiomsSyntax.select_extends _ ⟨b.1,?_,b.2.2.2.1⟩
  intro h
  have q := (domKeys _ _).mp h
  simp [mk_bool_ctxt,mk_eta_ctxt,init_ctxt,const_list,FLAT,MAP,consts_of_upd,ConstDef,mlit] at q
  revert q
  decide

theorem axCons {U : Type} {m : U → U → Prop} {i : U} {u : update} {c : List update}
    (k : ∀ p, u = NewAxiom p → admissible_axiom m i u c) (h : axioms_admissible m i c) :
    axioms_admissible m i (u::c) := by
  intro a p b e
  cases a with
  | nil => cases e; exact k _ rfl
  | cons x a => exact h a p b (List.cons.inj e).2

theorem finiteAx {U : Type} (m : U → U → Prop) (i : U) : axioms_admissible m i finite_hol_ctxt := by
  unfold finite_hol_ctxt mk_select_ctxt mk_bool_ctxt mk_eta_ctxt init_ctxt
  refine axCons (fun _ _ => .inr (.inl ⟨mk_eta_ctxt init_ctxt,rfl⟩)) ?_
  iterate 9 refine axCons (by intro p e; cases e) ?_
  refine axCons (fun _ _ => .inl rfl) ?_
  iterate 3 refine axCons (by intro p e; cases e) ?_
  intro a p b e
  cases a <;> cases e

theorem axExtend {U : Type} {m : U → U → Prop} {i : U} {c d : List update}
    (h : axioms_admissible m i d) (e : «extends» c d)
    (n : ∀ p, NewAxiom p ∈ TAKE (LENGTH c - LENGTH d) c → False) : axioms_admissible m i c := by
  obtain ⟨l,rfl⟩ := extends_appends _ _ e
  have a : ∀ p, NewAxiom p ∉ l := by
    simpa [TAKE,LENGTH] using n
  clear n e
  induction l with
  | nil => exact h
  | cons u l j =>
    refine axCons ?_ (j fun p z => a p (.tail _ z))
    rintro p rfl
    exact False.elim (a p (.head _))

end Aux.M14PartC
namespace overloading_holExtension
open overloading_holBoolSyntax (mk_bool_ctxt)
open overloading_holAxiomsSyntax (mk_eta_ctxt mk_select_ctxt mk_infinity_ctxt)

theorem eta_interpretation_admissible_axioms {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ ctxt, «extends» ctxt (mk_eta_ctxt init_ctxt) ∧
    (∀ p, NewAxiom p ∈ ctxt → NewAxiom p ∈ mk_eta_ctxt init_ctxt) →
    axioms_admissible mem (one mem) ctxt := by
  rintro _ c ⟨_,h⟩ l p r rfl
  have k := h p (by simp)
  simp [mk_eta_ctxt,init_ctxt] at k
  subst p
  exact .inl rfl

/- HOL4: finite_hol_ctxt extends init_ctxt -/
theorem finite_hol_ctxt_extends_init : «extends» finite_hol_ctxt init_ctxt := by
  exact extends_trans _ _ _ ⟨selectAfterBool,extends_trans _ _ _ ⟨boolAfterEta,mk_eta_ctxt_extends_init⟩⟩

/- HOL4: is_set_theory ^mem ⇒
    ∀ctxt. ctxt extends finite_hol_ctxt
            /\ (!p. MEM (NewAxiom p) (TAKE (LENGTH ctxt - LENGTH finite_hol_ctxt) ctxt) ==> F)
    ⇒
        axioms_admissible ^mem One ctxt -/
theorem finite_hol_admissible_axioms {U : Type} [Nonempty U] (mem : U → U → Prop) : is_set_theory mem → ∀ ctxt,
    «extends» ctxt finite_hol_ctxt ∧
    (∀ p, NewAxiom p ∈ TAKE (LENGTH ctxt - LENGTH finite_hol_ctxt) ctxt → False) →
    axioms_admissible mem (one mem) ctxt := by
  exact fun _ c ⟨e,n⟩ => axExtend (finiteAx _ _) e n

/- HOL4: hol_ctxt extends init_ctxt -/
theorem hol_ctxt_extends_init : «extends» hol_ctxt init_ctxt := by
  have b := overloading_holBoolSyntax.bool_has_bool_sig _
    (is_std_sig_extends _ _ mk_eta_ctxt_extends_init is_std_sig_init)
  obtain ⟨_,_,_,a,d,_,n,f,x⟩ := b
  have up := fun k v => FLOOKUP_tmsof_extends k v _ _ selectAfterBool
  refine extends_trans _ finite_hol_ctxt _ ⟨overloading_holAxiomsSyntax.infinity_extends _
    ⟨extends_theory_ok _ _ finite_hol_ctxt_extends_init init_theory_ok,(disj _ _).mpr ?_,?_,
     up _ _ a,up _ _ d,up _ _ f,up _ _ x,up _ _ n⟩,finite_hol_ctxt_extends_init⟩
  · rintro t m ⟨s,rfl,h⟩
    have q := (domKeys _ _).mp m
    simp [finite_hol_ctxt,mk_select_ctxt,mk_bool_ctxt,mk_eta_ctxt,init_ctxt,const_list,FLAT,MAP,
      consts_of_upd,ConstDef,mlit] at q
    simp [LIST_TO_SET] at h
    rcases h with rfl|rfl <;> revert q <;> decide
  · intro h
    have q := (domKeys _ _).mp h
    simp [finite_hol_ctxt,mk_select_ctxt,mk_bool_ctxt,mk_eta_ctxt,init_ctxt,type_list,FLAT,MAP,
      types_of_upd,ConstDef,mlit] at q
    revert q
    decide

/- HOL4: is_set_theory ^mem /\ is_infinite ^mem ind ⇒
    ∀ctxt. ctxt extends hol_ctxt
            /\ (!p. MEM (NewAxiom p) (TAKE (LENGTH ctxt - LENGTH hol_ctxt) ctxt) ==> F)
    ⇒
        axioms_admissible ^mem ind ctxt -/
theorem hol_admissible_axioms {U : Type} [Nonempty U] (mem : U → U → Prop) (ind : U) : is_set_theory mem ∧ is_infinite mem ind →
    ∀ ctxt, «extends» ctxt hol_ctxt ∧
    (∀ p, NewAxiom p ∈ TAKE (LENGTH ctxt - LENGTH hol_ctxt) ctxt → False) →
    axioms_admissible mem ind ctxt := by
  rintro ⟨_,i⟩ c ⟨e,n⟩
  refine axExtend ?_ e n
  unfold hol_ctxt mk_infinity_ctxt
  refine axCons (fun _ _ => .inr (.inr ⟨mk_eta_ctxt init_ctxt,rfl,i⟩)) ?_
  iterate 3 refine axCons (by intro p e; cases e) ?_
  exact finiteAx _ _

end overloading_holExtension
