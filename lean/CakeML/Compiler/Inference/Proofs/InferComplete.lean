import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.Ast
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Proofs.TypeSysProps
import CakeML.Compiler.Inference.Unify
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.InferT
import CakeML.Compiler.Inference.InferProps
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Compiler.Inference.Proofs.InferESound
import CakeML.Compiler.Inference.Proofs.InferEComplete
import CakeML.Compiler.Inference.Proofs.TypeEDeterm
import CakeML.Compiler.Inference.Proofs.TypeDCanon

import CakeML.Aux.M8PartB.Inference

noncomputable section
open Classical
namespace inferComplete



open HOL misc ast «namespace» semanticPrimitives typeSystem infer_t infer inferProps envRel
open type_dCanon infer_eComplete infer_eSound unify ml_monadBase typeSysProps

/- HOL4: (!m n s t dbvars.
  check_t dbvars {} t
  ⇒
  generalise m n s t = (0,s,t)) ∧
 (!m n s ts dbvars.
  EVERY (check_t dbvars {}) ts
  ⇒
  generalise_list m n s ts = (0,s,ts)) -/
theorem generalise_no_uvars :
    (∀ m n s t dbvars,
      check_t dbvars EMPTY t
      →
      generalise m n s t = (0,s,t)) ∧
     (∀ m n s ts dbvars,
      EVERY (check_t dbvars EMPTY) ts
      →
      generalise_list m n s ts = (0,s,ts)) := by
  have one (m n : Nat) (s : fmap Nat Nat) (t : infer_t) (db : Nat) :
      check_t db EMPTY t → generalise m n s t = (0,s,t) := by
    induction t using infer_t.rec (motive_2 := fun ts =>
        EVERY (check_t db EMPTY) ts → generalise_list m n s ts = (0,s,ts)) with
    | Infer_Tuvar k => simp [check_t,EMPTY]
    | Infer_Tvar_db k => simp [generalise]
    | Infer_Tapp ts c ih =>
      intro h
      rw [check_t] at h
      simp [generalise,ih ((Aux.EVERY_iff _ _).mpr h)]
    | nil => simp [generalise_list]
    | cons t ts ih it =>
      rename_i h
      simp [generalise_list, ih h.1, it h.2]
  refine ⟨one, ?_⟩
  intro m n s ts db
  induction ts with
  | nil => simp [generalise_list]
  | cons t ts ih =>
    intro h
    simp [generalise_list, one m n s t db h.1, ih h.2]

/- HOL4: !t fvs fvs' subst.
   check_freevars 0 fvs' t ∧
   set fvs' ⊆ set fvs ∧
   ALL_DISTINCT fvs'
   ⇒
   infer_deBruijn_subst subst
     (infer_type_subst (ZIP (fvs',MAP Infer_Tvar_db (COUNT_LIST (LENGTH (fvs'))))) t) =
   infer_deBruijn_subst
     (GENLIST (λn.
          infer_deBruijn_subst subst
            (case find_index (EL n fvs) fvs' 0 of
               NONE => Infer_Tapp [] arb
             | SOME t => Infer_Tvar_db t)) (LENGTH fvs))
     (infer_type_subst (ZIP (fvs,GENLIST (λx. Infer_Tvar_db x) (LENGTH fvs))) t) -/
end inferComplete

namespace Aux.M8PartB
open HOL misc ast typeSystem infer_t infer inferProps

theorem numbered (l : List tvarN) (x : tvarN) (n : Nat) :
    ALOOKUP (ZIP (l, (COUNT_LIST l.length).map (fun i => Infer_Tvar_db (n+i)))) x =
    (find_index x l n).map Infer_Tvar_db := by
  induction l generalizing n with
  | nil => simp [ALOOKUP,ZIP,COUNT_LIST,find_index]
  | cons y l ih =>
    by_cases e : y = x
    · simp [COUNT_LIST, ZIP, ALOOKUP, find_index_cons, e]
    · simpa [COUNT_LIST, ZIP, ALOOKUP, find_index_cons, e, Function.comp_def, Nat.add_assoc,
        Nat.add_comm 1] using ih (n+1)

theorem reindex (arb : type_ident) (t : typeSystem.t) (l r f : List tvarN) (s : List infer_t)
    (hl : SUBSET (LIST_TO_SET f) (LIST_TO_SET l)) (hr : SUBSET (LIST_TO_SET f) (LIST_TO_SET r))
    (h : check_freevars 0 f t) :
    infer_deBruijn_subst s (infer_type_subst (ZIP (l,MAP Infer_Tvar_db (COUNT_LIST (LENGTH l)))) t) =
    infer_deBruijn_subst
      (GENLIST (fun i => infer_deBruijn_subst s (match find_index (EL i r) l 0 with
        | none => Infer_Tapp [] arb | some j => Infer_Tvar_db j)) (LENGTH r))
      (infer_type_subst (ZIP (r,MAP Infer_Tvar_db (COUNT_LIST (LENGTH r)))) t) := by
  let sl := ZIP (l,MAP Infer_Tvar_db (COUNT_LIST (LENGTH l)))
  let sr := ZIP (r,MAP Infer_Tvar_db (COUNT_LIST (LENGTH r)))
  let g := fun i => infer_deBruijn_subst s (match find_index (EL i r) l 0 with
      | none => Infer_Tapp [] arb | some j => Infer_Tvar_db j)
  induction t using typeSystem.t.rec (motive_2 := fun ts =>
    EVERY (check_freevars 0 f) ts →
    infer_deBruijn_subst_list s (infer_type_subst_list sl ts) =
    infer_deBruijn_subst_list (GENLIST g (LENGTH r)) (infer_type_subst_list sr ts)) with
  | Tvar x =>
    rw [check_freevars] at h
    obtain ⟨i,hi,_,_⟩ := find_index_MEM l x 0 (hl x h)
    obtain ⟨j,hj,hlt,hx⟩ := find_index_MEM r x 0 (hr x h)
    have look (xs : List tvarN) :
        ALOOKUP (ZIP (xs,MAP Infer_Tvar_db (COUNT_LIST (LENGTH xs)))) x =
        (find_index x xs 0).map Infer_Tvar_db := by
      simpa [MAP,LENGTH] using numbered xs x 0
    simp only [Nat.zero_add] at hi hj
    rw [infer_type_subst, infer_type_subst, look, look, hi, hj]
    change _ = infer_deBruijn_subst (GENLIST g r.length) (Infer_Tvar_db j)
    have e : EL j (GENLIST g r.length) = g j := by
      rw [GENLIST_eq, EL_eq _ _ (by simp; exact hlt)]
      simp
    have eq : infer_deBruijn_subst (GENLIST g r.length) (Infer_Tvar_db j) = g j := by
      rw [infer_deBruijn_subst, if_pos (by rw [length_GENLIST]; exact hlt), e]
    rw [eq]
    simp [g,hx,hi]
  | Tvar_db n => simp [check_freevars] at h
  | Tapp ts c ih =>
    rw [check_freevars] at h
    rw [infer_type_subst,infer_type_subst,infer_deBruijn_subst,infer_deBruijn_subst]
    exact congrArg (fun xs => Infer_Tapp xs c) (ih h)
  | nil => rfl
  | cons a ts ha ht h =>
    have eq := congr (congrArg List.cons (ha h.1)) (ht h.2)
    exact eq

end Aux.M8PartB

namespace inferComplete
open HOL misc ast «namespace» semanticPrimitives typeSystem infer_t infer inferProps envRel
open type_dCanon infer_eComplete infer_eSound unify ml_monadBase typeSysProps

theorem env_rel_binding_lemma (arb : type_ident) :
    ∀ t fvs fvs' subst,
       check_freevars 0 fvs' t ∧
       SUBSET (LIST_TO_SET fvs') (LIST_TO_SET fvs) ∧
       ALL_DISTINCT fvs'
       →
       infer_deBruijn_subst subst
         (infer_type_subst (ZIP (fvs',MAP Infer_Tvar_db (COUNT_LIST (LENGTH (fvs'))))) t) =
       infer_deBruijn_subst
         (GENLIST (fun n =>
              infer_deBruijn_subst subst
                (match find_index (EL n fvs) fvs' 0 with
                 | none => Infer_Tapp [] arb
                 | some t => Infer_Tvar_db t)) (LENGTH fvs))
         (infer_type_subst (ZIP (fvs,GENLIST (fun x => Infer_Tvar_db x) (LENGTH fvs))) t) := by
  rintro t l r s ⟨hr,h,_⟩
  simpa only [Aux.GENLIST_eq, Aux.COUNT_LIST_eq, MAP] using
    Aux.M8PartB.reindex arb t r l r s (fun _ h => h) h hr

/- HOL4: !t fvs fvs' subst.
    check_freevars 0 fvs' t ∧
    set fvs' ⊆ set fvs ∧
    ALL_DISTINCT fvs'
    ⇒
    infer_deBruijn_subst subst
      (infer_type_subst (ZIP (fvs,GENLIST (λx. Infer_Tvar_db x) (LENGTH fvs))) t) =
    infer_deBruijn_subst
      (GENLIST (λn.
           infer_deBruijn_subst subst
             (case find_index (EL n fvs') fvs 0 of
                NONE => Infer_Tapp [] TC_int
              | SOME t => Infer_Tvar_db t)) (LENGTH fvs'))
      (infer_type_subst (ZIP (fvs',MAP Infer_Tvar_db (COUNT_LIST (LENGTH fvs')))) t) -/
theorem env_rel_binding_lemma2 (TC_int : type_ident) :
    ∀ t fvs fvs' subst,
        check_freevars 0 fvs' t ∧
        SUBSET (LIST_TO_SET fvs') (LIST_TO_SET fvs) ∧
        ALL_DISTINCT fvs'
        →
        infer_deBruijn_subst subst
          (infer_type_subst (ZIP (fvs,GENLIST (fun x => Infer_Tvar_db x) (LENGTH fvs))) t) =
        infer_deBruijn_subst
          (GENLIST (fun n =>
               infer_deBruijn_subst subst
                 (match find_index (EL n fvs') fvs 0 with
                  | none => Infer_Tapp [] TC_int
                  | some t => Infer_Tvar_db t)) (LENGTH fvs'))
          (infer_type_subst (ZIP (fvs',MAP Infer_Tvar_db (COUNT_LIST (LENGTH fvs')))) t) := by
  rintro t l r s ⟨hr,h,_⟩
  simpa only [Aux.GENLIST_eq, Aux.COUNT_LIST_eq, MAP] using
    Aux.M8PartB.reindex TC_int t l r r s h (fun _ h => h) hr

/- HOL4: (!t subst fvs.
     check_freevars 0 fvs t ∧ set fvs ⊆ set (MAP FST subst) ⇒
     unconvert_t (type_subst (alist_to_fmap subst) t) =
     infer_type_subst (MAP (\(x,y). (x, unconvert_t y)) subst) t) ∧
  (!ts subst fvs.
     EVERY (check_freevars 0 fvs) ts ∧ set fvs ⊆ set (MAP FST subst) ⇒
     MAP (unconvert_t o type_subst (alist_to_fmap subst)) ts =
     MAP (infer_type_subst (MAP (\(x,y). (x, unconvert_t y)) subst)) ts) -/
theorem unconvert_type_subst :
    (∀ t subst fvs,
         check_freevars 0 fvs t ∧ SUBSET (LIST_TO_SET fvs) (LIST_TO_SET (MAP Prod.fst subst)) →
         unconvert_t (type_subst (alist_to_fmap subst) t) =
         infer_type_subst (MAP (fun (x,y) => (x, unconvert_t y)) subst) t) ∧
      (∀ ts subst fvs,
         EVERY (check_freevars 0 fvs) ts ∧ SUBSET (LIST_TO_SET fvs) (LIST_TO_SET (MAP Prod.fst subst)) →
         MAP (unconvert_t ∘ type_subst (alist_to_fmap subst)) ts =
         MAP (infer_type_subst (MAP (fun (x,y) => (x, unconvert_t y)) subst)) ts) := by
  have one (s : List (tvarN × typeSystem.t)) (l : List tvarN)
      (sub : SUBSET (LIST_TO_SET l) (LIST_TO_SET (MAP Prod.fst s))) (u : typeSystem.t) :
      check_freevars 0 l u → unconvert_t (type_subst (alist_to_fmap s) u) =
        infer_type_subst (MAP (fun (x,y) => (x, unconvert_t y)) s) u := by
    induction u using typeSystem.t.rec (motive_2 := fun ts =>
      EVERY (check_freevars 0 l) ts →
      (MAP (type_subst (alist_to_fmap s)) ts).map unconvert_t =
        infer_type_subst_list (MAP (fun (x,y) => (x, unconvert_t y)) s) ts) with
    | Tvar x =>
      intro hx
      rw [check_freevars] at hx
      have look (p : List (tvarN × typeSystem.t)) :
          ALOOKUP (MAP (fun (a,b) => (a,unconvert_t b)) p) x = (ALOOKUP p x).map unconvert_t := by
        induction p with
        | nil => rfl
        | cons a p ih =>
          obtain ⟨a,b⟩ := a
          by_cases e : a = x <;> simp [MAP,ALOOKUP,e] at ih ⊢ <;> assumption
      rw [typeSystem.type_subst, FLOOKUP, Aux.look_alist_to_fmap, infer_type_subst, look]
      cases e : ALOOKUP s x with
      | none => exact False.elim ((Aux.ALOOKUP_none_iff _ _).mp e (sub x hx))
      | some y => rfl
    | Tvar_db n => simp [check_freevars]
    | Tapp ts c ih =>
      intro h
      rw [check_freevars] at h
      rw [typeSystem.type_subst,unconvert_t,infer_type_subst,ih h]
    | nil => rfl
    | cons a ts ha ht h =>
      have eq := congr (congrArg List.cons (ha h.1)) (ht h.2)
      exact eq
  refine ⟨fun t s l h => one s l h.2 t h.1, ?_⟩
  rintro ts s l ⟨h,sub⟩
  exact List.map_congr_left (fun t ht => one s l sub t ((Aux.EVERY_iff _ _).mp h t ht))

/- HOL4: !fvs t fvs' name.
   check_freevars 0 fvs' t ∧
   set fvs' ⊆ set fvs
   ⇒
   env_rel
     <|v :=
        nsSing name
          (LENGTH fvs,
           type_subst
             (alist_to_fmap (ZIP (fvs,MAP Tvar_db (GENLIST (λx. x) (LENGTH fvs)))))
             t);
      c := nsEmpty;
      t := nsEmpty|>
    <|inf_v :=
        nsSing name
          (LENGTH (nub fvs'),
           infer_type_subst
             (ZIP (nub fvs', MAP Infer_Tvar_db (COUNT_LIST (LENGTH (nub fvs')))))
             t);
      inf_c := nsEmpty;
      inf_t := nsEmpty|> -/
set_option maxHeartbeats 1200000 in
theorem env_rel_binding :
    ∀ fvs t fvs' name,
       check_freevars 0 fvs' t ∧
       SUBSET (LIST_TO_SET fvs') (LIST_TO_SET fvs)
       →
       env_rel
         { v :=
            nsSing name
              (LENGTH fvs,
               type_subst
                 (alist_to_fmap (ZIP (fvs,MAP Tvar_db (GENLIST (fun x => x) (LENGTH fvs)))))
                 t),
           c := nsEmpty,
           t := nsEmpty }
        { inf_v :=
            nsSing name
              (LENGTH (nub fvs'),
               infer_type_subst
                 (ZIP (nub fvs', MAP Infer_Tvar_db (COUNT_LIST (LENGTH (nub fvs')))))
                 t),
          inf_c := nsEmpty,
          inf_t := nsEmpty } := by
  rintro l t f name ⟨ht,hl⟩
  let r := nub f
  let S (xs : List tvarN) := ZIP (xs,MAP Infer_Tvar_db (COUNT_LIST (LENGTH xs)))
  let T := ZIP (l,MAP Tvar_db (GENLIST (fun i => i) (LENGTH l)))
  let u := typeSystem.type_subst (alist_to_fmap T) t
  let w := infer_type_subst (S r) t
  have hr : SUBSET (LIST_TO_SET f) (LIST_TO_SET r) := by
    have h (xs : List tvarN) (x : tvarN) : x ∈ xs → x ∈ nub xs := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        rw [nub]
        split <;> simp_all <;> grind
    exact fun x => h f x
  have numberedT (xs : List tvarN) (x : tvarN) (n : Nat) :
      ALOOKUP (ZIP (xs,(COUNT_LIST xs.length).map (fun i => Tvar_db (n+i)))) x =
      (find_index x xs n).map Tvar_db := by
    induction xs generalizing n with
    | nil => simp [ALOOKUP,ZIP,COUNT_LIST,find_index]
    | cons y xs ih =>
      by_cases e : y = x
      · simp [COUNT_LIST, ZIP, ALOOKUP, Aux.find_index_cons, e]
      · simpa [COUNT_LIST, ZIP, ALOOKUP, Aux.find_index_cons, e, Function.comp_def,
          Nat.add_assoc, Nat.add_comm 1] using ih (n+1)
  have ok (z : typeSystem.t) : check_freevars 0 f z →
      check_freevars (LENGTH l) [] (typeSystem.type_subst (alist_to_fmap T) z) ∧
      unconvert_t (typeSystem.type_subst (alist_to_fmap T) z) = infer_type_subst (S l) z ∧
      check_t (LENGTH r) EMPTY (infer_type_subst (S r) z) := by
    induction z using typeSystem.t.rec (motive_2 := fun ts =>
      EVERY (check_freevars 0 f) ts →
      EVERY (check_freevars (LENGTH l) []) (MAP (typeSystem.type_subst (alist_to_fmap T)) ts) ∧
      (MAP (typeSystem.type_subst (alist_to_fmap T)) ts).map unconvert_t = infer_type_subst_list (S l) ts ∧
      ∀ x ∈ infer_type_subst_list (S r) ts, check_t (LENGTH r) EMPTY x) with
    | Tvar x =>
      intro hx
      rw [check_freevars] at hx
      obtain ⟨i,hi,bi,_⟩ := find_index_MEM l x 0 (hl x hx)
      obtain ⟨j,hj,bj,_⟩ := find_index_MEM r x 0 (hr x hx)
      have atT : ALOOKUP T x = some (Tvar_db i) := by
        simpa [T,MAP,LENGTH,Aux.GENLIST_eq,Aux.COUNT_LIST_eq,hi] using numberedT l x 0
      have atS (xs : List tvarN) : ALOOKUP (S xs) x = (find_index x xs 0).map Infer_Tvar_db := by
        simpa [S,MAP,LENGTH] using Aux.M8PartB.numbered xs x 0
      try simp only [Nat.zero_add] at bi bj
      rw [typeSystem.type_subst, FLOOKUP, Aux.look_alist_to_fmap, atT]
      simp [infer_type_subst,atS,hi,hj,check_freevars,check_t,unconvert_t,bi,bj]
    | Tvar_db => simp [check_freevars]
    | Tapp ts c ih =>
      intro h
      rw [check_freevars] at h
      obtain ⟨o,e,i⟩ := ih h
      rw [typeSystem.type_subst,check_freevars,unconvert_t,infer_type_subst,infer_type_subst,check_t]
      exact ⟨o,congrArg (fun ts => Infer_Tapp ts c) e,i⟩
    | nil => simp [MAP,EVERY,infer_type_subst_list]
    | cons a as ha hs h =>
      obtain ⟨oa,ea,ia⟩ := ha h.1
      obtain ⟨os,es,is⟩ := hs h.2
      simp only [MAP] at es os
      simp [MAP,EVERY,infer_type_subst_list,oa,ea,ia,es,os] <;> exact is
  obtain ⟨ou,eu,ow⟩ := ok t ht
  have approx (xs ys : List tvarN) (hx : SUBSET (LIST_TO_SET f) (LIST_TO_SET xs))
      (hy : SUBSET (LIST_TO_SET f) (LIST_TO_SET ys)) :
      tscheme_approx 0 FEMPTY (LENGTH xs,infer_type_subst (S xs) t)
        (LENGTH ys,infer_type_subst (S ys) t) := by
    let a : type_ident := ARB
    let g := fun i => match find_index (EL i ys) xs 0 with
      | none => Infer_Tapp [] a
      | some j => Infer_Tvar_db j
    refine ⟨GENLIST g (LENGTH ys),by simp [Aux.GENLIST_eq,LENGTH],?_,?_⟩
    · apply (Aux.EVERY_iff _ _).mpr
      intro z hz
      rw [Aux.GENLIST_eq] at hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      unfold g
      split
      · simp [check_t]
      · rename_i j hj
        simpa [check_t] using (find_index_LESS_LENGTH _ _ _ _ hj).2
    · intro s _
      apply congrArg (t_walkstar FEMPTY)
      simpa only [S,g,Aux.GENLIST_eq,List.map_map,Function.comp_def] using
        Aux.M8PartB.reindex a t xs ys f s hx hy ht
  have sound : tscheme_approx 0 FEMPTY (LENGTH r,w) (LENGTH l,unconvert_t u) := by
    unfold u
    rw [eu]
    exact approx r l hr hl
  have complete : tscheme_approx 0 FEMPTY (LENGTH l,unconvert_t u) (LENGTH r,w) := by
    unfold u
    rw [eu]
    exact approx l r hl hr
  have look {α : Type} (z : α) (x : «namespace».id modN varN) (y : α) :
      nsLookup (nsSing name z) x = some y ↔ x = .Short name ∧ z = y := by
    cases x with
    | Long => simp [nsLookup,nsSing,ALOOKUP]
    | Short a => by_cases h : name = a <;> simp [nsLookup,nsSing,ALOOKUP,h,Ne.symm,eq_comm] <;> grind
  have mods (path : List modN) : nsLookupMod (nsSing name (LENGTH r,w)) path = none ↔
      nsLookupMod (nsSing name (LENGTH l,u)) path = none := by
    cases path <;> simp [nsLookupMod,nsSing,ALOOKUP]
  refine ⟨⟨?_,env_rel_empty.1.2⟩,⟨?_,env_rel_empty.2.1.2⟩,mods,
    ⟨rfl,rfl,⟨mods,fun _ _ => by simp [nsLookup,nsSing,ALOOKUP]⟩,?_⟩,⟨rfl,rfl,⟨mods,fun _ _ => by simp [nsLookup,nsSing,ALOOKUP]⟩,?_⟩⟩
  · intro x y h
    obtain ⟨_,rfl⟩ := (look _ _ _).mp h
    exact ow
  · intro x y h
    obtain ⟨_,rfl⟩ := (look _ _ _).mp h
    exact ou
  · intro x y h
    obtain ⟨rfl,rfl⟩ := (look _ _ _).mp h
    refine ⟨LENGTH l,u,ou,?_,sound⟩
    simp only [lookup_var,envRel.lookup_varE_empty]
    exact (look _ _ _).mpr ⟨rfl,rfl⟩
  · intro x n z h
    simp only [lookup_var,envRel.lookup_varE_empty] at h
    obtain ⟨rfl,he⟩ := (look _ _ _).mp h
    cases he
    exact ⟨⟨_,ou⟩,_,_,(look _ _ _).mpr ⟨rfl,rfl⟩,complete⟩


/- HOL4: env_rel_complete FEMPTY ienv tenv Empty ⇒
  env_rel_complete FEMPTY ienv tenv (bind_tvar tvs Empty) -/
theorem env_rel_complete_bind (ienv : inf_env) (tenv : type_env) (tvs : Nat) :
    env_rel_complete FEMPTY ienv tenv .Empty →
      env_rel_complete FEMPTY ienv tenv (bind_tvar tvs .Empty) := by
  rintro ⟨ht,hc,hm,hv⟩
  refine ⟨ht,hc,hm,?_⟩
  intro x tvs' t hx
  rw [inferSound.lookup_var_empty] at hx
  obtain ⟨hf,k',t',hl,ha⟩ := hv x tvs' t hx
  exact ⟨hf,k',t',hl,envRel.tscheme_approx_weakening _ _ _ _ _ _
    ⟨ha, inferProps.t_wfs_FEMPTY, fun _ h => ⟨h,rfl⟩, Nat.zero_le _⟩⟩

/- HOL4: !loc ienv p e st st' t t' new_bindings s.
  ALL_DISTINCT (MAP FST new_bindings) ∧
  env_rel_sound FEMPTY ienv tenv Empty ∧
  ienv_ok {} ienv ∧
  start_type_id ≤ ss.next_id ∧
  inf_set_tids_ienv (count ss.next_id) ienv ∧
  infer_e loc ienv e (init_infer_state ss) = (M_success t, st) ∧
  infer_p loc ienv p st = (M_success (t', new_bindings), st') ∧
  t_unify st'.subst t t' = SOME s ∧
  type_pe_determ_canon ss.next_id tenv Empty p e
  ⇒
  EVERY (\(n, t). check_t 0 {} (t_walkstar s t)) new_bindings -/
open type_eDeterm typeSoundInvariants in
set_option maxHeartbeats 2000000 in
theorem type_pe_determ_canon_infer_e (tenv : type_env) (ss : infer_st) :
    ∀ loc ienv p e st st' t t' new_bindings s,
      ALL_DISTINCT (MAP Prod.fst new_bindings) ∧
      env_rel_sound FEMPTY ienv tenv .Empty ∧
      ienv_ok EMPTY ienv ∧
      start_type_id ≤ ss.next_id ∧
      inf_set_tids_ienv (count ss.next_id) ienv ∧
      infer_e loc ienv e (init_infer_state ss) = (M_success t, st) ∧
      infer_p loc ienv p st = (M_success (t', new_bindings), st') ∧
      t_unify st'.subst t t' = some s ∧
      type_pe_determ_canon ss.next_id tenv .Empty p e
      →
      EVERY (fun (n, t) => check_t 0 EMPTY (t_walkstar s t)) new_bindings := by
  rintro loc ie p e st u a b bs s ⟨_,rel,ok,hn,ht,he,hp,hu,det⟩
  have zero : count (init_infer_state ss).next_uvar = EMPTY := by funext x; simp [init_infer_state,count,EMPTY]
  obtain ⟨wi,ci⟩ := init_infer_state_wfs ss
  have oi : ienv_ok (count (init_infer_state ss).next_uvar) ie := zero ▸ ok
  have we := infer_e_wfs.1 _ _ _ _ _ _ ⟨he,wi⟩
  have wp := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨we,hp⟩
  have ws := t_unify_wfs _ _ _ _ ⟨wp,hu⟩
  have ce := infer_e_check_s.1 _ _ _ _ _ _ 0 ⟨he,wi,oi,zero ▸ ci⟩
  have cp := infer_p_check_s.1 _ _ _ _ _ _ _ 0 ⟨hp,we,ok.2.1,ok.2.2,ce⟩
  have mono := infer_p_next_uvar_mono.1 _ _ _ _ _ _ _ hp
  have ca := infer_e_check_t.1 _ _ _ _ _ _ ⟨he,oi.1⟩
  obtain ⟨cbs,cb⟩ := infer_p_check_t.1 _ _ _ _ _ _ _ hp
  have cs := t_unify_check_s _ _ _ _ _ _ ⟨hu,wp,cp,check_t_more4.1 _ _ _ ca _ mono,cb⟩
  obtain ⟨pcs,hpcs⟩ := infer_p_constraints.1 _ _ _ _ _ _ _ hp
  have prim := start_type_id_prim_tids_count _ hn
  obtain ⟨ta,te⟩ := (infer_e_inf_set_tids _).1 _ _ _ _ _ _ he ⟨prim,ht,inf_set_tids_subst_FEMPTY _,wi⟩
  obtain ⟨tb,tbs,tp⟩ := (infer_p_inf_set_tids _).1 _ _ _ _ _ _ _ hp ⟨prim,ht,te,we⟩
  have ts := (t_unify_set_tids _).1 _ _ _ wp _ ⟨tp,ta,tb,hu⟩
  have fill (tc : type_ident) (lt : tc < ss.next_id) : ∃ z, t_wfs z ∧
      (∀ x, x < u.next_uvar → ¬ FDOM s x → t_walkstar z (Infer_Tuvar x) = Infer_Tapp [] tc) ∧
      (∀ t, t_walkstar z t = t_walkstar z (t_walkstar s t)) ∧
      type_p 0 tenv p (convert_t (t_walkstar z b)) (convert_env z bs) ∧
      type_e tenv Empty e (convert_t (t_walkstar z b)) ∧
      EVERY (fun x => set_tids_subset (count ss.next_id) x.2) (convert_env z bs) ∧
      ∀ v, check_t 0 (count u.next_uvar) v → check_t 0 EMPTY (t_walkstar z v) := by
    obtain ⟨xs,z,hx,wz,hlook⟩ := Aux.M3PartB.fillFree s ws tc (fun _ => Infer_Tapp [] tc) (fun _ => Or.inl rfl) u.next_uvar
    have comp := Aux.M3PartB.fillCompletion hx wz hlook cs (by simp [check_t])
    have pc : sub_completion 0 u.next_uvar u.subst ((a,b)::xs) z := ⟨⟨s,hu,hx⟩,comp.2⟩
    have ec : sub_completion 0 st.next_uvar st.subst (pcs ++ (a,b)::xs) z :=
      ⟨Aux.M3PartB.appendConstraints _ _ hpcs pc.1,fun n hn => pc.2.1 n (Nat.lt_of_lt_of_le hn mono),pc.2.2⟩
    refine ⟨z,wz,?_,?_,infer_eSound.infer_p_sound.1 _ _ _ _ _ _ _ _ _ _ _
      ⟨hp,we,rel.2.1 ▸ ok.2.1,rel.2.1,rel.1,rel.1 ▸ ok.2.2,pc⟩,?_,?_,?_⟩
    · intro x hlt hn
      have hm : s.look x = none := by
        cases h : s.look x with
        | none => rfl
        | some t => exact False.elim (hn ((Aux.FDOM_iff ..).mpr ⟨t,h⟩))
      rw [t_walkstar_eqn z wz,t_walk_eqn.1,t_vwalk_eqn z wz]
      simp [FLOOKUP,hlook,hm,hlt,MAP]
    · intro t
      exact pure_add_constraints_append2 _ _ _ _ _ ⟨ws,hx,(t_walkstar_idempotent _ ws _).symm⟩
    · rw [← pure_add_constraints_append2 s xs z a b ⟨ws,hx,t_unify_apply _ _ _ _ ⟨wp,hu⟩⟩]
      exact infer_eSound.infer_e_sound.1 _ _ _ _ _ _ _ _ _ _
        ⟨he,oi,env_rel_sound_weaken _ _ _ _ ⟨rel,wz⟩,wi,ec⟩
    · have tz : inf_set_tids_subst (count ss.next_id) z := by
        rintro _ ⟨i,hi,rfl⟩
        unfold FAPPLY
        rw [hlook]
        cases h : s.look i with
        | some v => exact ts v ⟨i,by simp [FDOM,h],by simp [FAPPLY,h]⟩
        | none =>
          by_cases l : i < u.next_uvar
          · simp [l,inf_set_tids_subset,inf_set_tids,SUBSET,INSERT,BIGUNION,LIST_TO_SET,count,lt]
          · simp [FDOM,hlook,h,l] at hi
      apply (Aux.EVERY_iff ..).mpr
      intro y hy
      obtain ⟨⟨n,v⟩,hv,rfl⟩ := List.mem_map.mp hy
      change set_tids_subset _ (convert_t (t_walkstar z v))
      have cv : check_t 0 (count u.next_uvar) v := (Aux.EVERY_iff ..).mp cbs (n,v) hv
      have chk := check_t_walkstar.1 v 0 z ⟨wz,Aux.M3PartB.checkMono (Nat.le_refl _) comp.2.1 _ cv,comp.2.2⟩
      unfold set_tids_subset
      rw [← inf_set_tids_unconvert, check_t_empty_unconvert_convert_id _ _ chk]
      exact t_walkstar_set_tids _ _ _ _ ⟨wz,tz,(Aux.EVERY_iff ..).mp tbs (n,v) hv,rfl⟩
    · intro v hv
      exact check_t_walkstar.1 v 0 z ⟨wz,Aux.M3PartB.checkMono (Nat.le_refl _) comp.2.1 _ hv,comp.2.2⟩
  obtain ⟨z,wz,ground,absorb,pt,et,ids,closed⟩ := fill 0 (Nat.lt_of_lt_of_le (by decide : 0 < 15) hn)
  obtain ⟨z',wz',ground',absorb',pt',et',ids',closed'⟩ := fill 1 (Nat.lt_of_lt_of_le (by decide : 1 < 15) hn)
  have henv := det _ _ _ _ ⟨pt,et,ids,pt',et',ids'⟩
  apply (Aux.EVERY_iff ..).mpr
  rintro ⟨x,v⟩ hv
  change check_t 0 EMPTY (t_walkstar s v)
  apply Classical.byContradiction
  intro bad
  have cv : check_t 0 (count u.next_uvar) v := (Aux.EVERY_iff ..).mp cbs (x,v) hv
  have cv' := t_walkstar_check s v 0 (count u.next_uvar) ⟨ws,check_s_more5 _ _ _ _ ⟨cs,fun _ h => Or.inl h⟩,
    Aux.M3PartB.checkMono (Nat.le_refl _) (fun _ h => Or.inl h) _ cv⟩
  obtain ⟨j,hj,hvar⟩ := (t_vars_check_t _).1 _ ⟨bad,cv'⟩
  have miss := t_walkstar_vars_notin s ws v j hvar
  have diff : t_walkstar z (Infer_Tuvar j) ≠ t_walkstar z' (Infer_Tuvar j) := by
    rw [ground _ hj miss,ground' _ hj miss]; simp
  apply (t_walkstar_diff _ _ _ ⟨wz,wz',diff⟩).1 _ hvar
  rw [← absorb,← absorb']
  have heq := congrArg Prod.snd ((List.map_inj_left.mp henv) (x,v) hv)
  exact infer_eComplete.convert_bi_remove ⟨heq,closed _ cv,closed' _ cv⟩

/- HOL4: !f. x = y ==> f x = f y -/
theorem ap_lemma {α β : Type} (x y : α) :
    ∀ f : α → β, x = y → f x = f y := by
  intro f h
  simpa [h]

/- HOL4: inf_set_tids_ienv (count n) ienv2
    /\ inf_set_tids_ienv (count m) ienv
    /\ m <= n
    ==> inf_set_tids_ienv (count n) (extend_dec_ienv ienv2 ienv) -/
theorem inf_set_tids_extend_dec_ienv (m n : Nat) (ienv ienv2 : inf_env) :
    inf_set_tids_ienv (count n) ienv2
        ∧ inf_set_tids_ienv (count m) ienv
        ∧ m ≤ n
        → inf_set_tids_ienv (count n) (extend_dec_ienv ienv2 ienv) := by
  rintro ⟨ha,hb,h⟩
  exact inf_set_tids_ienv_extend_dec_ienv _ _ _ ⟨ha,Aux.M8PartB.widenTids h ienv hb⟩

/- HOL4: (!ienv d n tenv ids tenv' st1.
   type_d_canon n tenv d ids tenv' ∧
   env_rel tenv ienv ∧
   inf_set_tids_ienv (count n) ienv ∧
   st1.next_id = n ∧ start_type_id ≤ n
   ⇒
   ?ienv' st2.
     env_rel tenv' ienv' ∧
     st2.next_id = st1.next_id + ids ∧
     infer_d ienv d st1 = (M_success ienv', st2)) ∧
  (!ienv ds n tenv ids tenv' st1.
   type_ds_canon n tenv ds ids tenv' ∧
   env_rel tenv ienv ∧
   inf_set_tids_ienv (count n) ienv ∧
   st1.next_id = n ∧ start_type_id ≤ n
   ⇒
   ?ienv' st2.
     env_rel tenv' ienv' ∧
     st2.next_id = st1.next_id + ids ∧
     infer_ds ienv ds st1 = (M_success ienv', st2)) -/
end inferComplete

namespace Aux.M8PartB
open HOL misc ast «namespace» semanticPrimitives typeSystem infer_t infer inferProps envRel
open type_dCanon infer_eComplete infer_eSound unify ml_monadBase typeSysProps
open type_eDeterm typeSoundInvariants
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open inferComplete

abbrev outEnv (n : Nat) (bs : List (varN × typeSystem.t)) : type_env :=
  ⟨alist_to_ns (tenv_add_tvs n bs),nsEmpty,nsEmpty⟩

def insts (k l : Nat) (xs ys : List (varN × typeSystem.t)) :=
  EVERY2 tscheme_inst (MAP Prod.snd (tenv_add_tvs k xs)) (MAP Prod.snd (tenv_add_tvs l ys))

theorem instLook {k l xs ys} (keys : MAP Prod.fst xs = MAP Prod.fst ys)
    (ins : insts k l xs ys) (x : «namespace».id modN varN) (a : Nat × typeSystem.t)
    (h : nsLookup (outEnv k xs).v x = some a) :
    ∃ b, nsLookup (outEnv l ys).v x = some b ∧ tscheme_inst a b := by
  cases x with
  | Long => contradiction
  | Short x =>
    induction xs generalizing ys with
    | nil => contradiction
    | cons p ps ih =>
      rcases p with ⟨n,t⟩
      rcases ys with _|⟨⟨m,u⟩,ys⟩ <;> simp [MAP] at keys
      obtain ⟨rfl,keys⟩ := keys
      simp only [insts,EVERY2,MAP,tenv_add_tvs,List.map_cons,LIST_REL] at ins
      by_cases he : n = x
      · simp [outEnv,tenv_add_tvs,alist_to_ns,nsLookup,ALOOKUP,he,MAP] at h ⊢
        subst a
        exact ins.1
      · have ht := ih keys ins.2 (by simpa [outEnv,tenv_add_tvs,alist_to_ns,nsLookup,ALOOKUP,he,MAP] using h)
        simpa [outEnv,tenv_add_tvs,alist_to_ns,nsLookup,ALOOKUP,he,MAP] using ht

theorem transfer {k l xs ys i} (keys : MAP Prod.fst xs = MAP Prod.fst ys)
    (f : insts k l xs ys) (g : insts l k ys xs)
    (ok : tenv_ok (outEnv k xs)) (r : env_rel (outEnv l ys) i) : env_rel (outEnv k xs) i := by
  obtain ⟨oi,_,_,⟨ht,hc,hm,hs⟩,_,_,_,hcpl⟩ := r
  have mods : env_rel_mods i (outEnv k xs) := by
    refine ⟨fun p => ?_,fun n x => ?_⟩
    · rw [hm.1]
      cases p <;> simp [outEnv,alist_to_ns,nsLookupMod,ALOOKUP]
    · rw [hm.2]
      rfl
  refine ⟨oi,ok,mods.1,⟨ht,hc,mods,?_⟩,ht,hc,mods,?_⟩
  · rintro x ⟨m,t⟩ hx
    obtain ⟨n,u,_,hl,ap⟩ := hs x _ hx
    simp only [lookup_var,lookup_varE_empty] at hl ⊢
    obtain ⟨⟨j,w⟩,he,hi⟩ := instLook keys.symm g _ _ hl
    exact ⟨j,w,ok.1 _ _ he,he,tscheme_approx_trans _ _ _ _ _ _ _ _ ⟨ap,tscheme_inst_to_approx _ _ _ _ hi⟩⟩
  · intro x n t hx
    simp only [lookup_var,lookup_varE_empty] at hx
    obtain ⟨⟨j,w⟩,he,hi⟩ := instLook keys f _ _ hx
    obtain ⟨_,m,u,hl,ap⟩ := hcpl x j w (by simpa only [lookup_var,lookup_varE_empty] using he)
    exact ⟨⟨n,ok.1 _ _ hx⟩,m,u,hl,tscheme_approx_trans _ _ _ _ _ _ _ _
      ⟨tscheme_inst_to_approx _ _ _ _ hi,ap⟩⟩

theorem outBounds {n i k bs} (e : outEnv k bs = ienv_to_tenv i) (ok : ienv_ok EMPTY i)
    (ti : inf_set_tids_ienv (count n) i) (dist : ALL_DISTINCT (MAP Prod.fst bs)) :
    EVERY (fun x => set_tids_subset (count n) x.2) bs := by
  have look : ∀ (ls : List (varN × typeSystem.t)) x t,
      ALL_DISTINCT (MAP Prod.fst ls) → (x,t) ∈ ls →
      nsLookup (outEnv k ls).v (Short x) = some (k,t) := by
    intro ls x t
    induction ls with
    | nil => simp
    | cons a ls ih =>
      rcases a with ⟨a,b⟩
      simp only [MAP,List.map_cons,ALL_DISTINCT,List.mem_cons]
      rintro ⟨ha,h⟩ (eq|mem)
      · cases eq
        simp [outEnv,tenv_add_tvs,MAP,nsLookup,alist_to_ns,ALOOKUP]
      · have ne : a ≠ x := by rintro rfl; exact ha (List.mem_map.mpr ⟨_,mem,rfl⟩)
        simpa [outEnv,tenv_add_tvs,MAP,nsLookup,alist_to_ns,ALOOKUP,ne] using ih h mem
  apply (Aux.EVERY_iff ..).mpr
  rintro ⟨x,t⟩ mem
  have h := look _ _ _ dist mem
  rw [e,ienv_to_tenv,namespaceProps.nsLookup_nsMap] at h
  cases hl : nsLookup i.inf_v (Short x) with
  | none => rw [hl] at h; contradiction
  | some v =>
    rcases v with ⟨j,v⟩
    rw [hl] at h
    cases h
    have hv : check_t k EMPTY v := ok.1 _ _ hl
    change SUBSET (set_tids (convert_t v)) _
    rw [← inf_set_tids_unconvert,check_t_empty_unconvert_convert_id _ _ hv]
    exact ti.2.2 _ _ hl

theorem canonRel {ie te d n out ids st}
    (ty : type_d_canon n te d ids out) (rel : env_rel te ie)
    (ti : inf_set_tids_ienv (count n) ie) (hn : st.next_id = n) (lo : start_type_id ≤ n)
    {i u} (ev : infer_d ie d st = (M_success i,u)) (endId : u.next_id = n + ids)
    (fr : dopen_free_dec d)
    (cmp : ∀ t, type_d True te d (inferSound.set_ids st.next_id u.next_id) t →
      env_rel t i → (t = ienv_to_tenv i) → inf_set_tids_ienv (count (n+ids)) i → tenv_ok out → env_rel out i) :
    env_rel out i := by
  subst n
  have ok := (inferSound.infer_d_sound.1 _ _ _ _ _ _ ⟨ev,rel,lo⟩).choose_spec.2.1
  apply cmp _ (inferSound.infer_d_sound_no_open.1 _ _ _ _ _ _ ⟨ev,rel,lo,fr⟩)
    (env_rel_ienv_to_tenv _ ok) rfl _ (type_d_canon_tenv_ok.1 _ _ _ _ _ ty rel.2.1)
  rw [← endId]
  exact infer_d_inf_set_tids.1 _ _ _ _ _ ⟨ev,lo,ti⟩

theorem runLet {n te ie p e k t bs} (loc : locs) (st : infer_st)
    (rel : env_rel te ie) (ti : inf_set_tids_ienv (count n) ie) (hn : st.next_id = n)
    (lo : start_type_id ≤ n) (hd : ALL_DISTINCT (pat_bindings p))
    (hp : type_p k te p t bs) (he : type_e te (bind_tvar k .Empty) e t)
    (guard : is_value e ∨ type_pe_determ_canon n te .Empty p e) :
    ∃ i u, u.next_id = n ∧ infer_d ie (Dlet loc p e) st = (M_success i,u) := by
  subst n
  let l : loc_err_info := ⟨some loc,ie.inf_t⟩
  obtain ⟨a,b,xs,m,u,s,cs,z,ea,eb,hu,_,_,_,_,_,_,eq⟩ :=
    infer_pe_complete _ _ _ _ _ _ _ l st
      ⟨rel.1,inferComplete.env_rel_complete_bind _ _ k rel.2.2.2.2,hd,hp,he⟩
  have distinct : ALL_DISTINCT (MAP Prod.fst xs) := by
    rw [← type_p_pat_bindings.1 _ _ _ _ _ hp,← eq] at hd
    simpa [convert_env,MAP,Function.comp_def] using hd
  have id : u.next_id = st.next_id :=
    ((infer_e_next_id_const.1 _ _ _ _ _ _ ea).trans (infer_p_next_id_const.1 _ _ _ _ _ _ _ eb)).symm
  have safe : (generalise_list 0 0 FEMPTY (MAP (t_walkstar s) (MAP Prod.snd xs))).1 = 0 ∨ is_value e := by
    rcases guard with h|h
    · exact .inr h
    have c := type_pe_determ_canon_infer_e te st _ _ _ _ _ _ _ _ _ _
      ⟨distinct,rel.2.2.2.1,rel.1,lo,ti,ea,eb,hu,h⟩
    left
    rw [generalise_no_uvars.2 _ _ _ _ 0]
    apply (Aux.EVERY_iff ..).mpr
    intro v hv
    obtain ⟨u,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨⟨x,w⟩,hw,rfl⟩ := List.mem_map.mp hm
    exact (Aux.EVERY_iff ..).mp c (x,w) hw
  rw [infer_d]
  simp only [infer.instMonadAction,bind,pure,inferProps.st_ex_bind_success,inferProps.st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and]
  refine ⟨_,{u with subst := s},id,(),_,rfl,_,_,⟨rfl,rfl⟩,_,_,ea,_,_,_,eb,(),_,⟨rfl,distinct⟩,(),_,⟨s,hu,rfl⟩,
    _,_,⟨rfl,rfl⟩,(),_,⟨safe,rfl⟩,rfl,rfl⟩

theorem runRec {te ie fs k bs} (loc : locs) (st : infer_st)
    (rel : env_rel te ie)
    (hf : type_funs te (bind_var_list 0 bs (bind_tvar k .Empty)) fs bs) :
    ∃ i u, u.next_id = st.next_id ∧ infer_d ie (Dletrec loc fs) st = (M_success i,u) := by
  let l : loc_err_info := ⟨some loc,ie.inf_t⟩
  obtain ⟨ts,m,u,cs,s,ev,h1,h2,pc,_⟩ :=
    type_eDeterm.infer_funs_complete _ _ _ _ _ l st ⟨rel.1,rel.2.1,rel.2.2.2.2,hf⟩
  have id := infer_e_next_id_const.2.2.2 _ _ _ _ _ _ ev
  have len := infer_funs_length _ _ _ _ _ _ ev
  rw [infer_d]
  simp only [infer.instMonadAction,bind,pure,inferProps.st_ex_bind_success,inferProps.st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and]
  refine ⟨_,u,(id.trans h2).symm,(),_,⟨rfl,type_funs_distinct _ _ _ _ hf⟩,(),_,rfl,
    _,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ts,m,?_,(),u,⟨?_,h1,h2,pc⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩
  · simpa only [init_infer_state_next_uvar,Nat.zero_add] using ev
  · simpa [MAP,LENGTH,Aux.COUNT_LIST_eq] using len


def CompleteD (n : Nat) (te : type_env) (d : dec) (ids : Nat) (out : type_env) :=
  ∀ (ie : inf_env) (st : infer_st), env_rel te ie → inf_set_tids_ienv (count n) ie →
    st.next_id = n → start_type_id ≤ n →
    ∃ i u, env_rel out i ∧ u.next_id = n + ids ∧ infer_d ie d st = (M_success i,u)

def CompleteDs (n : Nat) (te : type_env) (d : List dec) (ids : Nat) (out : type_env) :=
  ∀ (ie : inf_env) (st : infer_st), env_rel te ie → inf_set_tids_ienv (count n) ie →
    st.next_id = n → start_type_id ≤ n →
    ∃ i u, env_rel out i ∧ u.next_id = n + ids ∧ infer_ds ie d st = (M_success i,u)

theorem nilComplete {n te} :
    CompleteDs n te [] 0 ⟨nsEmpty,nsEmpty,nsEmpty⟩ := by
  intro ie st rel ti hn lo
  refine ⟨_,st,env_rel_empty,hn,?_⟩
  rw [infer_ds]
  rfl

theorem consComplete {n te d ds a b v w}
    (ih : CompleteD n te d a v) (jt : CompleteDs (n+a) (extend_dec_tenv v te) ds b w) :
    CompleteDs n te (d::ds) (a+b) (extend_dec_tenv w v) := by
  intro ie st rel ti hn lo
  subst n
  obtain ⟨i,u,hr,id,ev⟩ := ih ie st rel ti rfl lo
  have it := infer_d_inf_set_tids.1 _ _ _ _ _ ⟨ev,lo,ti⟩
  rw [id] at it
  obtain ⟨j,z,hj,iz,ez⟩ := jt _ u (env_rel_extend _ _ _ _ ⟨hr,rel⟩)
    (inf_set_tids_extend_dec_ienv _ _ _ _ ⟨it,ti,Nat.le_add_right _ _⟩) id
    (Nat.le_trans lo (Nat.le_add_right _ _))
  refine ⟨_,z,env_rel_extend _ _ _ _ ⟨hj,hr⟩,iz.trans (Nat.add_assoc ..),?_⟩
  rw [infer_ds]
  simp only [infer.instMonadAction,bind,pure,inferProps.st_ex_bind_success,inferProps.st_ex_return_success]
  exact ⟨i,u,ev,j,z,ez,rfl,rfl⟩

theorem finishCanon {n te d ids out} (h : type_d_canon n te d ids out) :
    CompleteD n te d ids out := by
  apply type_d_canon.rec (motive_1 := fun n te d ids out _ => CompleteD n te d ids out)
    (motive_2 := fun n te d ids out _ => CompleteDs n te d ids out) _ _ _ _ _ _ _ _ _ _ _ h
  all_goals intros
  · rename_i n k te p e t bs loc val dist hp he principal
    intro ie st rel ti hn lo
    obtain ⟨i,u,id,ev⟩ := runLet loc st rel ti hn lo dist hp he (.inl val)
    refine ⟨i,u,?_,id,ev⟩
    apply canonRel (.dlet_poly val dist hp he principal) rel ti hn lo ev id (by simp [dopen_free_dec])
    intro t' h' hr eq hi ok
    generalize inferSound.set_ids _ _ = tids at h'
    cases h' with
    | dlet_mono neg => exact ((neg trivial).1 val).elim
    | dlet_poly _ _ hp' he' pr =>
      have keys := (type_p_pat_bindings.1 _ _ _ _ _ hp).trans (type_p_pat_bindings.1 _ _ _ _ _ hp').symm
      have bounds := outBounds eq hr.1 hi (by rw [type_p_pat_bindings.1 _ _ _ _ _ hp']; exact dist)
      exact transfer keys (pr trivial _ _ _ ⟨hp,he⟩) (principal _ _ _ ⟨hp',he',bounds⟩) ok hr
  · rename_i n te p e t bs loc mono dist hp he
    intro ie st rel ti hn lo
    obtain ⟨i,u,id,ev⟩ := runLet loc st rel ti hn lo dist hp he (.inr mono.2)
    refine ⟨i,u,?_,id,ev⟩
    apply canonRel (.dlet_mono mono dist hp he) rel ti hn lo ev id (by simp [dopen_free_dec])
    intro t' h' hr eq hi ok
    generalize inferSound.set_ids _ _ = tids at h'
    cases h' with
    | dlet_poly val => exact (mono.1 val).elim
    | dlet_mono neg _ hp' he' =>
      have same := (neg trivial).2 _ _ _ _ ⟨hp',he',hp,he⟩
      rw [same] at hr
      exact hr
  · rename_i n te fs bs k loc hf principal
    intro ie st rel ti hn lo
    obtain ⟨i,u,id,ev⟩ := runRec loc st rel hf
    refine ⟨i,u,?_,id.trans hn,ev⟩
    apply canonRel (.dletrec hf principal) rel ti hn lo ev (id.trans hn) (by simp [dopen_free_dec])
    intro t' h' hr eq hi ok
    generalize inferSound.set_ids _ _ = tids at h'
    cases h' with
    | dletrec hf' pr =>
      have keys := (type_funs_MAP_FST _ _ _ _ hf).symm.trans (type_funs_MAP_FST _ _ _ _ hf')
      have bounds := outBounds eq hr.1 hi (by rw [← type_funs_MAP_FST _ _ _ _ hf']; exact type_funs_distinct _ _ _ _ hf)
      exact transfer keys (pr trivial _ _ hf) (principal _ _ hf' bounds) ok hr
  · rename_i n te defs ids tt loc fresh eq valid ttdef
    intro ie st rel ti hn lo
    have ok := type_d_canon_tenv_ok.1 _ _ _ _ _ (.dtype (locs := loc) fresh eq valid ttdef) rel.2.1
    refine ⟨_,{st with next_id := n+LENGTH defs},env_rel_tenv_to_ienv _ ok,rfl,?_⟩
    rw [infer_d]
    simp only [infer.instMonadAction,bind,pure,inferProps.st_ex_bind_success,inferProps.st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and]
    have gen : GENLIST (fun x => st.next_id + x) defs.length = ids := by
      rw [eq,hn]
      exact congrArg (fun f => GENLIST f defs.length) (funext fun x => Nat.add_comm _ _)
    rw [rel.2.2.2.1.1,gen,ttdef]
    exact ⟨_,_,⟨rfl,rfl⟩,(),_,⟨rfl,by rw [ttdef] at valid; exact valid⟩,by simp [tenv_to_ienv,nsMap,nsEmpty,MAP],by rw [hn]⟩
  · rename_i n te tvs tn t loc free names dist
    intro ie st rel ti hn lo
    have ok := type_d_canon_tenv_ok.1 _ _ _ _ _ (.dtabbrev (n := n) (tn := tn) (locs := loc) free names dist) rel.2.1
    refine ⟨_,st,env_rel_tenv_to_ienv _ ok,hn,?_⟩
    rw [infer_d,rel.2.2.2.1.1]
    simp only [infer.instMonadAction,bind,pure,inferProps.st_ex_bind_success,inferProps.st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and]
    exact ⟨(),_,⟨rfl,dist⟩,_,_,⟨rfl,rfl,free,names⟩,by simp [tenv_to_ienv,nsMap,nsEmpty,MAP],rfl⟩
  · rename_i n te cn ts loc free names
    intro ie st rel ti hn lo
    have ok := type_d_canon_tenv_ok.1 _ _ _ _ _ (.dexn (n := n) (cn := cn) (locs := loc) free names) rel.2.1
    refine ⟨_,st,env_rel_tenv_to_ienv _ ok,hn,?_⟩
    rw [infer_d,rel.2.2.2.1.1]
    simp only [infer.instMonadAction,bind,pure,inferProps.st_ex_bind_success,inferProps.st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and]
    exact ⟨_,_,⟨rfl,rfl,free,names⟩,by simp [tenv_to_ienv,nsMap,nsEmpty,MAP],rfl⟩
  · rename_i n te loc path opened op
    intro ie st rel ti hn lo
    obtain ⟨i,hi⟩ := env_rel_open_ienv_exists _ _ _ _ ⟨rel,op⟩
    refine ⟨i,st,env_rel_open _ _ _ _ _ ⟨rel,op,hi⟩,hn,?_⟩
    rw [infer_d,infer_open,hi]
    rfl
  · rename_i n te mn ds ids out ty ih
    intro ie st rel ti hn lo
    obtain ⟨i,u,hr,id,ev⟩ := ih ie st rel ti hn lo
    refine ⟨_,u,env_rel_lift _ _ _ hr,id,?_⟩
    rw [infer_d]
    simp only [infer.instMonadAction,bind,pure,inferProps.st_ex_bind_success,inferProps.st_ex_return_success]
    exact ⟨i,u,ev,rfl,rfl⟩
  · rename_i n te lds ds v w a b h1 h2 ih jt
    intro ie st rel ti hn lo
    subst n
    obtain ⟨i,u,hr,id,ev⟩ := ih ie st rel ti rfl lo
    have it := infer_d_inf_set_tids.2 _ _ _ _ _ ⟨ev,lo,ti⟩
    rw [id] at it
    obtain ⟨j,z,hj,iz,ez⟩ := jt _ u (env_rel_extend _ _ _ _ ⟨hr,rel⟩)
      (inf_set_tids_extend_dec_ienv _ _ _ _ ⟨it,ti,Nat.le_add_right _ _⟩) id
      (Nat.le_trans lo (Nat.le_add_right _ _))
    refine ⟨_,z,hj,iz.trans (Nat.add_assoc ..),?_⟩
    rw [infer_d]
    simp only [infer.instMonadAction,bind,inferProps.st_ex_bind_success]
    exact ⟨i,u,ev,ez⟩
  · exact nilComplete
  · rename_i ih jt
    exact consComplete ih jt

theorem finishList {n te ds ids out} (h : type_ds_canon n te ds ids out) :
    CompleteDs n te ds ids out := by
  induction ds generalizing n te ids out with
  | nil => cases h; exact nilComplete
  | cons d ds ih =>
    cases h with
    | cons hd ht => exact consComplete (finishCanon hd) (ih ht)

end Aux.M8PartB

namespace inferComplete
open HOL misc ast «namespace» semanticPrimitives typeSystem infer_t infer inferProps envRel
open type_dCanon infer_eComplete infer_eSound unify ml_monadBase typeSysProps

theorem infer_d_complete_canon :
    (∀ ienv d n tenv ids tenv', ∀ st1 : infer_st,
       type_d_canon n tenv d ids tenv' ∧
       env_rel tenv ienv ∧
       inf_set_tids_ienv (count n) ienv ∧
       st1.next_id = n ∧ start_type_id ≤ n
       →
       ∃ ienv', ∃ st2 : infer_st,
         env_rel tenv' ienv' ∧
         st2.next_id = st1.next_id + ids ∧
         infer_d ienv d st1 = (M_success ienv', st2)) ∧
      (∀ ienv ds n tenv ids tenv', ∀ st1 : infer_st,
       type_ds_canon n tenv ds ids tenv' ∧
       env_rel tenv ienv ∧
       inf_set_tids_ienv (count n) ienv ∧
       st1.next_id = n ∧ start_type_id ≤ n
       →
       ∃ ienv', ∃ st2 : infer_st,
         env_rel tenv' ienv' ∧
         st2.next_id = st1.next_id + ids ∧
         infer_ds ienv ds st1 = (M_success ienv', st2)) := by
  constructor
  · rintro ie d n te ids out st ⟨ty,rel,ti,hn,lo⟩
    subst n
    exact Aux.M8PartB.finishCanon ty ie st rel ti rfl lo
  · rintro ie ds n te ids out st ⟨ty,rel,ti,hn,lo⟩
    subst n
    exact Aux.M8PartB.finishList ty ie st rel ti rfl lo

/- HOL4: type_ds T tenv ds ids tenv' ∧
   env_rel tenv ienv ∧
   inf_set_tids_ienv (count st1.next_id) ienv ∧
   set_tids_tenv (count st1.next_id) tenv ∧
   DISJOINT ids (count st1.next_id) ∧
   start_type_id ≤ st1.next_id
   ⇒
   ∃g mapped_tenv' ienv' st2.
     infer_ds ienv ds st1 = (M_success ienv', st2) ∧
     tenv_equiv (remap_tenv g tenv') mapped_tenv' ∧
     env_rel mapped_tenv' ienv' ∧
     st2.next_id = st1.next_id + CARD ids -/
theorem infer_ds_complete (tenv tenv' : type_env) (ds : List dec) (ids : HOL.set Nat)
    (ienv : inf_env) (st1 : infer_st) :
    type_ds True tenv ds ids tenv' ∧
       env_rel tenv ienv ∧
       inf_set_tids_ienv (count st1.next_id) ienv ∧
       set_tids_tenv (count st1.next_id) tenv ∧
       DISJOINT ids (count st1.next_id) ∧
       start_type_id ≤ st1.next_id
       →
       ∃ g mapped_tenv' ienv', ∃ st2 : infer_st,
         infer_ds ienv ds st1 = (M_success ienv', st2) ∧
         tenv_equiv (remap_tenv g tenv') mapped_tenv' ∧
         env_rel mapped_tenv' ienv' ∧
         st2.next_id = st1.next_id + CARD ids := by
  rintro ⟨ht,hr,hi,hs,hd,hn⟩
  have hb : BIJ HOL.I (count st1.next_id) (count st1.next_id) :=
    ⟨⟨fun _ => id,fun _ _ _ _ h => h⟩,fun _ => id,fun x h => ⟨x,h,rfl⟩⟩
  have hp : prim_tids True (count st1.next_id) := by
    unfold start_type_id at hn
    simp only [prim_tids,prim_type_nums,EVERY,count,iff_true,Tarray_num,Tbool_num,Tchar_num,
      Texn_num,Tfn_num,Tint_num,Tlist_num,Tref_num,Tstring_num,Ttup_num,Tvector_num,
      Tword64_num,Tword8_num,Tword8array_num,Tdouble_num]
    repeat' constructor
    all_goals omega
  have he : tenv_equiv (remap_tenv HOL.I tenv) tenv := by
    rw [remap_tenv_I]
    exact tenv_equiv_refl _
  obtain ⟨g,u,_,_,_,_,hc,hu⟩ := type_d_type_d_canon.2 _ _ _ _ _ ht _ _ _ _
    ⟨rfl,hd,hs,hb,hp,by rfl,he⟩
  obtain ⟨i,t,hr',hn',hi'⟩ := infer_d_complete_canon.2 ienv ds _ tenv _ u st1
    ⟨hc,hr,hi,rfl,hn⟩
  exact ⟨_,u,i,t,hi',hu,hr',hn'⟩

end inferComplete
