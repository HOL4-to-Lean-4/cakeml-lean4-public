import CakeML.Compiler.Backend.SourceDce
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps
import CakeML.Semantics.Namespace

noncomputable section
open Classical
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce

abbrev IdN := «namespace».id modN varN
abbrev LocMap := fmap Nat Nat
/- HOL4: Definition fvs_def:
  fvs (Raise e) = fvs e ∧
  fvs (Handle e pes) = fvs e ∪ fvs_pes pes ∧
  fvs (ast$Lit l) = {} ∧
  fvs (Con cn es) = fvs_list es ∧
  fvs (Var v) = {v} ∧
  fvs (Fun x e) = fvs e DELETE Short x ∧
  fvs (App op es) = fvs_list es ∧
  fvs (Log lop e1 e2) = fvs e1 ∪ fvs e2 ∧
  fvs (If e1 e2 e3) = fvs e1 ∪ fvs e2 ∪ fvs e3 ∧
  fvs (Mat e pes) = fvs e ∪ fvs_pes pes ∧
  fvs (Let NONE e1 e2) = fvs e1 ∪ fvs e2 ∧
  fvs (Let (SOME x) e1 e2) = fvs e1 ∪ (fvs e2 DELETE Short x) ∧
  fvs (Letrec funs e) =
    (fvs_funs funs ∪ fvs e) DIFF set (MAP (Short o FST) funs) ∧
  fvs (Tannot e t) = fvs e ∧
  fvs (Lannot e l) = fvs e ∧
  fvs (Open path e) = fvs e ∧
  fvs (Assert e sa) = fvs e ∧
  fvs_list [] = {} ∧
  fvs_list (e::es) = fvs e ∪ fvs_list es ∧
  fvs_pes [] = {} ∧
  fvs_pes ((p,e)::pes) =
    (fvs e DIFF set (MAP Short (pat_bindings p))) ∪ fvs_pes pes ∧
  fvs_funs [] = {} ∧
  fvs_funs ((g,x,e)::funs) = (fvs e DELETE Short x) ∪ fvs_funs funs -/
mutual
def fvs : exp → set IdN
  | Raise e | Tannot e _ | Lannot e _ | Open _ e | Assert e _ => fvs e
  | Handle e ps | Mat e ps => UNION (fvs e) (fvs_pes ps)
  | Lit _ => EMPTY
  | Con _ es | App _ es => fvs_list es
  | Ident i => INSERT i EMPTY
  | Fun n e => DELETE (fvs e) (Short n)
  | Log _ x y | Let none x y => UNION (fvs x) (fvs y)
  | Let (some n) x y => UNION (fvs x) (DELETE (fvs y) (Short n))
  | If x y z => UNION (UNION (fvs x) (fvs y)) (fvs z)
  | Letrec fs e => DIFF (UNION (fvs_funs fs) (fvs e)) (LIST_TO_SET (fs.map fun x => Short x.1))
def fvs_list : List exp → set IdN
  | [] => EMPTY
  | x::xs => UNION (fvs x) (fvs_list xs)
def fvs_pes : List (pat × exp) → set IdN
  | [] => EMPTY
  | (p,e)::ps => UNION (DIFF (fvs e) (LIST_TO_SET ((pat_bindings p).map Short))) (fvs_pes ps)
def fvs_funs : List (varN × varN × exp) → set IdN
  | [] => EMPTY
  | (_,x,e)::fs => UNION (DELETE (fvs e) (Short x)) (fvs_funs fs)
end
/- HOL4: Definition names_set_def:
  names_set ((shorts,longs):names) =
    IMAGE Short (FDOM shorts) ∪ longs_set longs ∧
  longs_set (Names []) = {} ∧
  longs_set (Names ((mn,s)::xs)) =
    IMAGE (Long mn) (names_set s) ∪
    (longs_set (Names xs) DIFF IMAGE (Long mn) UNIV) -/
mutual
def names_set : names → set IdN
  | (s,l) => UNION (IMAGE Short (FDOM s)) (longs_set l)
termination_by x => sizeOf x
decreasing_by simp <;> omega
def longs_set : long_names → set IdN
  | Names [] => EMPTY
  | Names ((m,s)::xs) => UNION (IMAGE (Long m) (names_set s))
      (DIFF (longs_set (Names xs)) (IMAGE (Long m) UNIV))
termination_by x => sizeOf x
decreasing_by all_goals simp <;> omega
end
/- HOL4: Inductive v_rel:
[~Litv:]
  ∀f lit.
    v_rel f ((Litv lit):semanticPrimitives$v) ((Litv lit):semanticPrimitives$v)
[~Loc:]
  ∀f loc1 loc2 b.
    FLOOKUP f loc1 = SOME loc2 ⇒
    v_rel f (Loc b loc1) (Loc b loc2)
[~Conv:]
  ∀f vs1 vs2 c.
    LIST_REL (v_rel f) vs1 vs2 ⇒
    v_rel f (Conv c vs1) (Conv c vs2)
[~Vectorv:]
  ∀f vs1 vs2.
    LIST_REL (v_rel f) vs1 vs2 ⇒
    v_rel f (Vectorv vs1) (Vectorv vs2)
[~Closure:]
  ∀f env1 env2 v e.
    env1.c = env2.c ∧ no_Open e ∧
    (∀x v1.
       x ∈ fvs e ∧ x ≠ Short v ∧ nsLookup env1.v x = SOME v1 ⇒
       ∃v2. nsLookup env2.v x = SOME v2 ∧ v_rel f v1 v2) ⇒
    v_rel f (Closure env1 v e) (Closure env2 v e)
[~Recclosure:]
  ∀f env1 env2 funs n.
    env1.c = env2.c ∧ EVERY (λ(f,x,e). no_Open e) funs ∧
    (∀x v1.
       x ∈ fvs_funs funs ∧ ¬MEM x (MAP (Short o FST) funs) ∧
       nsLookup env1.v x = SOME v1 ⇒
       ∃v2. nsLookup env2.v x = SOME v2 ∧ v_rel f v1 v2) ⇒
    v_rel f (Recclosure env1 funs n) (Recclosure env2 funs n)
End -/
def v_rel (f : LocMap) (a b : v) : Prop :=
  ∀ R : v → v → Prop,
    (∀ l, R (Litv l) (Litv l)) →
    (∀ i j p, FLOOKUP f i = some j → R (Loc p i) (Loc p j)) →
    (∀ xs ys c, LIST_REL R xs ys → R (Conv c xs) (Conv c ys)) →
    (∀ xs ys, LIST_REL R xs ys → R (Vectorv xs) (Vectorv ys)) →
    (∀ (s t : sem_env v) n e, s.c = t.c ∧ no_Open e ∧
      (∀ x u, fvs e x ∧ x ≠ Short n ∧ nsLookup s.v x = some u →
        ∃ w, nsLookup t.v x = some w ∧ R u w) → R (Closure s n e) (Closure t n e)) →
    (∀ (s t : sem_env v) (fs : List (varN × varN × exp)) n,
      s.c = t.c ∧ EVERY (fun x => no_Open x.2.2) fs ∧
      (∀ x u, fvs_funs fs x ∧ x ∉ fs.map (fun z => Short z.1) ∧ nsLookup s.v x = some u →
        ∃ w, nsLookup t.v x = some w ∧ R u w) → R (Recclosure s fs n) (Recclosure t fs n)) →
    R a b
/- HOL4: Definition state_rel_def:
  state_rel f s1 s2 ⇔
    INJ (FAPPLY f) (FDOM f) UNIV ∧
    (∀loc1 loc2.
       FLOOKUP f loc1 = SOME loc2 ⇒
       ∃sv1 sv2.
         store_lookup loc1 s1.refs = SOME sv1 ∧
         store_lookup loc2 s2.refs = SOME sv2 ∧
         sv_rel (v_rel f) sv1 sv2) ∧
    s1.ptr_eq_oracle = s2.ptr_eq_oracle ∧
    s1.clock = s2.clock ∧
    s1.ffi = s2.ffi ∧
    s1.next_type_stamp = s2.next_type_stamp ∧
    s1.next_exn_stamp = s2.next_exn_stamp ∧
    ∀x. s1.eval_state = SOME x ⇒ ∃ev. x = EvalDecs ev
End -/
def state_rel {φ : Type} (f : LocMap) (s t : evalSem.state φ) :=
  INJ (FAPPLY f) (FDOM f) UNIV ∧
  (∀ i j, FLOOKUP f i = some j → ∃ a b, store_lookup i s.refs = some a ∧
    store_lookup j t.refs = some b ∧ sv_rel (v_rel f) a b) ∧
  s.ptr_eq_oracle = t.ptr_eq_oracle ∧ s.clock = t.clock ∧ s.ffi = t.ffi ∧
  s.next_type_stamp = t.next_type_stamp ∧ s.next_exn_stamp = t.next_exn_stamp ∧
  ∀ x, s.eval_state = some x → ∃ ev, x = evalSem.EvalDecs ev
/- HOL4: Definition env_rel_def:
  env_rel f names env1 env2 ⇔
    env1.c = env2.c ∧
    ∀x v1.
      x ∈ names ∧ nsLookup env1.v x = SOME v1 ⇒
      ∃v2. nsLookup env2.v x = SOME v2 ∧ v_rel f v1 v2
End -/
def env_rel (f : LocMap) (ns : set IdN) (s t : sem_env v) :=
  s.c = t.c ∧ ∀ x u, ns x ∧ nsLookup s.v x = some u →
    ∃ w, nsLookup t.v x = some w ∧ v_rel f u w
/- HOL4: Definition pure_st_def:
  pure_st (s:'ffi evalSem$state) s' ⇔
    s'.ptr_eq_oracle = s.ptr_eq_oracle ∧
    s'.clock = s.clock ∧ s'.ffi = s.ffi ∧
    s'.next_type_stamp = s.next_type_stamp ∧
    s'.next_exn_stamp = s.next_exn_stamp ∧
    ((∀x. s.eval_state = SOME x ⇒ ∃ev. x = EvalDecs ev) ⇒
     (∀x. s'.eval_state = SOME x ⇒ ∃ev. x = EvalDecs ev)) ∧
    ∃extra. s'.refs = s.refs ++ extra
End -/
def pure_st {φ : Type} (s t : evalSem.state φ) :=
  t.ptr_eq_oracle = s.ptr_eq_oracle ∧ t.clock = s.clock ∧ t.ffi = s.ffi ∧
  t.next_type_stamp = s.next_type_stamp ∧ t.next_exn_stamp = s.next_exn_stamp ∧
  ((∀ x, s.eval_state = some x → ∃ ev, x = evalSem.EvalDecs ev) →
   (∀ x, t.eval_state = some x → ∃ ev, x = evalSem.EvalDecs ev)) ∧
  ∃ extra, t.refs = s.refs ++ extra
/- HOL4: Definition binds_rel_def:
  binds_rel f used bs1 bs2 ⇔
    (∀x. MEM x (MAP FST bs2) ⇒ MEM x (MAP FST bs1)) ∧
    ∀x v1. Short x ∈ names_set used ∧ ALOOKUP bs1 x = SOME v1 ⇒
           ∃v2. ALOOKUP bs2 x = SOME v2 ∧ v_rel f v1 v2
End -/
def binds_rel (f : LocMap) (s : names) (a b : List (varN × v)) :=
  (∀ x, x ∈ b.map Prod.fst → x ∈ a.map Prod.fst) ∧
  ∀ x u, names_set s (Short x) ∧ ALOOKUP a x = some u →
    ∃ w, ALOOKUP b x = some w ∧ v_rel f u w
/- HOL4: Definition mods_rel_def:
  mods_rel v1 v2 ⇔ ∀mn. nsLookupMod v1 [mn] = NONE ⇔ nsLookupMod v2 [mn] = NONE
End -/
def mods_rel {m n o α β : Type} (a : «namespace» m n α) (b : «namespace» m o β) :=
  ∀ x, nsLookupMod a [x] = none ↔ nsLookupMod b [x] = none
/- HOL4: Definition new_rel_def:
  new_rel f names new1 new2 ⇔
    new1.c = new2.c ∧
    mods_rel new1.v new2.v ∧
    ∀x. x ∈ names ⇒
        case nsLookup new1.v x of
        | NONE => nsLookup new2.v x = NONE
        | SOME v1 => ∃v2. nsLookup new2.v x = SOME v2 ∧ v_rel f v1 v2
End -/
def new_rel (f : LocMap) (ns : set IdN) (s t : sem_env v) :=
  s.c = t.c ∧ mods_rel s.v t.v ∧ ∀ x, ns x →
    match nsLookup s.v x with
    | none => nsLookup t.v x = none
    | some u => ∃ w, nsLookup t.v x = some w ∧ v_rel f u w

/- HOL4: names_set empty_names = {} -/
theorem names_set_empty_names :
    names_set empty_names = EMPTY := by
  funext i; simp [empty_names,names_set,longs_set,UNION,IMAGE,FEMPTY,FDOM,EMPTY]

/- HOL4: (∀longs mn id.
     Long mn id ∈ longs_set longs ⇔ id ∈ names_set (lookup_mod longs mn)) ∧
  (∀longs n. Short n ∉ longs_set longs) -/
theorem longs_set_thms :
    (∀ longs mn id, longs_set longs (Long mn id) ↔ names_set (lookup_mod longs mn) id) ∧
    (∀ longs n, ¬longs_set longs (Short n)) := by
  constructor
  · rintro ⟨xs⟩ m i
    induction xs with
    | nil => simp [lookup_mod,ALOOKUP,names_set_empty_names,longs_set,EMPTY]
    | cons a xs ih =>
      obtain ⟨k,v⟩ := a
      by_cases eq : k = m
      · subst k; simp [lookup_mod,ALOOKUP,longs_set,UNION,IMAGE,DIFF,UNIV]
      · simp [lookup_mod,ALOOKUP,longs_set,UNION,IMAGE,DIFF,UNIV,eq,Ne.symm eq] at *
        exact ih
  · rintro ⟨xs⟩ m
    induction xs with
    | nil => simp [longs_set,EMPTY]
    | cons a xs ih => cases a; simp [longs_set,UNION,IMAGE,DIFF,ih]

/- HOL4: ∀s n. is_used s n ⇔ Short n ∈ names_set s -/
theorem is_used_names_set :
    ∀ s n, is_used s n ↔ names_set s (Short n) := by
  rintro ⟨s,l⟩ n; simp [names_set,is_used,UNION,IMAGE,longs_set_thms.2]

/- HOL4: ∀s mn id. Long mn id ∈ names_set s ⇔ id ∈ names_set (strip_mod mn s) -/
theorem names_set_strip_mod :
    ∀ s mn id, names_set s (Long mn id) ↔ names_set (strip_mod mn s) id := by
  rintro ⟨s,l⟩ m i; simp [names_set,UNION,IMAGE,longs_set_thms.1,strip_mod]

/- HOL4: ∀xs mn t id.
    names_set t = id INSERT names_set (lookup_mod (Names xs) mn) ⇒
    longs_set (Names (upd_alist xs mn t)) = Long mn id INSERT longs_set (Names xs) -/
theorem longs_set_upd_alist :
    ∀ xs mn t id,
      names_set t = INSERT id (names_set (lookup_mod (Names xs) mn)) →
      longs_set (Names (upd_alist xs mn t)) = INSERT (Long mn id) (longs_set (Names xs)) := by
  intro xs m t i eq
  have z (k : mlstring) : lookup_mod (Names (upd_alist xs m t)) k =
      if k = m then t else lookup_mod (Names xs) k := by
        clear eq
        induction xs with
        | nil => simp [lookup_mod,upd_alist,ALOOKUP]; split <;> simp_all <;> grind
        | cons a xs ih =>
          cases a
          simp [lookup_mod,upd_alist,ALOOKUP] at *
          split <;> simp [ALOOKUP] <;> split <;> simp_all <;> grind
  funext x
  cases x with
  | Short n => simp [INSERT,longs_set_thms.2]
  | Long k j =>
    simp only [INSERT,longs_set_thms.1,z]
    by_cases e : k = m <;> simp [e,eq,INSERT]

/- HOL4: ∀id s. names_set (add_name s id) = id INSERT names_set s -/
theorem names_set_add_name :
    ∀ id s, names_set (add_name s id) = INSERT id (names_set s) := by
  intro i
  induction i with
  | Short n =>
    rintro ⟨s,l⟩
    funext x
    cases x <;> simp [add_name,names_set,UNION,IMAGE,INSERT,longs_set_thms.2]
    simp [FDOM,FUPDATE]
    split <;> simp <;> grind
  | Long m i ih =>
    rintro ⟨s,⟨l⟩⟩
    rw [add_name,names_set,names_set,insert_mod,longs_set_upd_alist _ _ _ _ (ih _)]
    funext x; simp [UNION,INSERT,or_left_comm]

/- HOL4: ∀l mn t mn'.
    lookup_mod (insert_mod l mn t) mn' =
    if mn' = mn then t else lookup_mod l mn' -/
theorem lookup_mod_insert_mod :
    ∀ l mn t mn',
        lookup_mod (insert_mod l mn t) mn' =
        if mn' = mn then t else lookup_mod l mn' := by
  rintro ⟨xs⟩ m t n
  induction xs with
  | nil => simp [lookup_mod,insert_mod,upd_alist,ALOOKUP]; split <;> simp_all <;> grind
  | cons a xs ih =>
    cases a
    simp [lookup_mod,insert_mod,upd_alist,ALOOKUP] at *
    split <;> simp [ALOOKUP] <;> split <;> simp_all <;> grind

/- HOL4: (∀a b. names_set a ∪ names_set b ⊆ names_set (union_names a b)) ∧
  (∀l1 l2. longs_set l1 ∪ longs_set l2 ⊆ longs_set (union_longs l1 l2)) -/
theorem names_set_union_names :
    (∀ a b, SUBSET (UNION (names_set a) (names_set b)) (names_set (union_names a b))) ∧
    (∀ l1 l2, SUBSET (UNION (longs_set l1) (longs_set l2)) (longs_set (union_longs l1 l2))) := by
  have h : ∀ x : IdN,
      (∀ a b, names_set a x ∨ names_set b x → names_set (union_names a b) x) ∧
      (∀ a b, longs_set a x ∨ longs_set b x → longs_set (union_longs a b) x) := by
    intro x
    induction x with
    | Short n =>
      constructor
      · rintro ⟨s,l⟩ ⟨t,r⟩ h
        simp only [union_names,names_set,UNION,IMAGE,longs_set_thms.2,or_false,
          id.Short.injEq,exists_eq_right] at h ⊢
        simp only [FDOM,FUNION] at h ⊢
        rcases h with ⟨a,rfl,ha⟩|⟨a,rfl,ha⟩
        all_goals
          refine ⟨n,rfl,?_⟩
          cases he : s.look n <;> simp_all
      · intros; simp_all [longs_set_thms.2]
    | Long m i ih =>
      have hl : ∀ a b, longs_set a (Long m i) ∨ longs_set b (Long m i) →
          longs_set (union_longs a b) (Long m i) := by
        rintro ⟨xs⟩
        induction xs with
        | nil => intro b; simpa [longs_set,EMPTY,union_longs]
        | cons a xs hx =>
          rcases a with ⟨n,s⟩
          intro b h
          rw [union_longs]
          apply hx
          by_cases eq : m = n
          · subst n
            right
            rw [longs_set_thms.1,lookup_mod_insert_mod,if_pos rfl]
            apply ih.1
            simpa [longs_set,UNION,IMAGE,DIFF,UNIV,longs_set_thms.1,lookup_mod,ALOOKUP] using h
          · rcases h with h|h
            · left
              simpa [longs_set,UNION,IMAGE,DIFF,UNIV,eq,Ne.symm eq] using h
            · right
              simpa [longs_set_thms.1,lookup_mod_insert_mod,eq] using h
      exact ⟨by
        rintro ⟨s,l⟩ ⟨t,r⟩ h
        simpa [union_names,names_set,UNION,IMAGE] using
          hl l r (by simpa [names_set,UNION,IMAGE] using h),hl⟩
  exact ⟨fun a b x hx => (h x).1 a b hx,fun a b x hx => (h x).2 a b hx⟩

/- HOL4: (x ∈ names_set a ⇒ x ∈ names_set (union_names a b)) ∧
  (x ∈ names_set b ⇒ x ∈ names_set (union_names a b)) -/
theorem IN_names_set_union_names (x : IdN) (a b : names) :
    (names_set a x → names_set (union_names a b) x) ∧
    (names_set b x → names_set (union_names a b) x) := by
  constructor
  · exact fun h => names_set_union_names.1 a b x (.inl h)
  · exact fun h => names_set_union_names.1 a b x (.inr h)

/- HOL4: (∀locals acc e.
     names_set (free_vars locals acc e) =
     names_set acc ∪ (fvs e DIFF IMAGE Short (set locals))) ∧
  (∀locals acc es.
     names_set (free_vars_list locals acc es) =
     names_set acc ∪ (fvs_list es DIFF IMAGE Short (set locals))) ∧
  (∀locals acc pes.
     names_set (free_vars_pes locals acc pes) =
     names_set acc ∪ (fvs_pes pes DIFF IMAGE Short (set locals))) ∧
  (∀locals acc funs.
     names_set (free_vars_funs locals acc funs) =
     names_set acc ∪ (fvs_funs funs DIFF IMAGE Short (set locals))) -/
theorem names_set_free_vars :
    (∀ locals acc e, names_set (free_vars locals acc e) =
      UNION (names_set acc) (DIFF (fvs e) (IMAGE Short (LIST_TO_SET locals)))) ∧
    (∀ locals acc es, names_set (free_vars_list locals acc es) =
      UNION (names_set acc) (DIFF (fvs_list es) (IMAGE Short (LIST_TO_SET locals)))) ∧
    (∀ locals acc pes, names_set (free_vars_pes locals acc pes) =
      UNION (names_set acc) (DIFF (fvs_pes pes) (IMAGE Short (LIST_TO_SET locals)))) ∧
    (∀ locals acc funs, names_set (free_vars_funs locals acc funs) =
      UNION (names_set acc) (DIFF (fvs_funs funs) (IMAGE Short (LIST_TO_SET locals)))) := by
  have h :
      (∀ locals acc e, names_set (free_vars locals acc e) =
        UNION (names_set acc) (DIFF (fvs e) (IMAGE Short (LIST_TO_SET locals)))) ∧
      (∀ locals acc fs, names_set (free_vars_funs locals acc fs) =
        UNION (names_set acc) (DIFF (fvs_funs fs) (IMAGE Short (LIST_TO_SET locals)))) ∧
      (∀ locals acc es, names_set (free_vars_list locals acc es) =
        UNION (names_set acc) (DIFF (fvs_list es) (IMAGE Short (LIST_TO_SET locals)))) ∧
      (∀ locals acc ps, names_set (free_vars_pes locals acc ps) =
        UNION (names_set acc) (DIFF (fvs_pes ps) (IMAGE Short (LIST_TO_SET locals)))) := by
    apply free_vars.mutual_induct
    all_goals intros
    all_goals try dsimp +zetaDelta only at *
    all_goals simp_all only [free_vars,free_vars_list,free_vars_pes,free_vars_funs,
      names_set_add_name,fvs,fvs_list,fvs_pes,fvs_funs,if_pos,if_neg]
    all_goals try simp_all only [names_set_add_name]
    all_goals funext i; apply propext
    all_goals simp_all [names_set_add_name,UNION,DIFF,IMAGE,LIST_TO_SET,INSERT,EMPTY,DELETE,List.mem_map]
    all_goals grind
  exact ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩

/- HOL4: ∀xs ys. fvs_list (xs ++ ys) = fvs_list xs ∪ fvs_list ys -/
theorem fvs_list_APPEND :
    ∀ xs ys, fvs_list (xs ++ ys) = UNION (fvs_list xs) (fvs_list ys) := by
  intro xs ys
  induction xs with
  | nil => funext i; simp [fvs_list,UNION,EMPTY]
  | cons x xs ih => funext i; simp [fvs_list,ih,UNION,or_assoc]

/- HOL4: ∀es. fvs_list (REVERSE es) = fvs_list es -/
theorem fvs_list_REVERSE :
    ∀ es, fvs_list (REVERSE es) = fvs_list es := by
  intro es
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext x
    simp [REVERSE,List.reverse_cons,fvs_list_APPEND,fvs_list,UNION,EMPTY] at *
    rw [ih,or_comm]

/- HOL4: (no_Open (Raise e) ⇔ no_Open e) ∧
  (no_Open (Handle e pes) ⇔ no_Open e ∧ EVERY (λ(p,e). no_Open e) pes) ∧
  (no_Open (Lit l) ⇔ T) ∧
  (no_Open (Con cn es) ⇔ EVERY no_Open es) ∧
  (no_Open (Var v) ⇔ T) ∧
  (no_Open (Fun x e) ⇔ no_Open e) ∧
  (no_Open (App op es) ⇔ EVERY no_Open es) ∧
  (no_Open (Log lop e1 e2) ⇔ no_Open e1 ∧ no_Open e2) ∧
  (no_Open (If e1 e2 e3) ⇔ no_Open e1 ∧ no_Open e2 ∧ no_Open e3) ∧
  (no_Open (Mat e pes) ⇔ no_Open e ∧ EVERY (λ(p,e). no_Open e) pes) ∧
  (no_Open (Let xo e1 e2) ⇔ no_Open e1 ∧ no_Open e2) ∧
  (no_Open (Letrec funs e) ⇔
     no_Open e ∧ EVERY (λ(f,x,e). no_Open e) funs) ∧
  (no_Open (Tannot e t) ⇔ no_Open e) ∧
  (no_Open (Lannot e a) ⇔ no_Open e) ∧
  (no_Open (Open path e) ⇔ F) ∧
  (no_Open (Assert e sa) ⇔ no_Open e) -/
theorem no_Open_thm (e : exp) (pes : List (pat × exp)) (l : ast.lit) (cn : Option IdN)
    (es : List exp) (v : IdN) (x : varN) (op : ast.op) (lop : ast.lop) (e1 e2 e3 : exp)
    (xo : Option varN) (funs : List (varN × varN × exp)) (t : ast_t) (a : locs)
    (path : List modN) (sa : shape_assert) :
    (no_Open (Raise e) ↔ no_Open e) ∧
      (no_Open (Handle e pes) ↔ no_Open e ∧ EVERY (fun z => no_Open z.2) pes) ∧
      (no_Open (Lit l) ↔ True) ∧
      (no_Open (Con cn es) ↔ EVERY no_Open es) ∧
      (no_Open (Ident v) ↔ True) ∧
      (no_Open (Fun x e) ↔ no_Open e) ∧
      (no_Open (App op es) ↔ EVERY no_Open es) ∧
      (no_Open (Log lop e1 e2) ↔ no_Open e1 ∧ no_Open e2) ∧
      (no_Open (If e1 e2 e3) ↔ no_Open e1 ∧ no_Open e2 ∧ no_Open e3) ∧
      (no_Open (Mat e pes) ↔ no_Open e ∧ EVERY (fun z => no_Open z.2) pes) ∧
      (no_Open (Let xo e1 e2) ↔ no_Open e1 ∧ no_Open e2) ∧
      (no_Open (Letrec funs e) ↔
         no_Open e ∧ EVERY (fun z => no_Open z.2.2) funs) ∧
      (no_Open (Tannot e t) ↔ no_Open e) ∧
      (no_Open (Lannot e a) ↔ no_Open e) ∧
      (no_Open (Open path e) ↔ False) ∧
      (no_Open (Assert e sa) ↔ no_Open e) := by
  intros; simp [no_Open,every_exp,is_Open]

/- HOL4: (∀p l e. open_free_dec (Dlet l p e) ⇔ no_Open e) ∧
  (∀l funs. open_free_dec (Dletrec l funs) ⇔ EVERY (λ(f,x,e). no_Open e) funs) ∧
  (∀path l. open_free_dec (Dopen l path) ⇔ F) ∧ (∀mn ds. open_free_dec (Dmod mn ds) ⇔ open_free_decs ds) ∧
  (∀lds ds. open_free_dec (Dlocal lds ds) ⇔ open_free_decs lds ∧ open_free_decs ds) ∧
  (∀v8 v7. open_free_dec (Dtype v7 v8) ⇔ T) ∧ (∀v9 v12 v11 v10. open_free_dec (Dtabbrev v9 v10 v11 v12) ⇔ T) ∧
  (∀v15 v14 v13. open_free_dec (Dexn v13 v14 v15) ⇔ T) ∧ (∀v20. open_free_dec (Denv v20) ⇔ T) ∧
  (open_free_decs [] ⇔ T) ∧ ∀ds d. open_free_decs (d::ds) ⇔ open_free_dec d ∧ open_free_decs ds -/
theorem open_free_dec_simp :
    (∀ p l e, open_free_dec (Dlet l p e) ↔ no_Open e) ∧
      (∀ l funs, open_free_dec (Dletrec l funs) ↔ EVERY (fun z => no_Open z.2.2) funs) ∧
      (∀ path l, open_free_dec (Dopen l path) ↔ False) ∧ (∀ mn ds, open_free_dec (Dmod mn ds) ↔ open_free_decs ds) ∧
      (∀ lds ds, open_free_dec (Dlocal lds ds) ↔ open_free_decs lds ∧ open_free_decs ds) ∧
      (∀ v8 v7, open_free_dec (Dtype v7 v8) ↔ True) ∧ (∀ v9 v12 v11 v10, open_free_dec (Dtabbrev v9 v10 v11 v12) ↔ True) ∧
      (∀ v15 v14 v13, open_free_dec (Dexn v13 v14 v15) ↔ True) ∧ (∀ v20, open_free_dec (Denv v20) ↔ True) ∧
      (open_free_decs [] ↔ True) ∧ ∀ ds d, open_free_decs (d::ds) ↔ open_free_dec d ∧ open_free_decs ds := by
  simp [open_free_dec,open_free_decs]

/- HOL4: (∀used ds ds1 used1.
     dce_decs used ds = (ds1,used1) ∧ append ds1 = [] ⇒ used1 = used) ∧
  (∀used d ds1 used1.
     dce_dec used d = (ds1,used1) ∧ append ds1 = [] ⇒ used1 = used) -/
theorem dce_decs_empty_used :
    (∀ used ds ds1 used1,
         dce_decs used ds = (ds1,used1) ∧ misc.append ds1 = [] → used1 = used) ∧
      (∀ used d ds1 used1,
         dce_dec used d = (ds1,used1) ∧ misc.append ds1 = [] → used1 = used) := by
  apply dce_decs.mutual_induct
  · intro s m ds xs u he zs hz ih
    change misc.append _ = [] at hz
    simp only [dce_dec,he,hz,if_pos]
    rintro zs t ⟨he,hn⟩
    cases he
    simp [misc.append,misc.append_aux] at hn
  · intro s m ds xs u he zs hz ih
    change ¬ misc.append _ = [] at hz
    simp only [dce_dec,he,hz,if_neg]
    rintro zs t ⟨he,hn⟩
    cases he
    simp [misc.append,misc.append_aux] at hn
  · intro s ls ds xs u he ys w hf zs' hz ih₁ ih₂
    change misc.append _ = [] at hz
    intro zs t h
    simp only [dce_dec,he,hf,hz,if_pos,Prod.mk.injEq] at h
    exact ih₁ zs t ⟨by simpa [he] using h.1,h.2⟩
  · intro s ls ds xs u he ys w hf zs' hz ih₁ ih₂
    change ¬ misc.append _ = [] at hz
    simp only [dce_dec,he,hf,hz,if_neg]
    rintro zs t ⟨he,hn⟩
    cases he
    simp [misc.append,misc.append_aux] at hn
  · intro s d hm hl hr
    cases d <;> simp_all [dce_dec]
  · intro s d hm hl hr
    cases d <;> simp_all [dce_dec,misc.append,misc.append_aux]
  · intro s
    simp [dce_decs]
  · intro s d ds xs u he ys w hf ih₁ ih₂ zs t h
    simp only [dce_decs,he,hf,Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl,rfl⟩,hz⟩
    rw [misc.append_SmartAppend,List.append_eq_nil_iff] at hz
    exact (ih₂ ys w ⟨hf,hz.1⟩).trans (ih₁ xs u ⟨he,hz.2⟩)

/- HOL4: build_conv c cn vs1 = SOME v1 ⇒
  ∃s. v1 = Conv s vs1 ∧ ∀vs2. build_conv c cn vs2 = SOME (Conv s vs2) -/
theorem build_conv_thm (c : «namespace» modN conN (Nat × stamp)) (cn : Option IdN)
    (vs1 : List v) (v1 : v) :
    build_conv c cn vs1 = some v1 →
      ∃ s, v1 = Conv s vs1 ∧ ∀ vs2, build_conv c cn vs2 = some (Conv s vs2) := by
  intros
  unfold build_conv at *
  repeat' first | split at * | contradiction
  all_goals simp_all

/- HOL4: ∀f1 f2 v1 v2. v_rel f1 v1 v2 ∧ f1 ⊑ f2 ⇒ v_rel f2 v1 v2 -/
theorem v_rel_submap :
    ∀ f1 f2 v1 v2, v_rel f1 v1 v2 ∧ SUBMAP f1 f2 → v_rel f2 v1 v2 := by
  rintro f g a b ⟨h,sub⟩ R li lo co ve cl re
  refine h R li ?_ co ve cl re
  intro i j p he
  apply lo
  unfold FLOOKUP at *
  have u := sub i (by simp [FDOM,he])
  cases hg : g.look i <;> simp [FDOM,hg,FAPPLY,he] at u ⊢
  exact u.symm

/- HOL4: ∀f1 f2 names env1 env2.
    env_rel f1 names env1 env2 ∧ f1 ⊑ f2 ⇒ env_rel f2 names env1 env2 -/
theorem env_rel_submap :
    ∀ f1 f2 names env1 env2,
        env_rel f1 names env1 env2 ∧ SUBMAP f1 f2 → env_rel f2 names env1 env2 := by
  rintro f g ns s t ⟨⟨hc,h⟩,sub⟩
  refine ⟨hc,?_⟩
  intro x u hx
  obtain ⟨w,hw,rel⟩ := h x u hx
  exact ⟨w,hw,v_rel_submap _ _ _ _ ⟨rel,sub⟩⟩

/- HOL4: ∀f names1 names2 env1 env2.
    env_rel f names1 env1 env2 ∧ names2 ⊆ names1 ⇒ env_rel f names2 env1 env2 -/
theorem env_rel_SUBSET :
    ∀ f names1 names2 env1 env2,
        env_rel f names1 env1 env2 ∧ SUBSET names2 names1 → env_rel f names2 env1 env2 := by
  rintro f a b s t ⟨⟨hc,h⟩,sub⟩
  exact ⟨hc,fun x u hx => h x u ⟨sub x hx.1,hx.2⟩⟩

/- HOL4: ∀f1 f2 names1 names2 env1 env2.
    env_rel f1 names1 env1 env2 ∧ f1 ⊑ f2 ∧ names2 ⊆ names1 ⇒
    env_rel f2 names2 env1 env2 -/
theorem env_rel_mono :
    ∀ f1 f2 names1 names2 env1 env2,
        env_rel f1 names1 env1 env2 ∧ SUBMAP f1 f2 ∧ SUBSET names2 names1 →
        env_rel f2 names2 env1 env2 := by
  intros; rename_i h; apply env_rel_SUBSET; exact ⟨env_rel_submap _ _ _ _ _ ⟨h.1,h.2.1⟩,h.2.2⟩

/- HOL4: ∀f names env1 env2 xo v1 v2 names2.
    env_rel f names env1 env2 ∧ v_rel f v1 v2 ∧
    names2 DIFF (case xo of NONE => {} | SOME x => {Short x}) ⊆ names ⇒
    env_rel f names2 (env1 with v := nsOptBind xo v1 env1.v)
                     (env2 with v := nsOptBind xo v2 env2.v) -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» semanticPrimitives source_dceProof

theorem absent (xs : List (varN × v)) (x : varN) :
    ALOOKUP xs x = none ↔ x ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp [ALOOKUP]
  | cons a xs ih =>
    cases a
    simp [ALOOKUP,ih]
    split <;> simp_all [eq_comm]

theorem append_lookup (bs : List (varN × v)) (e : «namespace» modN varN v) (x : IdN) :
    nsLookup (nsAppend (alist_to_ns bs) e) x =
      match x with
      | Short n => (ALOOKUP bs n).or (nsLookup e x)
      | Long _ _ => nsLookup e x := by
  cases e; cases x with
  | Long => rfl
  | Short n =>
    induction bs with
    | nil => rfl
    | cons a bs ih =>
      cases a
      simp [nsLookup,alist_to_ns,nsAppend,ALOOKUP] at ih ⊢
      split <;> first | exact ih | rfl

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem env_rel_nsOptBind :
    ∀ f names env1 env2 xo v1 v2 names2,
        env_rel f names env1 env2 ∧ v_rel f v1 v2 ∧
        SUBSET (DIFF names2 (match xo with | none => EMPTY | some x => INSERT (Short x) EMPTY)) names →
        env_rel f names2 {env1 with v := nsOptBind xo v1 env1.v}
                         {env2 with v := nsOptBind xo v2 env2.v} := by
  rintro f ns a b xo x y ms ⟨⟨c,l⟩,r,sub⟩
  refine ⟨c,?_⟩
  rintro z u ⟨hz,hu⟩
  cases xo with
  | none => exact l _ _ ⟨sub z ⟨hz,by simp [EMPTY]⟩,hu⟩
  | some n =>
    cases ha : a.v <;> cases hb : b.v
    cases z with
    | Long m z =>
      obtain ⟨w,hw,r⟩ := l (Long m z) u ⟨sub _ ⟨hz,by simp [INSERT,EMPTY]⟩,by rw [ha]; rw [ha] at hu; exact hu⟩
      rw [hb] at hw
      exact ⟨w,hw,r⟩
    | Short z =>
      simp [nsOptBind,ha,nsBind,nsLookup,ALOOKUP] at hu ⊢
      by_cases e : n = z
      · simp [e] at hu ⊢; subst u; exact r
      · obtain ⟨w,hw,g⟩ := l (Short z) u ⟨sub _ ⟨hz,by simp [INSERT,EMPTY,Ne.symm e]⟩,by simpa [ha,nsLookup,e] using hu⟩
        exact ⟨w,by simpa [hb,nsLookup,e] using hw,g⟩

/- HOL4: ∀bs1 bs2.
    LIST_REL (λx y. FST x = FST y ∧ R (SND x) (SND y)) bs1 bs2 ⇒
    ∀x. case ALOOKUP bs1 x of
        | NONE => ALOOKUP bs2 x = NONE
        | SOME v1 => ∃v2. ALOOKUP bs2 x = SOME v2 ∧ R v1 v2 -/
theorem ALOOKUP_LIST_REL {κ α β : Type} [Nonempty κ] [Nonempty α] [Nonempty β] (R : α → β → Prop) :
    ∀ (bs1 : List (κ × α)) (bs2 : List (κ × β)),
        LIST_REL (fun x y => Prod.fst x = Prod.fst y ∧ R (Prod.snd x) (Prod.snd y)) bs1 bs2 →
        ∀ x, match ALOOKUP bs1 x with
            | none => ALOOKUP bs2 x = none
            | some v1 => ∃ v2, ALOOKUP bs2 x = some v2 ∧ R v1 v2 := by
  intro a
  induction a with
  | nil => intro b h x; cases b <;> first | rfl | contradiction
  | cons a l ih =>
    rintro (_|⟨b,r⟩) h x
    · contradiction
    obtain ⟨k,v⟩ := a; obtain ⟨k',v'⟩ := b
    simp only [LIST_REL] at h
    obtain ⟨⟨rfl,hv⟩,hr⟩ := h
    by_cases e : k = x <;> simp [ALOOKUP,e]
    · exact hv
    · exact ih _ hr x

/- HOL4: ∀f names names2 env1 env2 bs1 bs2.
    env_rel f names env1 env2 ∧
    LIST_REL (λx y. FST x = FST y ∧ v_rel f (SND x) (SND y)) bs1 bs2 ∧
    names2 DIFF set (MAP (Short o FST) bs1) ⊆ names ⇒
    env_rel f names2 (env1 with v := nsAppend (alist_to_ns bs1) env1.v)
                     (env2 with v := nsAppend (alist_to_ns bs2) env2.v) -/
theorem env_rel_nsAppend :
    ∀ f names names2 env1 env2 bs1 bs2,
        env_rel f names env1 env2 ∧
        LIST_REL (fun x y => Prod.fst x = Prod.fst y ∧ v_rel f (Prod.snd x) (Prod.snd y)) bs1 bs2 ∧
        SUBSET (DIFF (names2) (LIST_TO_SET (MAP (Short ∘ Prod.fst) bs1))) names →
        env_rel f names2 {env1 with v := nsAppend (alist_to_ns bs1) env1.v}
                         {env2 with v := nsAppend (alist_to_ns bs2) env2.v} := by
  rintro f ns ms a b xs ys ⟨⟨c,l⟩,r,sub⟩
  refine ⟨c,?_⟩
  rintro z u ⟨hz,hu⟩
  simp only [append_lookup] at hu ⊢
  cases z with
  | Long m z =>
    exact l (Long m z) _ ⟨sub _ ⟨hz,by simp [IMAGE,LIST_TO_SET,MAP]⟩,hu⟩
  | Short x =>
    have hl := ALOOKUP_LIST_REL (v_rel f) xs ys r x
    cases e : ALOOKUP xs x with
    | none =>
      rw [e] at hl
      have k : ALOOKUP ys x = none := hl
      have ne := (absent _ _).mp e
      simp [e,k] at hu ⊢
      exact l (Short x) _ ⟨sub _ ⟨hz,by simpa [IMAGE,LIST_TO_SET,MAP] using ne⟩,hu⟩
    | some w =>
      simp [e] at hu
      subst u
      rw [e] at hl
      obtain ⟨w',k,g⟩ := hl
      exact ⟨w',by simp [k],g⟩

/- HOL4: (∀envC refs1 p v1 bs1 refs2 v2 bs2 f.
     v_rel f v1 v2 ∧
     LIST_REL (λx y. FST x = FST y ∧ v_rel f (SND x) (SND y)) bs1 bs2 ∧
     (∀loc1 loc2.
        FLOOKUP f loc1 = SOME loc2 ⇒
        ∃sv1 sv2.
          store_lookup loc1 refs1 = SOME sv1 ∧
          store_lookup loc2 refs2 = SOME sv2 ∧ sv_rel (v_rel f) sv1 sv2) ⇒
     case pmatch envC refs1 p v1 bs1 of
     | Match bs1' =>
         ∃bs2'.
           pmatch envC refs2 p v2 bs2 = Match bs2' ∧
           LIST_REL (λx y. FST x = FST y ∧ v_rel f (SND x) (SND y)) bs1' bs2'
     | No_match => pmatch envC refs2 p v2 bs2 = No_match
     | _ => T) ∧
  (∀envC refs1 ps vs1 bs1 refs2 vs2 bs2 f.
     LIST_REL (v_rel f) vs1 vs2 ∧
     LIST_REL (λx y. FST x = FST y ∧ v_rel f (SND x) (SND y)) bs1 bs2 ∧
     (∀loc1 loc2.
        FLOOKUP f loc1 = SOME loc2 ⇒
        ∃sv1 sv2.
          store_lookup loc1 refs1 = SOME sv1 ∧
          store_lookup loc2 refs2 = SOME sv2 ∧ sv_rel (v_rel f) sv1 sv2) ⇒
     case pmatch_list envC refs1 ps vs1 bs1 of
     | Match bs1' =>
         ∃bs2'.
           pmatch_list envC refs2 ps vs2 bs2 = Match bs2' ∧
           LIST_REL (λx y. FST x = FST y ∧ v_rel f (SND x) (SND y)) bs1' bs2'
     | No_match => pmatch_list envC refs2 ps vs2 bs2 = No_match
     | _ => T) -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce source_dceProof

abbrev BindingsD := List (varN × v)

def matchPost (B : BindingsD → BindingsD → Prop) (a b : match_result BindingsD) :=
  match a with
  | Match xs => ∃ ys, b = Match ys ∧ B xs ys
  | No_match => b = No_match
  | _ => True

theorem matchView {f x y} (h : v_rel f x y) :
    match (generalizing := false) x with
    | Litv l => y = Litv l
    | Conv c xs => ∃ ys, y = Conv c ys ∧ LIST_REL (v_rel f) xs ys
    | Loc p i => ∃ j, y = Loc p j ∧ FLOOKUP f i = some j
    | _ => True := by
  let R (x y : v) := v_rel f x y ∧
    match x with
    | Litv l => y = Litv l
    | Conv c xs => ∃ ys, y = Conv c ys ∧ LIST_REL (v_rel f) xs ys
    | Loc p i => ∃ j, y = Loc p j ∧ FLOOKUP f i = some j
    | _ => True
  have step (a b) (r : R a b) := r.1
  suffices R x y from this.2
  refine h R (fun l => ⟨fun _ li _ _ _ _ _ => li l,rfl⟩)
    (fun i j p e => ⟨fun _ _ lo _ _ _ _ => lo i j p e, j,rfl,e⟩) ?_ ?_ ?_ ?_
  · intro xs ys c r
    refine ⟨?_,ys,rfl,Aux.LIST_REL_mono _ _ step _ _ r⟩
    intro S a b d e u w
    exact d _ _ _ (Aux.LIST_REL_mono R S (fun i j z => z.1 S a b d e u w) _ _ r)
  · intro xs ys r
    refine ⟨?_,True.intro⟩
    intro S a b d e u w
    exact e _ _ (Aux.LIST_REL_mono R S (fun i j z => z.1 S a b d e u w) _ _ r)
  all_goals
    rintro s t n m ⟨a,b,k⟩
    refine ⟨?_,True.intro⟩
    intro S li lo co ve cl re
    first | apply cl | apply re
    refine ⟨a,b,?_⟩
    intro i j g
    obtain ⟨v,l,r⟩ := k i j g
    exact ⟨v,l,r.1 S li lo co ve cl re⟩

theorem patBoth (P : pat → Prop) (Q : List pat → Prop)
    (a : P Pany) (b : ∀ n, P (Pvar n)) (c : ∀ l, P (Plit l))
    (d : ∀ n ps, Q ps → P (Pcon n ps)) (e : ∀ p, P p → P (Pref p))
    (g : ∀ p n, P p → P (Pas p n)) (j : ∀ p t, P p → P (Ptannot p t))
    (z : Q []) (k : ∀ p ps, P p → Q ps → Q (p::ps)) :
    (∀ p, P p) ∧ (∀ ps, Q ps) :=
  ⟨@pat.rec P Q a b c d e g j z k,@pat.rec_1 P Q a b c d e g j z k⟩

set_option maxHeartbeats 1000000 in
theorem matchBoth (f : LocMap) (c : «namespace» modN conN (Nat × stamp)) (s t : store v)
    (look : ∀ i j, FLOOKUP f i = some j → ∃ a b, store_lookup i s = some a ∧
      store_lookup j t = some b ∧ sv_rel (v_rel f) a b)
    (B : BindingsD → BindingsD → Prop) (u : Option names)
    (add : ∀ n x y a b, v_rel f x y → B a b →
      B ((n,x)::a) (if ∀ w, u = some w → is_used w n then (n,y)::b else b)) :
    (∀ p x y a b, v_rel f x y → B a b →
      matchPost B (pmatch c s p x a) (pmatch c t (u.elim p (fun w => prune_pat w p)) y b)) ∧
    (∀ ps xs ys a b, LIST_REL (v_rel f) xs ys → B a b →
      matchPost B (pmatch_list c s ps xs a)
        (pmatch_list c t (u.elim ps (fun w => prune_pat_list w ps)) ys b)) := by
  apply patBoth
  · intro x y a b r h
    cases u <;> exact ⟨_,rfl,h⟩
  · intro n x y a b r h
    have k := add n x y a b r h
    cases u with
    | none => simp only [reduceCtorEq, false_implies, implies_true, if_true] at k; exact ⟨_,rfl,k⟩
    | some w =>
      by_cases e : is_used w n <;> simp [Option.elim,prune_pat,e,pmatch,matchPost] at k ⊢ <;> exact k
  · intro l x y a b r h
    have k := matchView r
    cases x <;> try exact True.intro
    subst y
    cases u <;> simp only [Option.elim,prune_pat,pmatch] <;>
      repeat' first | split | exact True.intro | exact ⟨_,rfl,h⟩ | rfl
  · intro n ps ih x y a b r h
    have k := matchView r
    cases x <;> try (cases n <;> exact True.intro)
    rename_i z xs
    obtain ⟨ys,rfl,g⟩ := k
    have len : LENGTH xs = LENGTH ys := by
      clear ih r
      induction xs generalizing ys with
      | nil => cases ys <;> first | contradiction | rfl
      | cons x xs step =>
        cases ys with
        | nil => contradiction
        | cons y ys => simp [LENGTH,show xs.length = ys.length from step ys g.2]
    have plen (w) : LENGTH (prune_pat_list w ps) = LENGTH ps := by
      clear ih
      induction ps <;> simp_all [LENGTH,prune_pat_list]
    have j := ih _ _ _ _ g h
    cases n <;> cases z <;> cases u <;>
      simp only [Option.elim,prune_pat,pmatch,len,plen] at j ⊢ <;>
      repeat' first | exact j | exact True.intro | rfl | split
  · intro p ih x y a b r h
    have k := matchView r
    cases x <;> try exact True.intro
    obtain ⟨j,rfl,g⟩ := k
    obtain ⟨v,w,l,m,z⟩ := look _ _ g
    cases v <;> simp only [pmatch,l] <;> try exact True.intro
    cases w <;> try contradiction
    cases u <;> simp only [Option.elim,prune_pat,pmatch,m] <;> exact ih _ _ _ _ z h
  · intro p n ih x y a b r h
    have k := add n x y a b r h
    cases u with
    | none =>
      simp at k
      exact ih _ _ _ _ r k
    | some w =>
      by_cases e : is_used w n <;> simp [Option.elim,prune_pat,e,pmatch] at k ⊢ <;> exact ih _ _ _ _ r k
  · intro p ty ih x y a b r h
    cases u <;> exact ih _ _ _ _ r h
  · rintro (_|⟨x,xs⟩) (_|⟨y,ys⟩) a b r h <;> try contradiction
    · cases u <;> exact ⟨_,rfl,h⟩
    exact True.intro
  · rintro p ps ih it (_|⟨x,xs⟩) (_|⟨y,ys⟩) a b r h <;> try contradiction
    · exact True.intro
    have e : u.elim (p::ps) (fun w => prune_pat_list w (p::ps)) =
        u.elim p (fun w => prune_pat w p) :: u.elim ps (fun w => prune_pat_list w ps) := by
      cases u <;> rfl
    rw [e,pmatch_list,pmatch_list]
    have j := ih _ _ _ _ r.1 h
    cases g : pmatch c s p x a <;> rw [g] at j
    case Match =>
      obtain ⟨b',k,h'⟩ := j
      rw [k]; exact it _ _ _ _ r.2 h'
    case Match_type_error => exact True.intro
    case No_match =>
      simp only [matchPost] at j
      rw [j]
      have k := it _ _ _ _ r.2 h
      cases l : pmatch_list c s ps xs a <;> rw [l] at k
      case Match => obtain ⟨_,q,_⟩ := k; rw [q]; rfl
      case Match_type_error => exact True.intro
      case No_match => simp only [matchPost] at k; rw [k]; rfl

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem pmatch_v_rel :
    (∀ envC refs1 p v1 bs1 refs2 v2 bs2 f,
         v_rel f v1 v2 ∧
         LIST_REL (fun x y => Prod.fst x = Prod.fst y ∧ v_rel f (Prod.snd x) (Prod.snd y)) bs1 bs2 ∧
         (∀ loc1 loc2,
            FLOOKUP f loc1 = some loc2 →
            ∃ sv1 sv2,
              store_lookup loc1 refs1 = some sv1 ∧
              store_lookup loc2 refs2 = some sv2 ∧ sv_rel (v_rel f) sv1 sv2) →
         match pmatch envC refs1 p v1 bs1 with
         | Match bs1' =>
             ∃ bs2',
               pmatch envC refs2 p v2 bs2 = Match bs2' ∧
               LIST_REL (fun x y => Prod.fst x = Prod.fst y ∧ v_rel f (Prod.snd x) (Prod.snd y)) bs1' bs2'
         | No_match => pmatch envC refs2 p v2 bs2 = No_match
         | _ => True) ∧
      (∀ envC refs1 ps vs1 bs1 refs2 vs2 bs2 f,
         LIST_REL (v_rel f) vs1 vs2 ∧
         LIST_REL (fun x y => Prod.fst x = Prod.fst y ∧ v_rel f (Prod.snd x) (Prod.snd y)) bs1 bs2 ∧
         (∀ loc1 loc2,
            FLOOKUP f loc1 = some loc2 →
            ∃ sv1 sv2,
              store_lookup loc1 refs1 = some sv1 ∧
              store_lookup loc2 refs2 = some sv2 ∧ sv_rel (v_rel f) sv1 sv2) →
         match pmatch_list envC refs1 ps vs1 bs1 with
         | Match bs1' =>
             ∃ bs2',
               pmatch_list envC refs2 ps vs2 bs2 = Match bs2' ∧
               LIST_REL (fun x y => Prod.fst x = Prod.fst y ∧ v_rel f (Prod.snd x) (Prod.snd y)) bs1' bs2'
         | No_match => pmatch_list envC refs2 ps vs2 bs2 = No_match
         | _ => True) := by
  constructor <;> rintro c s p x a t y b f ⟨r,h,l⟩
  all_goals
    let B := LIST_REL (fun x y : varN × v => x.1 = y.1 ∧ v_rel f x.2 y.2)
    have k := matchBoth f c s t l B none (by
      intro n x y a b g d
      simp only [reduceCtorEq, false_implies, implies_true, if_true]
      exact ⟨⟨rfl,g⟩,d⟩)
  · exact k.1 p x y a b r h
  · exact k.2 p x y a b r h

/- HOL4: ∀ps envC refs1 refs2 v1 v2 f.
    can_pmatch_all envC refs1 ps v1 ∧ v_rel f v1 v2 ∧
    (∀loc1 loc2.
       FLOOKUP f loc1 = SOME loc2 ⇒
       ∃sv1 sv2.
         store_lookup loc1 refs1 = SOME sv1 ∧
         store_lookup loc2 refs2 = SOME sv2 ∧ sv_rel (v_rel f) sv1 sv2) ⇒
    can_pmatch_all envC refs2 ps v2 -/
theorem can_pmatch_all_v_rel :
    ∀ ps envC refs1 refs2 v1 v2 f,
        can_pmatch_all envC refs1 ps v1 ∧ v_rel f v1 v2 ∧
        (∀ loc1 loc2,
           FLOOKUP f loc1 = some loc2 →
           ∃ sv1 sv2,
             store_lookup loc1 refs1 = some sv1 ∧
             store_lookup loc2 refs2 = some sv2 ∧ sv_rel (v_rel f) sv1 sv2) →
        can_pmatch_all envC refs2 ps v2 := by
  intro ps env a b x y f
  induction ps with
  | nil => intro; trivial
  | cons p ps ih =>
    rintro ⟨h,r,l⟩
    have t := pmatch_v_rel.1 env a p x [] b y [] f ⟨r,trivial,l⟩
    rw [can_pmatch_all] at h ⊢
    split at h
    · contradiction
    rw [if_neg]
    · exact ih ⟨h,r,l⟩
    · cases e : pmatch env a p x [] <;> simp [e] at t
      all_goals first | contradiction | (rw [t]; simp) | (obtain ⟨_,he,_⟩ := t; rw [he]; simp)

/- HOL4: v_rel f bind_exn_v bind_exn_v -/
theorem v_rel_bind_exn_v (f : LocMap) :
    v_rel f bind_exn_v bind_exn_v := by
  intro R li lo co ve cl re; exact co [] [] _ trivial

/- HOL4: ∀xs env funs.
    MAP (λ(f,n,e). (f,Recclosure env funs f)) xs =
    MAP (λname. (name,Recclosure env funs name)) (MAP FST xs) -/
theorem map_rec_env_names {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (xs : List (varN × α × β)) env funs,
      MAP (fun z => (z.1,Recclosure env funs z.1)) xs =
      MAP (fun name => (name,Recclosure env funs name)) (MAP Prod.fst xs) := by
  intros; simp [MAP,List.map_map,Function.comp_def]

/- HOL4: ∀f names names2 env1 env2 funs.
    env_rel f names env1 env2 ∧ EVERY (λ(f,x,e). no_Open e) funs ∧
    fvs_funs funs DIFF set (MAP (Short o FST) funs) ⊆ names ∧
    names2 DIFF set (MAP (Short o FST) funs) ⊆ names ⇒
    env_rel f names2 (env1 with v := build_rec_env funs env1 env1.v)
                     (env2 with v := build_rec_env funs env2 env2.v) -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» semanticPrimitives source_dceProof source_dce

def rec_entries (s : sem_env v) (fs : List (varN × varN × exp)) :=
  fs.map (fun z => (z.1,Recclosure s fs z.1))

theorem entries_append (s : sem_env v) fs e :
    build_rec_env fs s e = nsAppend (alist_to_ns (rec_entries s fs)) e := by
  unfold build_rec_env rec_entries
  generalize fs = gs at *
  have aux (xs : List (varN × varN × exp)) :
      FOLDR (fun (n,_,_) b => nsBind n (Recclosure s gs n) b) e xs =
      nsAppend (alist_to_ns (xs.map fun z => (z.1,Recclosure s gs z.1))) e := by
    cases e
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨n,y,z⟩
      simp [FOLDR,alist_to_ns,nsAppend] at ih ⊢
      rw [ih]; rfl
  exact aux gs

theorem entries_rel {f ns a b} {fs : List (varN × varN × exp)}
    (ab : env_rel f ns a b) (no : EVERY (fun z => no_Open z.2.2) fs)
    (sub : SUBSET (DIFF (fvs_funs fs) (LIST_TO_SET (MAP (Short ∘ Prod.fst) fs))) ns) :
    LIST_REL (fun x y => x.1 = y.1 ∧ v_rel f x.2 y.2) (rec_entries a fs) (rec_entries b fs) := by
  have recs (n) : v_rel f (Recclosure a fs n) (Recclosure b fs n) := by
    intro R li lo co ve cl re
    apply re
    refine ⟨ab.1,no,?_⟩
    rintro x u ⟨hx,ne,hu⟩
    obtain ⟨w,hw,r⟩ := ab.2 x u ⟨sub x ⟨hx,ne⟩,hu⟩
    exact ⟨w,hw,r R li lo co ve cl re⟩
  unfold rec_entries
  suffices ∀ xs : List (varN × varN × exp),
      LIST_REL (fun x y => x.1 = y.1 ∧ v_rel f x.2 y.2)
        (xs.map fun z => (z.1,Recclosure a fs z.1)) (xs.map fun z => (z.1,Recclosure b fs z.1)) from this fs
  intro xs; induction xs <;> simp_all [LIST_REL]

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem env_rel_build_rec_env :
    ∀ f names names2 env1 env2 funs,
        env_rel f names env1 env2 ∧ EVERY (fun z => no_Open z.2.2) funs ∧
        SUBSET (DIFF (fvs_funs funs) (LIST_TO_SET (MAP (Short ∘ Prod.fst) funs))) names ∧
        SUBSET (DIFF (names2) (LIST_TO_SET (MAP (Short ∘ Prod.fst) funs))) names →
        env_rel f names2 {env1 with v := build_rec_env funs env1 env1.v}
                         {env2 with v := build_rec_env funs env2 env2.v} := by
  rintro f ns ms a b fs ⟨ab,no,sub,sub'⟩
  rw [entries_append,entries_append]
  exact env_rel_nsAppend f ns ms a b _ _ ⟨ab,entries_rel ab no sub,by
    simpa [MAP,rec_entries,Function.comp_def] using sub'⟩

/- HOL4: ∀f names env1 env2 funs.
    env_rel f names env1 env2 ∧ EVERY (λ(g,x,e). Short g ∉ names) funs ⇒
    env_rel f names (env1 with v := build_rec_env funs env1 env1.v) env2 -/
theorem env_rel_build_rec_env_unused :
    ∀ f (names : set IdN) env1 env2 (funs : List (varN × varN × exp)),
        env_rel f names env1 env2 ∧ EVERY (fun z => ¬names (Short z.1)) funs →
        env_rel f names {env1 with v := build_rec_env funs env1 env1.v} env2 := by
  rintro f ns a b fs ⟨ab,no⟩
  rw [entries_append]
  refine ⟨ab.1,?_⟩
  rintro x u ⟨hx,hu⟩
  apply ab.2 x u
  refine ⟨hx,?_⟩
  simp only [append_lookup] at hu
  cases x with
  | Long => exact hu
  | Short n =>
    have h : n ∉ fs.map Prod.fst := by
      clear hu
      induction fs with
      | nil => simp
      | cons x xs ih =>
        rintro h
        rcases List.mem_cons.mp h with h|h
        · exact no.1 (h ▸ hx)
        · exact ih no.2 h
    have he := (absent (rec_entries a fs) n).mpr (by simpa [rec_entries,Function.comp_def] using h)
    simpa [he] using hu

/- HOL4: ∀ns s. names_set (delete_names s ns) = names_set s DIFF IMAGE Short (set ns) -/
theorem names_set_delete_names :
    ∀ ns s, names_set (delete_names s ns) = DIFF (names_set s) (IMAGE Short (LIST_TO_SET ns)) := by
  intro ns
  induction ns with
  | nil => intro s; funext x; simp [delete_names,DIFF,IMAGE,LIST_TO_SET]
  | cons n ns ih =>
    rintro ⟨s,l⟩
    rw [delete_names,ih]
    funext x
    simp only [delete_name,names_set,UNION,DIFF,IMAGE,LIST_TO_SET,FDOM,fdomsub]
    cases x <;> simp [List.mem_cons,DRESTRICT,COMPL,INSERT,EMPTY,longs_set_thms.2]
    split <;> simp_all <;> grind

/- HOL4: ∀f b v. v_rel f (Boolv b) v ⇔ v = Boolv b -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce source_dceProof

theorem rel_map {R S : v → v → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ xs ys, LIST_REL R xs ys → LIST_REL S xs ys := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [LIST_REL]
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) r
    · contradiction
    exact ⟨h x y r.1,ih ys r.2⟩

def view (f : LocMap) (a b : v) : Prop :=
  match a with
  | Litv l => b = Litv l
  | Loc p i => ∃ j, b = Loc p j ∧ FLOOKUP f i = some j
  | Conv c xs => ∃ ys, b = Conv c ys ∧ LIST_REL (v_rel f) xs ys
  | Vectorv xs => ∃ ys, b = Vectorv ys ∧ LIST_REL (v_rel f) xs ys
  | Env _ _ => False
  | Closure s n e => ∃ t, b = Closure t n e ∧ s.c = t.c ∧ no_Open e ∧
      ∀ x u, fvs e x ∧ x ≠ Short n ∧ nsLookup s.v x = some u →
        ∃ w, nsLookup t.v x = some w ∧ v_rel f u w
  | Recclosure s fs n => ∃ t, b = Recclosure t fs n ∧ s.c = t.c ∧
      EVERY (fun x => no_Open x.2.2) fs ∧
      ∀ x u, fvs_funs fs x ∧ x ∉ fs.map (fun z => Short z.1) ∧ nsLookup s.v x = some u →
        ∃ w, nsLookup t.v x = some w ∧ v_rel f u w

theorem pack {f a b} (h : view f a b) : v_rel f a b := by
  intro R li lo co ve cl re
  have sub (x y) (g : v_rel f x y) := g R li lo co ve cl re
  cases a <;> simp only [view] at h
  · subst b; apply li
  · obtain ⟨_,rfl,g⟩ := h; exact co _ _ _ (rel_map sub _ _ g)
  · obtain ⟨_,rfl,g,k,u⟩ := h
    apply cl
    refine ⟨g,k,?_⟩
    intro x y e
    obtain ⟨z,w,r⟩ := u x y e
    exact ⟨z,w,sub _ _ r⟩
  · obtain ⟨_,rfl,g,k,u⟩ := h
    apply re
    refine ⟨g,k,?_⟩
    intro x y e
    obtain ⟨z,w,r⟩ := u x y e
    exact ⟨z,w,sub _ _ r⟩
  · obtain ⟨_,rfl,g⟩ := h; exact lo _ _ _ g
  · obtain ⟨_,rfl,g⟩ := h; exact ve _ _ (rel_map sub _ _ g)
 
theorem unpack {f a b} (h : v_rel f a b) : view f a b := by
  refine h (view f) (fun _ => rfl) (fun _ j _ g => ⟨j,rfl,g⟩)
    (fun _ ys _ g => ⟨ys,rfl,rel_map (fun _ _ => pack) _ _ g⟩)
    (fun _ ys g => ⟨ys,rfl,rel_map (fun _ _ => pack) _ _ g⟩) ?_ ?_
  all_goals
    rintro s t x y ⟨g,k,u⟩
    refine ⟨t,rfl,g,k,?_⟩
    intro x y e
    obtain ⟨z,w,r⟩ := u x y e
    exact ⟨z,w,pack r⟩

theorem lookup_append {n : Nat} {s : store v} {a} (h : store_lookup n s = some a) (l : store v) :
    store_lookup n (s ++ l) = some a := by
  unfold store_lookup at *
  split at h
  next hn =>
    rw [if_pos (by simp [LENGTH] at *; omega)]
    rw [← h]
    congr 1
    clear h
    induction n generalizing s with
    | zero => cases s <;> simp_all [LENGTH,EL,HD]
    | succ n ih =>
      cases s with
      | nil => simp [LENGTH] at hn
      | cons x xs => exact ih (s := xs) (by simp [LENGTH] at hn ⊢; omega)
  next => contradiction

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem v_rel_Boolv :
    ∀ f b v, v_rel f (Boolv b) v ↔ v = Boolv b := by
  intro f b w
  unfold Boolv
  split <;> constructor
  all_goals first
    | (intro h; obtain ⟨ys,rfl,g⟩ := unpack h; cases ys <;> first | rfl | contradiction)
    | (rintro rfl; apply pack; exact ⟨[],rfl,trivial⟩)

/- HOL4: sv_rel (v_rel f) sv1 sv2 ∧ f ⊑ f' ⇒ sv_rel (v_rel f') sv1 sv2 -/
theorem sv_rel_submap (f f' : LocMap) (sv1 sv2 : store_v v) :
    sv_rel (v_rel f) sv1 sv2 ∧ SUBMAP f f' → sv_rel (v_rel f') sv1 sv2 := by
  rintro ⟨h,sub⟩
  cases sv1 <;> cases sv2 <;> simp [sv_rel] at h ⊢
  all_goals first | exact h | exact v_rel_submap _ _ _ _ ⟨h,sub⟩ | skip
  all_goals try exact ⟨h.1,v_rel_submap _ _ _ _ ⟨h.2,sub⟩⟩
  rename_i xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> first | trivial | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact ⟨v_rel_submap _ _ _ _ ⟨h.1,sub⟩,ih ys h.2⟩

/- HOL4: (v_rel f (Litv l) v ⇔ v = Litv l) ∧
  (v_rel f (Loc b n) v ⇔ ∃m. v = Loc b m ∧ FLOOKUP f n = SOME m) ∧
  (v_rel f (Conv c vs) v ⇔ ∃ws. v = Conv c ws ∧ LIST_REL (v_rel f) vs ws) ∧
  (v_rel f (Vectorv vs) v ⇔ ∃ws. v = Vectorv ws ∧ LIST_REL (v_rel f) vs ws) ∧
  (v_rel f (Env e i) v ⇔ F) ∧
  (v_rel f (Closure e1 x body) v ⇔
     ∃e2. v = Closure e2 x body ∧ e1.c = e2.c ∧ no_Open body ∧
          ∀y v1. y ∈ fvs body ∧ y ≠ Short x ∧ nsLookup e1.v y = SOME v1 ⇒
                 ∃v2. nsLookup e2.v y = SOME v2 ∧ v_rel f v1 v2) ∧
  (v_rel f (Recclosure e1 funs g) v ⇔
     ∃e2. v = Recclosure e2 funs g ∧ e1.c = e2.c ∧
          EVERY (λ(f,x,e). no_Open e) funs ∧
          ∀y v1. y ∈ fvs_funs funs ∧ ¬MEM y (MAP (Short o FST) funs) ∧
                 nsLookup e1.v y = SOME v1 ⇒
                 ∃v2. nsLookup e2.v y = SOME v2 ∧ v_rel f v1 v2) -/
theorem v_rel_simps (f : LocMap) (l : ast.lit) (b : Prop) (n : Nat) (c : Option stamp) (vs : List v)
    (e e1 : sem_env v) (i : Nat × Nat) (x : varN) (body : exp)
    (funs : List (varN × varN × exp)) (g : varN) (v : semanticPrimitives.v) :
    (v_rel f (Litv l) v ↔ v = Litv l) ∧
      (v_rel f (Loc b n) v ↔ ∃ m, v = Loc b m ∧ FLOOKUP f n = some m) ∧
      (v_rel f (Conv c vs) v ↔ ∃ ws, v = Conv c ws ∧ LIST_REL (v_rel f) vs ws) ∧
      (v_rel f (Vectorv vs) v ↔ ∃ ws, v = Vectorv ws ∧ LIST_REL (v_rel f) vs ws) ∧
      (v_rel f (Env e i) v ↔ False) ∧
      (v_rel f (Closure e1 x body) v ↔
         ∃ e2, v = Closure e2 x body ∧ e1.c = e2.c ∧ no_Open body ∧
              ∀ y v1, fvs body y ∧ y ≠ Short x ∧ nsLookup e1.v y = some v1 →
                     ∃ v2, nsLookup e2.v y = some v2 ∧ v_rel f v1 v2) ∧
      (v_rel f (Recclosure e1 funs g) v ↔
         ∃ e2, v = Recclosure e2 funs g ∧ e1.c = e2.c ∧
              EVERY (fun z => no_Open z.2.2) funs ∧
              ∀ y v1, fvs_funs funs y ∧ y ∉ (MAP (Short ∘ Prod.fst) funs) ∧
                     nsLookup e1.v y = some v1 →
                     ∃ v2, nsLookup e2.v y = some v2 ∧ v_rel f v1 v2) := by
  have eq (a : semanticPrimitives.v) : v_rel f a v ↔ view f a v := ⟨unpack,pack⟩
  exact ⟨eq _,eq _,eq _,eq _,eq _,eq _,eq _⟩

/- HOL4: state_rel f s1 s2 ∧ FLOOKUP f n = SOME m ⇒
  ∃sv1 sv2. store_lookup n s1.refs = SOME sv1 ∧
            store_lookup m s2.refs = SOME sv2 ∧ sv_rel (v_rel f) sv1 sv2 -/
theorem state_rel_store_lookup {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (n m : Nat) :
    state_rel f s1 s2 ∧ FLOOKUP f n = some m →
      ∃ sv1 sv2, store_lookup n s1.refs = some sv1 ∧
                store_lookup m s2.refs = some sv2 ∧ sv_rel (v_rel f) sv1 sv2 := by
  exact fun h => h.1.2.1 n m h.2

/- HOL4: state_rel f s1 s2 ∧ sv_rel (v_rel f) sv1 sv2 ⇒
  f ⊑ f |+ (LENGTH s1.refs, LENGTH s2.refs) ∧
  state_rel (f |+ (LENGTH s1.refs, LENGTH s2.refs))
    (s1 with refs := s1.refs ++ [sv1]) (s2 with refs := s2.refs ++ [sv2]) -/
theorem state_rel_alloc {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (sv1 sv2 : store_v v) :
    state_rel f s1 s2 ∧ sv_rel (v_rel f) sv1 sv2 →
      SUBMAP f (FUPDATE f (LENGTH s1.refs, LENGTH s2.refs)) ∧
      state_rel (FUPDATE f (LENGTH s1.refs, LENGTH s2.refs))
        {s1 with refs := s1.refs ++ [sv1]} {s2 with refs := s2.refs ++ [sv2]} := by
  rintro ⟨⟨inj,l,rest⟩,rel⟩
  have bounds (i j : Nat) (h : f.look i = some j) : i < s1.refs.length ∧ j < s2.refs.length := by
    obtain ⟨_,_,a,b,_⟩ := l i j h
    simp only [store_lookup,LENGTH] at a b
    split at a <;> split at b <;> first | contradiction | exact ⟨by assumption,by assumption⟩
  let g := FUPDATE f (s1.refs.length,s2.refs.length)
  have sub : SUBMAP f g := by
    intro i hi
    cases he : f.look i with
    | none => simp [FDOM,he] at hi
    | some j =>
      have ne := Nat.ne_of_lt (bounds i j he).1
      simp [g,FDOM,FAPPLY,FUPDATE,ne,he]
  have apply_old (i : Nat) (hi : FDOM g i) (ne : i ≠ s1.refs.length) :
      FDOM f i ∧ FAPPLY g i = FAPPLY f i ∧ FAPPLY g i < s2.refs.length := by
    cases he : f.look i with
    | none => simp [FDOM,g,FUPDATE,ne,he] at hi
    | some j => simp [FDOM,g,FUPDATE,FAPPLY,ne,he,(bounds i j he).2]
  have last (s : store v) (a : store_v v) : store_lookup s.length (s ++ [a]) = some a := by
    simp [store_lookup,LENGTH]
    induction s with
    | nil => rfl
    | cons x xs ih => exact ih
  refine ⟨sub,⟨fun _ _ => True.intro,?_⟩,?_,rest⟩
  · change ∀ i j, FDOM g i → FDOM g j → FAPPLY g i = FAPPLY g j → i = j
    intro i j hi hj e
    have new : FAPPLY g s1.refs.length = s2.refs.length := by simp [g,FAPPLY,FUPDATE]
    by_cases h : i = s1.refs.length
    · subst i
      by_cases k : j = s1.refs.length
      · exact k.symm
      · have := (apply_old j hj k).2.2; omega
    obtain ⟨a,b,c⟩ := apply_old i hi h
    by_cases k : j = s1.refs.length
    · subst j; omega
    obtain ⟨d,q,_⟩ := apply_old j hj k
    exact inj.2 i j a d (b.symm.trans (e.trans q))
  · intro i j h
    simp only [FLOOKUP,FUPDATE,LENGTH] at h
    split at h
    · subst i
      cases h
      exact ⟨sv1,sv2,last _ _,last _ _,sv_rel_submap _ _ _ _ ⟨rel,sub⟩⟩
    · obtain ⟨x,y,a,b,r⟩ := l i j h
      exact ⟨x,y,lookup_append a _,lookup_append b _,sv_rel_submap _ _ _ _ ⟨r,sub⟩⟩

/- HOL4: state_rel f s1 s2 ∧ FLOOKUP f n = SOME m ∧ sv_rel (v_rel f) sv1 sv2 ∧
  store_assign n sv1 s1.refs = SOME refs1 ⇒
  ∃refs2. store_assign m sv2 s2.refs = SOME refs2 ∧
          state_rel f (s1 with refs := refs1) (s2 with refs := refs2) -/
theorem state_rel_assign {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (n m : Nat) (sv1 sv2 : store_v v) (refs1 : store v) :
    state_rel f s1 s2 ∧ FLOOKUP f n = some m ∧ sv_rel (v_rel f) sv1 sv2 ∧
      store_assign n sv1 s1.refs = some refs1 →
      ∃ refs2, store_assign m sv2 s2.refs = some refs2 ∧
              state_rel f {s1 with refs := refs1} {s2 with refs := refs2} := by
  rintro ⟨⟨inj,l,rest⟩,e,r,h⟩
  have upd (s : store v) (i j : Nat) (a : store_v v) (hi : i < s.length) :
      store_lookup j (LUPDATE a i s) = if j = i then some a else store_lookup j s := by
    induction s generalizing i j with
    | nil => contradiction
    | cons x xs ih =>
      cases i <;> cases j <;> simp [store_lookup,LUPDATE,LENGTH,EL,TL,HD]
      simpa [store_lookup,LENGTH] using ih _ _ (Nat.lt_of_succ_lt_succ hi)
  obtain ⟨a,b,ha,hb,q⟩ := l _ _ e
  simp only [store_lookup,LENGTH] at ha hb
  split at ha <;> try contradiction
  split at hb <;> try contradiction
  obtain rfl := Option.some.inj ha
  obtain rfl := Option.some.inj hb
  unfold store_assign at h ⊢
  split at h <;> try contradiction
  next hn =>
    cases h
    have same : ∀ a b c d, sv_rel (v_rel f) a b → sv_rel (v_rel f) c d →
        store_v_same_type a c → store_v_same_type b d := by
      intro a b c d hab hcd
      cases a <;> cases b <;> simp [sv_rel] at hab
      all_goals cases c <;> cases d <;> simp [sv_rel] at hcd
      all_goals simp [store_v_same_type]
      all_goals rename_i m1 a m2 b m3 c m4 d
      all_goals rw [hab.1,hcd.1]; cases m2 <;> simp
    rw [if_pos ⟨by assumption,same _ _ _ _ q r hn.2⟩]
    refine ⟨_,rfl,inj,?_,rest⟩
    intro i j he
    by_cases k : i = n
    · subst i
      rw [e] at he
      cases he
      exact ⟨sv1,sv2,by rw [upd _ _ _ _ hn.1,if_pos rfl],by rw [upd _ _ _ _ (by assumption),if_pos rfl],r⟩
    have ne : j ≠ m := by
      intro heq
      subst j
      apply k
      unfold FLOOKUP at *
      exact inj.2 i n (by simp [FDOM,he]) (by simp [FDOM,e]) (by simp [FAPPLY,he,e])
    simp only [upd _ _ _ _ hn.1,upd s2.refs m _ sv2 (by assumption),if_neg k,if_neg ne]
    exact l _ _ he

/- HOL4: (∀x1 y1 x2 y2.
     v_rel f x1 x2 ∧ v_rel f y1 y2 ∧ INJ (FAPPLY f) (FDOM f) UNIV ⇒
     do_eq x1 y1 = do_eq x2 y2) ∧
  (∀x1 y1 x2 y2.
     LIST_REL (v_rel f) x1 x2 ∧ LIST_REL (v_rel f) y1 y2 ∧
     INJ (FAPPLY f) (FDOM f) UNIV ⇒
     do_eq_list x1 y1 = do_eq_list x2 y2) -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce source_dceProof

theorem rel_lengths {R : v → v → Prop} {xs ys : List v} (h : LIST_REL R xs ys) :
    LENGTH xs = LENGTH ys ∧ (NULL xs ↔ NULL ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL, NULL]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => simp [NULL,LENGTH,show xs.length = ys.length from (ih h.2).1]

def cmpRel (f : LocMap) (x x' : v) :=
  ∀ y y', v_rel f y y' → do_eq x y = do_eq x' y' ∧ do_compare x y = do_compare x' y'

theorem cmpLists {f xs xs'} (h : LIST_REL (cmpRel f) xs xs') :
    ∀ ys ys', LIST_REL (v_rel f) ys ys' →
      do_eq_list xs ys = do_eq_list xs' ys' ∧ do_compare_list xs ys = do_compare_list xs' ys' := by
  induction xs generalizing xs' with
  | nil =>
    cases xs' <;> try contradiction
    intro ys ys' r; cases ys <;> cases ys' <;> first | contradiction | exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases xs' with
    | nil => contradiction
    | cons x' xs' =>
      rintro (_|⟨y,ys⟩) (_|⟨y',ys'⟩) r <;> try contradiction
      · exact ⟨rfl,rfl⟩
      obtain ⟨a,b⟩ := h.1 y y' r.1
      obtain ⟨c,d⟩ := ih h.2 ys ys' r.2
      simp only [do_eq_list,do_compare_list,a,b,c,d,and_self]

set_option maxHeartbeats 1000000 in
theorem cmpValues {f x x'} (inj : INJ (FAPPLY f) (FDOM f) UNIV) (h : v_rel f x x') :
    cmpRel f x x' := by
  refine h (cmpRel f) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    unfold cmpRel
    intros
    rename_i y y' hy
    have k := unpack hy
    cases y <;> simp only [view] at k <;> first | contradiction | subst y' | obtain ⟨_,rfl,r⟩ := k
  all_goals try exact ⟨rfl,rfl⟩
  · rename_i i j p a b n m
    have eq : (i = n) = (j = m) := by
      apply propext
      constructor
      · rintro rfl; exact Option.some.inj (a.symm.trans r)
      · rintro rfl
        unfold FLOOKUP at a r
        exact inj.2 _ _ (by simp [FDOM,a]) (by simp [FDOM,r]) (by simp [FAPPLY,a,r])
    simp only [do_eq,do_compare,eq,and_self]
  case' Conv => rename_i xs ys c h₁ _ _ _
  case' Vectorv => rename_i xs ys h₁ _ _
  all_goals
    obtain ⟨a,b⟩ := cmpLists h₁ _ _ r
    simp only [do_eq,do_compare,a,b,(rel_lengths h₁).1,(rel_lengths h₁).2,
      (rel_lengths r).1,(rel_lengths r).2,and_self]

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem v_rel_do_eq (f : LocMap) :
    (∀ x1 y1 x2 y2,
         v_rel f x1 x2 ∧ v_rel f y1 y2 ∧ INJ (FAPPLY f) (FDOM f) UNIV →
         do_eq x1 y1 = do_eq x2 y2) ∧
      (∀ x1 y1 x2 y2,
         LIST_REL (v_rel f) x1 x2 ∧ LIST_REL (v_rel f) y1 y2 ∧
         INJ (FAPPLY f) (FDOM f) UNIV →
         do_eq_list x1 y1 = do_eq_list x2 y2) := by
  constructor
  · rintro x y x' y' ⟨a,b,c⟩
    exact (cmpValues c a y y' b).1
  · rintro xs ys xs' ys' ⟨a,b,c⟩
    exact (cmpLists (rel_map (fun _ _ => cmpValues c) xs xs' a) ys ys' b).1

/- HOL4: (∀x1 y1 x2 y2.
     v_rel f x1 x2 ∧ v_rel f y1 y2 ∧ INJ (FAPPLY f) (FDOM f) UNIV ⇒
     do_compare x1 y1 = do_compare x2 y2) ∧
  (∀x1 y1 x2 y2.
     LIST_REL (v_rel f) x1 x2 ∧ LIST_REL (v_rel f) y1 y2 ∧
     INJ (FAPPLY f) (FDOM f) UNIV ⇒
     do_compare_list x1 y1 = do_compare_list x2 y2) -/
theorem v_rel_do_compare (f : LocMap) :
    (∀ x1 y1 x2 y2,
         v_rel f x1 x2 ∧ v_rel f y1 y2 ∧ INJ (FAPPLY f) (FDOM f) UNIV →
         do_compare x1 y1 = do_compare x2 y2) ∧
      (∀ x1 y1 x2 y2,
         LIST_REL (v_rel f) x1 x2 ∧ LIST_REL (v_rel f) y1 y2 ∧
         INJ (FAPPLY f) (FDOM f) UNIV →
         do_compare_list x1 y1 = do_compare_list x2 y2) := by
  constructor
  · rintro x y x' y' ⟨a,b,c⟩
    exact (cmpValues c a y y' b).2
  · rintro xs ys xs' ys' ⟨a,b,c⟩
    exact (cmpLists (rel_map (fun _ _ => cmpValues c) xs xs' a) ys ys' b).2

/- HOL4: ∀x1 x2. v_rel f x1 x2 ⇒
          OPTREL (LIST_REL (v_rel f)) (v_to_list x1) (v_to_list x2) -/
theorem v_rel_v_to_list (f : LocMap) :
    ∀ x1 x2, v_rel f x1 x2 →
              OPTREL (LIST_REL (v_rel f)) (v_to_list x1) (v_to_list x2) := by
  intro x
  induction x using WellFounded.induction (show WellFounded (fun a b : v => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h x ih =>
  intro y h
  have r := unpack h
  cases x <;> simp only [view] at r
  · subst y; trivial
  case Conv c xs =>
    obtain ⟨ys,rfl,e⟩ := r
    rcases xs with _|⟨a,_|⟨b,_|⟨d,t⟩⟩⟩ <;> rcases ys with _|⟨u,_|⟨w,_|⟨z,l⟩⟩⟩ <;>
      simp only [LIST_REL,and_false,and_true] at e
    all_goals try contradiction
    all_goals cases c <;> try trivial
    all_goals try (rw [v_to_list]; split <;> exact True.intro)
    have hh := ih b (by simp; omega) w e.2
    simp only [v_to_list]
    split
    · cases hb : v_to_list b <;> cases hw : v_to_list w <;> simp [hb,hw,OPTREL,LIST_REL,e.1] at hh ⊢
      exact hh
    · trivial
  all_goals obtain ⟨_,rfl,_⟩ := r; trivial

/- HOL4: ∀xs ys. LIST_REL (v_rel f) xs ys ⇒ v_rel f (list_to_v xs) (list_to_v ys) -/
theorem v_rel_list_to_v (f : LocMap) :
    ∀ xs ys, LIST_REL (v_rel f) xs ys → v_rel f (list_to_v xs) (list_to_v ys) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h; cases ys <;> try contradiction
    intro R li lo co ve cl re; exact co [] [] _ trivial
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) h
    · contradiction
    intro R li lo co ve cl re
    apply co
    exact ⟨h.1 R li lo co ve cl re,(ih ys h.2) R li lo co ve cl re,trivial⟩

/- HOL4: ∀xs ys. LIST_REL (v_rel f) xs ys ⇒ vs_to_string xs = vs_to_string ys -/
theorem v_rel_vs_to_string (f : LocMap) :
    ∀ xs ys, LIST_REL (v_rel f) xs ys → vs_to_string xs = vs_to_string ys := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) h
    · contradiction
    have e := ih ys h.2
    have r := unpack h.1
    cases x <;> simp only [view] at r
    · subst y; rename_i l; cases l <;> simp [vs_to_string,e]
    all_goals first | contradiction | (obtain ⟨_,rfl,_⟩ := r; rfl)

/- HOL4: ∀x1 x2. v_rel f x1 x2 ⇒ v_to_char_list x1 = v_to_char_list x2 -/
theorem v_rel_v_to_char_list (f : LocMap) :
    ∀ x1 x2, v_rel f x1 x2 → v_to_char_list x1 = v_to_char_list x2 := by
  intro x
  induction x using WellFounded.induction (show WellFounded (fun a b : v => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h x ih =>
  intro y h
  have r := unpack h
  cases x <;> simp only [view] at r
  · subst y; rfl
  case Conv c xs =>
    obtain ⟨ys,rfl,e⟩ := r
    rcases xs with _|⟨a,_|⟨b,_|⟨d,t⟩⟩⟩ <;> rcases ys with _|⟨u,_|⟨w,_|⟨z,l⟩⟩⟩ <;>
      simp only [LIST_REL,and_false,and_true] at e
    all_goals try contradiction
    all_goals cases c <;> try rfl
    all_goals try (simp [v_to_char_list]; done)
    all_goals try (have u := unpack e; cases a <;> simp only [view] at u <;> first | contradiction | (subst_vars; rfl) | (obtain ⟨_,rfl,_⟩ := u; rfl))
    have hh := ih b (by simp; omega) w e.2
    have ra := unpack e.1
    cases a <;> simp only [view] at ra
    · subst u; cases ‹ast.lit› <;> simp [v_to_char_list,hh]
    all_goals obtain ⟨_,rfl,_⟩ := ra; rfl
  all_goals obtain ⟨_,rfl,_⟩ := r; rfl

/- HOL4: ∀ty v1 v2. v_rel f v1 v2 ⇒
             (check_type ty v1 ⇔ check_type ty v2) ∧
             (check_type ty v1 ⇒ v1 = v2) -/
theorem v_rel_check_type (f : LocMap) :
    ∀ ty v1 v2, v_rel f v1 v2 →
                 (check_type ty v1 ↔ check_type ty v2) ∧
                 (check_type ty v1 → v1 = v2) := by
  intro ty v w h
  refine h (fun a b => (check_type ty a ↔ check_type ty b) ∧ (check_type ty a → a = b)) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  all_goals intros
  all_goals try cases ty <;> simp [check_type,Boolv]
  all_goals repeat' split <;> simp_all [LIST_REL]
  rename_i xs ys c h
  cases xs <;> cases ys <;> simp_all [LIST_REL]

/- HOL4: ∀vs ws. LIST_REL (v_rel f) vs ws ∧ EVERY (check_type ty) vs ⇒ vs = ws -/
theorem v_rel_EVERY_check_type (f : LocMap) (ty : prim_type) :
    ∀ vs ws, LIST_REL (v_rel f) vs ws ∧ EVERY (check_type ty) vs → vs = ws := by
  intro vs
  induction vs with
  | nil => rintro (_|_) ⟨h,_⟩ <;> first | rfl | contradiction
  | cons v vs ih =>
    rintro (_|⟨w,ws⟩) ⟨h,g⟩
    · contradiction
    exact congr (congrArg List.cons ((v_rel_check_type f ty _ _ h.1).2 g.1)) (ih _ ⟨h.2,g.2⟩)

/- HOL4: ∀v1 v2. v_rel f v1 v2 ⇒ dest_Litv v1 = dest_Litv v2 -/
theorem v_rel_dest_Litv (f : LocMap) :
    ∀ v1 v2, v_rel f v1 v2 → dest_Litv v1 = dest_Litv v2 := by
  intro v w h
  exact h (fun a b => dest_Litv a = dest_Litv b) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

/- HOL4: v_rel f v1 w1 ∧ v_rel f v2 w2 ⇒ do_test test ty v1 v2 = do_test test ty w1 w2 -/
theorem v_rel_do_test (f : LocMap) (v1 w1 v2 w2 : v) (test : ast.test) (ty : prim_type) :
    v_rel f v1 w1 ∧ v_rel f v2 w2 → do_test test ty v1 v2 = do_test test ty w1 w2 := by
  rintro ⟨h,g⟩
  obtain ⟨a,b⟩ := v_rel_check_type _ ty _ _ h
  obtain ⟨c,d⟩ := v_rel_check_type _ ty _ _ g
  cases test <;> simp only [do_test,←a,←c, v_rel_dest_Litv _ _ _ h,v_rel_dest_Litv _ _ _ g] <;> split <;> first | rfl | (rename_i h; rw [b h.1,d h.2])

/- HOL4: (∀l. v_rel f (Litv l) (Litv l)) ∧
  (∀c. v_rel f (Conv c []) (Conv c [])) ∧
  (∀n. v_rel f (nat_to_v n) (nat_to_v n)) ∧
  v_rel f sub_exn_v sub_exn_v ∧ v_rel f chr_exn_v chr_exn_v ∧
  v_rel f div_exn_v div_exn_v -/
theorem v_rel_refl (f : LocMap) :
    (∀ l, v_rel f (Litv l) (Litv l)) ∧
      (∀ c, v_rel f (Conv c []) (Conv c [])) ∧
      (∀ n, v_rel f (nat_to_v n) (nat_to_v n)) ∧
      v_rel f sub_exn_v sub_exn_v ∧ v_rel f chr_exn_v chr_exn_v ∧
      v_rel f div_exn_v div_exn_v := by
  repeat' apply And.intro
  all_goals intros; intro R li lo co ve cl re; first | apply li | exact co [] [] _ trivial

/- HOL4: ∀a ty vs x.
    do_arith a ty vs = SOME x ⇒
    (∀e. x = INL e ⇒ v_rel f e e) ∧ (∀v. x = INR v ⇒ v_rel f v v) -/
theorem v_rel_do_arith_res (f : LocMap) :
    ∀ a ty vs x,
        do_arith a ty vs = some x →
        (∀ e, x = Sum.inl e → v_rel f e e) ∧ (∀ v, x = Sum.inr v → v_rel f v v) := by
  intro a ty vs x h
  unfold do_arith at h
  repeat' split at h
  all_goals cases h
  all_goals
    constructor <;> intro y hy <;> cases hy
    first
    | exact v_rel_refl f |>.1 _
    | exact v_rel_refl f |>.2.2.2.2.2
    | exact (v_rel_Boolv f _ _).mpr rfl

/- HOL4: ∀v ty1 ty2 x.
    do_conversion v ty1 ty2 = SOME x ⇒
    (∀e. x = INL e ⇒ v_rel f e e) ∧ (∀w. x = INR w ⇒ v_rel f w w) -/
theorem v_rel_do_conversion_res (f : LocMap) :
    ∀ v ty1 ty2 x,
        do_conversion v ty1 ty2 = some x →
        (∀ e, x = Sum.inl e → v_rel f e e) ∧ (∀ w, x = Sum.inr w → v_rel f w w) := by
  intro v ty1 ty2 x h
  unfold do_conversion at h
  repeat' first | split at h | dsimp only at h
  all_goals cases h
  all_goals
    constructor <;> intro y hy <;> cases hy
    first
    | exact v_rel_refl f |>.1 _
    | exact v_rel_refl f |>.2.2.2.2.1

/- HOL4: state_rel f s1 s2 ∧ FLOOKUP f n = SOME m ⇒
  (∀ws. store_lookup n s1.refs = SOME (W8array ws) ⇒
        store_lookup m s2.refs = SOME (W8array ws)) ∧
  (∀v. store_lookup n s1.refs = SOME (Refv v) ⇒
       ∃w. store_lookup m s2.refs = SOME (Refv w) ∧ v_rel f v w) ∧
  (∀vs. store_lookup n s1.refs = SOME (Varray vs) ⇒
        ∃xs. store_lookup m s2.refs = SOME (Varray xs) ∧
             LIST_REL (v_rel f) vs xs) -/
theorem state_rel_store_lookup_type {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (n m : Nat) :
    state_rel f s1 s2 ∧ FLOOKUP f n = some m →
      (∀ ws, store_lookup n s1.refs = some (W8array ws) →
            store_lookup m s2.refs = some (W8array ws)) ∧
      (∀ v, store_lookup n s1.refs = some (Refv v) →
           ∃ w, store_lookup m s2.refs = some (Refv w) ∧ v_rel f v w) ∧
      (∀ vs, store_lookup n s1.refs = some (Varray vs) →
            ∃ xs, store_lookup m s2.refs = some (Varray xs) ∧
                 LIST_REL (v_rel f) vs xs) := by
  intro h
  obtain ⟨a,b,ha,hb,hr⟩ := state_rel_store_lookup _ _ _ _ _ h
  cases a <;> cases b <;> simp [sv_rel] at hr <;> simp [ha,hb,hr]

/- HOL4: state_rel f s1 s2 ∧ sv_rel (v_rel f) sv1 sv2 ⇒
  ∃f'. f ⊑ f' ∧
       state_rel f' (s1 with refs := s1.refs ++ [sv1])
                    (s2 with refs := s2.refs ++ [sv2]) ∧
       FLOOKUP f' (LENGTH s1.refs) = SOME (LENGTH s2.refs) -/
theorem state_rel_alloc_fresh {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (sv1 sv2 : store_v v) :
    state_rel f s1 s2 ∧ sv_rel (v_rel f) sv1 sv2 →
      ∃ f', SUBMAP f f' ∧
           state_rel f' {s1 with refs := s1.refs ++ [sv1]}
                        {s2 with refs := s2.refs ++ [sv2]} ∧
           FLOOKUP f' (LENGTH s1.refs) = some (LENGTH s2.refs) := by
  intro h
  obtain ⟨a,b⟩ := state_rel_alloc f s1 s2 sv1 sv2 h
  exact ⟨_,a,b,by simp [FLOOKUP,FUPDATE]⟩

/- HOL4: ((s:'ffi evalSem$state) with refs := s.refs = s) ∧
  ((s:'ffi evalSem$state) with <|refs := r; ffi := s.ffi|> =
   s with refs := r) -/
theorem state_with_id {φ : Type} [Nonempty φ] (s : evalSem.state φ) (r : store v) :
    {s with refs := s.refs} = s ∧ {s with refs := r, ffi := s.ffi} = {s with refs := r} := by
  intros; exact ⟨rfl,rfl⟩

/- HOL4: state_rel f s1 s2 ∧ LIST_REL (v_rel f) vs ws ⇒
  (∀m v1. dest_thunk vs s1.refs = IsThunk m v1 ⇒
          ∃v2. dest_thunk ws s2.refs = IsThunk m v2 ∧ v_rel f v1 v2) ∧
  (dest_thunk vs s1.refs = NotThunk ⇒ dest_thunk ws s2.refs = NotThunk) -/
theorem state_rel_dest_thunk {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (vs ws : List v) :
    state_rel f s1 s2 ∧ LIST_REL (v_rel f) vs ws →
      (∀ m v1, dest_thunk vs s1.refs = IsThunk m v1 →
              ∃ v2, dest_thunk ws s2.refs = IsThunk m v2 ∧ v_rel f v1 v2) ∧
      (dest_thunk vs s1.refs = NotThunk → dest_thunk ws s2.refs = NotThunk) := by
  rintro ⟨s,r⟩
  rcases vs with _|⟨x,_|⟨y,xs⟩⟩ <;> rcases ws with _|⟨w,_|⟨z,ys⟩⟩ <;>
    simp [LIST_REL] at r
  all_goals try (simp [dest_thunk]; done)
  have t := unpack r
  cases x <;> simp only [view] at t
  case Loc b n =>
    obtain ⟨j,rfl,e⟩ := t
    obtain ⟨a,c,ha,hc,q⟩ := s.2.1 n j e
    cases a <;> cases c <;> simp [sv_rel] at q
    all_goals simp [dest_thunk,ha,hc]
    obtain ⟨rfl,h⟩ := q
    cases ‹thunk_mode› <;> by_cases hb : b <;> simp [hb,h]
  all_goals first | (subst w; simp [dest_thunk]) | (obtain ⟨_,rfl,_⟩ := t; simp [dest_thunk])

/- HOL4: state_rel f s1 s2 ∧ v_rel f v w ∧ ¬bad_thunk_update m v s1.refs ⇒
  ¬bad_thunk_update m w s2.refs -/
theorem state_rel_bad_thunk_update {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (m : thunk_mode) (v w : semanticPrimitives.v) :
    state_rel f s1 s2 ∧ v_rel f v w ∧ ¬bad_thunk_update m v s1.refs →
      ¬bad_thunk_update m w s2.refs := by
  rintro ⟨s,r,h⟩ ⟨e,ne⟩
  exact ne ((state_rel_dest_thunk f s1 s2 [v] [w] ⟨s,r,trivial⟩).2
    (Classical.byContradiction (fun g => h ⟨e,g⟩)))

/- HOL4: state_rel f s1 s2 ∧ LIST_REL (v_rel f) vs ws ∧ LIST_REL (v_rel f) vs' ws' ∧
  update_thunk vs s1.refs vs' = SOME refs1 ⇒
  ∃refs2. update_thunk ws s2.refs ws' = SOME refs2 ∧
          state_rel f (s1 with refs := refs1) (s2 with refs := refs2) -/
theorem state_rel_update_thunk {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (vs ws vs' ws' : List v) (refs1 : store v) :
    state_rel f s1 s2 ∧ LIST_REL (v_rel f) vs ws ∧ LIST_REL (v_rel f) vs' ws' ∧
      update_thunk vs s1.refs vs' = some refs1 →
      ∃ refs2, update_thunk ws s2.refs ws' = some refs2 ∧
              state_rel f {s1 with refs := refs1} {s2 with refs := refs2} := by
  rintro ⟨s,r,q,h⟩
  rcases vs with _|⟨x,_|⟨_,_⟩⟩ <;> try (simp [update_thunk] at h)
  rcases vs' with _|⟨y,_|⟨_,_⟩⟩ <;> try (simp [update_thunk] at h)
  rcases ws with _|⟨u,_|⟨_,_⟩⟩ <;> simp [LIST_REL] at r
  rcases ws' with _|⟨w,_|⟨_,_⟩⟩ <;> simp [LIST_REL] at q
  cases x <;> simp [update_thunk] at h
  case Loc b n =>
    obtain ⟨m,rfl,e⟩ := unpack r
    by_cases hb : b
    · simp [hb] at h
    simp [hb] at h
    cases d : dest_thunk [y] s1.refs <;> simp [d] at h
    have d' := (state_rel_dest_thunk f s1 s2 [y] [w] ⟨s,q,trivial⟩).2 d
    simp [update_thunk,hb,d']
    exact state_rel_assign f s1 s2 n m _ _ refs1 ⟨s,e,show sv_rel (v_rel f) (.Thunk Evaluated y) (.Thunk Evaluated w) from ⟨rfl,q⟩,h⟩

/- HOL4: ∀funs g x e.
    find_recfun g funs = SOME (x,e) ⇒ fvs e DELETE Short x ⊆ fvs_funs funs -/
theorem fvs_find_recfun :
    ∀ funs g x e,
        find_recfun g funs = some (x,e) → SUBSET (DELETE (fvs e) (Short x)) (fvs_funs funs) := by
  intro funs g
  induction funs with
  | nil => simp [find_recfun]
  | cons a fs ih =>
    obtain ⟨n,y,d⟩ := a
    intro x e h
    simp only [find_recfun] at h
    rw [fvs_funs]
    split at h
    · cases h; exact fun i h => .inl h
    · exact fun i hx => .inr (ih _ _ h i hx)

/- HOL4: ∀funs g x e.
    find_recfun g funs = SOME (x,e) ∧ EVERY (λ(f,x,e). no_Open e) funs ⇒
    no_Open e -/
theorem no_Open_find_recfun {α : Type} [Nonempty α] :
    ∀ (funs : List (varN × α × exp)) g x e,
        find_recfun g funs = some (x,e) ∧ EVERY (fun z => no_Open z.2.2) funs →
        no_Open e := by
  intro funs g
  induction funs with
  | nil => simp [find_recfun]
  | cons a fs ih =>
    obtain ⟨n,y,d⟩ := a
    rintro x e ⟨h,hf⟩
    simp only [find_recfun] at h
    split at h
    · cases h; exact hf.1
    · exact ih _ _ ⟨h,hf.2⟩

/- HOL4: LIST_REL (v_rel f) vs ws ∧ do_opapp vs = SOME (env1,e) ⇒
  ∃env2. do_opapp ws = SOME (env2,e) ∧ env_rel f (fvs e) env1 env2 ∧
         no_Open e -/
theorem do_opapp_v_rel (f : LocMap) (vs ws : List v) (env1 : sem_env v) (e : exp) :
    LIST_REL (v_rel f) vs ws ∧ do_opapp vs = some (env1,e) →
      ∃ env2, do_opapp ws = some (env2,e) ∧ env_rel f (fvs e) env1 env2 ∧
             no_Open e := by
  rintro ⟨r,h⟩
  rcases vs with _|⟨a,_|⟨x,_|⟨_,_⟩⟩⟩ <;> try (simp [do_opapp] at h)
  rcases ws with _|⟨b,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp [LIST_REL] at r
  have g := unpack r.1
  cases a <;> simp [do_opapp] at h
  case Closure s n body =>
    obtain ⟨t,rfl,c,no,l⟩ := g
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨_,rfl,?_,no⟩
    have rel : env_rel f (DELETE (fvs body) (Short n)) s t :=
      ⟨c,fun z u h => l z u ⟨h.1.1,h.1.2,h.2⟩⟩
    exact env_rel_nsOptBind f _ s t (some n) x y _ ⟨rel,r.2,by simp [SUBSET,DIFF,INSERT,EMPTY,DELETE]⟩
  case Recclosure s fs n =>
    obtain ⟨t,rfl,c,no,l⟩ := g
    obtain ⟨hd,h⟩ := h
    ·
      cases k : find_recfun n fs with
      | none => simp [k] at h
      | some p =>
        obtain ⟨z,body⟩ := p
        simp [k] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [do_opapp,hd,k,no_Open_find_recfun _ _ _ _ ⟨k,no⟩]
        let ns := DIFF (fvs_funs fs) (LIST_TO_SET (MAP (Short ∘ Prod.fst) fs))
        have rel : env_rel f ns s t := ⟨c,fun z u h => l z u ⟨h.1.1,h.1.2,h.2⟩⟩
        have recs := env_rel_build_rec_env f ns (fvs_funs fs) s t fs ⟨rel,no,fun _ h => h,fun _ h => h⟩
        exact env_rel_nsOptBind f _ _ _ (some z) x y _ ⟨recs,r.2,by
          simpa [SUBSET,DIFF,DELETE,INSERT,EMPTY] using fvs_find_recfun _ _ _ _ k⟩

/- HOL4: state_rel f s1 s2 ∧ v_rel f v w ⇒
  index_witness_length s1.refs v = index_witness_length s2.refs w -/
theorem v_rel_index_witness_length {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (v w : semanticPrimitives.v) :
    state_rel f s1 s2 ∧ v_rel f v w →
      index_witness_length s1.refs v = index_witness_length s2.refs w := by
  rintro ⟨s,r⟩
  have len : ∀ xs ys, LIST_REL (v_rel f) xs ys → xs.length = ys.length := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys <;> first | rfl | contradiction
    | cons x xs ih =>
      rintro (_|⟨y,ys⟩) h
      · contradiction
      exact congrArg Nat.succ (ih ys h.2)
  have hr := unpack r
  cases v <;> simp only [view] at hr
  · subst w; cases ‹ast.lit› <;> rfl
  · obtain ⟨_,rfl,_⟩ := hr; rfl
  · obtain ⟨_,rfl,_⟩ := hr; rfl
  · obtain ⟨_,rfl,_⟩ := hr; rfl
  · obtain ⟨j,rfl,e⟩ := hr
    obtain ⟨a,b,ha,hb,rel⟩ := s.2.1 _ _ e
    cases a <;> cases b <;> simp [sv_rel] at rel
    all_goals simp [index_witness_length,ha,hb,LENGTH]
    all_goals first | assumption | rw [rel] | rw [len _ _ rel]
  · obtain ⟨_,rfl,hz⟩ := hr
    simp [index_witness_length,LENGTH,len _ _ hz]

/- HOL4: state_rel f s1 s2 ∧ LIST_REL (v_rel f) vs ws ⇒
  unsafe_index_bound s1.refs vs = unsafe_index_bound s2.refs ws -/
theorem v_rel_unsafe_index_bound {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (vs ws : List v) :
    state_rel f s1 s2 ∧ LIST_REL (v_rel f) vs ws →
      unsafe_index_bound s1.refs vs = unsafe_index_bound s2.refs ws := by
  rintro ⟨s,h⟩
  rcases vs with _|⟨x,_|⟨y,xs⟩⟩ <;> rcases ws with _|⟨w,_|⟨z,ys⟩⟩ <;>
    simp [LIST_REL,unsafe_index_bound] at h ⊢
  rw [v_rel_index_witness_length f s1 s2 x w ⟨s,h⟩]

/- HOL4: state_rel f s1 s2 ∧ LIST_REL (v_rel f) vs ws ∧
  do_app (s1.refs,s1.ffi) op vs = SOME ((refs1,ffi1),r) ∧
  r ≠ Rerr (Rabort Rtype_error) ⇒
  ∃f' refs2 ffi2 r'.
    do_app (s2.refs,s2.ffi) op ws = SOME ((refs2,ffi2),r') ∧ f ⊑ f' ∧
    state_rel f' (s1 with <| refs := refs1; ffi := ffi1 |>)
                 (s2 with <| refs := refs2; ffi := ffi2 |>) ∧
    result_rel (v_rel f') (v_rel f') r r' -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce source_dceProof

theorem subId (f : LocMap) : SUBMAP f f := fun _ h => ⟨h,rfl⟩

theorem subSeq {f g k : LocMap} (a : SUBMAP f g) (b : SUBMAP g k) : SUBMAP f k :=
  fun x h => ⟨(b x (a x h).1).1,(a x h).2.trans (b x (a x h).1).2⟩


end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce source_dceProof

def opSimD {φ : Type} (f : LocMap) (s t : evalSem.state φ)
    (a b : Option ((store v × ffi.ffi_state φ) × result v v)) :=
  ∀ refs ffi r, a = some ((refs,ffi),r) →
    ∃ k refs' ffi' r', b = some ((refs',ffi'),r') ∧ SUBMAP f k ∧
      state_rel k {s with refs := refs, ffi := ffi} {t with refs := refs', ffi := ffi'} ∧
      result_rel (v_rel k) (v_rel k) r r'

variable {φ : Type} {f : LocMap} {s t : evalSem.state φ}

theorem retD {r r'} (st : state_rel f s t) (h : result_rel (v_rel f) (v_rel f) r r') :
    opSimD f s t (some ((s.refs,s.ffi),r)) (some ((t.refs,t.ffi),r')) := by
  intro refs ffi res g; cases g
  exact ⟨f,_,_,_,rfl,subId _,st,h⟩

theorem noneD {b} : opSimD f s t none b := by
  intro refs ffi r h; contradiction

variable [Nonempty φ]

theorem allocD {a b} {p : Prop} (st : state_rel f s t) (h : sv_rel (v_rel f) a b) :
    opSimD f s t (some ((s.refs ++ [a],s.ffi),Rval (Loc p (LENGTH s.refs))))
      (some ((t.refs ++ [b],t.ffi),Rval (Loc p (LENGTH t.refs)))) := by
  intro refs ffi r e; cases e
  obtain ⟨k,i,j,l⟩ := state_rel_alloc_fresh f s t a b ⟨st,h⟩
  exact ⟨k,_,_,_,rfl,i,j,pack ⟨_,rfl,l⟩⟩

theorem assignD {a b i j} (st : state_rel f s t) (l : FLOOKUP f i = some j)
    (h : sv_rel (v_rel f) a b) :
    opSimD f s t
      (match store_assign i a s.refs with
       | none => none
       | some r => some ((r,s.ffi),Rval (Conv none [])))
      (match store_assign j b t.refs with
       | none => none
       | some r => some ((r,t.ffi),Rval (Conv none []))) := by
  split
  · exact noneD
  rename_i r g
  obtain ⟨r',e,q⟩ := state_rel_assign _ _ _ _ _ _ _ _ ⟨st,l,h,g⟩
  rw [e]
  intro refs ffi res eq; cases eq
  exact ⟨f,_,_,_,rfl,subId _,q,(v_rel_refl f).2.1 _⟩

theorem consD {x xs ys} (h : LIST_REL (v_rel f) (x::xs) ys) :
    ∃ y zs, ys = y::zs ∧ v_rel f x y ∧ LIST_REL (v_rel f) xs zs := by
  cases ys <;> first | contradiction | exact ⟨_,_,rfl,h⟩

theorem nilD {ys} (h : LIST_REL (v_rel f) [] ys) : ys = [] := by cases ys <;> trivial

theorem litD {l y} (h : v_rel f (Litv l) y) : y = Litv l := unpack h

theorem locD {p i y} (h : v_rel f (Loc p i) y) :
    ∃ j, y = Loc p j ∧ FLOOKUP f i = some j := unpack h

theorem vecD {xs y} (h : v_rel f (Vectorv xs) y) :
    ∃ ys, y = Vectorv ys ∧ LIST_REL (v_rel f) xs ys := unpack h
theorem assignRefD {a b i j} (st : state_rel f s t) (l : FLOOKUP f i = some j)
    (h : sv_rel (v_rel f) a b) :
    opSimD f s t
      (match store_assign i a s.refs with
       | some r => some ((r,s.ffi),Rval (Conv none []))
       | none => none)
      (match store_assign j b t.refs with
       | some r => some ((r,t.ffi),Rval (Conv none []))
       | none => none) := by
  split
  rename_i r g
  obtain ⟨r',e,q⟩ := state_rel_assign _ _ _ _ _ _ _ _ ⟨st,l,h,g⟩
  rw [e]
  intro refs ffi res eq; cases eq
  exact ⟨f,_,_,_,rfl,subId _,q,(v_rel_refl f).2.1 _⟩
  exact noneD

theorem assignCopyD {a b i j} (st : state_rel f s t) (l : FLOOKUP f i = some j)
    (h : sv_rel (v_rel f) a b) :
    opSimD f s t
      (match store_assign i a s.refs with
       | some r => some ((r,s.ffi),Rval (Conv none []))
       | _ => none)
      (match store_assign j b t.refs with
       | some r => some ((r,t.ffi),Rval (Conv none []))
       | _ => none) := by
  split
  rename_i r g
  obtain ⟨r',e,q⟩ := state_rel_assign _ _ _ _ _ _ _ _ ⟨st,l,h,g⟩
  rw [e]
  intro refs ffi res eq; cases eq
  exact ⟨f,_,_,_,rfl,subId _,q,(v_rel_refl f).2.1 _⟩
  exact noneD

theorem appendOpD {xs ys us vs : List v} (h : LIST_REL (v_rel f) xs ys)
    (k : LIST_REL (v_rel f) us vs) : LIST_REL (v_rel f) (xs ++ us) (ys ++ vs) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | contradiction | exact k
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact ⟨h.1,ih h.2⟩

theorem slicesD {xs ys : List v} (h : LIST_REL (v_rel f) xs ys) (n : Nat) :
    LIST_REL (v_rel f) (TAKE n xs) (TAKE n ys) ∧ LIST_REL (v_rel f) (DROP n xs) (DROP n ys) := by
  induction n generalizing xs ys with
  | zero => exact ⟨True.intro,h⟩
  | succ n ih =>
    cases xs <;> cases ys <;> try contradiction
    · simp [TAKE,DROP,LIST_REL]
    · exact ⟨⟨h.1,(ih h.2).1⟩,(ih h.2).2⟩

theorem copyD {xs ys : List v} (h : LIST_REL (v_rel f) xs ys) (i j : Int) :
    OPTREL (LIST_REL (v_rel f)) (copy_array (xs,i) j none) (copy_array (ys,i) j none) := by
  simp only [copy_array,(rel_lengths h).1]
  split
  · trivial
  · exact (slicesD (slicesD h _).2 _).1

theorem copyToD {xs ys us vs : List v} (h : LIST_REL (v_rel f) xs ys)
    (k : LIST_REL (v_rel f) us vs) (i j l : Int) :
    OPTREL (LIST_REL (v_rel f)) (copy_array (xs,i) j (some (us,l))) (copy_array (ys,i) j (some (vs,l))) := by
  simp only [copy_array,(rel_lengths h).1,(rel_lengths k).1]
  repeat' split
  all_goals first | trivial | exact appendOpD (appendOpD (slicesD k _).1
    (slicesD (slicesD h _).2 _).1) (slicesD k _).2

theorem updateD {x y xs ys} (h : LIST_REL (v_rel f) xs ys) (k : v_rel f x y) (n : Nat) :
    LIST_REL (v_rel f) (LUPDATE x n xs) (LUPDATE y n ys) := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> first | contradiction | trivial | exact ⟨k,h.2⟩
  | succ n ih =>
    cases xs <;> cases ys <;> first | contradiction | trivial | exact ⟨h.1,ih h.2⟩

theorem elD {xs ys} (h : LIST_REL (v_rel f) xs ys) {n : Nat} (k : n < LENGTH xs) :
    v_rel f (EL n xs) (EL n ys) := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> first | contradiction | exact h.1 | simp [LENGTH] at k
  | succ n ih =>
    cases xs <;> cases ys <;> first | contradiction | (simp [LENGTH] at k; exact ih h.2 k)

theorem replicateD {x y} (r : v_rel f x y) (n : Nat) :
    LIST_REL (v_rel f) (REPLICATE n x) (REPLICATE n y) := by
  induction n <;> simp_all [REPLICATE,LIST_REL]

theorem charsD (f : LocMap) (xs : List char) :
    v_rel f (list_to_v (MAP (fun c => Litv (.Char c)) xs)) (list_to_v (MAP (fun c => Litv (.Char c)) xs)) := by
  apply v_rel_list_to_v
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨(v_rel_refl _).1 _,ih⟩

theorem isBoolD {x y} (h : v_rel f x y) (k : x = Boolv True ∨ x = Boolv False) : y = x := by
  rcases k with rfl|rfl <;> exact (v_rel_Boolv _ _ _).mp h

set_option linter.unusedSectionVars false
theorem primEquality {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Equality vs) (do_app (t.refs,t.ffi) Equality ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases nilD r1
  delta do_app
  dsimp only
  rw [(v_rel_do_eq f).1 _ _ _ _ ⟨h0,h1,st.1⟩]
  split <;> first | exact noneD | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primPolyCompare {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) PolyCompare vs) (do_app (t.refs,t.ffi) PolyCompare ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases nilD r1
  delta do_app
  dsimp only
  rw [(v_rel_do_compare f).1 _ _ _ _ ⟨h0,h1,st.1⟩]
  split <;> first | exact noneD | exact retD st ((v_rel_refl _).1 _)

theorem primOpref {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Opref vs) (do_app (t.refs,t.ffi) Opref ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases nilD r0
  delta do_app
  dsimp only
  exact allocD st h0

theorem primOpassign {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Opassign vs) (do_app (t.refs,t.ffi) Opassign ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases nilD r1
  delta do_app
  dsimp only
  apply assignRefD st p0
  exact h1

theorem primOpderef {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Opderef vs) (do_app (t.refs,t.ffi) Opderef ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  cases nilD r0
  delta do_app
  dsimp only
  split
  · rename_i x g
    obtain ⟨y,k,r⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).2.1 x g
    rw [k]; exact retD st r
  · exact noneD

theorem primAw8alloc {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8alloc vs) (do_app (t.refs,t.ffi) Aw8alloc ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  split
  · exact retD st (v_rel_refl _).2.2.2.1
  · exact allocD st rfl

theorem primAalloc {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aalloc vs) (do_app (t.refs,t.ffi) Aalloc ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases nilD r1
  delta do_app
  dsimp only
  split
  · exact retD st (v_rel_refl _).2.2.2.1
  · exact allocD st (replicateD h1 _)

theorem primAallocFixed {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) AallocFixed vs) (do_app (t.refs,t.ffi) AallocFixed ws) := by
  exact allocD st h

theorem primConfigGC {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) ConfigGC vs) (do_app (t.refs,t.ffi) ConfigGC ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  exact retD st ((v_rel_refl _).2.1 _)

theorem primStrlen {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Strlen vs) (do_app (t.refs,t.ffi) Strlen ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  cases nilD r0
  exact retD st ((v_rel_refl _).1 _)

theorem primExplode {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Explode vs) (do_app (t.refs,t.ffi) Explode ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases nilD r0
  cases x0 <;> try exact noneD
  rename_i l
  cases l <;> try exact noneD
  cases litD h0; exact retD st (charsD _ _)

theorem primImplode {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Implode vs) (do_app (t.refs,t.ffi) Implode ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases nilD r0
  delta do_app
  dsimp only
  rw [v_rel_v_to_char_list _ _ _ h0]
  split <;> first | exact noneD | exact retD st ((v_rel_refl _).1 _)

theorem primTest (a : ast.test) (ty : prim_type) {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) (Test a ty) vs) (do_app (t.refs,t.ffi) (Test a ty) ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases nilD r1
  delta do_app
  dsimp only
  rw [v_rel_do_test _ _ _ _ _ _ _ ⟨h0,h1⟩]
  split <;> first | exact noneD | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primStrsub {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Strsub vs) (do_app (t.refs,t.ffi) Strsub ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1

theorem primStrsub_unsafe {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Strsub_unsafe vs) (do_app (t.refs,t.ffi) Strsub_unsafe ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1

theorem primStrScanEq {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) StrScanEq vs) (do_app (t.refs,t.ffi) StrScanEq ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs2 with _|⟨x3,xs3⟩ <;> try exact noneD
  cases x3 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs3 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  obtain ⟨y3,ys3,rfl,h3,r3⟩ := consD r2
  cases litD h3
  cases nilD r3
  delta do_app
  dsimp only
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1

theorem primStrScanNeq {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) StrScanNeq vs) (do_app (t.refs,t.ffi) StrScanNeq ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs2 with _|⟨x3,xs3⟩ <;> try exact noneD
  cases x3 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs3 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  obtain ⟨y3,ys3,rfl,h3,r3⟩ := consD r2
  cases litD h3
  cases nilD r3
  delta do_app
  dsimp only
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1

theorem primCopyStrStr {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) CopyStrStr vs) (do_app (t.refs,t.ffi) CopyStrStr ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  cases nilD r2
  delta do_app
  dsimp only
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1

theorem primAw8sub {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8sub vs) (do_app (t.refs,t.ffi) Aw8sub ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1 | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primAw8sub_unsafe {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8sub_unsafe vs) (do_app (t.refs,t.ffi) Aw8sub_unsafe ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1 | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primAw8length {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8length vs) (do_app (t.refs,t.ffi) Aw8length ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  cases nilD r0
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1 | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primAw8ScanEq {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8ScanEq vs) (do_app (t.refs,t.ffi) Aw8ScanEq ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs2 with _|⟨x3,xs3⟩ <;> try exact noneD
  cases x3 <;> try exact noneD
  cases xs3 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  obtain ⟨y3,ys3,rfl,h3,r3⟩ := consD r2
  obtain ⟨z3,rfl,p3⟩ := locD h3
  cases nilD r3
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g3
  have e3 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p3⟩).1 _ g3
  simp only [e3]
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1 | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primAw8ScanNeq {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8ScanNeq vs) (do_app (t.refs,t.ffi) Aw8ScanNeq ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs2 with _|⟨x3,xs3⟩ <;> try exact noneD
  cases x3 <;> try exact noneD
  cases xs3 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  obtain ⟨y3,ys3,rfl,h3,r3⟩ := consD r2
  obtain ⟨z3,rfl,p3⟩ := locD h3
  cases nilD r3
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g3
  have e3 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p3⟩).1 _ g3
  simp only [e3]
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1 | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primAw8update {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8update vs) (do_app (t.refs,t.ffi) Aw8update ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  cases nilD r2
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  repeat' first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply assignD st p0; rfl) | split

theorem primAw8update_unsafe {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8update_unsafe vs) (do_app (t.refs,t.ffi) Aw8update_unsafe ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  cases nilD r2
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  repeat' first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply assignD st p0; rfl) | split

theorem primAw8subBit {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8subBit vs) (do_app (t.refs,t.ffi) Aw8subBit ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1 | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primAw8subBit_unsafe {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8subBit_unsafe vs) (do_app (t.refs,t.ffi) Aw8subBit_unsafe ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1 | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primAw8updateBit {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8updateBit vs) (do_app (t.refs,t.ffi) Aw8updateBit ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases nilD r2
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  split
  · exact noneD
  rename_i k
  rw [isBoolD h2 (Classical.byContradiction k),if_neg k]
  split
  · apply assignD st p0; rfl
  · exact retD st (v_rel_refl _).2.2.2.1

theorem primAw8updateBit_unsafe {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aw8updateBit_unsafe vs) (do_app (t.refs,t.ffi) Aw8updateBit_unsafe ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases nilD r2
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  split
  · rename_i k
    rw [isBoolD h2 k.2.2,if_pos k]
    apply assignD st p0; rfl
  · exact noneD

theorem primCopyStrAw8 {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) CopyStrAw8 vs) (do_app (t.refs,t.ffi) CopyStrAw8 ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs2 with _|⟨x3,xs3⟩ <;> try exact noneD
  cases x3 <;> try exact noneD
  rcases xs3 with _|⟨x4,xs4⟩ <;> try exact noneD
  cases x4 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs4 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  obtain ⟨y3,ys3,rfl,h3,r3⟩ := consD r2
  obtain ⟨z3,rfl,p3⟩ := locD h3
  obtain ⟨y4,ys4,rfl,h4,r4⟩ := consD r3
  cases litD h4
  cases nilD r4
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g3
  have e3 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p3⟩).1 _ g3
  simp only [e3]
  repeat' first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply assignCopyD st p3; rfl) | split

theorem primCopyAw8Str {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) CopyAw8Str vs) (do_app (t.refs,t.ffi) CopyAw8Str ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  cases nilD r2
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_refl _).1 _) | exact retD st (v_rel_refl _).2.2.2.1 | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primCopyAw8Aw8 {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) CopyAw8Aw8 vs) (do_app (t.refs,t.ffi) CopyAw8Aw8 ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs2 with _|⟨x3,xs3⟩ <;> try exact noneD
  cases x3 <;> try exact noneD
  rcases xs3 with _|⟨x4,xs4⟩ <;> try exact noneD
  cases x4 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs4 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  obtain ⟨y3,ys3,rfl,h3,r3⟩ := consD r2
  obtain ⟨z3,rfl,p3⟩ := locD h3
  obtain ⟨y4,ys4,rfl,h4,r4⟩ := consD r3
  cases litD h4
  cases nilD r4
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0 g3
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  have e3 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p3⟩).1 _ g3
  simp only [e0,e3]
  repeat' first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply assignCopyD st p3; rfl) | split

theorem primXorAw8Str_unsafe {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) XorAw8Str_unsafe vs) (do_app (t.refs,t.ffi) XorAw8Str_unsafe ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0
  have e0 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).1 _ g0
  simp only [e0]
  repeat' first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply assignD st p0; rfl) | split

theorem primFFI (n : mlstring) {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) (FFI n) vs) (do_app (t.refs,t.ffi) (FFI n) ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  obtain ⟨z1,rfl,p1⟩ := locD h1
  cases nilD r1
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g1
  have e1 := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p1⟩).1 _ g1
  simp only [e1]
  rw [← st.2.2.2.2.1]
  split
  · rename_i t' bytes he
    split <;> try exact noneD
    rename_i g
    obtain ⟨r',e,q⟩ := state_rel_assign f s t _ _ (W8array bytes) (W8array bytes) _ ⟨st,p1,rfl,g⟩
    rw [e]
    intro refs ffi res eq; cases eq
    exact ⟨f,_,_,_,rfl,subId _,⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1,rfl,q.2.2.2.2.2⟩,(v_rel_refl f).2.1 _⟩
  · intro refs ffi res eq; cases eq
    exact ⟨f,_,_,_,rfl,subId _,⟨st.1,st.2.1,st.2.2.1,st.2.2.2.1,rfl,st.2.2.2.2.2⟩,rfl⟩

theorem primVlength {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Vlength vs) (do_app (t.refs,t.ffi) Vlength ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := vecD h0
  cases nilD r0
  delta do_app
  dsimp only
  rw [← (rel_lengths p0).1]
  exact retD st ((v_rel_refl _).1 _)

theorem primVsub {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Vsub vs) (do_app (t.refs,t.ffi) Vsub ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := vecD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  rw [← (rel_lengths p0).1]
  repeat' split
  all_goals first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply retD st; exact elD p0 (by omega))

theorem primVsub_unsafe {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Vsub_unsafe vs) (do_app (t.refs,t.ffi) Vsub_unsafe ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := vecD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  rw [← (rel_lengths p0).1]
  repeat' split
  all_goals first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply retD st; exact elD p0 (by omega))

theorem primAlength {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Alength vs) (do_app (t.refs,t.ffi) Alength ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  cases nilD r0
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i xs g
  obtain ⟨ys,e,rel⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).2.2 _ g
  simp only [e]
  rw [← (rel_lengths rel).1]
  exact retD st ((v_rel_refl _).1 _)

theorem primAsub {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Asub vs) (do_app (t.refs,t.ffi) Asub ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i xs g
  obtain ⟨ys,e,rel⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).2.2 _ g
  simp only [e]
  rw [← (rel_lengths rel).1]
  repeat' split
  all_goals first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply retD st; exact elD rel (by omega))

theorem primAsub_unsafe {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Asub_unsafe vs) (do_app (t.refs,t.ffi) Asub_unsafe ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  cases nilD r1
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i xs g
  obtain ⟨ys,e,rel⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).2.2 _ g
  simp only [e]
  rw [← (rel_lengths rel).1]
  repeat' split
  all_goals first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply retD st; exact elD rel (by omega))

theorem primAupdate {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aupdate vs) (do_app (t.refs,t.ffi) Aupdate ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases nilD r2
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i xs g
  obtain ⟨ys,e,rel⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).2.2 _ g
  simp only [e]
  rw [← (rel_lengths rel).1]
  repeat' first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply assignD st p0; exact updateD rel h2 _) | split

theorem primAupdate_unsafe {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Aupdate_unsafe vs) (do_app (t.refs,t.ffi) Aupdate_unsafe ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases nilD r2
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i xs g
  obtain ⟨ys,e,rel⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).2.2 _ g
  simp only [e]
  rw [← (rel_lengths rel).1]
  repeat' first | exact noneD | exact retD st (v_rel_refl _).2.2.2.1 | (apply assignD st p0; exact updateD rel h2 _) | split

theorem primCopyVecVec {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) CopyVecVec vs) (do_app (t.refs,t.ffi) CopyVecVec ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := vecD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  cases nilD r2
  delta do_app
  dsimp only
  generalize h1' : copy_array _ _ _ = left
  generalize h2' : copy_array _ _ _ = right
  have cp : OPTREL (LIST_REL (v_rel f)) left right := by
    rw [← h1',← h2']
    exact copyD p0 _ _
  cases left <;> cases right <;> try contradiction
  · exact retD st (v_rel_refl _).2.2.2.1
  · apply retD st; exact pack ⟨_,rfl,cp⟩
  

theorem primCopyArrVec {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) CopyArrVec vs) (do_app (t.refs,t.ffi) CopyArrVec ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs2 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  cases nilD r2
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0 
  obtain ⟨ys0',e0,rel0⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).2.2 _ g0
  simp only [e0]
  generalize h1' : copy_array _ _ _ = left
  generalize h2' : copy_array _ _ _ = right
  have cp : OPTREL (LIST_REL (v_rel f)) left right := by
    rw [← h1',← h2']
    exact copyD rel0 _ _
  cases left <;> cases right <;> try contradiction
  · exact retD st (v_rel_refl _).2.2.2.1
  · apply retD st; exact pack ⟨_,rfl,cp⟩
  

theorem primCopyVecArr {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) CopyVecArr vs) (do_app (t.refs,t.ffi) CopyVecArr ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs2 with _|⟨x3,xs3⟩ <;> try exact noneD
  cases x3 <;> try exact noneD
  rcases xs3 with _|⟨x4,xs4⟩ <;> try exact noneD
  cases x4 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs4 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := vecD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  obtain ⟨y3,ys3,rfl,h3,r3⟩ := consD r2
  obtain ⟨z3,rfl,p3⟩ := locD h3
  obtain ⟨y4,ys4,rfl,h4,r4⟩ := consD r3
  cases litD h4
  cases nilD r4
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i  g3
  obtain ⟨ys3',e3,rel3⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p3⟩).2.2 _ g3
  simp only [e3]
  generalize h1' : copy_array _ _ _ = left
  generalize h2' : copy_array _ _ _ = right
  have cp : OPTREL (LIST_REL (v_rel f)) left right := by
    rw [← h1',← h2']
    exact copyToD p0 rel3 _ _ _
  cases left <;> cases right <;> try contradiction
  · exact retD st (v_rel_refl _).2.2.2.1
  · apply assignCopyD st p3; exact cp
  

theorem primCopyArrArr {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) CopyArrArr vs) (do_app (t.refs,t.ffi) CopyArrArr ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs1 with _|⟨x2,xs2⟩ <;> try exact noneD
  cases x2 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs2 with _|⟨x3,xs3⟩ <;> try exact noneD
  cases x3 <;> try exact noneD
  rcases xs3 with _|⟨x4,xs4⟩ <;> try exact noneD
  cases x4 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  cases xs4 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨z0,rfl,p0⟩ := locD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  obtain ⟨y2,ys2,rfl,h2,r2⟩ := consD r1
  cases litD h2
  obtain ⟨y3,ys3,rfl,h3,r3⟩ := consD r2
  obtain ⟨z3,rfl,p3⟩ := locD h3
  obtain ⟨y4,ys4,rfl,h4,r4⟩ := consD r3
  cases litD h4
  cases nilD r4
  delta do_app
  dsimp only
  split <;> try exact noneD
  rename_i g0 g3
  obtain ⟨ys0',e0,rel0⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p0⟩).2.2 _ g0
  obtain ⟨ys3',e3,rel3⟩ := (state_rel_store_lookup_type _ _ _ _ _ ⟨st,p3⟩).2.2 _ g3
  simp only [e0,e3]
  generalize h1' : copy_array _ _ _ = left
  generalize h2' : copy_array _ _ _ = right
  have cp : OPTREL (LIST_REL (v_rel f)) left right := by
    rw [← h1',← h2']
    exact copyToD rel0 rel3 _ _ _
  cases left <;> cases right <;> try contradiction
  · exact retD st (v_rel_refl _).2.2.2.1
  · apply assignCopyD st p3; exact cp
  

theorem primArith (a : arith) (ty : prim_type) {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) (Arith a ty) vs) (do_app (t.refs,t.ffi) (Arith a ty) ws) := by
  delta do_app
  dsimp only
  split
  · rename_i ck
    have e := v_rel_EVERY_check_type f ty _ _ ⟨h,ck⟩
    subst ws
    rw [if_pos ck]
    split
    · rename_i x g; exact retD st ((v_rel_do_arith_res f _ _ _ _ g).2 _ rfl)
    · rename_i x g; exact retD st ((v_rel_do_arith_res f _ _ _ _ g).1 _ rfl)
    · exact noneD
  · exact noneD

theorem primFromTo (a b : prim_type) {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) (FromTo a b) vs) (do_app (t.refs,t.ffi) (FromTo a b) ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases nilD r0
  delta do_app
  dsimp only
  split
  · rename_i ck
    have e := (v_rel_check_type f a _ _ h0).2 ck
    subst y0
    rw [if_pos ck]
    split
    · rename_i x g; exact retD st ((v_rel_do_conversion_res f _ _ _ _ g).2 _ rfl)
    · rename_i x g; exact retD st ((v_rel_do_conversion_res f _ _ _ _ g).1 _ rfl)
    · exact noneD
  · exact noneD

theorem primUnsafeIndexArith (a : arith) {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) (UnsafeIndexArith a) vs) (do_app (t.refs,t.ffi) (UnsafeIndexArith a) ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  delta do_app
  dsimp only
  simp only [do_unsafe_index_arith,v_rel_unsafe_index_bound _ _ _ _ _ ⟨st,r1⟩]
  split
  · rename_i g
    repeat' split at g
    all_goals cases g
    exact retD st ((v_rel_refl _).1 _)
  · rename_i g
    repeat' split at g
    all_goals cases g
    rename_i e
    exact retD st ((v_rel_do_arith_res f _ _ _ _ e).1 _ rfl)
  · exact noneD

theorem primUnsafeIndexTest (a : ast.test) {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) (UnsafeIndexTest a) vs) (do_app (t.refs,t.ffi) (UnsafeIndexTest a) ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases x0 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases x1 <;> try exact noneD
  rename_i l; cases l <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases litD h0
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases litD h1
  delta do_app
  dsimp only
  simp only [do_unsafe_index_test,v_rel_unsafe_index_bound _ _ _ _ _ ⟨st,r1⟩]
  repeat' split
  all_goals first | exact noneD | exact retD st ((v_rel_Boolv _ _ _).2 rfl)

theorem primAallocEmpty {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) AallocEmpty vs) (do_app (t.refs,t.ffi) AallocEmpty ws) := by
  rcases vs with _|⟨x,xs⟩ <;> try exact noneD
  cases x <;> try exact noneD
  rename_i c l
  cases c <;> try exact noneD
  cases l <;> try exact noneD
  cases xs <;> try exact noneD
  obtain ⟨y,ys,rfl,h0,r0⟩ := consD h
  cases nilD r0
  obtain ⟨zs,rfl,r⟩ := unpack h0
  cases nilD r
  exact allocD st True.intro

theorem primEnv_id {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Env_id vs) (do_app (t.refs,t.ffi) Env_id ws) := by
  rcases vs with _|⟨x,xs⟩ <;> try exact noneD
  obtain ⟨y,ys,rfl,h0,r0⟩ := consD h
  cases x <;> try exact noneD
  case Env => exact False.elim (unpack h0)
  rename_i c l
  cases c <;> try exact noneD
  rcases l with _|⟨x,_|⟨z,_|⟨_,_⟩⟩⟩ <;> try exact noneD
  cases xs <;> try exact noneD
  cases nilD r0
  obtain ⟨zs,rfl,r⟩ := unpack h0
  obtain ⟨y,ys,rfl,h1,r1⟩ := consD r
  obtain ⟨w,ws,rfl,h2,r2⟩ := consD r1
  cases nilD r2
  exact retD st h0

theorem primThunkOp (a : ast.thunk_op) {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) (ThunkOp a) vs) (do_app (t.refs,t.ffi) (ThunkOp a) ws) := by
  change opSimD f s t (semanticPrimitives.thunk_op (s.refs,s.ffi) a vs)
    (semanticPrimitives.thunk_op (t.refs,t.ffi) a ws)
  simp only [semanticPrimitives.thunk_op]
  split
  · obtain ⟨w,ys,rfl,h0,r0⟩ := consD h
    cases nilD r0
    split <;> try exact noneD
    rename_i good
    have g := state_rel_bad_thunk_update _ _ _ _ _ _ ⟨st,h0,good⟩
    simp only [if_neg g]
    apply allocD st; exact ⟨rfl,h0⟩
  · obtain ⟨w,ys,rfl,h0,r0⟩ := consD h
    obtain ⟨y,zs,rfl,h1,r1⟩ := consD r0
    cases nilD r1
    obtain ⟨j,rfl,l⟩ := locD h0
    dsimp only
    split <;> try exact noneD
    split <;> try exact noneD
    rename_i good
    have g := state_rel_bad_thunk_update _ _ _ _ _ _ ⟨st,h1,good⟩
    rw [if_neg g]
    apply assignRefD st l; exact ⟨rfl,h1⟩
  · exact noneD

theorem primVfromList {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) VfromList vs) (do_app (t.refs,t.ffi) VfromList ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases nilD r0
  delta do_app
  dsimp only
  have p := v_rel_v_to_list f _ _ h0
  cases g : v_to_list x0 <;> cases g' : v_to_list y0 <;> rw [g,g'] at p <;>
    first | exact noneD | contradiction | skip
  apply retD st; exact pack ⟨_,rfl,p⟩

theorem primStrcat {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) Strcat vs) (do_app (t.refs,t.ffi) Strcat ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  cases xs0 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  cases nilD r0
  delta do_app
  dsimp only
  have p := v_rel_v_to_list f _ _ h0
  cases g : v_to_list x0 <;> cases g' : v_to_list y0 <;> rw [g,g'] at p <;>
    first | exact noneD | contradiction | skip
  simp only [← v_rel_vs_to_string _ _ _ (show LIST_REL (v_rel f) _ _ from p)]
  split <;> first | exact noneD | exact retD st ((v_rel_refl _).1 _)

theorem primListAppend {vs ws : List v} (st : state_rel f s t) (h : LIST_REL (v_rel f) vs ws) :
    opSimD f s t (do_app (s.refs,s.ffi) ListAppend vs) (do_app (t.refs,t.ffi) ListAppend ws) := by
  rcases vs with _|⟨x0,xs0⟩ <;> try exact noneD
  rcases xs0 with _|⟨x1,xs1⟩ <;> try exact noneD
  cases xs1 <;> try exact noneD
  obtain ⟨y0,ys0,rfl,h0,r0⟩ := consD h
  obtain ⟨y1,ys1,rfl,h1,r1⟩ := consD r0
  cases nilD r1
  delta do_app
  dsimp only
  have p := v_rel_v_to_list f _ _ h0
  cases g : v_to_list x0 <;> cases g' : v_to_list y0 <;> rw [g,g'] at p <;>
    first | exact noneD | contradiction | skip
  have q := v_rel_v_to_list f _ _ h1
  cases l : v_to_list x1 <;> cases l' : v_to_list y1 <;> rw [l,l'] at q <;>
    first | exact noneD | contradiction | skip
  apply retD st; apply v_rel_list_to_v; exact appendOpD p q

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem do_app_v_rel {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) (vs ws : List v)
    (op : ast.op) (refs1 : store v) (ffi1 : ffi.ffi_state φ) (r : result v v) :
    state_rel f s1 s2 ∧ LIST_REL (v_rel f) vs ws ∧
      do_app (s1.refs,s1.ffi) op vs = some ((refs1,ffi1),r) ∧
      r ≠ Rerr (Rabort Rtype_error) →
      ∃ f' refs2 ffi2 r',
        do_app (s2.refs,s2.ffi) op ws = some ((refs2,ffi2),r') ∧ SUBMAP f f' ∧
        state_rel f' {s1 with refs := refs1, ffi := ffi1}
                     {s2 with refs := refs2, ffi := ffi2} ∧
        result_rel (v_rel f') (v_rel f') r r' := by
  rintro ⟨st,h,g,_⟩
  have sim : opSimD f s1 s2 (do_app (s1.refs,s1.ffi) op vs) (do_app (s2.refs,s2.ffi) op ws) := by
    cases op
    case Equality => exact primEquality st h
    case PolyCompare => exact primPolyCompare st h
    case Opref => exact primOpref st h
    case Opassign => exact primOpassign st h
    case Opderef => exact primOpderef st h
    case Aw8alloc => exact primAw8alloc st h
    case Aalloc => exact primAalloc st h
    case AallocFixed => exact primAallocFixed st h
    case ConfigGC => exact primConfigGC st h
    case Strlen => exact primStrlen st h
    case Explode => exact primExplode st h
    case Implode => exact primImplode st h
    case Test => exact primTest _ _ st h
    case Strsub => exact primStrsub st h
    case Strsub_unsafe => exact primStrsub_unsafe st h
    case StrScanEq => exact primStrScanEq st h
    case StrScanNeq => exact primStrScanNeq st h
    case CopyStrStr => exact primCopyStrStr st h
    case Aw8sub => exact primAw8sub st h
    case Aw8sub_unsafe => exact primAw8sub_unsafe st h
    case Aw8length => exact primAw8length st h
    case Aw8ScanEq => exact primAw8ScanEq st h
    case Aw8ScanNeq => exact primAw8ScanNeq st h
    case Aw8update => exact primAw8update st h
    case Aw8update_unsafe => exact primAw8update_unsafe st h
    case Aw8subBit => exact primAw8subBit st h
    case Aw8subBit_unsafe => exact primAw8subBit_unsafe st h
    case Aw8updateBit => exact primAw8updateBit st h
    case Aw8updateBit_unsafe => exact primAw8updateBit_unsafe st h
    case CopyStrAw8 => exact primCopyStrAw8 st h
    case CopyAw8Str => exact primCopyAw8Str st h
    case CopyAw8Aw8 => exact primCopyAw8Aw8 st h
    case XorAw8Str_unsafe => exact primXorAw8Str_unsafe st h
    case FFI => exact primFFI _ st h
    case Vlength => exact primVlength st h
    case Vsub => exact primVsub st h
    case Vsub_unsafe => exact primVsub_unsafe st h
    case Alength => exact primAlength st h
    case Asub => exact primAsub st h
    case Asub_unsafe => exact primAsub_unsafe st h
    case Aupdate => exact primAupdate st h
    case Aupdate_unsafe => exact primAupdate_unsafe st h
    case CopyVecVec => exact primCopyVecVec st h
    case CopyArrVec => exact primCopyArrVec st h
    case CopyVecArr => exact primCopyVecArr st h
    case CopyArrArr => exact primCopyArrArr st h
    case Arith => exact primArith _ _ st h
    case FromTo => exact primFromTo _ _ st h
    case UnsafeIndexArith => exact primUnsafeIndexArith _ st h
    case UnsafeIndexTest => exact primUnsafeIndexTest _ st h
    case AallocEmpty => exact primAallocEmpty st h
    case Env_id => exact primEnv_id st h
    case ThunkOp => exact primThunkOp _ st h
    case VfromList => exact primVfromList st h
    case Strcat => exact primStrcat st h
    case ListAppend => exact primListAppend st h
    all_goals exact noneD
  exact sim refs1 ffi1 r g

/- HOL4: ∀n vs env.
    pmatch_list envC st (REPLICATE n Pany) vs env =
    if LENGTH vs = n then Match env else Match_type_error -/
theorem pmatch_list_REPLICATE_Pany (envC : «namespace» modN conN (Nat × stamp)) (st : store v) :
    ∀ n vs env,
        pmatch_list envC st (REPLICATE n Pany) vs env =
        if LENGTH vs = n then Match env else Match_type_error := by
  intro n
  induction n with
  | zero => intro vs e; cases vs <;> simp [REPLICATE,LENGTH,pmatch_list]
  | succ n ih =>
    intro vs e; cases vs <;> simp [REPLICATE,LENGTH,pmatch_list,pmatch] at *
    apply ih

/- HOL4: (∀c sa x y. v_rel f x y ∧ check_shape c sa x ⇒ check_shape c sa y) ∧
  (∀c sas xs ys.
     LIST_REL (v_rel f) xs ys ∧ check_shapes c sas xs ⇒ check_shapes c sas ys) -/
theorem v_rel_check_shape (f : LocMap) :
    (∀ c sa x y, v_rel f x y ∧ check_shape c sa x → check_shape c sa y) ∧
      (∀ c sas xs ys,
         LIST_REL (v_rel f) xs ys ∧ check_shapes c sas xs → check_shapes c sas ys) := by
  have both (P : shape_assert → Prop) (Q : List shape_assert → Prop)
      (a : P AnyA) (b : ∀ t, P (PrimA t)) (d : ∀ n, P (ConsA n))
      (e : ∀ l, Q l → P (TupleA l)) (g : ∀ s, P s → P (ListA s))
      (z : Q []) (k : ∀ s l, P s → Q l → Q (s::l)) :
      (∀ s, P s) ∧ (∀ l, Q l) :=
    ⟨@shape_assert.rec P Q a b d e g z k, @shape_assert.rec_1 P Q a b d e g z k⟩
  have aux (c : «namespace» modN conN (Nat × stamp)) :
      (∀ sa x y, v_rel f x y ∧ check_shape c sa x → check_shape c sa y) ∧
      (∀ sas xs ys, LIST_REL (v_rel f) xs ys ∧ check_shapes c sas xs → check_shapes c sas ys) := by
    apply both
    · simp [check_shape]
    · rintro t x y ⟨r,h⟩
      exact (v_rel_check_type f t x y r).1.mp h
    · rintro n x y ⟨r,h⟩
      have k := unpack r
      cases x <;> simp only [check_shape,pmatch,ne_eq,not_true_eq_false,view] at h k <;> try contradiction
      obtain ⟨ys,rfl,u⟩ := k
      rename_i ct xs
      cases ct <;> simp only [check_shape,pmatch,pmatch_list_REPLICATE_Pany,(rel_lengths u).1] at h ⊢
      all_goals first | contradiction | exact h
    · rintro l ih x y ⟨r,h⟩
      cases x <;> simp only [check_shape] at h <;> try contradiction
      rename_i ct xs
      cases ct <;> try contradiction
      obtain ⟨ys,rfl,u⟩ := unpack r
      exact ih xs ys ⟨u,h⟩
    · rintro s ih x y ⟨r,h⟩
      have u := v_rel_v_to_list f x y r
      cases a : v_to_list x <;> cases b : v_to_list y <;>
        simp only [check_shape,a,b,OPTREL] at h u ⊢ <;> try contradiction
      rename_i xs ys
      clear a b
      induction xs generalizing ys with
      | nil => cases ys <;> trivial
      | cons x xs step =>
        cases ys with
        | nil => contradiction
        | cons y ys => exact ⟨ih x y ⟨u.1,h.1⟩,step ys h.2 u.2⟩
    · rintro (_|⟨x,xs⟩) (_|⟨y,ys⟩) ⟨r,h⟩ <;> first | contradiction | trivial
    · rintro s l i j (_|⟨x,xs⟩) (_|⟨y,ys⟩) ⟨r,h⟩ <;> try contradiction
      exact ⟨i _ _ ⟨r.1,h.1⟩,j _ _ ⟨r.2,h.2⟩⟩
  exact ⟨fun c => (aux c).1, fun c => (aux c).2⟩

/- HOL4: state_rel f (s1:'ffi evalSem$state) s2 ⇒
  (∀r. s1.eval_state ≠ SOME (EvalRun r)) ∧
  (∀r. s1.eval_state ≠ SOME (EvalPending r)) ∧
  (∀vs. do_eval_init vs s1.eval_state (:'ffi) = NONE) ∧
  (∀vs. do_eval_fail vs s1.eval_state = NONE) ∧
  ∀x. eval_result s1.eval_state x = x -/
theorem state_rel_eval_state {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 : evalSem.state φ) :
    state_rel f s1 s2 →
      (∀ r, s1.eval_state ≠ some (evalSem.EvalRun r)) ∧
      (∀ r, s1.eval_state ≠ some (evalSem.EvalPending r)) ∧
      (∀ vs, evalSem.do_eval_init vs s1.eval_state (itself.the_value : itself φ) = none) ∧
      (∀ vs, evalSem.do_eval_fail vs s1.eval_state = none) ∧
      ∀ x, evalSem.eval_result s1.eval_state x = x := by
  rintro ⟨_,_,_,_,_,_,_,h⟩
  cases he : s1.eval_state with
  | none => simp [evalSem.do_eval_init,evalSem.do_eval_fail,evalSem.eval_result]
  | some x =>
    obtain ⟨ev,rfl⟩ := h x he
    simp [evalSem.do_eval_init,evalSem.do_eval_fail,evalSem.eval_result]

/- HOL4: (∀(s1:'ffi evalSem$state) env1 es s1' res1.
     evaluate s1 env1 es = (s1',res1) ∧
     res1 ≠ Rerr (Rabort Rtype_error) ⇒
     ∀f s2 env2.
       state_rel f s1 s2 ∧ env_rel f (fvs_list es) env1 env2 ∧
       EVERY no_Open es ⇒
       ∃f' s2' res2.
         evaluate s2 env2 es = (s2',res2) ∧ f ⊑ f' ∧
         state_rel f' s1' s2' ∧
         result_rel (LIST_REL (v_rel f')) (v_rel f') res1 res2) ∧
  (∀(s1:'ffi evalSem$state) env1 v1 pes err_v1 s1' res1.
     evaluate_match s1 env1 v1 pes err_v1 = (s1',res1) ∧
     res1 ≠ Rerr (Rabort Rtype_error) ⇒
     ∀f s2 env2 v2 err_v2.
       state_rel f s1 s2 ∧ env_rel f (fvs_pes pes) env1 env2 ∧
       EVERY (λ(p,e). no_Open e) pes ∧
       v_rel f v1 v2 ∧ v_rel f err_v1 err_v2 ⇒
       ∃f' s2' res2.
         evaluate_match s2 env2 v2 pes err_v2 = (s2',res2) ∧ f ⊑ f' ∧
         state_rel f' s1' s2' ∧
         result_rel (LIST_REL (v_rel f')) (v_rel f') res1 res2) -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce source_dceProof

theorem appendRelD {f : LocMap} {xs ys us vs : List v}
    (h : LIST_REL (v_rel f) xs ys) (k : LIST_REL (v_rel f) us vs) :
    LIST_REL (v_rel f) (xs ++ us) (ys ++ vs) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | contradiction | exact k
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact ⟨h.1,ih h.2⟩

theorem revRelD {f : LocMap} {xs ys : List v} (h : LIST_REL (v_rel f) xs ys) :
    LIST_REL (v_rel f) (REVERSE xs) (REVERSE ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> trivial
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [REVERSE,List.reverse_cons]
      exact appendRelD (ih h.2) ⟨h.1,True.intro⟩

theorem revNoD {es} (h : EVERY no_Open es) : EVERY no_Open (REVERSE es) := by
  have aux (xs : List exp) (e : exp) (g : EVERY no_Open xs) (k : no_Open e) :
      EVERY no_Open (xs ++ [e]) := by
    induction xs with
    | nil => exact ⟨k,True.intro⟩
    | cons x xs ih => exact ⟨g.1,ih g.2⟩
  induction es with
  | nil => trivial
  | cons e es ih =>
    simp only [REVERSE,List.reverse_cons]
    exact aux _ _ (ih h.2) h.1

set_option maxHeartbeats 1800000 in
theorem lenD {φ : Type} [Nonempty φ] :
    (∀ (s : evalSem.state φ) a es t vs,
      evalSem.evaluate s a es = (t,Rval vs) → LENGTH vs = LENGTH es) ∧
    (∀ (s : evalSem.state φ) a v ps err t vs,
      evalSem.evaluate_match s a v ps err = (t,Rval vs) → LENGTH vs = 1) := by
  obtain ⟨en,ec,el,era,eh,eco,ev,ef,ea,elo,ei,em,elet,er,et,ela,eo,eas,emn,emc⟩ :=
    evalSem.evaluate_def (φ := φ)
  apply evalSem.evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro s a  t vs h
    rw [en] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
  · rintro s a e d es ⟨it,ih⟩ t vs h
    rw [ec] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    rename_i g _ _ _ l; cases h
    simp only [LENGTH,List.length_cons]
    exact congrArg Nat.succ (it _ _ g _ _ l)
  · rintro s a l t vs h
    rw [el] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
  · rintro s a e ih t vs h
    rw [era] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
  · rintro s a e ps ⟨it,ih⟩ t vs h
    rw [eh] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    · cases h; exact ih _ _ (by assumption)
    · exact it _ _ ⟨by assumption,by assumption⟩ _ _ h
  · rintro s a cn es ih t vs h
    rw [eco] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
  · rintro s a n t vs h
    rw [ev] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
  · rintro s a x e t vs h
    rw [ef] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
  · rintro s a op es ⟨app,force,ih⟩ t vs h
    rw [ea] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    · change LENGTH vs = 1; exact app _ _ _ _ ⟨by assumption,by assumption,by assumption,by assumption⟩ _ _ h
    · cases h; change LENGTH _ = 1; exact force _ _ _ _ _ ⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩ _ _ (by assumption)
    · rename_i r g
      cases r <;> cases h; rfl
  · rintro s a op e d ⟨it,ih⟩ t vs h
    rw [elo] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    change LENGTH vs = 1; exact it _ _ _ ⟨by assumption,by assumption⟩ _ _ h
  · rintro s a e d z ⟨it,ih⟩ t vs h
    rw [ei] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    change LENGTH vs = 1; exact it _ _ _ ⟨by assumption,by assumption⟩ _ _ h
  · rintro s a e ps ⟨it,ih⟩ t vs h
    rw [em] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    exact it _ _ ⟨by assumption,by assumption⟩ _ _ h
  · rintro s a x e d ⟨it,ih⟩ t vs h
    rw [elet] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    exact it _ _ (by assumption) _ _ h
  · rintro s a fs e ih t vs h
    rw [er] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    exact ih (by assumption) _ _ h
  · rintro s a e ty ih t vs h
    rw [et] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    exact ih _ _ h
  · rintro s a e l ih t vs h
    rw [ela] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    exact ih _ _ h
  · rintro s a path e ih t vs h
    rw [eo] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    exact ih _ (by assumption) _ _ h
  · rintro s a e sa ih t vs h
    rw [eas] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    cases h; exact ih _ _ (by assumption)
  · rintro s a v err t vs h
    rw [emn] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
  · rintro s a v p e ps err ⟨ih,it⟩ t vs h
    rw [emc] at h
    repeat' split at h
    all_goals try (solve | cases h <;> rfl)
    · exact it ⟨by assumption,by assumption⟩ _ _ h
    · exact ih _ ⟨by assumption,by assumption⟩ _ _ h

theorem snocD {φ : Type} [Nonempty φ] (s : evalSem.state φ) (env : sem_env v) (xs : List exp) (e : exp) :
    evalSem.evaluate s env (xs ++ [e]) =
      match evalSem.evaluate s env xs with
      | (t,Rval vs) =>
        match evalSem.evaluate t env [e] with
        | (u,Rval ws) => (u,Rval (vs ++ ws))
        | err => err
      | err => err := by
  have ec := (evalSem.evaluate_def (φ := φ)).2.1
  induction xs generalizing s with
  | nil =>
    simp only [List.nil_append,evalSem.evaluate_def.1]
    split <;> first | rfl | assumption
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [List.cons_append,List.nil_append,ec]
      cases g : evalSem.evaluate s env [x] with
      | mk t r =>
        cases r with
        | Rerr => rfl
        | Rval vs =>
          have len := lenD.1 _ _ _ _ _ g
          rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> simp [LENGTH] at len
          dsimp only
          cases evalSem.evaluate t env [e] with
          | mk u res => cases res <;> rfl
    | cons y ys =>
      rw [List.cons_append,List.cons_append,ec,ec s ys]
      cases evalSem.evaluate s env [x] with
      | mk t r =>
        cases r with
        | Rerr => rfl
        | Rval vs =>
          have step := ih t
          rw [List.cons_append] at step
          simp only [step]
          cases evalSem.evaluate t env (y::ys) with
          | mk u res =>
            cases res with
            | Rerr => rfl
            | Rval ws =>
              dsimp only
              cases evalSem.evaluate u env [e] with
              | mk z q => cases q <;> rfl

theorem hdRelD {φ : Type} [Nonempty φ] {s : evalSem.state φ} {a e t vs ws f}
    (g : evalSem.evaluate s a [e] = (t,Rval vs)) (r : LIST_REL (v_rel f) vs ws) :
    v_rel f (HD vs) (HD ws) := by
  have h := lenD.1 _ _ _ _ _ g
  cases vs <;> cases ws <;> first | contradiction | exact r.1 | simp [LENGTH] at h

theorem singleD (e : exp) : fvs_list [e] = fvs e := by
  funext i; simp [fvs_list,UNION,EMPTY]

theorem noEvalD {φ : Type} [Nonempty φ] {s t : evalSem.state φ} {f vs ws}
    (st : state_rel f s t) (r : LIST_REL (v_rel f) vs ws) :
    evalSem.do_eval_res vs s = (s,Rerr (Rabort Rtype_error)) := by
  cases e : s.eval_state with
  | none => simp [evalSem.do_eval_res,e,evalSem.do_eval]
  | some x =>
    obtain ⟨a,rfl⟩ := st.2.2.2.2.2.2.2 _ e
    have h : evalSem.do_eval vs (some (evalSem.EvalDecs a)) = none := by
      unfold evalSem.do_eval
      split
      case h_2 => rename_i eq; cases eq
      case h_3 => rfl
      cases ws <;> try contradiction
      exact False.elim (unpack r.1)
    simp [evalSem.do_eval_res,e,h]

theorem decRelD {φ : Type} {s t : evalSem.state φ} {f} (st : state_rel f s t) :
    state_rel f (evalSem.dec_clock s) (evalSem.dec_clock t) :=
  ⟨st.1,st.2.1,st.2.2.1,congrArg (· - 1) st.2.2.2.1,st.2.2.2.2⟩

theorem oracleD {φ : Type} {s t : evalSem.state φ} {f} (st : state_rel f s t) :
    state_rel f {s with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle}
      {t with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (t.ptr_eq_oracle 0)) t.ptr_eq_oracle} :=
  ⟨st.1,st.2.1,by simp [st.2.2.1],st.2.2.2⟩

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

set_option maxHeartbeats 2500000 in
theorem evaluate_v_rel {φ : Type} [Nonempty φ] :
    (∀ (s1 : evalSem.state φ) env1 es s1' res1,
         evalSem.evaluate s1 env1 es = (s1',res1) ∧
         res1 ≠ Rerr (Rabort Rtype_error) →
         ∀ f s2 env2,
           state_rel f s1 s2 ∧ env_rel f (fvs_list es) env1 env2 ∧
           EVERY no_Open es →
           ∃ f' s2' res2,
             evalSem.evaluate s2 env2 es = (s2',res2) ∧ SUBMAP f f' ∧
             state_rel f' s1' s2' ∧
             result_rel (LIST_REL (v_rel f')) (v_rel f') res1 res2) ∧
      (∀ (s1 : evalSem.state φ) env1 v1 pes err_v1 s1' res1,
         evalSem.evaluate_match s1 env1 v1 pes err_v1 = (s1',res1) ∧
         res1 ≠ Rerr (Rabort Rtype_error) →
         ∀ f s2 env2 v2 err_v2,
           state_rel f s1 s2 ∧ env_rel f (fvs_pes pes) env1 env2 ∧
           EVERY (fun z => no_Open z.2) pes ∧
           v_rel f v1 v2 ∧ v_rel f err_v1 err_v2 →
           ∃ f' s2' res2,
             evalSem.evaluate_match s2 env2 v2 pes err_v2 = (s2',res2) ∧ SUBMAP f f' ∧
             state_rel f' s1' s2' ∧
             result_rel (LIST_REL (v_rel f')) (v_rel f') res1 res2) := by
  obtain ⟨en,ec,el,era,eh,eco,ev,ef,ea,elo,ei,em,elet,er,et,ela,_,eas,emn,emc⟩ :=
    evalSem.evaluate_def (φ := φ)
  apply evalSem.evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro s a  t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    rw [en] at h
    rw [en]
    cases h; exact ⟨f,_,_,rfl,subId _,st,True.intro⟩
  · rintro s a e d es ⟨it,ih⟩ t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    rw [ec] at h
    rw [ec]
    rw [fvs_list] at env
    have subenv : env_rel f (fvs_list [e]) a b := by
      rw [singleD]
      exact env_rel_SUBSET _ _ _ _ _ ⟨env,fun _ h => Or.inl h⟩
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,no.1,True.intro⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := hdRelD g q
      simp only [d']
      have en := env_rel_mono _ _ _ (fvs_list (d::es)) _ _ ⟨env,sub,fun _ h => Or.inr h⟩
      split at h <;> rename_i n r' g' <;> cases h
      · obtain ⟨l,z,res,e',sub',st'',q'⟩ := it _ _ g _ _ ⟨g',by simp⟩ _ _ _ ⟨st',en,no.2⟩
        cases res <;> try contradiction
        rw [e']
        exact ⟨l,_,_,rfl,subSeq sub sub',st'',v_rel_submap _ _ _ _ ⟨hv,sub'⟩,q'⟩
      · obtain ⟨l,z,res,e',sub',st'',q'⟩ := it _ _ g _ _ ⟨g',ne⟩ _ _ _ ⟨st',en,no.2⟩
        cases res <;> try contradiction
        rw [e']; exact ⟨l,_,_,rfl,subSeq sub sub',st'',q'⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,no.1,True.intro⟩
      cases res <;> try contradiction
      rename_i err'
      exact ⟨k,y,Rerr err',by simp only [d'],sub,st',q⟩
  · rintro s a l t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    rw [el] at h
    rw [el]
    cases h; exact ⟨f,_,_,rfl,subId _,st,v_rel_refl f |>.1 _,True.intro⟩
  · rintro s a e ih t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [era] at h
    rw [era]
    rw [singleD,fvs] at env
    have subenv : env_rel f (fvs_list [e]) a b := by
      rw [singleD]
      exact env
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,no.1.2,True.intro⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := hdRelD g q
      simp only [d']
      cases h; exact ⟨k,_,_,rfl,sub,st',hv⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,no.1.2,True.intro⟩
      cases res <;> try contradiction
      rename_i err'
      exact ⟨k,y,Rerr err',by simp only [d'],sub,st',q⟩
  · rintro s a e ps ⟨it,ih⟩ t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [eh] at h
    rw [eh]
    rw [singleD,fvs] at env
    have subenv : env_rel f (fvs_list [e]) a b := by
      rw [singleD]
      exact env_rel_SUBSET _ _ _ _ _ ⟨env,fun _ h => Or.inl h⟩
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := hdRelD g q
      simp only [d']
      cases h; exact ⟨k,_,_,rfl,sub,st',q⟩
    · rename_i m v g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      rcases res with _|⟨w|_⟩ <;> try contradiction
      split at h <;> try (cases h; contradiction)
      rename_i ok
      have p := can_pmatch_all_v_rel _ _ _ _ _ _ _ ⟨ok,show v_rel k v w from q,st'.2.1⟩
      simp only [d',← env.1,if_pos p]
      obtain ⟨l,z,res,e',sub',st'',q'⟩ := it _ _ ⟨g,ok⟩ _ _ ⟨h,ne⟩ _ _ _ _ _
        ⟨st',env_rel_mono _ _ _ _ _ _ ⟨env,sub,fun _ h => Or.inr h⟩,no.1.2.2,q,q⟩
      exact ⟨l,z,res,e',subSeq sub sub',st'',q'⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      rcases res with _|⟨_|err'⟩ <;> try contradiction
      exact ⟨k,y,Rerr (Rabort err'),by simp only [d'],sub,st',q⟩
  · rintro s a cn es ih t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [eco] at h
    rw [eco]
    have cenv := env.1
    rw [← cenv]
    split at h <;> try (cases h; contradiction)
    rename_i ck
    rw [if_pos ck]
    specialize ih ck
    rw [singleD,fvs] at env
    have subenv : env_rel f (fvs_list (REVERSE es)) a b := by
      rw [fvs_list_REVERSE]
      exact env
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,revNoD no.1.2⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := revRelD q
      simp only [d']
      split at h <;> try (cases h; contradiction)
      rename_i v l
      obtain ⟨c,rfl,rw'⟩ := build_conv_thm _ _ _ _ l
      cases h; rw [rw']
      exact ⟨k,_,_,rfl,sub,st',pack ⟨_,rfl,hv⟩,True.intro⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,revNoD no.1.2⟩
      cases res <;> try contradiction
      rename_i err'
      exact ⟨k,y,Rerr err',by simp only [d'],sub,st',q⟩
  · rintro s a n t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    rw [ev] at h
    rw [ev]
    split at h <;> try (cases h; contradiction)
    rename_i v g
    obtain ⟨w,l,k⟩ := env.2 n v ⟨Or.inl (Or.inl rfl),g⟩
    cases h; rw [l]; exact ⟨f,_,_,rfl,subId _,st,k,True.intro⟩
  · rintro s a x e t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [ef] at h
    rw [ef]
    cases h
    refine ⟨f,_,_,rfl,subId _,st,pack ⟨b,rfl,env.1,no.1.2,?_⟩,True.intro⟩
    rintro n v ⟨k,l,g⟩; exact env.2 n v ⟨Or.inl ⟨k,l⟩,g⟩
  · rintro s a op es ⟨app,force,ih⟩ t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [ea] at h
    rw [ea]
    rw [singleD,fvs] at env
    have subenv : env_rel f (fvs_list (REVERSE es)) a b := by
      rw [fvs_list_REVERSE]
      exact env
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,revNoD no.1.2⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := revRelD q
      simp only [d']
      have clk := st'.2.2.2.1
      split at h
      · rename_i isApp
        rw [if_pos isApp]
        split at h <;> try (cases h; contradiction)
        rename_i a' e l
        obtain ⟨b',w,en,op'⟩ := do_opapp_v_rel _ _ _ _ _ ⟨hv,l⟩
        simp only [w,← clk]
        split at h
        · rename_i z; cases h; rw [if_pos z]; exact ⟨k,_,_,rfl,sub,st',rfl⟩
        rename_i z
        rw [if_neg z]
        obtain ⟨j,n,r',p,q',s',o⟩ := app _ _ _ _ ⟨g,isApp,l,z⟩ _ _ ⟨h,ne⟩ _ _ b'
          ⟨decRelD st',by rw [singleD]; exact en,op',True.intro⟩
        exact ⟨j,n,r',p,subSeq sub q',s',o⟩
      rename_i notApp
      rw [if_neg notApp]
      split at h
      · rename_i isForce
        rw [if_pos isForce]
        split at h <;> try (cases h; contradiction)
        · rename_i x l
          obtain ⟨w,p,rw'⟩ := (state_rel_dest_thunk _ _ _ _ _ ⟨st',hv⟩).1 _ _ l
          cases h; rw [p]; exact ⟨k,_,_,rfl,sub,st',rw',True.intro⟩
        rename_i x l
        obtain ⟨w,p,rw'⟩ := (state_rel_dest_thunk _ _ _ _ _ ⟨st',hv⟩).1 _ _ l
        simp only [p]
        split at h <;> try (cases h; contradiction)
        rename_i a' e d
        obtain ⟨b',w',en,op'⟩ := do_opapp_v_rel k [x,Conv none []] [w,Conv none []] _ _
          ⟨⟨rw',pack ⟨[],rfl,True.intro⟩,True.intro⟩,d⟩
        simp only [w',← clk]
        split at h
        · rename_i z; cases h; rw [if_pos z]; exact ⟨k,_,_,rfl,sub,st',rfl⟩
        rename_i z
        rw [if_neg z]
        have recH := force _ _ _ _ _ ⟨g,notApp,isForce,l,d,z⟩
        have en' : env_rel k (fvs_list [e]) a' b' := by rw [singleD]; exact en
        split at h
        · rename_i m' vs' ge
          obtain ⟨j,n,r',pe,q',s',o⟩ := recH _ _ ⟨ge,by simp⟩ _ _ b'
            ⟨decRelD st',en',op',True.intro⟩
          cases r' <;> try contradiction
          rename_i ws'
          split at h <;> try (cases h; contradiction)
          rename_i refs ur
          obtain ⟨refs',ur',s''⟩ := state_rel_update_thunk j _ _ _ _ vs' ws' _
            ⟨s',rel_map (fun x y h => v_rel_submap _ _ _ _ ⟨h,q'⟩) _ _ hv,o,ur⟩
          cases h; simp only [pe,ur']
          exact ⟨j,_,_,rfl,subSeq sub q',s'',o⟩
        · rename_i m' err ge; cases h
          obtain ⟨j,n,r',pe,q',s',o⟩ := recH _ _ ⟨ge,ne⟩ _ _ b'
            ⟨decRelD st',en',op',True.intro⟩
          cases r' <;> try contradiction
          rw [pe]; exact ⟨j,_,_,rfl,subSeq sub q',s',o⟩
      rename_i notForce
      rw [if_neg notForce]
      split at h
      · obtain ⟨_,_,ini,fail,_⟩ := state_rel_eval_state _ _ _ st'
        simp only [ini,fail,noEvalD st' hv] at h
        cases h; contradiction
      rename_i notEval
      rw [if_neg notEval]
      split at h
      · rename_i ptr
        rw [if_pos ptr]
        split at h <;> try (cases h; contradiction)
        rename_i x x' l
        rw [l] at hv
        generalize REVERSE ws = us at hv ⊢
        rcases us with _|⟨w,_|⟨w',_|⟨w'',rest⟩⟩⟩ <;> simp only [LIST_REL] at hv <;>
          try (simp at hv)
        split at h <;> try (cases h; contradiction)
        rename_i c eq
        rw [(v_rel_do_eq k).1 _ _ _ _ ⟨hv.1,hv.2,st'.1⟩] at eq
        cases h; simp only [eq]
        refine ⟨k,_,_,rfl,sub,oracleD st',?_,True.intro⟩
        rw [st'.2.2.1]; exact (v_rel_Boolv _ _ _).2 rfl
      rename_i notPtr
      rw [if_neg notPtr]
      split at h <;> try (cases h; contradiction)
      rename_i refs ffi res ap
      cases h
      have ok : res ≠ Rerr (Rabort Rtype_error) := by intro bad; subst res; exact ne rfl
      obtain ⟨j,refs',ffi',r',pe,q',s',o⟩ := do_app_v_rel _ _ _ _ _ _ _ _ _ ⟨st',hv,ap,ok⟩
      rw [pe]
      refine ⟨j,_,_,rfl,subSeq sub q',s',?_⟩
      cases res <;> cases r' <;> first | contradiction | exact o | exact ⟨o,True.intro⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,revNoD no.1.2⟩
      cases res <;> try contradiction
      rename_i err'
      exact ⟨k,y,Rerr err',by simp only [d'],sub,st',q⟩
  · rintro s a op e d ⟨it,ih⟩ t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [elo] at h
    rw [elo]
    rw [singleD,fvs] at env
    have subenv : env_rel f (fvs_list [e]) a b := by
      rw [singleD]
      exact env_rel_SUBSET _ _ _ _ _ ⟨env,fun _ h => Or.inl h⟩
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := hdRelD g q
      simp only [d']
      split at h <;> try (cases h; contradiction)
      · rename_i j l
        have hd : j = d ∧ do_log op (HD ws) d = some (Exp j) := by
          unfold do_log at l ⊢
          split at l
          · rename_i ok
            have a : HD ws = HD vs := by
              rcases ok with ⟨_,o⟩|⟨_,o⟩ <;> rw [o] at hv ⊢ <;> exact (v_rel_Boolv _ _ _).mp hv
            cases l; rw [a,if_pos ok]; exact ⟨rfl,rfl⟩
          · split at l <;> cases l
        obtain ⟨rfl,hd⟩ := hd
        rw [hd]
        obtain ⟨l,z,res,e',sub',st'',q'⟩ := it _ _ _ ⟨g,l⟩ _ _ ⟨h,ne⟩ _ _ _
          ⟨st',env_rel_mono _ _ _ _ _ _ ⟨env,sub,by rw [singleD]; exact fun _ h => Or.inr h⟩,no.1.2.2,True.intro⟩
        exact ⟨l,z,res,e',subSeq sub sub',st'',q'⟩
      · rename_i j l
        have hd : HD ws = HD vs ∧ HD vs = j := by
          unfold do_log at l
          split at l <;> try (solve | cases l)
          split at l <;> try (solve | cases l)
          rename_i ok
          cases l; refine ⟨?_,rfl⟩
          rcases ok with ⟨_,o⟩|⟨_,o⟩ <;> rw [o] at hv ⊢ <;> exact (v_rel_Boolv _ _ _).mp hv
        cases h; rw [hd.1,l]; rw [hd.1,hd.2] at hv
        exact ⟨k,_,_,rfl,sub,st',hv,True.intro⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      cases res <;> try contradiction
      rename_i err'
      exact ⟨k,y,Rerr err',by simp only [d'],sub,st',q⟩
  · rintro s a e d z ⟨it,ih⟩ t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [ei] at h
    rw [ei]
    rw [singleD,fvs] at env
    have subenv : env_rel f (fvs_list [e]) a b := by
      rw [singleD]
      exact env_rel_SUBSET _ _ _ _ _ ⟨env,fun _ h => Or.inl (Or.inl h)⟩
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := hdRelD g q
      simp only [d']
      split at h <;> try (cases h; contradiction)
      rename_i j l
      have hd : HD ws = HD vs ∧ (j = d ∨ j = z) := by
        unfold do_if at l
        repeat' split at l
        all_goals try contradiction
        all_goals
          rename_i ok; cases l
          rw [ok] at hv ⊢
          exact ⟨(v_rel_Boolv _ _ _).mp hv,by simp⟩
      rw [hd.1,l]
      have need : SUBSET (fvs_list [j]) (UNION (UNION (fvs e) (fvs d)) (fvs z)) ∧ no_Open j := by
        rw [singleD]; rcases hd.2 with rfl|rfl
        · exact ⟨fun _ h => Or.inl (Or.inr h),no.1.2.2.1⟩
        · exact ⟨fun _ h => Or.inr h,no.1.2.2.2⟩
      obtain ⟨l,y',res,e',sub',st'',q'⟩ := it _ _ _ ⟨g,l⟩ _ _ ⟨h,ne⟩ _ _ _
        ⟨st',env_rel_mono _ _ _ _ _ _ ⟨env,sub,need.1⟩,need.2,True.intro⟩
      exact ⟨l,y',res,e',subSeq sub sub',st'',q'⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      cases res <;> try contradiction
      rename_i err'
      exact ⟨k,y,Rerr err',by simp only [d'],sub,st',q⟩
  · rintro s a e ps ⟨it,ih⟩ t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [em] at h
    rw [em]
    rw [singleD,fvs] at env
    have subenv : env_rel f (fvs_list [e]) a b := by
      rw [singleD]
      exact env_rel_SUBSET _ _ _ _ _ ⟨env,fun _ h => Or.inl h⟩
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := hdRelD g q
      simp only [d']
      split at h <;> try (cases h; contradiction)
      rename_i ok
      have p := can_pmatch_all_v_rel _ _ _ _ _ _ _ ⟨ok,hv,st'.2.1⟩
      rw [← env.1,if_pos p]
      obtain ⟨l,z,res,e',sub',st'',q'⟩ := it _ _ ⟨g,ok⟩ _ _ ⟨h,ne⟩ _ _ _ _ _
        ⟨st',env_rel_mono _ _ _ _ _ _ ⟨env,sub,fun _ h => Or.inr h⟩,no.1.2.2,hv,v_rel_bind_exn_v k⟩
      exact ⟨l,z,res,e',subSeq sub sub',st'',q'⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      cases res <;> try contradiction
      rename_i err'
      exact ⟨k,y,Rerr err',by simp only [d'],sub,st',q⟩
  · rintro s a x e d ⟨it,ih⟩ t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [elet] at h
    rw [elet]
    rw [singleD] at env
    have subenv : env_rel f (fvs_list [e]) a b := by
      rw [singleD]
      cases x <;> rw [fvs] at env <;> exact env_rel_SUBSET _ _ _ _ _ ⟨env,fun _ h => Or.inl h⟩
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := hdRelD g q
      simp only [d']
      have en := env_rel_submap _ _ _ _ _ ⟨env,sub⟩
      have inc : SUBSET (DIFF (fvs_list [d]) (match (generalizing := false) x with
          | none => EMPTY | some n => INSERT (Short n) EMPTY)) (fvs (Let x e d)) := by
        rw [singleD]
        cases x <;> simp [SUBSET,DIFF,DELETE,INSERT,EMPTY,fvs,UNION] <;> grind
      obtain ⟨l,z,res,e',sub',st'',q'⟩ := it _ _ g _ _ ⟨h,ne⟩ _ _ _
        ⟨st',env_rel_nsOptBind _ _ _ _ x _ _ _ ⟨en,hv,inc⟩,no.1.2.2,True.intro⟩
      exact ⟨l,z,res,e',subSeq sub sub',st'',q'⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,no.1.2.1,True.intro⟩
      cases res <;> try contradiction
      rename_i err'
      exact ⟨k,y,Rerr err',by simp only [d'],sub,st',q⟩
  · rintro s a fs e ih t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [er] at h
    rw [er]
    split at h <;> try (cases h; contradiction)
    rename_i k
    rw [if_pos k]
    rw [singleD,fvs] at env
    have ab := env_rel_build_rec_env _ _ (fvs_list [e]) _ _ fs
      ⟨env,no.1.2.2,fun x h => ⟨Or.inl h.1,h.2⟩,by
        rw [singleD]; exact fun x h => ⟨Or.inr h.1,h.2⟩⟩
    exact ih k _ _ ⟨h,ne⟩ _ _ _ ⟨st,ab,no.1.2.1,True.intro⟩
  · rintro s a e ty ih t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [et] at h
    rw [et]
    rw [singleD,fvs] at env
    exact ih _ _ ⟨h,ne⟩ _ _ _ ⟨st,by rw [singleD]; exact env,no.1.2,True.intro⟩
  · rintro s a e l ih t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [ela] at h
    rw [ela]
    rw [singleD,fvs] at env
    exact ih _ _ ⟨h,ne⟩ _ _ _ ⟨st,by rw [singleD]; exact env,no.1.2,True.intro⟩
  · rintro s a path e ih t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    exact (no.1.1 True.intro).elim
  · rintro s a e sa ih t r ⟨h,ne⟩ f u b ⟨st,env,no⟩
    simp only [EVERY,no_Open,every_exp] at no
    rw [eas] at h
    rw [eas]
    rw [singleD,fvs] at env
    have subenv : env_rel f (fvs_list [e]) a b := by
      rw [singleD]
      exact env
    split at h
    · rename_i m vs g
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,by simp⟩ _ _ _ ⟨st,subenv,no.1.2,True.intro⟩
      cases res <;> try contradiction
      rename_i ws
      change LIST_REL (v_rel k) vs ws at q
      have hv := hdRelD g q
      simp only [d']
      split at h <;> try (cases h; contradiction)
      rename_i l; cases h
      rw [← env.1,if_pos (v_rel_check_shape k |>.1 _ _ _ _ ⟨hv,l⟩)]
      exact ⟨k,_,_,rfl,sub,st',q⟩
    · rename_i m err g; cases h
      obtain ⟨k,y,res,d',sub,st',q⟩ := ih _ _ ⟨g,ne⟩ _ _ _ ⟨st,subenv,no.1.2,True.intro⟩
      cases res <;> try contradiction
      rename_i err'
      exact ⟨k,y,Rerr err',by simp only [d'],sub,st',q⟩
  · rintro s a v err t r ⟨h,ne⟩ f u b w err₂ ⟨st,env,no,hv,herr⟩
    rw [emn] at h
    rw [emn]
    cases h; exact ⟨f,_,_,rfl,subId _,st,herr⟩
  · rintro s a v p e ps err ⟨ih,it⟩ t r ⟨h,ne⟩ f u b w err₂ ⟨st,env,no,hv,herr⟩
    rw [emc] at h
    rw [emc]
    split at h <;> try (cases h; contradiction)
    rename_i k
    rw [if_pos k]
    have pair := pmatch_v_rel.1 a.c s.refs p v [] u.refs w [] f ⟨hv,True.intro,st.2.1⟩
    have eq : pmatch b.c u.refs p w [] = pmatch a.c u.refs p w [] := by rw [env.1]
    rw [eq]
    rw [fvs_pes] at env
    split at h <;> rename_i g <;> rw [g] at pair
    · simp only [pair]
      exact it ⟨k,g⟩ _ _ ⟨h,ne⟩ _ _ _ _ _
        ⟨st,env_rel_SUBSET _ _ _ _ _ ⟨env,fun _ h => Or.inr h⟩,no.2,hv,herr⟩
    · cases h; contradiction
    · obtain ⟨bs,l,hb⟩ := pair
      simp only [l]
      refine ih _ ⟨k,g⟩ _ _ ⟨h,ne⟩ _ _ _ ⟨st,env_rel_nsAppend _ _ _ _ _ _ _ ⟨env,hb,?_⟩,no.1,True.intro⟩
      rw [singleD]
      obtain ⟨xs,rfl,hx⟩ := (pmatch_extend (α := Unit) (β := Unit)).1 _ _ _ _ _ _ () g
      simp only [MAP,List.append_nil,← List.map_map,show xs.map Prod.fst = pat_bindings p from hx]
      exact fun _ h => Or.inl h

/- HOL4: pure_st s s -/
theorem pure_st_refl {φ : Type} [Nonempty φ] (s : evalSem.state φ) :
    pure_st s s := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun h => h,[],by simp⟩

/- HOL4: pure_st s1 s2 ∧ pure_st s2 s3 ⇒ pure_st s1 s3 -/
theorem pure_st_trans {φ : Type} [Nonempty φ] (s1 s2 s3 : evalSem.state φ) :
    pure_st s1 s2 ∧ pure_st s2 s3 → pure_st s1 s3 := by
  rintro ⟨⟨a,b,c,d,e,g,l,h⟩,u,v,w,x,y,z,m,k⟩
  exact ⟨u.trans a,v.trans b,w.trans c,x.trans d,y.trans e,fun h => z (g h),l++m,by rw [k,h,List.append_assoc]⟩

/- HOL4: state_rel f s1 s2 ∧ pure_st s1 s1' ⇒ state_rel f s1' s2 -/
theorem state_rel_pure_st {φ : Type} [Nonempty φ] (f : LocMap) (s1 s2 s1' : evalSem.state φ) :
    state_rel f s1 s2 ∧ pure_st s1 s1' → state_rel f s1' s2 := by
  rintro ⟨⟨inj,look,a,b,c,d,e,m⟩,a',b',c',d',e',m',l,hl⟩
  refine ⟨inj,?_,a'.trans a,b'.trans b,c'.trans c,d'.trans d,e'.trans e,m' m⟩
  intro i j h
  obtain ⟨x,y,hx,hy,r⟩ := look i j h
  rw [hl]
  exact ⟨x,y,lookup_append hx l,hy,r⟩

/- HOL4: pure_op op ∧ do_app (refs,ffi) op vs = SOME ((refs',ffi'),r) ⇒
  refs' = refs ∧ ffi' = ffi ∧ ∃v. r = Rval v -/
theorem pure_op_do_app {φ : Type} [Nonempty φ] (op : ast.op) (refs refs' : store v) (ffi ffi' : _root_.ffi.ffi_state φ)
    (r : result v v) (vs : List v) :
    pure_op op ∧ do_app (refs,ffi) op vs = some ((refs',ffi'),r) →
      refs' = refs ∧ ffi' = ffi ∧ ∃ v, r = Rval v := by
  rintro ⟨p,h⟩
  cases op <;> simp only [pure_op] at p <;> try contradiction
  case Arith =>
    obtain ⟨a,t,x,e,_,g,k⟩ := (Aux.caseArith _ _ _ _ _).mp h
    cases e
    cases x with
    | inl ex =>
      unfold do_arith at g
      repeat' split at g
      all_goals cases g
      all_goals simp at p
    | inr y => cases k; exact ⟨rfl,rfl,_,rfl⟩
  case FromTo =>
    obtain ⟨a,b,v,l,e,_,k,z⟩ := (Aux.caseFromTo _ _ _ _ _).mp h
    cases e
    obtain ⟨x,_,g,k⟩ := k.resolve_left (not_not_intro z)
    cases x with
    | inl ex =>
      unfold do_conversion at g
      repeat' first | split at g | dsimp only at g
      all_goals cases g
      all_goals simp at p
    | inr y => cases k; exact ⟨rfl,rfl,_,rfl⟩
  case' Equality => rw [Aux.caseEquality] at h
  case' Test => rw [Aux.caseTest] at h
  case' Opderef => rw [Aux.caseOpderef] at h
  case' Aw8length => rw [Aux.caseAw8length] at h
  case' Alength => rw [Aux.caseAlength] at h
  case' Vlength => rw [Aux.caseVlength] at h
  case' Strlen => rw [Aux.caseStrlen] at h
  case' Implode => rw [Aux.caseImplode] at h
  case' Explode => rw [Aux.caseExplode] at h
  case' Strcat => rw [Aux.caseStrcat] at h
  case' VfromList => rw [Aux.caseVfromList] at h
  case' ListAppend => rw [Aux.caseListAppend] at h
  all_goals
    simp only [Prod.mk.injEq] at h
    repeat' first | rcases h with ⟨a,h⟩
    obtain ⟨rfl,rfl⟩ := a
    subst_vars
    all_goals exact ⟨rfl,rfl,_,rfl⟩


/- HOL4: alloc_op op ∧ do_app (refs,ffi) op vs = SOME ((refs',ffi'),r) ⇒
  ffi' = ffi ∧ (∃extra. refs' = refs ++ extra) ∧ ∃v. r = Rval v -/
theorem alloc_op_do_app {φ : Type} [Nonempty φ] (op : ast.op) (refs refs' : store v) (ffi ffi' : _root_.ffi.ffi_state φ)
    (r : result v v) (vs : List v) :
    alloc_op op ∧ do_app (refs,ffi) op vs = some ((refs',ffi'),r) →
      ffi' = ffi ∧ (∃ extra, refs' = refs ++ extra) ∧ ∃ v, r = Rval v := by
  rintro ⟨hop,h⟩
  cases op <;> simp only [alloc_op] at hop <;> try contradiction
  · obtain ⟨x,s,n,_,_,ha,hst,hr⟩ := (Aux.caseOpref _ _ _ _ _).mp h
    simp only [store_alloc,Prod.mk.injEq] at ha hst
    exact ⟨hst.2.symm,⟨[Refv x],hst.1.symm.trans ha.1.symm⟩,_,hr.symm⟩
  · obtain ⟨s,n,_,_,ha,hst,hr⟩ := (Aux.caseAallocEmpty _ _ _ _ _).mp h
    simp only [store_alloc,Prod.mk.injEq] at ha hst
    exact ⟨hst.2.symm,⟨[Varray []],hst.1.symm.trans ha.1.symm⟩,_,hr.symm⟩
  · obtain ⟨s,n,_,ha,hst,hr⟩ := (Aux.caseAallocFixed _ _ _ _ _).mp h
    simp only [store_alloc,Prod.mk.injEq] at ha hst
    exact ⟨hst.2.symm,⟨[Varray vs],hst.1.symm.trans ha.1.symm⟩,_,hr.symm⟩
  · rename_i th
    cases th <;> simp only [alloc_op] at hop <;> try contradiction
    obtain ⟨th,he,h⟩ := (Aux.caseThunkOp _ _ _ _ _).mp h
    cases he
    simp only [semanticPrimitives.thunk_op] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [store_alloc,Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨h.1.2.symm,⟨_,h.1.1.symm⟩,_,h.2.symm⟩

/- HOL4: do_app (refs,ffi) op (Litv (IntLit n)::rest) = SOME ((refs',ffi'),r) ∧
  (op = Aalloc ∨ op = Aw8alloc) ∧ 0 ≤ n ⇒
  ffi' = ffi ∧ (∃extra. refs' = refs ++ extra) ∧ ∃v. r = Rval v -/
theorem alloc_len_do_app {φ : Type} [Nonempty φ] (op : ast.op) (refs refs' : store v) (ffi ffi' : _root_.ffi.ffi_state φ)
    (r : result v v) (n : Int) (rest : List v) :
    do_app (refs,ffi) op (Litv (IntLit n)::rest) = some ((refs',ffi'),r) ∧
      (op = Aalloc ∨ op = Aw8alloc) ∧ 0 ≤ n →
      ffi' = ffi ∧ (∃ extra, refs' = refs ++ extra) ∧ ∃ v, r = Rval v := by
  rintro ⟨h,hops,hn⟩
  rcases hops with rfl | rfl
  · obtain ⟨x,tail,m,_,he,_,ha⟩ := (Aux.caseAalloc _ _ _ _ _).mp h
    simp only [List.cons.injEq,v.Litv.injEq,lit.IntLit.injEq] at he
    rcases he with ⟨rfl,_⟩
    rcases ha with hneg | ⟨s,l,_,hs,hst,hr⟩
    · omega
    · simp only [store_alloc,Prod.mk.injEq] at hs hst
      exact ⟨hst.2.symm,⟨_,hst.1.symm.trans hs.1.symm⟩,_,hr.symm⟩
  · obtain ⟨tail,w,m,_,he,_,ha⟩ := (Aux.caseAw8alloc _ _ _ _ _).mp h
    simp only [List.cons.injEq,v.Litv.injEq,lit.IntLit.injEq] at he
    rcases he with ⟨rfl,_⟩
    rcases ha with hneg | ⟨s,l,_,hs,hst,hr⟩
    · omega
    · simp only [store_alloc,Prod.mk.injEq] at hs hst
      exact ⟨hst.2.symm,⟨_,hst.1.symm.trans hs.1.symm⟩,_,hr.symm⟩

/- HOL4: ∀e n s env s' res.
    dest_int_lit e = SOME n ∧ evaluate s env [e] = (s',res) ⇒
    res = Rval [Litv (IntLit n)] ∧ s' = s -/
theorem dest_int_lit_thm {φ : Type} [Nonempty φ] :
    ∀ e n (s : evalSem.state φ) env s' res,
        dest_int_lit e = some n ∧ evalSem.evaluate s env [e] = (s',res) →
        res = Rval [Litv (IntLit n)] ∧ s' = s := by
  intro e
  induction e using dest_int_lit.induct with
  | case1 i =>
    intro n s env s' res h
    simp only [dest_int_lit,Option.some.injEq] at h
    rcases h with ⟨rfl,he⟩
    rw [evalSem.evaluate] at he
    exact ⟨(Prod.mk.inj he).2.symm,(Prod.mk.inj he).1.symm⟩
  | case2 e t ih =>
    intro n s env s' res h
    apply ih n s env s' res
    simpa only [dest_int_lit,evalSem.evaluate] using h
  | case3 e l ih =>
    intro n s env s' res h
    apply ih n s env s' res
    simpa only [dest_int_lit,evalSem.evaluate] using h
  | case4 e h =>
    intros
    simp_all [dest_int_lit]

/- HOL4: alloc_app op es ∧ evaluate s env (REVERSE es) = (st',Rval vs) ∧
  do_app (st'.refs,st'.ffi) op (REVERSE vs) = SOME ((refs,ffi),r) ⇒
  ffi = st'.ffi ∧ (∃extra. refs = st'.refs ++ extra) ∧ ∃v. r = Rval v -/
theorem alloc_app_do_app {φ : Type} [Nonempty φ] (op : ast.op) (es : List exp) (s st' : evalSem.state φ)
    (env : sem_env v) (vs : List v) (refs : store v) (ffi : ffi.ffi_state φ) (r : result v v) :
    alloc_app op es ∧ evalSem.evaluate s env (REVERSE es) = (st',Rval vs) ∧
      do_app (st'.refs,st'.ffi) op (REVERSE vs) = some ((refs,ffi),r) →
      ffi = st'.ffi ∧ (∃ extra, refs = st'.refs ++ extra) ∧ ∃ v, r = Rval v := by
  rintro ⟨hop,he,ha⟩
  rcases hop with hop | ⟨hop,hes⟩
  · exact alloc_op_do_app op _ _ _ _ r _ ⟨hop,ha⟩
  · cases es with
    | nil => simp [alloc_app] at hes
    | cons e es =>
      cases hd : dest_int_lit e with
      | none => simp [hd] at hes
      | some n =>
        have hn : 0 ≤ n := by simpa only [hd] using hes
        have heval : ∀ t : evalSem.state φ,
            evalSem.evaluate t env [e] = (t,Rval [Litv (IntLit n)]) := by
          intro t
          have h := dest_int_lit_thm e n t env _ _ ⟨hd,rfl⟩
          exact Prod.ext h.2 h.1
        simp only [REVERSE,List.reverse_cons,snocD] at he
        generalize hv : evalSem.evaluate s env es.reverse = rr at he
        rcases rr with ⟨t,r0⟩
        cases r0 with
        | Rerr err => simp at he
        | Rval us =>
          simp only [heval,Prod.mk.injEq,result.Rval.injEq] at he
          rcases he with ⟨rfl,rfl⟩
          simp only [REVERSE,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append] at ha
          exact alloc_len_do_app op _ _ _ _ r n us.reverse ⟨ha,hop,hn⟩

/- HOL4: (∀envC refs p v bs. total_pat p ⇒ pmatch envC refs p v bs ≠ No_match) ∧
  (∀envC refs ps vs bs.
     total_pat_list ps ⇒ pmatch_list envC refs ps vs bs ≠ No_match) -/
theorem total_pat_pmatch :
    (∀ envC refs p v bs, total_pat p → pmatch envC refs p v bs ≠ No_match) ∧
      (∀ envC refs ps vs bs,
         total_pat_list ps → pmatch_list envC refs ps vs bs ≠ No_match) := by
  have h : ∀ envC refs,
      (∀ p v bs, total_pat p → pmatch envC refs p v bs ≠ No_match) ∧
      (∀ ps vs bs, total_pat_list ps → pmatch_list envC refs ps vs bs ≠ No_match) := by
    intro envC refs
    apply pmatch.mutual_induct envC refs <;> intros <;>
      simp_all [total_pat,total_pat_list,pmatch,pmatch_list]
  exact ⟨fun c r => (h c r).1,fun c r => (h c r).2⟩

/- HOL4: ∀xs ys. pure_exp_list (xs++ys) ⇔ pure_exp_list xs ∧ pure_exp_list ys -/
theorem pure_exp_list_APPEND :
    ∀ xs ys, pure_exp_list (xs++ys) ↔ pure_exp_list xs ∧ pure_exp_list ys := by
  intro xs ys; induction xs <;> simp_all [pure_exp_list,and_assoc]

/- HOL4: ∀es. pure_exp_list (REVERSE es) ⇔ pure_exp_list es -/
theorem pure_exp_list_REVERSE :
    ∀ es, pure_exp_list (REVERSE es) ↔ pure_exp_list es := by
  intro es; induction es <;> simp_all [REVERSE,pure_exp_list_APPEND,pure_exp_list,and_comm]

/- HOL4: (∀(s:'ffi evalSem$state) env es s' res.
     evaluate s env es = (s',res) ∧ pure_exp_list es ∧
     res ≠ Rerr (Rabort Rtype_error) ⇒
     (∃vs. res = Rval vs) ∧ pure_st s s') ∧
  (∀(s:'ffi evalSem$state) env v pes err_v s' res.
     evaluate_match s env v pes err_v = (s',res) ∧ pure_exp_pes pes ∧
     EXISTS total_pat (MAP FST pes) ∧
     res ≠ Rerr (Rabort Rtype_error) ⇒
     (∃vs. res = Rval vs) ∧ pure_st s s') -/
theorem pure_exp_evaluate {φ : Type} [Nonempty φ] :
    (∀ (s : evalSem.state φ) env es s' res,
         evalSem.evaluate s env es = (s',res) ∧ pure_exp_list es ∧
         res ≠ Rerr (Rabort Rtype_error) →
         (∃ vs, res = Rval vs) ∧ pure_st s s') ∧
      (∀ (s : evalSem.state φ) env v pes err_v s' res,
         evalSem.evaluate_match s env v pes err_v = (s',res) ∧ pure_exp_pes pes ∧
         EXISTS total_pat (MAP Prod.fst pes) ∧
         res ≠ Rerr (Rabort Rtype_error) →
         (∃ vs, res = Rval vs) ∧ pure_st s s') := by
  obtain ⟨en,ec,el,_,eh,eco,ev,ef,ea,elo,ei,em,elet,er,et,ela,_,_,_,emc⟩ :=
    evalSem.evaluate_def (φ := φ)
  have one (e) (p : pure_exp e) : pure_exp_list [e] := ⟨p,True.intro⟩
  apply evalSem.evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro s env t r ⟨h,_,_⟩
    rw [en] at h; cases h; exact ⟨⟨_,rfl⟩,pure_st_refl _⟩
  · rintro s env e d es ⟨it,ih⟩ t r ⟨h,pe,ne⟩
    rw [ec] at h
    split at h
    · rename_i m vs g
      have u := (ih _ _ ⟨g,one _ pe.1,by simp⟩).2
      split at h <;> rename_i z w l <;> cases h
      · exact ⟨⟨_,rfl⟩,pure_st_trans _ _ _ ⟨u,(it _ _ g _ _ ⟨l,pe.2,by simp⟩).2⟩⟩
      · obtain ⟨_,k⟩ := (it _ _ g _ _ ⟨l,pe.2,ne⟩).1; contradiction
    · rename_i m err g; cases h
      obtain ⟨_,k⟩ := (ih _ _ ⟨g,one _ pe.1,ne⟩).1; contradiction
  · rintro s env l t r ⟨h,_,_⟩
    rw [el] at h; cases h; exact ⟨⟨_,rfl⟩,pure_st_refl _⟩
  · simp [pure_exp_list,pure_exp]
  · rintro s env e ps ⟨_,ih⟩ t r ⟨h,p,ne⟩
    rw [eh] at h
    split at h
    · rename_i m vs g; cases h; exact ih _ _ ⟨g,p,ne⟩
    · rename_i m v g; obtain ⟨_,k⟩ := (ih _ _ ⟨g,p,by simp⟩).1; contradiction
    · rename_i m v g; cases h; exact ih _ _ ⟨g,p,ne⟩
  · rintro s env cn es ih t r ⟨h,p,ne⟩
    rw [eco] at h
    split at h <;> try (cases h; contradiction)
    rename_i c
    have q := (pure_exp_list_REVERSE es).2 p.1
    split at h
    · rename_i m vs g
      split at h <;> cases h <;> try contradiction
      exact ⟨⟨_,rfl⟩,(ih c _ _ ⟨g,q,by simp⟩).2⟩
    · rename_i m err g; cases h; exact ih c _ _ ⟨g,q,ne⟩
  · rintro s env n t r ⟨h,_,ne⟩
    rw [ev] at h; split at h <;> cases h <;> first | contradiction | exact ⟨⟨_,rfl⟩,pure_st_refl _⟩
  · rintro s env x e t r ⟨h,_,_⟩
    rw [ef] at h; cases h; exact ⟨⟨_,rfl⟩,pure_st_refl _⟩
  · rintro s env op es ⟨_,_,ih⟩ t r ⟨h,p,ne⟩
    simp only [pure_exp_list,pure_exp,and_true] at p
    have q := (pure_exp_list_REVERSE es).2 p.2
    have dis : op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ Eval ∧ op ≠ PtrEq := by
      refine ⟨?_,?_,?_,?_⟩ <;> intro g <;> subst op <;> simp [pure_op,alloc_app,alloc_op] at p
    rw [ea] at h
    split at h
    · rename_i m vs g
      simp only [if_neg dis.1,if_neg dis.2.1,if_neg dis.2.2.1,if_neg dis.2.2.2] at h
      split at h <;> try (cases h; contradiction)
      rename_i refs ffi res d
      have k : ffi = m.ffi ∧ (∃ l, refs = m.refs ++ l) ∧ ∃ v, res = Rval v := by
        rcases p.1 with a|a
        · obtain ⟨rfl,rfl,z⟩ := pure_op_do_app _ _ _ _ _ _ _ ⟨a,d⟩
          exact ⟨rfl,⟨[],by simp⟩,z⟩
        exact alloc_app_do_app _ _ _ _ _ _ _ _ _ ⟨a,g,d⟩
      obtain ⟨rfl,⟨l,b⟩,v,rfl⟩ := k
      cases h
      exact ⟨⟨_,rfl⟩,pure_st_trans _ _ _ ⟨(ih _ _ ⟨g,q,by simp⟩).2,
        rfl,rfl,rfl,rfl,rfl,fun x => x,l,b⟩⟩
    · rename_i m err g; cases h; exact ih _ _ ⟨g,q,ne⟩
  · rintro s env op e d ⟨it,ih⟩ t r ⟨h,p,ne⟩
    simp only [pure_exp_list,pure_exp,and_true] at p
    rw [elo] at h
    split at h
    · rename_i m vs g
      have u := (ih _ _ ⟨g,one _ p.1,by simp⟩).2
      split at h
      · cases h; contradiction
      · rename_i y l
        have ey : y = d := by
          unfold do_log at l; repeat' split at l
          all_goals cases l <;> rfl
        subst y
        obtain ⟨w,k⟩ := it _ _ _ ⟨g,l⟩ _ _ ⟨h,one _ p.2,ne⟩
        exact ⟨w,pure_st_trans _ _ _ ⟨u,k⟩⟩
      · cases h; exact ⟨⟨_,rfl⟩,u⟩
    · rename_i m err g; cases h; exact ih _ _ ⟨g,one _ p.1,ne⟩
  · rintro s env e d z ⟨it,ih⟩ t r ⟨h,p,ne⟩
    simp only [pure_exp_list,pure_exp,and_true] at p
    rw [ei] at h
    split at h
    · rename_i m vs g
      have u := (ih _ _ ⟨g,one _ p.1,by simp⟩).2
      split at h <;> try (cases h; contradiction)
      rename_i y l
      have py : pure_exp y := by
        unfold do_if at l; repeat' split at l
        all_goals cases l
        · exact p.2.1
        · exact p.2.2
      obtain ⟨w,k⟩ := it _ _ _ ⟨g,l⟩ _ _ ⟨h,one _ py,ne⟩
      exact ⟨w,pure_st_trans _ _ _ ⟨u,k⟩⟩
    · rename_i m err g; cases h; exact ih _ _ ⟨g,one _ p.1,ne⟩
  · rintro s env e ps ⟨it,ih⟩ t r ⟨h,p,ne⟩
    simp only [pure_exp_list,pure_exp,and_true] at p
    rw [em] at h
    split at h
    · rename_i m vs g
      have u := (ih _ _ ⟨g,one _ p.1,by simp⟩).2
      split at h <;> try (cases h; contradiction)
      rename_i k
      obtain ⟨w,l⟩ := it _ _ ⟨g,k⟩ _ _ ⟨h,p.2.2,p.2.1,ne⟩
      exact ⟨w,pure_st_trans _ _ _ ⟨u,l⟩⟩
    · rename_i m err g; cases h; exact ih _ _ ⟨g,one _ p.1,ne⟩
  · rintro s env x e d ⟨it,ih⟩ t r ⟨h,p,ne⟩
    simp only [pure_exp_list,pure_exp,and_true] at p
    rw [elet] at h
    split at h
    · rename_i m vs g
      have u := (ih _ _ ⟨g,one _ p.1,by simp⟩).2
      obtain ⟨w,k⟩ := it _ _ g _ _ ⟨h,one _ p.2,ne⟩
      exact ⟨w,pure_st_trans _ _ _ ⟨u,k⟩⟩
    · rename_i m err g; cases h; exact ih _ _ ⟨g,one _ p.1,ne⟩
  · rintro s env fs e ih t r ⟨h,p,ne⟩
    rw [er] at h
    split at h
    · rename_i k; exact ih k _ _ ⟨h,p,ne⟩
    · cases h; contradiction
  · rintro s env e ty ih t r ⟨h,p,ne⟩; rw [et] at h; exact ih _ _ ⟨h,p,ne⟩
  · rintro s env e loc ih t r ⟨h,p,ne⟩; rw [ela] at h; exact ih _ _ ⟨h,p,ne⟩
  · simp [pure_exp_list,pure_exp]
  · simp [pure_exp_list,pure_exp]
  · simp [EXISTS,MAP]
  · rintro s env v p e ps err ⟨ih,it⟩ t r ⟨h,q,a,ne⟩
    rw [emc] at h
    split at h <;> try (cases h; contradiction)
    rename_i d
    split at h
    · rename_i l
      exact it ⟨d,l⟩ _ _ ⟨h,q.2,Or.resolve_left a (fun b => total_pat_pmatch.1 _ _ _ _ _ b l),ne⟩
    · cases h; contradiction
    · rename_i bs l
      exact ih bs ⟨d,l⟩ _ _ ⟨h,one _ q.1,ne⟩

/- HOL4: ∀used ps. LENGTH (prune_pat_list used ps) = LENGTH ps -/
theorem prune_pat_list_LENGTH :
    ∀ used ps, LENGTH (prune_pat_list used ps) = LENGTH ps := by
  intro s ps; induction ps <;> simp_all [prune_pat_list,LENGTH]

/- HOL4: (∀used p.
     set (pat_bindings (prune_pat used p)) ⊆ set (pat_bindings p) ∧
     (ALL_DISTINCT (pat_bindings p) ⇒
      ALL_DISTINCT (pat_bindings (prune_pat used p)))) ∧
  (∀used ps.
     set (pats_bindings (prune_pat_list used ps)) ⊆ set (pats_bindings ps) ∧
     (ALL_DISTINCT (pats_bindings ps) ⇒
      ALL_DISTINCT (pats_bindings (prune_pat_list used ps)))) -/
end source_dceProof

namespace Aux.M8PartD
open HOL ast source_dce

theorem prune_bindings_sublist (s : names) :
    (∀ p, (pat_bindings (prune_pat s p)).Sublist (pat_bindings p)) ∧
    (∀ ps, (pats_bindings (prune_pat_list s ps)).Sublist (pats_bindings ps)) := by
  apply prune_pat.mutual_induct s
  · intro n h
    simp [prune_pat,h]
  · intro n h
    simp [prune_pat,h,pat_bindings]
  · intro c ps ih
    simpa only [prune_pat,pat_bindings] using ih
  · intro p ih
    simpa only [prune_pat,pat_bindings] using ih
  · intro p n h ih
    simpa only [prune_pat,if_pos h,pat_bindings] using ih.append (List.Sublist.refl [n])
  · intro p n h ih
    simpa only [prune_pat,if_neg h,pat_bindings] using
      ih.trans (List.sublist_append_left (pat_bindings p) [n])
  · intro p t ih
    simpa only [prune_pat,pat_bindings] using ih
  · intro p h₁ h₂ h₃ h₄ h₅
    cases p <;> simp_all [prune_pat,pat_bindings]
  · simp [prune_pat_list,pats_bindings]
  · intro p ps hp hps
    simpa only [prune_pat_list,pats_bindings] using hps.append hp

theorem distinct_iff_nodup {α : Type} (xs : List α) : ALL_DISTINCT xs ↔ xs.Nodup := by
  induction xs <;> simp_all [ALL_DISTINCT]

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem prune_pat_bindings :
    (∀ used p,
         SUBSET (LIST_TO_SET (pat_bindings (prune_pat used p))) (LIST_TO_SET (pat_bindings p)) ∧
         (ALL_DISTINCT (pat_bindings p) →
          ALL_DISTINCT (pat_bindings (prune_pat used p)))) ∧
      (∀ used ps,
         SUBSET (LIST_TO_SET (pats_bindings (prune_pat_list used ps))) (LIST_TO_SET (pats_bindings ps)) ∧
         (ALL_DISTINCT (pats_bindings ps) →
          ALL_DISTINCT (pats_bindings (prune_pat_list used ps)))) := by
  constructor
  · intro s p
    have h := (Aux.M8PartD.prune_bindings_sublist s).1 p
    exact ⟨h.subset,fun hd => (distinct_iff_nodup _).mpr (h.nodup ((distinct_iff_nodup _).mp hd))⟩
  · intro s ps
    have h := (Aux.M8PartD.prune_bindings_sublist s).2 ps
    exact ⟨h.subset,fun hd => (distinct_iff_nodup _).mpr (h.nodup ((distinct_iff_nodup _).mp hd))⟩

/- HOL4: binds_rel f used bs1 bs2 ∧ ¬is_used used x ⇒
  binds_rel f used ((x,v1)::bs1) bs2 -/
theorem binds_rel_cons_unused (f : LocMap) (used : names) (bs1 bs2 : List (varN × v))
    (x : varN) (v1 : v) :
    binds_rel f used bs1 bs2 ∧ ¬is_used used x →
      binds_rel f used ((x,v1)::bs1) bs2 := by
  rintro ⟨⟨a,b⟩,h⟩
  rw [is_used_names_set] at h
  constructor
  · intro y hy; exact List.mem_cons_of_mem _ (a y hy)
  · rintro y u ⟨hy,g⟩
    have e : x ≠ y := by intro eq; subst y; contradiction
    exact b y u ⟨hy,by simpa [ALOOKUP,e] using g⟩

/- HOL4: binds_rel f used bs1 bs2 ∧ v_rel f v1 v2 ⇒
  binds_rel f used ((x,v1)::bs1) ((x,v2)::bs2) -/
theorem binds_rel_cons (f : LocMap) (used : names) (bs1 bs2 : List (varN × v))
    (x : varN) (v1 v2 : v) :
    binds_rel f used bs1 bs2 ∧ v_rel f v1 v2 →
      binds_rel f used ((x,v1)::bs1) ((x,v2)::bs2) := by
  rintro ⟨⟨a,b⟩,h⟩
  constructor
  · intro y hy; simp only [List.map_cons,List.mem_cons] at *; exact hy.imp_right (a y)
  · rintro y u ⟨hy,g⟩
    by_cases e : x = y
    · simp [ALOOKUP,e] at g ⊢; subst u; exact h
    · simp [ALOOKUP,e] at g ⊢; exact b y u ⟨hy,g⟩

/- HOL4: (∀envC refs1 p v1 bs1 refs2 v2 bs2 f used.
     v_rel f v1 v2 ∧ binds_rel f used bs1 bs2 ∧
     (∀loc1 loc2.
        FLOOKUP f loc1 = SOME loc2 ⇒
        ∃sv1 sv2.
          store_lookup loc1 refs1 = SOME sv1 ∧
          store_lookup loc2 refs2 = SOME sv2 ∧ sv_rel (v_rel f) sv1 sv2) ⇒
     case pmatch envC refs1 p v1 bs1 of
     | Match bs1' =>
         ∃bs2'. pmatch envC refs2 (prune_pat used p) v2 bs2 = Match bs2' ∧
                binds_rel f used bs1' bs2'
     | No_match => pmatch envC refs2 (prune_pat used p) v2 bs2 = No_match
     | _ => T) ∧
  (∀envC refs1 ps vs1 bs1 refs2 vs2 bs2 f used.
     LIST_REL (v_rel f) vs1 vs2 ∧ binds_rel f used bs1 bs2 ∧
     (∀loc1 loc2.
        FLOOKUP f loc1 = SOME loc2 ⇒
        ∃sv1 sv2.
          store_lookup loc1 refs1 = SOME sv1 ∧
          store_lookup loc2 refs2 = SOME sv2 ∧ sv_rel (v_rel f) sv1 sv2) ⇒
     case pmatch_list envC refs1 ps vs1 bs1 of
     | Match bs1' =>
         ∃bs2'.
           pmatch_list envC refs2 (prune_pat_list used ps) vs2 bs2 =
             Match bs2' ∧ binds_rel f used bs1' bs2'
     | No_match =>
         pmatch_list envC refs2 (prune_pat_list used ps) vs2 bs2 = No_match
     | _ => T) -/
theorem pmatch_prune_pat :
    (∀ envC refs1 p v1 bs1 refs2 v2 bs2 f used,
         v_rel f v1 v2 ∧ binds_rel f used bs1 bs2 ∧
         (∀ loc1 loc2,
            FLOOKUP f loc1 = some loc2 →
            ∃ sv1 sv2,
              store_lookup loc1 refs1 = some sv1 ∧
              store_lookup loc2 refs2 = some sv2 ∧ sv_rel (v_rel f) sv1 sv2) →
         match pmatch envC refs1 p v1 bs1 with
         | Match bs1' =>
             ∃ bs2', pmatch envC refs2 (prune_pat used p) v2 bs2 = Match bs2' ∧
                    binds_rel f used bs1' bs2'
         | No_match => pmatch envC refs2 (prune_pat used p) v2 bs2 = No_match
         | _ => True) ∧
      (∀ envC refs1 ps vs1 bs1 refs2 vs2 bs2 f used,
         LIST_REL (v_rel f) vs1 vs2 ∧ binds_rel f used bs1 bs2 ∧
         (∀ loc1 loc2,
            FLOOKUP f loc1 = some loc2 →
            ∃ sv1 sv2,
              store_lookup loc1 refs1 = some sv1 ∧
              store_lookup loc2 refs2 = some sv2 ∧ sv_rel (v_rel f) sv1 sv2) →
         match pmatch_list envC refs1 ps vs1 bs1 with
         | Match bs1' =>
             ∃ bs2',
               pmatch_list envC refs2 (prune_pat_list used ps) vs2 bs2 =
                 Match bs2' ∧ binds_rel f used bs1' bs2'
         | No_match =>
             pmatch_list envC refs2 (prune_pat_list used ps) vs2 bs2 = No_match
         | _ => True) := by
  constructor <;> rintro c s p x a t y b f u ⟨r,h,l⟩
  all_goals
    have k := matchBoth f c s t l (binds_rel f u) (some u) (by
      intro n x y a b g d
      by_cases e : is_used u n <;> simp [e]
      · exact binds_rel_cons f u a b n x y ⟨d,g⟩
      · exact binds_rel_cons_unused f u a b n x ⟨d,e⟩)
  · exact k.1 p x y a b r h
  · exact k.2 p x y a b r h

/- HOL4: ∀f names env1 env2 bs.
    env_rel f names env1 env2 ∧ (∀x. MEM x (MAP FST bs) ⇒ Short x ∉ names) ⇒
    env_rel f names (env1 with v := nsAppend (alist_to_ns bs) env1.v) env2 -/
theorem env_rel_nsAppend_unused :
    ∀ f names env1 env2 bs,
        env_rel f names env1 env2 ∧ (∀ x, x ∈ MAP Prod.fst bs → ¬names (Short x)) →
        env_rel f names {env1 with v := nsAppend (alist_to_ns bs) env1.v} env2 := by
  rintro f ns a b bs ⟨⟨c,l⟩,sub⟩
  refine ⟨c,?_⟩
  rintro x u ⟨hx,hu⟩
  apply l x u
  refine ⟨hx,?_⟩
  rw [append_lookup] at hu
  cases x with
  | Long => exact hu
  | Short n =>
    have e := (absent bs n).mpr (fun h => sub n h hx)
    simpa [e] using hu

/- HOL4: ∀f used env1 env2 bs1 bs2.
    env_rel f (names_set used DIFF IMAGE Short (set (MAP FST bs1))) env1 env2 ∧
    binds_rel f used bs1 bs2 ⇒
    env_rel f (names_set used)
      (env1 with v := nsAppend (alist_to_ns bs1) env1.v)
      (env2 with v := nsAppend (alist_to_ns bs2) env2.v) -/
theorem env_rel_nsAppend_binds :
    ∀ f used env1 env2 bs1 bs2,
        env_rel f (DIFF (names_set used) (IMAGE Short (LIST_TO_SET (MAP Prod.fst bs1)))) env1 env2 ∧
        binds_rel f used bs1 bs2 →
        env_rel f (names_set used)
          {env1 with v := nsAppend (alist_to_ns bs1) env1.v}
          {env2 with v := nsAppend (alist_to_ns bs2) env2.v} := by
  rintro f used a b xs ys ⟨⟨c,l⟩,sub,r⟩
  refine ⟨c,?_⟩
  rintro z u ⟨hz,hu⟩
  simp only [append_lookup] at hu ⊢
  cases z with
  | Long m z =>
    exact l (Long m z) _ ⟨⟨hz,by simp [IMAGE,LIST_TO_SET,MAP]⟩,hu⟩
  | Short x =>
    
    cases e : ALOOKUP xs x with
    | none =>
      have k := (absent ys x).mpr (fun h => (absent _ _).mp e (sub x h))
      have ne := (absent _ _).mp e
      simp [e,k] at hu ⊢
      exact l (Short x) _ ⟨⟨hz,by simpa [IMAGE,LIST_TO_SET,MAP] using ne⟩,hu⟩
    | some w =>
      simp [e] at hu
      subst u
      
      obtain ⟨w',k,g⟩ := r x w ⟨hz,e⟩
      exact ⟨w',by simp [k],g⟩

/- HOL4: extend_dec_env <|v := alist_to_ns bs; c := nsEmpty|> env =
  env with v := nsAppend (alist_to_ns bs) env.v -/
theorem extend_dec_env_alist (bs : List (varN × v)) (env : sem_env v) :
    extend_dec_env {v := alist_to_ns bs, c := nsEmpty} env =
      {env with v := nsAppend (alist_to_ns bs) env.v} := by
  rcases env with ⟨a,⟨b,c⟩⟩; rfl

/- HOL4: ∀e mn y.
    nsLookup e (Long mn y) =
    case nsLookupMod e [mn] of NONE => NONE | SOME m => nsLookup m y -/
theorem nsLookup_Long_nsLookupMod {μ ν α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] :
    ∀ (e : «namespace» μ ν α) mn y,
        nsLookup e (Long mn y) =
        match nsLookupMod e [mn] with | none => none | some m => nsLookup m y := by
  rintro ⟨a,b⟩ m y; simp [nsLookup,nsLookupMod]; split <;> rfl

/- HOL4: nsLookup (alist_to_ns bs) (Short n) = ALOOKUP bs n ∧
  nsLookup (alist_to_ns bs) (Long mn y) = NONE -/
theorem nsLookup_alist_to_ns_eq {μ ν α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] {ρ : Type} [Nonempty ρ]
    (bs : List (ν × α)) (n : ν) (mn : μ) (y : «namespace».id μ ν) :
    nsLookup (alist_to_ns (m := ρ) bs) (Short n) = ALOOKUP bs n ∧
      nsLookup (alist_to_ns bs) (Long mn y) = none := by
  exact ⟨rfl,rfl⟩

/- HOL4: nsLookup (nsLift mn A) (Short n) = NONE ∧
  nsLookup (nsLift mn A) (Long mn' y) = (if mn' = mn then nsLookup A y else NONE) -/
theorem nsLookup_nsLift_eq {μ ν α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] (mn mn' : μ) (A : «namespace» μ ν α)
    (n : ν) (y : «namespace».id μ ν) :
    nsLookup (nsLift mn A) (Short n) = none ∧
      nsLookup (nsLift mn A) (Long mn' y) = (if mn' = mn then nsLookup A y else none) := by
  simp [nsLift,nsLookup,ALOOKUP]; split <;> simp_all [eq_comm]

/- HOL4: ∀e1 e2 id.
    nsLookup (nsAppend e1 e2) id =
    case id of
    | Short n => (case nsLookup e1 (Short n) of
                  | NONE => nsLookup e2 (Short n)
                  | SOME v => SOME v)
    | Long mn y => (case nsLookupMod e1 [mn] of
                    | NONE => nsLookup e2 (Long mn y)
                    | SOME m => nsLookup e1 (Long mn y)) -/
theorem nsLookup_nsAppend_eq {μ ν α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] :
    ∀ (e1 e2 : «namespace» μ ν α) id,
        nsLookup (nsAppend e1 e2) id =
        match id with
        | Short n => (match nsLookup e1 (Short n) with
                      | none => nsLookup e2 (Short n)
                      | some v => some v)
        | Long mn y => (match nsLookupMod e1 [mn] with
                        | none => nsLookup e2 (Long mn y)
                        | some m => nsLookup e1 (Long mn y)) := by
  have al {a b : Type} (l r : List (a × b)) (n : a) :
      ALOOKUP (l ++ r) n = (ALOOKUP l n).or (ALOOKUP r n) := by
    induction l with
    | nil => rfl
    | cons x l ih => cases x; simp [ALOOKUP,ih]; split <;> rfl
  rintro ⟨a,b⟩ ⟨c,d⟩ (n|m)
  · simp [nsAppend,nsLookup,al]; cases ALOOKUP a n <;> rfl
  · simp [nsAppend,nsLookup,nsLookupMod,al]; cases ALOOKUP b m <;> rfl

/- HOL4: ∀e1 e2 mn.
    nsLookupMod (nsAppend e1 e2) [mn] =
    case nsLookupMod e1 [mn] of
    | NONE => nsLookupMod e2 [mn]
    | SOME m => SOME m -/
theorem nsLookupMod_nsAppend {μ ν α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] :
    ∀ (e1 e2 : «namespace» μ ν α) mn,
        nsLookupMod (nsAppend e1 e2) [mn] =
        match nsLookupMod e1 [mn] with
        | none => nsLookupMod e2 [mn]
        | some m => some m := by
  have al {a b : Type} (l r : List (a × b)) (n : a) :
      ALOOKUP (l ++ r) n = (ALOOKUP l n).or (ALOOKUP r n) := by
    induction l with
    | nil => rfl
    | cons x l ih => cases x; simp [ALOOKUP,ih]; split <;> rfl
  rintro ⟨a,b⟩ ⟨c,d⟩ m
  simp [nsAppend,nsLookupMod,al]; cases ALOOKUP b m <;> rfl

/- HOL4: nsLookupMod (nsLift mn e) [mn'] = if mn' = mn then SOME e else NONE -/
theorem nsLookupMod_nsLift {μ ν α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] (mn mn' : μ) (e : «namespace» μ ν α) :
    nsLookupMod (nsLift mn e) [mn'] = if mn' = mn then some e else none := by
  simp [nsLift,nsLookupMod,ALOOKUP]; split <;> simp_all [eq_comm,nsLookupMod]

/- HOL4: mods_rel v v -/
theorem mods_rel_refl {μ ν α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] (v : «namespace» μ ν α) :
    mods_rel v v := by
  intro; rfl

/- HOL4: mods_rel a1 a2 ∧ mods_rel b1 b2 ⇒ mods_rel (nsAppend a1 b1) (nsAppend a2 b2) -/
theorem mods_rel_nsAppend {μ ν α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] {κ β : Type} [Nonempty κ] [Nonempty β]
    (a1 b1 : «namespace» μ ν α) (a2 b2 : «namespace» μ κ β) :
    mods_rel a1 a2 ∧ mods_rel b1 b2 → mods_rel (nsAppend a1 b1) (nsAppend a2 b2) := by
  rintro ⟨h,g⟩ x
  specialize h x; specialize g x
  rw [nsLookupMod_nsAppend,nsLookupMod_nsAppend]
  cases h1 : nsLookupMod a1 [x] <;> cases h2 : nsLookupMod a2 [x] <;> simp_all

/- HOL4: mods_rel (alist_to_ns bs1) (alist_to_ns bs2) ∧
  mods_rel (alist_to_ns bs1) nsEmpty ∧
  mods_rel nsEmpty (alist_to_ns bs2) -/
theorem mods_rel_alist {μ ν α κ β ρ σ η θ ε δ : Type}
    [Nonempty μ] [Nonempty ν] [Nonempty α] [Nonempty κ] [Nonempty β]
    [Nonempty ρ] [Nonempty σ] [Nonempty η] [Nonempty θ] [Nonempty ε] [Nonempty δ]
    (bs1 : List (ν × α)) (bs2 : List (κ × β)) :
    mods_rel (alist_to_ns (m := μ) bs1) (alist_to_ns bs2) ∧
    mods_rel (alist_to_ns bs1) (nsEmpty : «namespace» ρ σ η) ∧
    mods_rel (nsEmpty : «namespace» θ ε δ) (alist_to_ns bs2) := by
  simp [mods_rel,alist_to_ns,nsEmpty,nsLookupMod,ALOOKUP]

/- HOL4: (∀used ds ds1 used1.
     dce_decs used ds = (ds1,used1) ⇒
     ∀mn y. Long mn y ∈ names_set used ⇒ Long mn y ∈ names_set used1) ∧
  (∀used d ds1 used1.
     dce_dec used d = (ds1,used1) ⇒
     ∀mn y. Long mn y ∈ names_set used ⇒ Long mn y ∈ names_set used1) -/
theorem dce_decs_longs :
    (∀ used ds ds1 used1,
         dce_decs used ds = (ds1,used1) →
         ∀ mn y, names_set used (Long mn y) → names_set used1 (Long mn y)) ∧
      (∀ used d ds1 used1,
         dce_dec used d = (ds1,used1) →
         ∀ mn y, names_set used (Long mn y) → names_set used1 (Long mn y)) := by
  have fv (s : names) (d : dec) (i : IdN) (h : names_set s i) :
      names_set (free_vars_dec s d) i := by
    cases d <;> simp only [free_vars_dec]
    all_goals first
      | exact h
      | (rw [names_set_free_vars.1]; exact Or.inl h)
      | (rw [names_set_free_vars.2.2.2]; exact Or.inl h)
  have upd (s : names) (d : dec) (m) (i) (h : names_set s (Long m i)) :
      names_set (update_names s d) (Long m i) := by
    apply fv
    rw [names_set_delete_names]
    refine ⟨h,?_⟩
    rintro ⟨x,he,_⟩
    cases he
  apply dce_decs.mutual_induct
  · intro s m ds xs u he zs hz ih
    change misc.append xs = [] at hz
    simp only [dce_dec,he,hz,if_pos,Prod.mk.injEq]
    rintro ys t ⟨rfl,rfl⟩ n i hi
    exact hi
  · intro s m ds xs u he zs hz ih
    change ¬misc.append xs = [] at hz
    simp only [dce_dec,he,hz,if_neg,Prod.mk.injEq]
    rintro ys t ⟨rfl,rfl⟩ n i hi
    exact (IN_names_set_union_names _ _ _).1 hi
  · intro s ls ds xs u he ys w hf zs hz ih₁ ih₂
    change misc.append ys = [] at hz
    simp only [dce_dec,he,hf,hz,if_pos,Prod.mk.injEq]
    rintro zs t ⟨rfl,rfl⟩
    exact ih₁ _ _ he
  · intro s ls ds xs u he ys w hf zs hz ih₁ ih₂
    change ¬misc.append ys = [] at hz
    simp only [dce_dec,he,hf,hz,if_neg,Prod.mk.injEq]
    rintro zs t ⟨rfl,rfl⟩ n i hi
    exact (IN_names_set_union_names _ _ _).1 hi
  · intro s d hm hl hr
    have hd : dce_dec s d = (.Nil,s) := by cases d <;> simp_all [dce_dec]
    simp only [hd,Prod.mk.injEq]
    rintro xs t ⟨rfl,rfl⟩ m i hi
    exact hi
  · intro s d hm hl hr
    have hd : dce_dec s d = (.List [prune_dec s d],update_names s d) := by
      cases d <;> simp_all [dce_dec]
    simp only [hd,Prod.mk.injEq]
    rintro xs t ⟨rfl,rfl⟩ m i hi
    exact upd _ _ _ _ hi
  · intro s
    simp [dce_decs]
  · intro s d ds xs u he ys w hf ih₁ ih₂
    simp only [dce_decs,he,hf,Prod.mk.injEq]
    rintro zs t ⟨rfl,rfl⟩ m i hi
    exact ih₂ _ _ hf m i (ih₁ _ _ he m i hi)

/- HOL4: ∀(s1:'ffi evalSem$state) env1 ds s1' new1 used ds1 used1.
    evaluate_decs s1 env1 ds = (s1',Rval new1) ∧
    dce_decs used ds = (ds1,used1) ⇒
    ∀n. Short n ∈ names_set used ∧ nsLookup new1.v (Short n) = NONE ⇒
        Short n ∈ names_set used1 -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce source_dceProof

theorem decStep {φ : Type} [Nonempty φ] (s : evalSem.state φ) (env : sem_env v) (d : dec) (ds : List dec) :
    evalSem.evaluate_decs s env (d::ds) =
    match evalSem.evaluate_decs s env [d] with
    | (m,Rval a) =>
      match evalSem.evaluate_decs m (extend_dec_env a env) ds with
      | (t,r) => (t,combine_dec_result a r)
    | (m,Rerr e) => (m,Rerr e) := by
  cases ds with
  | cons => exact evalSem.evaluate_decs_def.2.1 _ _ _ _ _
  | nil =>
    cases h : evalSem.evaluate_decs s env [d] with
    | mk m r =>
      cases r with
      | Rerr => rfl
      | Rval a =>
        simp only [evalSem.evaluate_decs_def.1]
        rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩
        rfl

theorem matchNames {c s p x bs} (h : pmatch c s p x [] = Match bs) :
    bs.map Prod.fst = pat_bindings p := by
  obtain ⟨l,rfl,k⟩ := (pmatch_extend (α := Unit) (β := Unit)).1 _ _ _ _ _ _ () h
  simpa using k

theorem neededName {φ : Type} [Nonempty φ] (s : evalSem.state φ) (env : sem_env v)
    (d : dec) (t : evalSem.state φ) (a : sem_env v) (u : names) (n : varN)
    (h : evalSem.evaluate_decs s env [d] = (t,Rval a))
    (k : names_set u (Short n)) (l : nsLookup a.v (Short n) = none) :
    names_set (update_names u d) (Short n) := by
  have out : n ∉ dec_binds d := by
    obtain ⟨_,_,el,er,_,_,ee,_⟩ := evalSem.evaluate_decs_def (φ := φ)
    cases d <;> simp only [dec_binds] <;> try simp
    · rw [el] at h
      repeat' split at h
      all_goals cases h
      rename_i he
      rw [← matchNames he]
      exact (absent _ n).mp l
    · rw [er] at h
      split at h <;> cases h
      simp only [entries_append,rec_entries,alist_to_ns,nsAppend,nsEmpty,List.append_nil,nsLookup] at l
      simpa [Function.comp_def] using (absent _ n).mp l
    · rw [ee] at h
      split at h <;> cases h
      simpa [nsSing,nsLookup,ALOOKUP,eq_comm] using l
  have hn : names_set (delete_names u (dec_binds d)) (Short n) := by
    rw [names_set_delete_names]
    exact ⟨k,by simpa [IMAGE,LIST_TO_SET] using out⟩
  unfold update_names
  cases d <;> simp only [free_vars_dec]
  all_goals first
    | exact hn
    | (rw [names_set_free_vars.1]; exact Or.inl hn)
    | (rw [names_set_free_vars.2.2.2]; exact Or.inl hn)

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem dce_decs_binds {φ : Type} [Nonempty φ] :
    ∀ (s1 : evalSem.state φ) env1 ds s1' new1 used ds1 used1,
        evalSem.evaluate_decs s1 env1 ds = (s1',Rval new1) ∧
        dce_decs used ds = (ds1,used1) →
        ∀ n, names_set used (Short n) ∧ nsLookup new1.v (Short n) = none →
            names_set used1 (Short n) := by
  let P (u : names) (ds : List dec) :=
    ∀ xs w, dce_decs u ds = (xs,w) → ∀ (s : evalSem.state φ) env t a,
      evalSem.evaluate_decs s env ds = (t,Rval a) →
      ∀ n, names_set u (Short n) ∧ nsLookup a.v (Short n) = none → names_set w (Short n)
  let Q (u : names) (d : dec) :=
    ∀ xs w, dce_dec u d = (xs,w) → ∀ (s : evalSem.state φ) env t a,
      evalSem.evaluate_decs s env [d] = (t,Rval a) →
      ∀ n, names_set u (Short n) ∧ nsLookup a.v (Short n) = none → names_set w (Short n)
  suffices (∀ u ds, P u ds) ∧ (∀ u d, Q u d) by
    rintro s env ds t a u xs w ⟨he,h⟩; exact this.1 _ _ _ _ h _ _ _ _ he
  unfold P Q
  apply dce_decs.mutual_induct
  · intro u m ds xs w he zs hz ih
    change misc.append xs = [] at hz
    simp only [dce_dec,he,hz,if_pos,Prod.mk.injEq]
    rintro _ _ ⟨rfl,rfl⟩ _ _ _ _ _ _ ⟨k,_⟩; exact k
  · intro u m ds xs w he zs hz ih
    change ¬misc.append xs = [] at hz
    simp only [dce_dec,he,hz]
    rintro _ _ ⟨rfl,rfl⟩ _ _ _ _ _ _ ⟨k,_⟩; exact (IN_names_set_union_names _ _ _).1 k
  · intro u ls ds xs w he ys v hf zs hz i j
    change misc.append ys = [] at hz
    simp only [dce_dec,he,hf,hz,if_pos,Prod.mk.injEq]
    rintro _ _ ⟨rfl,rfl⟩ s env t a h
    rw [evalSem.evaluate_decs_def.2.2.2.2.2.2.2.2.2.2] at h
    split at h <;> try (solve | cases h)
    exact i _ _ he _ _ _ _ h
  · intro u ls ds xs w he ys v hf zs hz i j
    change ¬misc.append ys = [] at hz
    simp only [dce_dec,he,hf,hz]
    rintro _ _ ⟨rfl,rfl⟩ _ _ _ _ _ _ ⟨k,_⟩; exact (IN_names_set_union_names _ _ _).1 k
  · intro u d hm hl hr
    have hd : dce_dec u d = (.Nil,u) := by cases d <;> simp_all [dce_dec]
    simp only [hd,Prod.mk.injEq]
    rintro _ _ ⟨rfl,rfl⟩ _ _ _ _ _ _ ⟨k,_⟩; exact k
  · intro u d hm hl hr
    have hd : dce_dec u d = (.List [prune_dec u d],update_names u d) := by cases d <;> simp_all [dce_dec]
    simp only [hd,Prod.mk.injEq]
    rintro _ _ ⟨rfl,rfl⟩ s env t a h n ⟨k,l⟩; exact neededName _ _ _ _ _ _ _ h k l
  · intro u
    simp only [dce_decs,Prod.mk.injEq]
    rintro _ _ ⟨rfl,rfl⟩ _ _ _ _ _ _ ⟨k,_⟩; exact k
  · intro u d ds xs w he ys v hf i j
    simp only [dce_decs,he,hf,Prod.mk.injEq]
    rintro _ _ ⟨rfl,rfl⟩ s env t a h n ⟨k,l⟩
    rw [decStep] at h
    split at h <;> try (solve | cases h)
    rename_i m b g
    split at h
    rename_i z r q
    cases r <;> simp only [combine_dec_result] at h <;> cases h
    simp only [nsLookup_nsAppend_eq] at l
    split at l <;> try contradiction
    rename_i e
    exact j _ _ hf _ _ _ _ g n ⟨i _ _ he _ _ _ _ q n ⟨k,e⟩,l⟩

/- HOL4: ∀(s1:'ffi evalSem$state) env1 ds s1' res1 used ds1 used1.
    evaluate_decs s1 env1 ds = (s1',res1) ∧ res1 ≠ Rerr (Rabort Rtype_error) ∧
    dce_decs used ds = (ds1,used1) ∧ append ds1 = [] ⇒
    pure_st s1 s1' ∧
    ∃new1. res1 = Rval new1 ∧ new1.c = nsEmpty ∧
           (∀mn. nsLookupMod new1.v [mn] = NONE) ∧
           ∀x v. nsLookup new1.v x = SOME v ⇒ x ∉ names_set used -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce source_dceProof

def droppedD {φ : Type} (u : names) (ds : List dec) (s : evalSem.state φ)
    (env : sem_env v) (t : evalSem.state φ) (r : result (sem_env v) v) :=
  evalSem.evaluate_decs s env ds = (t,r) → r ≠ Rerr (Rabort Rtype_error) →
    pure_st s t ∧ ∃ a, r = Rval a ∧ a.c = nsEmpty ∧ (∀ m, nsLookupMod a.v [m] = none) ∧
      ∀ x y, nsLookup a.v x = some y → ¬names_set u x

theorem everyD {α : Type} {P : α → Prop} {xs : List α} (h : EVERY P xs) :
    ∀ x, x ∈ xs → P x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y g
    rcases List.mem_cons.mp g with rfl|k
    · exact h.1
    exact ih h.2 _ k

theorem unusedD {u : names} (bs : BindingsD)
    (h : ∀ n, n ∈ bs.map Prod.fst → ¬is_used u n) :
    ∀ x y, nsLookup (alist_to_ns bs) x = some y → ¬names_set u x := by
  rintro (n|m) y l
  · rw [← is_used_names_set]
    apply h
    apply Classical.byContradiction
    intro a
    have g := (absent bs n).2 a
    change ALOOKUP bs n = some y at l
    rw [g] at l; contradiction
  · simp [alist_to_ns,nsLookup,ALOOKUP] at l

theorem dropOne {φ : Type} [Nonempty φ] (u : names) (d : dec) (p : can_remove u d)
    (s : evalSem.state φ) env t r : droppedD u [d] s env t r := by
  obtain ⟨_,_,el,er,_,et,ee,_⟩ := evalSem.evaluate_decs_def (φ := φ)
  intro h ne
  cases d <;> simp only [can_remove] at p <;> try contradiction
  case Dlet loc pat e =>
    rw [el] at h
    split at h <;> try (cases h; contradiction)
    split at h
    · rename_i m vs g
      have q := (pure_exp_evaluate.1 _ _ _ _ _ ⟨g,⟨p.1,True.intro⟩,by simp⟩).2
      split at h
      · rename_i k; exact (total_pat_pmatch.1 _ _ _ _ _ p.2.1 k).elim
      · cases h; contradiction
      · rename_i k; cases h
        refine ⟨q,_,rfl,rfl,fun _ => rfl,unusedD _ ?_⟩
        rw [matchNames k]; exact everyD p.2.2
    · rename_i m err g; cases h
      obtain ⟨_,k⟩ := (pure_exp_evaluate.1 _ _ _ _ _ ⟨g,⟨p.1,True.intro⟩,by simpa using ne⟩).1
      contradiction
  case Dletrec l fs =>
    rw [er] at h; split at h <;> cases h <;> try contradiction
    rw [entries_append]
    simp only [alist_to_ns,nsAppend,nsEmpty,List.append_nil]
    refine ⟨pure_st_refl _,_,rfl,rfl,fun _ => rfl,unusedD (rec_entries env fs) ?_⟩
    simp only [rec_entries,List.map_map,Function.comp_def,List.mem_map]
    rintro _ ⟨z,hz,rfl⟩; exact everyD p z hz
  case Dtabbrev =>
    rw [et] at h; cases h
    exact ⟨pure_st_refl _,_,rfl,rfl,fun _ => rfl,unusedD [] (by simp)⟩
  case Denv n =>
    rw [ee] at h; split at h <;> cases h <;> try contradiction
    rename_i x es he
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,[],by simp⟩,_,rfl,rfl,fun _ => rfl,
      unusedD [(n,x)] (by simpa using p)⟩
    intro k y g
    cases e : s.eval_state with
    | none => simp [e,evalSem.declare_env] at he
    | some z =>
      obtain ⟨a,rfl⟩ := k z e
      simp only [e,evalSem.declare_env,Option.some.injEq,Prod.mk.injEq] at he
      change es = some y at g
      rw [← he.2] at g; cases g; exact ⟨_,rfl⟩

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem dce_decs_dropped {φ : Type} [Nonempty φ] :
    ∀ (s1 : evalSem.state φ) env1 ds s1' res1 used ds1 used1,
        evalSem.evaluate_decs s1 env1 ds = (s1',res1) ∧ res1 ≠ Rerr (Rabort Rtype_error) ∧
        dce_decs used ds = (ds1,used1) ∧ misc.append ds1 = [] →
        pure_st s1 s1' ∧
        ∃ new1, res1 = Rval new1 ∧ new1.c = nsEmpty ∧
               (∀ mn, nsLookupMod new1.v [mn] = none) ∧
               ∀ x v, nsLookup new1.v x = some v → ¬names_set used x := by
  have aux :
      (∀ u ds xs w, dce_decs u ds = (xs,w) → misc.append xs = [] →
        ∀ (s : evalSem.state φ) env t r, droppedD u ds s env t r) ∧
      (∀ u d xs w, dce_dec u d = (xs,w) → misc.append xs = [] →
        ∀ (s : evalSem.state φ) env t r, droppedD u [d] s env t r) := by
    apply dce_decs.mutual_induct
    · intro u m ds xs w he zs hz ih
      change misc.append xs = [] at hz
      simp only [dce_dec,he,hz,if_pos]
      rintro _ _ h; cases h; simp [misc.append,misc.append_aux]
    · intro u m ds xs w he zs hz ih
      change ¬misc.append xs = [] at hz
      simp only [dce_dec,he,hz]
      rintro _ _ h; cases h; simp [misc.append,misc.append_aux]
    · intro u ls ds xs w he ys v hf zs hz i j
      change misc.append ys = [] at hz
      simp only [dce_dec,he,hf,hz,if_pos,Prod.mk.injEq]
      rintro _ _ ⟨rfl,rfl⟩ empty s env t r h ne
      rw [evalSem.evaluate_decs_def.2.2.2.2.2.2.2.2.2.2] at h
      split at h
      · rename_i m a g
        have q := (j _ _ hf hz _ _ _ _ g (by simp)).1
        obtain ⟨b,c⟩ := i _ _ he empty _ _ _ _ h ne
        exact ⟨pure_st_trans _ _ _ ⟨q,b⟩,c⟩
      · rename_i m e g; cases h
        obtain ⟨_,_,z,_⟩ := j _ _ hf hz _ _ _ _ g ne; contradiction
    · intro u ls ds xs w he ys v hf zs hz i j
      change ¬misc.append ys = [] at hz
      simp only [dce_dec,he,hf,hz]
      rintro _ _ h; cases h; simp [misc.append,misc.append_aux]
    · intro u d hm hl hr _ _ _ _; exact dropOne u d hr
    · intro u d hm hl hr
      have hd : dce_dec u d = (.List [prune_dec u d],update_names u d) := by cases d <;> simp_all [dce_dec]
      rw [hd]; rintro _ _ h; cases h; simp [misc.append,misc.append_aux]
    · intro u xs w he empty s env t r h ne
      rw [evalSem.evaluate_decs_def.1] at h; cases h
      exact ⟨pure_st_refl _,_,rfl,rfl,fun _ => rfl,unusedD [] (by simp)⟩
    · intro u d ds xs w he ys v hf i j
      simp only [dce_decs,he,hf,Prod.mk.injEq]
      rintro _ _ ⟨rfl,rfl⟩ empty s env t r h ne
      rw [misc.append_SmartAppend,List.append_eq_nil_iff] at empty
      have eq := dce_decs_empty_used.1 _ _ _ _ ⟨he,empty.2⟩
      subst w
      rw [decStep] at h
      split at h
      · rename_i m a g
        obtain ⟨q,b,k,c,l,f⟩ := j _ _ hf empty.1 _ _ _ _ g (by simp)
        cases k
        split at h
        rename_i z res e
        have nr : res ≠ Rerr (Rabort Rtype_error) := by intro bad; subst res; cases h; contradiction
        obtain ⟨q',b,rfl,c',l',f'⟩ := i _ _ he empty.2 _ _ _ _ e nr
        cases h
        refine ⟨pure_st_trans _ _ _ ⟨q,q'⟩,extend_dec_env b a,rfl,?_,?_,?_⟩
        · simp only [extend_dec_env,c,c']; rfl
        · intro n; simp only [extend_dec_env,nsLookupMod_nsAppend,l',l]
        · intro x y h
          rw [extend_dec_env,nsLookup_nsAppend_eq] at h
          cases x with
          | Short n =>
            simp only at h
            split at h
            · exact f _ _ h
            · cases h; exact f' _ _ (by assumption)
          | Long n x => simp only [l'] at h; exact f _ _ h
      · rename_i m e g; cases h
        obtain ⟨_,_,z,_⟩ := j _ _ hf empty.1 _ _ _ _ g ne; contradiction
  rintro s env ds t r u xs w ⟨h,ne,he,hz⟩
  exact aux.1 u ds xs w he hz s env t r h ne

/- HOL4: ∀mn A B id.
    nsLookup (nsAppend (nsLift mn A) B) id =
    case id of
    | Short x => nsLookup B (Short x)
    | Long mn' y => if mn' = mn then nsLookup A y else nsLookup B (Long mn' y) -/
theorem nsLookup_nsAppend_nsLift {μ ν α : Type} [Nonempty μ] [Nonempty ν] [Nonempty α] :
    ∀ mn (A B : «namespace» μ ν α) id,
        nsLookup (nsAppend (nsLift mn A) B) id =
        match id with
        | Short x => nsLookup B (Short x)
        | Long mn' y => if mn' = mn then nsLookup A y else nsLookup B (Long mn' y) := by
  rintro m A B (n|⟨k,y⟩)
  · rw [nsLookup_nsAppend_eq]; rfl
  · simp only [nsLookup_nsAppend_eq,nsLookupMod_nsLift,(nsLookup_nsLift_eq m k A (ARB) y).2]; by_cases h : k = m <;> simp [h]

/- HOL4: ∀f1 f2 names1 names2 new1 new2.
    new_rel f1 names1 new1 new2 ∧ f1 ⊑ f2 ∧ names2 ⊆ names1 ⇒
    new_rel f2 names2 new1 new2 -/
theorem new_rel_mono :
    ∀ f1 f2 names1 names2 new1 new2,
        new_rel f1 names1 new1 new2 ∧ SUBMAP f1 f2 ∧ SUBSET names2 names1 →
        new_rel f2 names2 new1 new2 := by
  rintro f g ns ms s t ⟨⟨c,l,h⟩,sub,inc⟩
  refine ⟨c,l,?_⟩
  intro x hx
  specialize h x (inc x hx)
  cases he : nsLookup s.v x <;> rw [he] at h
  · exact h
  · obtain ⟨w,hw,hr⟩ := h
    exact ⟨w,hw,v_rel_submap _ _ _ _ ⟨hr,sub⟩⟩

/- HOL4: new_rel f names <|v := nsEmpty; c := nsEmpty|> <|v := nsEmpty; c := nsEmpty|> -/
theorem new_rel_empty (f : LocMap) (names : set IdN) :
    new_rel f names { v := nsEmpty, c := nsEmpty } { v := nsEmpty, c := nsEmpty } := by
  refine ⟨rfl,mods_rel_refl _,?_⟩; intro x _; cases x <;> rfl

/- HOL4: ∀f names ns.
    (∀x v. nsLookup ns x = SOME v ⇒ x ∉ names) ∧
    (∀mn. nsLookupMod ns [mn] = NONE) ⇒
    new_rel f names <|v := ns; c := nsEmpty|> <|v := nsEmpty; c := nsEmpty|> -/
theorem new_rel_unused :
    ∀ f (names : set IdN) ns,
        (∀ x v, nsLookup ns x = some v → ¬names x) ∧
        (∀ mn, nsLookupMod ns [mn] = none) →
        new_rel f names { v := ns, c := nsEmpty } { v := nsEmpty, c := nsEmpty } := by
  rintro f names ns ⟨h,k⟩
  refine ⟨rfl,fun m => ?_,?_⟩
  · rw [show nsLookupMod ns [m] = _ from k m]; exact Iff.rfl
  · intro x hx
    change match nsLookup ns x with | none => _ | some _ => _
    cases e : nsLookup ns x with
    | none => cases x <;> rfl
    | some v => exact False.elim (h x v e hx)

/- HOL4: ∀f used bs1 bs2.
    binds_rel f used bs1 bs2 ⇒
    new_rel f (names_set used)
      <|v := alist_to_ns bs1; c := nsEmpty|>
      <|v := alist_to_ns bs2; c := nsEmpty|> -/
theorem new_rel_binds :
    ∀ f used bs1 bs2,
        binds_rel f used bs1 bs2 →
        new_rel f (names_set used)
          { v := alist_to_ns bs1, c := nsEmpty }
          { v := alist_to_ns bs2, c := nsEmpty } := by
  rintro f used xs ys ⟨sub,l⟩
  refine ⟨rfl,fun _ => Iff.rfl,?_⟩
  rintro (x|⟨m,x⟩) hx
  · simp only [alist_to_ns,nsLookup]
    cases e : ALOOKUP xs x with
    | none => exact (absent _ _).mpr (fun h => (absent _ _).mp e (sub x h))
    | some u => exact l x u ⟨hx,e⟩
  · rfl

/- HOL4: ∀f names names2 env1 env2 funs.
    env_rel f names env1 env2 ∧ EVERY (λ(f,x,e). no_Open e) funs ∧
    fvs_funs funs DIFF set (MAP (Short o FST) funs) ⊆ names ⇒
    new_rel f names2 <|v := build_rec_env funs env1 nsEmpty; c := nsEmpty|>
                     <|v := build_rec_env funs env2 nsEmpty; c := nsEmpty|> -/
theorem new_rel_build_rec_env :
    ∀ f names names2 env1 env2 funs,
        env_rel f names env1 env2 ∧ EVERY (fun z => no_Open z.2.2) funs ∧
        SUBSET (DIFF (fvs_funs funs) (LIST_TO_SET (MAP (Short ∘ Prod.fst) funs))) names →
        new_rel f names2 { v := build_rec_env funs env1 nsEmpty, c := nsEmpty }
                         { v := build_rec_env funs env2 nsEmpty, c := nsEmpty } := by
  rintro f ns ms a b fs ⟨ab,no,sub⟩
  rw [entries_append,entries_append]
  refine ⟨rfl,fun _ => Iff.rfl,?_⟩
  rintro (n|⟨m,x⟩) _
  · have t := ALOOKUP_LIST_REL (v_rel f) _ _ (entries_rel ab no sub) n
    simp only [append_lookup]
    cases h : ALOOKUP (rec_entries a fs) n with
    | none => rw [h] at t; rw [show ALOOKUP (rec_entries b fs) n = none from t]; rfl
    | some u =>
      rw [h] at t
      obtain ⟨w,hw,r⟩ := t
      exact ⟨w,by simp [hw],r⟩
  · rfl

/- HOL4: ∀f used mn A1 Ac1 A2 Ac2.
    new_rel f (names_set (strip_mod mn used))
      <|v := A1; c := Ac1|> <|v := A2; c := Ac2|> ⇒
    new_rel f (names_set used)
      <|v := nsLift mn A1; c := nsLift mn Ac1|>
      <|v := nsLift mn A2; c := nsLift mn Ac2|> -/
theorem new_rel_nsLift :
    ∀ f used mn A1 Ac1 A2 Ac2,
        new_rel f (names_set (strip_mod mn used))
          { v := A1, c := Ac1 } { v := A2, c := Ac2 } →
        new_rel f (names_set used)
          { v := nsLift mn A1, c := nsLift mn Ac1 }
          { v := nsLift mn A2, c := nsLift mn Ac2 } := by
  rintro f used m A C B D ⟨hc,_,g⟩
  simp only at hc g
  subst D
  refine ⟨rfl,fun x => ?_,?_⟩
  · simp [nsLookupMod_nsLift]
  · rintro (n|⟨k,y⟩) h
    · rfl
    · simp only [nsLift,nsLookup,ALOOKUP]
      by_cases eq : m = k
      · subst k; simp; exact g y ((names_set_strip_mod _ _ _).mp h)
      · simp [eq]

/- HOL4: ∀f names names2 new1 new2 env1 env2.
    new_rel f names new1 new2 ∧ env_rel f names2 env1 env2 ∧
    (∀x. x ∈ names ∧ nsLookup new1.v x = NONE ⇒ x ∈ names2) ⇒
    env_rel f names (extend_dec_env new1 env1) (extend_dec_env new2 env2) -/
theorem env_rel_extend_dec_env :
    ∀ f names names2 new1 new2 env1 env2,
        new_rel f names new1 new2 ∧ env_rel f names2 env1 env2 ∧
        (∀ x, names x ∧ nsLookup new1.v x = none → names2 x) →
        env_rel f names (extend_dec_env new1 env1) (extend_dec_env new2 env2) := by
  rintro f ns ms a b c d ⟨⟨ab,mods,l⟩,⟨cd,k⟩,sub⟩
  refine ⟨by simp [extend_dec_env,ab,cd],?_⟩
  rintro x u ⟨hx,hu⟩
  specialize l x hx
  simp only [extend_dec_env,nsLookup_nsAppend_eq] at hu ⊢
  cases x with
  | Short n =>
    cases h : nsLookup a.v (Short n) with
    | none =>
      rw [h] at l
      simp only [show nsLookup b.v (Short n) = none from l]
      exact k _ u ⟨sub _ ⟨hx,h⟩,by simpa [h] using hu⟩
    | some w =>
      rw [h] at l
      obtain ⟨z,hz,r⟩ := l
      simp [h] at hu
      subst u
      exact ⟨z,by simp [hz],r⟩
  | Long m x =>
    specialize mods m
    cases h : nsLookupMod a.v [m] with
    | none =>
      have hn : nsLookup a.v (Long m x) = none := by rw [nsLookup_Long_nsLookupMod,h]
      obtain ⟨z,hz,r⟩ := k _ u ⟨sub _ ⟨hx,hn⟩,by simpa [h] using hu⟩
      exact ⟨z,by simp [mods.mp h,hz],r⟩
    | some w =>
      cases h' : nsLookupMod b.v [m] with
      | none => have eq := mods.mpr h'; rw [h] at eq; contradiction
      | some z =>
        have hu' : nsLookup a.v (Long m x) = some u := by simpa [h] using hu
        rw [hu'] at l
        simpa [h'] using l

/- HOL4: ∀f names names2 new1 new2 env1 env2.
    new_rel f names new1 new2 ∧ new_rel f names2 env1 env2 ∧
    (∀x. x ∈ names ∧ nsLookup new1.v x = NONE ⇒ x ∈ names2) ⇒
    new_rel f names (extend_dec_env new1 env1) (extend_dec_env new2 env2) -/
theorem new_rel_extend :
    ∀ f names names2 new1 new2 env1 env2,
        new_rel f names new1 new2 ∧ new_rel f names2 env1 env2 ∧
        (∀ x, names x ∧ nsLookup new1.v x = none → names2 x) →
        new_rel f names (extend_dec_env new1 env1) (extend_dec_env new2 env2) := by
  rintro f ns ms a b c d ⟨⟨ab,mods,l⟩,⟨cd,mods',k⟩,sub⟩
  refine ⟨by simp [extend_dec_env,ab,cd],mods_rel_nsAppend _ _ _ _ ⟨mods,mods'⟩,?_⟩
  intro x hx
  specialize l x hx
  simp only [extend_dec_env,nsLookup_nsAppend_eq]
  cases x with
  | Short n =>
    cases h : nsLookup a.v (Short n) with
    | none =>
      rw [h] at l
      simpa [h,show nsLookup b.v (Short n) = none from l] using k _ (sub _ ⟨hx,h⟩)
    | some w =>
      rw [h] at l
      obtain ⟨z,hz,r⟩ := l
      simp [h,hz,r]
  | Long m x =>
    specialize mods m
    cases h : nsLookupMod a.v [m] with
    | none =>
      have hn : nsLookup a.v (Long m x) = none := by rw [nsLookup_Long_nsLookupMod,h]
      simpa [h,mods.mp h] using k _ (sub _ ⟨hx,hn⟩)
    | some w =>
      cases h' : nsLookupMod b.v [m] with
      | none => have eq := mods.mpr h'; rw [h] at eq; contradiction
      | some z =>
        simpa [h,h'] using l

/- HOL4: ∀f names new1 env1 env2.
    env_rel f names env1 env2 ∧ new1.c = nsEmpty ∧
    (∀mn. nsLookupMod new1.v [mn] = NONE) ∧
    (∀x v. nsLookup new1.v x = SOME v ⇒ x ∉ names) ⇒
    env_rel f names (extend_dec_env new1 env1) env2 -/
theorem env_rel_extend_unused :
    ∀ f names (new1 : sem_env v) env1 env2,
        env_rel f names env1 env2 ∧ new1.c = nsEmpty ∧
        (∀ mn, nsLookupMod new1.v [mn] = none) ∧
        (∀ x v, nsLookup new1.v x = some v → ¬names x) →
        env_rel f names (extend_dec_env new1 env1) env2 := by
  rintro f names n a b ⟨⟨c,l⟩,e,m,h⟩
  constructor
  · simp [extend_dec_env,e,c,nsEmpty,nsAppend]; cases b.c; rfl
  · rintro x u ⟨hx,hu⟩
    apply l x u
    refine ⟨hx,?_⟩
    simp only [extend_dec_env,nsLookup_nsAppend_eq] at hu
    cases x with
    | Long mn y => simpa [m mn] using hu
    | Short x =>
      cases k : nsLookup n.v (Short x) with
      | none => simpa [k] using hu
      | some w => exact False.elim (h _ _ k hx)

/- HOL4: ∀f names names2 new1 new2 env1 env2.
    new_rel f names new1 new2 ∧ new_rel f names2 env1 env2 ∧
    (∀x. x ∈ names ∧ nsLookup new1.v x = NONE ⇒ x ∈ names2) ⇒
    new_rel f names
      <|v := nsAppend new1.v env1.v; c := nsAppend new1.c env1.c|>
      <|v := nsAppend new2.v env2.v; c := nsAppend new2.c env2.c|> -/
theorem new_rel_extend_alt :
    ∀ f names names2 new1 new2 env1 env2,
        new_rel f names new1 new2 ∧ new_rel f names2 env1 env2 ∧
        (∀ x, names x ∧ nsLookup new1.v x = none → names2 x) →
        new_rel f names
          { v := nsAppend new1.v env1.v, c := nsAppend new1.c env1.c }
          { v := nsAppend new2.v env2.v, c := nsAppend new2.c env2.c } := by
  exact new_rel_extend

/- HOL4: ∀f names mn A Ac A' Ac' env1 env2.
    env_rel f names env1 env2 ∧ Ac = Ac' ∧
    (∀y v. Long mn y ∈ names ∧ nsLookup A y = SOME v ⇒
           ∃v2. nsLookup A' y = SOME v2 ∧ v_rel f v v2) ⇒
    env_rel f names
      (<|v := nsLift mn A; c := nsLift mn Ac|> +++ env1)
      (<|v := nsLift mn A'; c := nsLift mn Ac'|> +++ env2) -/
theorem env_rel_Dmod :
    ∀ f names mn A Ac A' Ac' env1 env2,
        env_rel f names env1 env2 ∧ Ac = Ac' ∧
        (∀ y v, names (Long mn y) ∧ nsLookup A y = some v →
               ∃ v2, nsLookup A' y = some v2 ∧ v_rel f v v2) →
        env_rel f names
          (extend_dec_env { v := nsLift mn A, c := nsLift mn Ac } env1)
          (extend_dec_env { v := nsLift mn A', c := nsLift mn Ac' } env2) := by
  rintro f ns mn a c b d x y ⟨⟨eq,l⟩,rfl,g⟩
  refine ⟨by simp [extend_dec_env,eq],?_⟩
  rintro z u ⟨hz,hu⟩
  simp only [extend_dec_env,nsLookup_nsAppend_nsLift] at hu ⊢
  cases z with
  | Short n => exact l _ _ ⟨hz,hu⟩
  | Long m z =>
    by_cases h : m = mn
    · subst m; simp at hu ⊢; exact g z u ⟨hz,hu⟩
    · simp [h] at hu ⊢; exact l _ _ ⟨hz,hu⟩

/- HOL4: ∀xs ys. has_Denv_decs (xs ++ ys) ⇔ has_Denv_decs xs ∨ has_Denv_decs ys -/
theorem has_Denv_decs_append :
    ∀ xs ys, has_Denv_decs (xs ++ ys) ↔ has_Denv_decs xs ∨ has_Denv_decs ys := by
  intro xs ys; induction xs <;> simp_all [has_Denv_decs,or_assoc]

/- HOL4: extend_dec_env a (extend_dec_env b c) = extend_dec_env (extend_dec_env a b) c -/
theorem extend_dec_env_assoc (a b c : sem_env v) :
    extend_dec_env a (extend_dec_env b c) = extend_dec_env (extend_dec_env a b) c := by
  rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩; rcases b with ⟨⟨_,_⟩,⟨_,_⟩⟩; rcases c with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp [extend_dec_env,nsAppend]

/- HOL4: ∀(s1:'ffi evalSem$state) env1 ds s1' res1.
    evaluate_decs s1 env1 ds = (s1',res1) ∧
    res1 ≠ Rerr (Rabort Rtype_error) ⇒
    ∀f s2 env2 used ds1 used1.
      dce_decs used ds = (ds1,used1) ∧
      ¬has_Denv_decs (append ds1) ∧ open_free_decs ds ∧
      state_rel f s1 s2 ∧
      env_rel f (names_set used1) env1 env2 ⇒
      ∃f' s2' res2.
        evaluate_decs s2 env2 (append ds1) = (s2',res2) ∧ f ⊑ f' ∧
        state_rel f' s1' s2' ∧
        result_rel
          (λnew1 new2.
             env_rel f' (names_set used)
               (extend_dec_env new1 env1) (extend_dec_env new2 env2) ∧
             new_rel f' (names_set used) new1 new2)
          (v_rel f') res1 res2 -/
end source_dceProof
namespace Aux.M8PartD
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce source_dceProof

def simD (φ : Type) (u : names) (ds xs : List dec) (w : names) :=
  ¬has_Denv_decs xs → open_free_decs ds →
  ∀ (s : evalSem.state φ) env t r, evalSem.evaluate_decs s env ds = (t,r) →
    r ≠ Rerr (Rabort Rtype_error) → ∀ f z b, state_rel f s z → env_rel f (names_set w) env b →
    ∃ g y a, evalSem.evaluate_decs z b xs = (y,a) ∧ SUBMAP f g ∧ state_rel g t y ∧
      result_rel (new_rel g (names_set u)) (v_rel g) r a

theorem outsideD {φ : Type} [Nonempty φ] {u ds xs w} (hd : dce_decs u ds = (xs,w))
    {s : evalSem.state φ} {env t a} (he : evalSem.evaluate_decs s env ds = (t,Rval a)) :
    ∀ x, names_set u x ∧ nsLookup a.v x = none → names_set w x := by
  rintro (n|m)
  · exact dce_decs_binds _ _ _ _ _ _ _ _ ⟨he,hd⟩ n
  · exact fun h => dce_decs_longs.1 _ _ _ _ hd _ _ h.1

theorem oneD {u d xs w} (hd : dce_dec u d = (xs,w)) : dce_decs u [d] = (xs,w) := by
  simp only [dce_decs,hd]; cases xs <;> rfl

theorem dropSimD {φ : Type} [Nonempty φ] {u ds xs w} (hd : dce_decs u ds = (xs,w))
    (empty : misc.append xs = []) {w' : names} : simD φ u ds [] w' := by
  intro _ _ s env t r h ne f z b st _
  obtain ⟨q,⟨a,c⟩,rfl,rfl,l,k⟩ := dce_decs_dropped _ _ _ _ _ _ _ _ ⟨h,ne,hd,empty⟩
  exact ⟨_,_,_,evalSem.evaluate_decs_def.1 _ _,subId _,state_rel_pure_st _ _ _ _ ⟨st,q⟩,
    new_rel_unused _ _ _ ⟨k,l⟩⟩

theorem letSimD {φ : Type} [Nonempty φ] (u : names) l p e :
    simD φ u [Dlet l p e] [Dlet l (prune_pat u p) e] (update_names u (Dlet l p e)) := by
  intro _ op s a t r h ne f z b st env
  have el := (evalSem.evaluate_decs_def (φ := φ)).2.2.1
  rw [el] at h
  rw [el,← env.1]
  split at h <;> try (cases h; contradiction)
  rename_i ok
  rw [if_pos ⟨(prune_pat_bindings.1 u p).2 ok.1,ok.2⟩]
  have fr : env_rel f (fvs_list [e]) a b := by
    refine env_rel_SUBSET _ _ _ _ _ ⟨env,?_⟩
    simp only [update_names,free_vars_dec,names_set_free_vars.1]
    intro x hx
    exact Or.inr ⟨by simpa [fvs_list,UNION,EMPTY] using hx,by simp [IMAGE,LIST_TO_SET]⟩
  have no : EVERY no_Open [e] := ⟨op.1,True.intro⟩
  split at h
  · rename_i m vs g
    obtain ⟨k,y,res,d,i,j,q⟩ := evaluate_v_rel.1 _ _ _ _ _ ⟨g,by simp⟩ _ _ _ ⟨st,fr,no⟩
    cases res <;> try contradiction
    rename_i ws
    have hv : v_rel k (HD vs) (HD ws) := by
      have len := lenD.1 _ _ _ _ _ g
      cases vs <;> cases ws <;> first | contradiction | exact q.1 | simp [LENGTH] at len
    have pair := pmatch_prune_pat.1 a.c m.refs p (HD vs) [] y.refs (HD ws) [] k u
      ⟨hv,⟨fun _ h => h,by simp [ALOOKUP]⟩,j.2.1⟩
    rw [d]
    split at h <;> rename_i hm <;> rw [hm] at pair <;> cases h <;> try contradiction
    · exact ⟨k,y,Rerr (Rraise bind_exn_v),by simp only [pair],i,j,v_rel_bind_exn_v k⟩
    · obtain ⟨bs,he,br⟩ := pair
      refine ⟨k,y,Rval {v := alist_to_ns bs,c := nsEmpty},?_,i,j,new_rel_binds k u _ _ br⟩
      simp only [he]
  · rename_i m err g
    cases h
    obtain ⟨k,y,res,d,i,j,q⟩ := evaluate_v_rel.1 _ _ _ _ _ ⟨g,by simpa using ne⟩ _ _ _ ⟨st,fr,no⟩
    cases res <;> try contradiction
    rename_i err'
    exact ⟨k,y,Rerr err',by rw [d],i,j,q⟩

theorem keptD {φ : Type} [Nonempty φ] (u : names) (d : dec)
    (hm : ∀ m ds, d ≠ Dmod m ds) (hl : ∀ ls ds, d ≠ Dlocal ls ds)
    (hr : ¬ can_remove u d) : simD φ u [d] [prune_dec u d] (update_names u d) := by
  cases d
  case Dlet => exact letSimD _ _ _ _
  case Dmod => exact (hm _ _ rfl).elim
  case Dlocal => exact (hl _ _ rfl).elim
  case Dtabbrev => exact (hr True.intro).elim
  case Denv => intro no; exact (no (Or.inl True.intro)).elim
  case Dopen => intro _ op; exact False.elim op.1
  all_goals
    intro _ op s a t r h ne f z b st env
    obtain ⟨_,_,_,er,et,_,_,ex,_⟩ := evalSem.evaluate_decs_def (φ := φ)
    simp only [prune_dec]
  case Dletrec l fs =>
    rw [er] at h
    rw [er,← env.1]
    split at h <;> try (cases h; contradiction)
    rename_i ok
    rw [if_pos ok]
    cases h
    refine ⟨f,z,_,rfl,subId _,st,new_rel_build_rec_env _ _ _ _ _ _ ⟨env,op.1,?_⟩⟩
    simp only [update_names,free_vars_dec,names_set_free_vars.2.2.2]
    intro x hx
    apply Or.inr
    refine ⟨hx.1,?_⟩
    rintro ⟨n,rfl,h⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact hx.2 (List.mem_map.mpr ⟨y,hy,rfl⟩)
  case Dtype =>
    rw [et] at h
    split at h <;> try (cases h; contradiction)
    rename_i ok
    cases h
    rw [et,if_pos ok]
    refine ⟨f,_,_,rfl,subId _,?_,?_⟩
    · exact ⟨st.1,st.2.1,st.2.2.1,st.2.2.2.1,st.2.2.2.2.1,
        congrArg (· + _) st.2.2.2.2.2.1,st.2.2.2.2.2.2⟩
    · exact ⟨by simp [st.2.2.2.2.2.1],mods_rel_refl _,fun x _ => by cases x <;> rfl⟩
  case Dexn =>
    rw [ex] at h; cases h
    rw [ex]
    refine ⟨f,_,_,rfl,subId _,?_,?_⟩
    · exact ⟨st.1,st.2.1,st.2.2.1,st.2.2.2.1,st.2.2.2.2.1,st.2.2.2.2.2.1,
        congrArg (· + 1) st.2.2.2.2.2.2.1,st.2.2.2.2.2.2.2⟩
    · exact ⟨by simp [st.2.2.2.2.2.2.1],mods_rel_refl _,fun x _ => by cases x <;> rfl⟩

theorem joinD {φ : Type} [Nonempty φ] (s : evalSem.state φ) (env : sem_env v) (xs ys : List dec) :
    evalSem.evaluate_decs s env (xs ++ ys) =
      match evalSem.evaluate_decs s env xs with
      | (m,Rval a) =>
        match evalSem.evaluate_decs m (extend_dec_env a env) ys with
        | (t,r) => (t,combine_dec_result a r)
      | (m,Rerr e) => (m,Rerr e) := by
  induction xs generalizing s env with
  | nil =>
    rcases env with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp only [List.nil_append,evalSem.evaluate_decs_def.1,extend_dec_env,nsEmpty,nsAppend]
    generalize evalSem.evaluate_decs _ _ _ = z
    obtain ⟨a,b⟩ := z
    cases b with
    | Rerr => rfl
    | Rval c => rcases c with ⟨⟨_,_⟩,⟨_,_⟩⟩; simp [combine_dec_result,nsAppend]
  | cons x xs ih =>
    rw [List.cons_append,decStep,decStep s env x xs]
    cases evalSem.evaluate_decs s env [x] with
    | mk m r =>
      cases r with
      | Rerr => rfl
      | Rval a =>
        simp only [ih]
        cases evalSem.evaluate_decs m (extend_dec_env a env) xs with
        | mk t q =>
          cases q with
          | Rerr => rfl
          | Rval b =>
            simp only [combine_dec_result,source_dceProof.extend_dec_env_assoc]
            rw [← show extend_dec_env b a = {v := nsAppend b.v a.v,c := nsAppend b.c a.c} from rfl]
            cases evalSem.evaluate_decs t (extend_dec_env (extend_dec_env b a) env) ys with
            | mk z u =>
              cases u with
              | Rerr => rfl
              | Rval c =>
                change (z,Rval (extend_dec_env (extend_dec_env c b) a)) =
                  (z,Rval (extend_dec_env c (extend_dec_env b a)))
                rw [source_dceProof.extend_dec_env_assoc]

theorem seqD {φ : Type} [Nonempty φ] {u d ds xs w ys v}
    (he : dce_decs u ds = (xs,w)) (hf : dce_dec w d = (ys,v))
    (i : simD φ u ds (misc.append xs) w) (j : simD φ w [d] (misc.append ys) v) :
    simD φ u (d::ds) (misc.append ys ++ misc.append xs) v := by
  intro no op s a t r h ne f z b st env
  rw [has_Denv_decs_append] at no
  rw [decStep] at h
  rw [joinD]
  split at h
  · rename_i m c g
    obtain ⟨k,y,q,l,sub,st',rel⟩ := j (fun h => no (.inl h)) ⟨op.1,True.intro⟩
      _ _ _ _ g (by simp) _ _ _ st env
    cases q <;> try contradiction
    rename_i c'
    have en := env_rel_extend_dec_env _ _ _ _ _ _ _
      ⟨show new_rel k _ c c' from rel,env_rel_submap _ _ _ _ _ ⟨env,sub⟩,outsideD (oneD hf) g⟩
    split at h
    rename_i n res e
    have nr : res ≠ Rerr (Rabort Rtype_error) := by intro bad; subst res; cases h; contradiction
    obtain ⟨k',y',q',l',sub',st'',rel'⟩ :=
      i (fun h => no (.inr h)) op.2 _ _ _ _ e nr _ _ _ st' en
    cases h
    refine ⟨k',y',combine_dec_result c' q',by simp only [l,l'],subSeq sub sub',st'',?_⟩
    cases res <;> cases q' <;> try contradiction
    · exact new_rel_extend _ _ _ _ _ _ _ ⟨rel',new_rel_mono _ _ _ _ _ _
        ⟨rel,sub',fun _ h => h⟩,outsideD he e⟩
    · exact rel'
  · rename_i m err g
    cases h
    obtain ⟨k,y,q,l,sub,st',rel⟩ := j (fun h => no (.inl h)) ⟨op.1,True.intro⟩
      _ _ _ _ g ne _ _ _ st env
    cases q <;> try contradiction
    rename_i err'
    exact ⟨k,y,Rerr err',by simp only [l],sub,st',rel⟩

theorem modD {φ : Type} [Nonempty φ] {u m ds xs w}
    (i : simD φ (strip_mod m u) ds xs w)
    {v} (inc : SUBSET (names_set w) (names_set v)) :
    simD φ u [Dmod m ds] [Dmod m xs] v := by
  intro no op s a t r h ne f z b st env
  have em := (evalSem.evaluate_decs_def (φ := φ)).2.2.2.2.2.2.2.2.2.1
  rw [em] at h
  rw [em]
  split at h
  rename_i n res e
  have nr : res ≠ Rerr (Rabort Rtype_error) := by intro bad; subst res; cases h; contradiction
  obtain ⟨k,y,q,l,sub,st',rel⟩ := i (fun h => no (.inl h)) op.1 _ _ _ _ e nr _ _ _ st
    (env_rel_SUBSET _ _ _ _ _ ⟨env,inc⟩)
  rw [l]
  cases h
  cases res <;> cases q <;> try contradiction
  · exact ⟨k,_,_,rfl,sub,st',new_rel_nsLift _ _ _ _ _ _ _ rel⟩
  · exact ⟨k,_,_,rfl,sub,st',rel⟩

theorem localD {φ : Type} [Nonempty φ] {u ls ds xs w ys v}
    (hf : dce_decs w ls = (ys,v))
    (i : simD φ u ds (misc.append xs) w) (j : simD φ w ls (misc.append ys) v) :
    simD φ u [Dlocal ls ds] [Dlocal (misc.append ys) (misc.append xs)] (union_names u v) := by
  intro no op s a t r h ne f z b st env
  have el := (evalSem.evaluate_decs_def (φ := φ)).2.2.2.2.2.2.2.2.2.2
  rw [el] at h
  rw [el]
  have en := env_rel_SUBSET _ _ _ _ _ ⟨env,show SUBSET (names_set v) _ from
    fun x => (IN_names_set_union_names x u v).2⟩
  simp only [open_free_decs,open_free_dec] at op
  split at h
  · rename_i m c g
    obtain ⟨k,y,q,l,sub,st',rel⟩ := j (fun h => no (.inl (.inl h))) op.1.1 _ _ _ _ g
      (by simp) _ _ _ st en
    cases q <;> try contradiction
    rename_i c'
    have en' := env_rel_extend_dec_env _ _ _ _ _ _ _
      ⟨show new_rel k _ c c' from rel,env_rel_submap _ _ _ _ _ ⟨en,sub⟩,outsideD hf g⟩
    obtain ⟨k',y',q',l',sub',st'',rel'⟩ :=
      i (fun h => no (.inl (.inr h))) op.1.2 _ _ _ _ h ne _ _ _ st' en'
    exact ⟨k',y',q',by simp only [l,l'],subSeq sub sub',st'',rel'⟩
  · rename_i m err g
    cases h
    obtain ⟨k,y,q,l,sub,st',rel⟩ := j (fun h => no (.inl (.inl h))) op.1.1
      _ _ _ _ g ne _ _ _ st en
    cases q <;> try contradiction
    rename_i err'
    exact ⟨k,y,Rerr err',by simp only [l],sub,st',rel⟩

theorem shortLocalD {φ : Type} [Nonempty φ] {u ls ds xs w ys v}
    (hf : dce_decs w ls = (ys,v)) (hz : misc.append ys = [])
    (i : simD φ u ds (misc.append xs) w) :
    simD φ u [Dlocal ls ds] (misc.append xs) w := by
  intro no op s a t r h ne f z b st env
  rw [evalSem.evaluate_decs_def.2.2.2.2.2.2.2.2.2.2] at h
  simp only [open_free_decs,open_free_dec] at op
  split at h
  · rename_i m c g
    obtain ⟨q,_,eq,l,k,o⟩ := dce_decs_dropped _ _ _ _ _ _ _ _ ⟨g,by simp,hf,hz⟩
    cases eq
    exact i no op.1.2 _ _ _ _ h ne _ _ _ (state_rel_pure_st _ _ _ _ ⟨st,q⟩)
      (env_rel_extend_unused _ _ _ _ _ ⟨env,l,k,o⟩)
  · rename_i m err g; cases h
    obtain ⟨_,_,eq,_⟩ := dce_decs_dropped _ _ _ _ _ _ _ _ ⟨g,ne,hf,hz⟩
    contradiction

theorem allSimD {φ : Type} [Nonempty φ] :
    (∀ u ds xs w, dce_decs u ds = (xs,w) → simD φ u ds (misc.append xs) w) ∧
    (∀ u d xs w, dce_dec u d = (xs,w) → simD φ u [d] (misc.append xs) w) := by
  apply dce_decs.mutual_induct
  · intro u m ds xs w he zs hz ih
    change misc.append xs = [] at hz
    simp only [dce_dec,he,hz,if_pos]
    rintro _ _ h; cases h
    exact modD (dropSimD he hz) (fun _ h => h)
  · intro u m ds xs w he zs hz ih
    change ¬misc.append xs = [] at hz
    simp only [dce_dec,he,hz]
    rintro _ _ h; cases h
    exact modD (ih _ _ he) (fun x => (IN_names_set_union_names x _ _).2)
  · intro u ls ds xs w he ys v hf zs hz i j
    change misc.append ys = [] at hz
    simp only [dce_dec,he,hf,hz,if_pos]
    rintro _ _ h; cases h
    exact shortLocalD hf hz (i _ _ he)
  · intro u ls ds xs w he ys v hf zs hz i j
    change ¬misc.append ys = [] at hz
    simp only [dce_dec,he,hf,hz]
    rintro _ _ h; cases h
    exact localD hf (i _ _ he) (j _ _ hf)
  · intro u d hm hl hr
    have hd : dce_dec u d = (.Nil,u) := by cases d <;> simp_all [dce_dec]
    rw [hd]; rintro _ _ h; cases h
    exact dropSimD (oneD hd) rfl
  · intro u d hm hl hr
    have hd : dce_dec u d = (.List [prune_dec u d],update_names u d) := by cases d <;> simp_all [dce_dec]
    rw [hd]; rintro _ _ h; cases h
    exact keptD _ _ hm hl hr
  · intro u
    rw [dce_decs]; rintro _ _ h; cases h
    exact dropSimD (show dce_decs u [] = (.Nil,u) by rw [dce_decs]) rfl
  · intro u d ds xs w he ys v hf i j
    simp only [dce_decs,he,hf]
    rintro _ _ h; cases h
    rw [misc.append_SmartAppend]
    exact seqD he hf (i _ _ he) (j _ _ hf)

end Aux.M8PartD
namespace source_dceProof
open HOL ast «namespace» mlstring semanticPrimitives semanticPrimitivesProps source_dce Aux.M8PartD

theorem evaluate_decs_v_rel {φ : Type} [Nonempty φ] :
    ∀ (s1 : evalSem.state φ) env1 ds s1' res1,
        evalSem.evaluate_decs s1 env1 ds = (s1',res1) ∧
        res1 ≠ Rerr (Rabort Rtype_error) →
        ∀ f s2 env2 used ds1 used1,
          dce_decs used ds = (ds1,used1) ∧
          ¬has_Denv_decs (misc.append ds1) ∧ open_free_decs ds ∧
          state_rel f s1 s2 ∧
          env_rel f (names_set used1) env1 env2 →
          ∃ f' s2' res2,
            evalSem.evaluate_decs s2 env2 (misc.append ds1) = (s2',res2) ∧ SUBMAP f f' ∧
            state_rel f' s1' s2' ∧
            result_rel
              (fun new1 new2 =>
                 env_rel f' (names_set used)
                   (extend_dec_env new1 env1) (extend_dec_env new2 env2) ∧
                 new_rel f' (names_set used) new1 new2)
              (v_rel f') res1 res2 := by
  rintro s a ds t r ⟨h,ne⟩ f z b u xs w ⟨hd,no,op,st,env⟩
  obtain ⟨k,y,q,l,sub,st',rel⟩ := allSimD.1 _ _ _ _ hd no op _ _ _ _ h ne _ _ _ st env
  refine ⟨k,y,q,l,sub,st',?_⟩
  cases r <;> cases q <;> try contradiction
  · exact ⟨env_rel_extend_dec_env _ _ _ _ _ _ _
      ⟨rel,env_rel_submap _ _ _ _ _ ⟨env,sub⟩,outsideD hd h⟩,rel⟩
  · exact rel

/- HOL4: env.v = nsEmpty ⇒ env_rel f names env env -/
theorem env_rel_nsEmpty (env : sem_env v) (f : LocMap) (names : set IdN) :
    env.v = nsEmpty → env_rel f names env env := by
  intro h
  refine ⟨rfl,?_⟩
  intro x u
  cases x <;> simp [h,nsEmpty,nsLookup,ALOOKUP]

/- HOL4: evaluate_prog_with_clock s env k prog = (ffi,r1) ∧
  r1 ≠ Rerr (Rabort Rtype_error) ∧
  dce_decs empty_names prog = (res,x') ∧
  ¬has_Denv_decs (append res) ∧ open_free_decs prog ∧
  (∀x. s.eval_state = SOME x ⇒ ∃ev. x = EvalDecs ev) ∧
  env.v = nsEmpty ⇒
  ∃r2. evaluate_prog_with_clock s env k (append res) = (ffi,r2) ∧
       result_rel (λx y. T) (λx y. T) r1 r2 -/
theorem evaluate_prog_with_clock_correct {φ : Type} [Nonempty φ] (s : evalSem.state φ) (env : sem_env v) (prog : List dec)
    (k : Nat) (ffi : ffi.ffi_state φ) (r1 : result (sem_env v) v) (res : misc.app_list dec) (x' : names) :
    evalSem.evaluate_prog_with_clock s env k prog = (ffi,r1) ∧
      r1 ≠ Rerr (Rabort Rtype_error) ∧
      dce_decs empty_names prog = (res,x') ∧
      ¬has_Denv_decs (misc.append res) ∧ open_free_decs prog ∧
      (∀ x, s.eval_state = some x → ∃ ev, x = evalSem.EvalDecs ev) ∧
      env.v = nsEmpty →
      ∃ r2, evalSem.evaluate_prog_with_clock s env k (misc.append res) = (ffi,r2) ∧
           result_rel (fun _ _ => True) (fun _ _ => True) r1 r2 := by
  rintro ⟨he,hr,hd,hn,ho,hs,hv⟩
  generalize hrun : evalSem.evaluate_decs {s with clock := k} env prog = z
  obtain ⟨st,r⟩ := z
  simp only [evalSem.evaluate_prog_with_clock,hrun,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩
  have sr : state_rel FEMPTY {s with clock := k} {s with clock := k} := by
    refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,hs⟩
    · simp [INJ,FDOM,FEMPTY]
    · simp [FLOOKUP,FEMPTY]
  obtain ⟨f',st',r',he',_,hs',rr⟩ :=
    evaluate_decs_v_rel _ _ _ _ _ ⟨hrun,hr⟩ FEMPTY _ _ _ _ _ ⟨hd,hn,ho,sr,env_rel_nsEmpty _ _ _ hv⟩
  refine ⟨r',?_,?_⟩
  · simpa only [evalSem.evaluate_prog_with_clock,he',hs'.2.2.2.2.1] using rfl
  · cases r with
    | Rval a => cases r' <;> simp_all [result_rel]
    | Rerr e =>
      cases r' with
      | Rval a => contradiction
      | Rerr e' => cases e <;> cases e' <;> simp_all [result_rel,exc_rel]

/- HOL4: env.v = nsEmpty ∧
  dce_decs empty_names prog = (res,x) ∧
  ¬has_Denv_decs (append res) ∧ open_free_decs prog ∧
  (∀x. s.eval_state = SOME x ⇒ ∃ev. x = EvalDecs ev) ∧
  ¬semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
    semantics_determ s env (append res) outcome -/
theorem dce_decs_semantics {φ : Type} [Nonempty φ] (s : evalSem.state φ) (env : sem_env v) (prog : List dec)
    (res : misc.app_list dec) (x : names) (outcome : ffi.behaviour) :
    env.v = nsEmpty ∧
      dce_decs empty_names prog = (res,x) ∧
      ¬has_Denv_decs (misc.append res) ∧ open_free_decs prog ∧
      (∀ x, s.eval_state = some x → ∃ ev, x = evalSem.EvalDecs ev) ∧
      ¬evalSem.semantics_determ s env prog ffi.Fail ∧
      evalSem.semantics_determ s env prog outcome →
        evalSem.semantics_determ s env (misc.append res) outcome := by
  rintro ⟨hv,hd,hn,ho,hs,hfail,hout⟩
  have sim k f r (he : evalSem.evaluate_prog_with_clock s env k prog = (f,r))
      (hr : r ≠ Rerr (Rabort Rtype_error)) :=
    evaluate_prog_with_clock_correct s env prog k f r res x ⟨he,hr,hd,hn,ho,hs,hv⟩
  cases outcome with
  | Fail => exact False.elim (hfail hout)
  | Terminate oc io =>
    obtain ⟨k,f,r,he,hr,hi,ht⟩ := hout
    obtain ⟨r',he',rr⟩ := sim k f r he ht
    refine ⟨k,f,r',he',?_,hi,?_⟩
    all_goals
      cases r with
      | Rval a => cases r' <;> simp_all [result_rel]
      | Rerr e =>
        cases r' with
        | Rval a => contradiction
        | Rerr e' =>
          cases e <;> cases e' <;> simp_all [result_rel,exc_rel]
          all_goals subst_vars; assumption
  | Diverge trace =>
    obtain ⟨ht,hl⟩ := hout
    have eq k : evalSem.evaluate_prog_with_clock s env k (misc.append res) =
        evalSem.evaluate_prog_with_clock s env k prog := by
      obtain ⟨f,he⟩ := ht k
      obtain ⟨r',he',rr⟩ := sim k f (Rerr (Rabort Rtimeout_error)) he (by simp)
      have hr' : r' = Rerr (Rabort Rtimeout_error) := by
        simpa [result_rel_Rerr1,exc_rel_type_error1] using rr
      exact (hr' ▸ he').trans he.symm
    refine ⟨?_,?_⟩
    · intro k; rw [eq]; exact ht k
    · simpa only [eq] using hl

/- HOL4: env.v = nsEmpty ∧
  (∀x. s.eval_state = SOME x ⇒ ∃ev. x = EvalDecs ev) ∧
  ¬semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
    semantics_determ s env (source_dce$compile_decs prog) outcome -/
theorem compile_semantics {φ : Type} [Nonempty φ] (s : evalSem.state φ) (env : sem_env v) (prog : List dec) (outcome : ffi.behaviour) :
    env.v = nsEmpty ∧
      (∀ x, s.eval_state = some x → ∃ ev, x = evalSem.EvalDecs ev) ∧
      ¬evalSem.semantics_determ s env prog ffi.Fail ∧
      evalSem.semantics_determ s env prog outcome →
        evalSem.semantics_determ s env (source_dce.compile_decs prog) outcome := by
  rintro ⟨hv,hs,hfail,hsem⟩
  unfold source_dce.compile_decs
  split
  · exact hsem
  · dsimp only
    split
    · exact hsem
    · rename_i ho hn
      generalize hd : dce_decs empty_names prog = z at hn ⊢
      obtain ⟨res,used⟩ := z
      simp only [hd] at hn ⊢
      exact dce_decs_semantics s env prog res used outcome ⟨hv,hd,hn,by simpa using ho,hs,hfail,hsem⟩

end source_dceProof
