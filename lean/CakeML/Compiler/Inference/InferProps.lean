import CakeML.Compiler.Inference.Infer
import CakeML.Semantics.Proofs.TypeSysProps

noncomputable section
open Classical

namespace Aux.M3PartB

theorem mapSelf {α : Type} {f : α → α} {xs : List α} :
    xs.map f = xs ↔ ∀ x ∈ xs, f x = x := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem inferTypeInd (P : infer_t.infer_t → Prop)
    (db : ∀ n, P (.Infer_Tvar_db n)) (uv : ∀ n, P (.Infer_Tuvar n))
    (app : ∀ ts tc, (∀ t ∈ ts, P t) → P (.Infer_Tapp ts tc)) :
    ∀ t, P t
  | .Infer_Tvar_db n => db n
  | .Infer_Tuvar n => uv n
  | .Infer_Tapp ts tc => app ts tc fun t _ => inferTypeInd P db uv app t
termination_by t => sizeOf t
decreasing_by decreasing_tactic

theorem checkMono {k k' : Nat} {s s' : HOL.set Nat} (hk : k ≤ k')
    (hs : HOL.SUBSET s s') (t : infer_t.infer_t) :
    infer.check_t k s t → infer.check_t k' s' t := by
  induction t using inferTypeInd with
  | db n => simpa [infer.check_t] using (fun h : n < k => Nat.lt_of_lt_of_le h hk)
  | uv n => simpa [infer.check_t] using hs n
  | app ts tc ih =>
    simp only [infer.check_t]
    exact fun h x hx => ih x hx (h x hx)

theorem emptyWfs : unify.t_wfs HOL.FEMPTY := by
  intro B ⟨w, hw⟩
  exact ⟨w, hw, fun _ h => False.elim (show False from h)⟩

theorem typeInd (P : typeSystem.t → Prop)
    (var : ∀ n, P (.Tvar n)) (db : ∀ n, P (.Tvar_db n))
    (app : ∀ ts tc, (∀ t ∈ ts, P t) → P (.Tapp ts tc)) :
    ∀ t, P t
  | .Tvar n => var n
  | .Tvar_db n => db n
  | .Tapp ts tc => app ts tc fun t _ => typeInd P var db app t
termination_by t => sizeOf t
decreasing_by decreasing_tactic

theorem freevarsMono {k vs vs'} (h : ∀ v ∈ vs, v ∈ vs') (t : typeSystem.t) :
    typeSystem.check_freevars k vs t → typeSystem.check_freevars k vs' t := by
  induction t using typeInd with
  | var v => simpa [typeSystem.check_freevars, HOL.MEM] using h v
  | db n => simp [typeSystem.check_freevars]
  | app ts tc ih =>
    simp only [typeSystem.check_freevars, Aux.EVERY_iff]
    exact fun ht x hx => ih x hx (ht x hx)

theorem substListMap (s ts) :
    infer.infer_deBruijn_subst_list s ts = ts.map (infer.infer_deBruijn_subst s) := by
  induction ts with
  | nil => simp [infer.infer_deBruijn_subst_list]
  | cons t ts ih => simp [infer.infer_deBruijn_subst_list, ih]

theorem typeSubstListMap (s ts) :
    infer.infer_type_subst_list s ts = ts.map (infer.infer_type_subst s) := by
  induction ts with
  | nil => simp [infer.infer_type_subst_list]
  | cons t ts ih => simp [infer.infer_type_subst_list, ih]

theorem map2Every {α β γ : Type} (f : α → β → γ) (P : γ → Prop) (xs : List α) (ys : List β)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, P (f x y)) : HOL.EVERY P (HOL.MAP2 f xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> trivial
  | cons x xs ih =>
    cases ys with
    | nil => trivial
    | cons y ys => exact ⟨h _ (by simp) _ (by simp),ih ys (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))⟩


theorem openComponents {path ienv op} (h : infer.open_ienv path ienv = some op) :
    «namespace».nsOpen path ienv.inf_v = some op.inf_v ∧
    «namespace».nsOpen path ienv.inf_c = some op.inf_c ∧
    «namespace».nsOpen path ienv.inf_t = some op.inf_t := by
  cases hv : «namespace».nsOpen path ienv.inf_v <;>
    cases hc : «namespace».nsOpen path ienv.inf_c <;>
    cases ht : «namespace».nsOpen path ienv.inf_t <;>
    simp [infer.open_ienv, hv, hc, ht] at h
  subst op
  exact ⟨rfl, rfl, rfl⟩

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

/- HOL4: ienv_ok uvars ienv ⇔
    ienv_val_ok uvars ienv.inf_v ∧
    tenv_ctor_ok ienv.inf_c ∧
    tenv_abbrev_ok ienv.inf_t -/
def ienv_ok (uvars : set Nat) (ienv : inf_env) : Prop :=
  ienv_val_ok uvars ienv.inf_v ∧ tenv_ctor_ok ienv.inf_c ∧ tenv_abbrev_ok ienv.inf_t

/- HOL4: (infer_subst_var s (Infer_Tuvar n) =
  case FLOOKUP s n of
    | NONE => Infer_Tuvar n
    | SOME tv => Infer_Tvar_db tv) ∧
(infer_subst_var s t = t) -/
def infer_subst_var (s : fmap Nat Nat) : infer_t → infer_t
  | .Infer_Tuvar n => match FLOOKUP s n with
    | none => .Infer_Tuvar n
    | some tv => .Infer_Tvar_db tv
  | t => t

/- HOL4: (ts_tid_rename f (Tapp ts tn) = Tapp (MAP (ts_tid_rename f) ts) (f tn)) ∧
  (ts_tid_rename f t = t) -/
def ts_tid_rename (f : type_ident → type_ident) : t → t
  | .Tapp ts tn => .Tapp (ts.map (ts_tid_rename f)) (f tn)
  | ty => ty

/- HOL4: (set_tids (Tapp ts tn) = tn INSERT (BIGUNION (set (MAP set_tids ts)))) ∧
  (set_tids _ = {}) -/
def set_tids : t → set type_ident
  | .Tapp ts tn => INSERT tn (BIGUNION (LIST_TO_SET (ts.map set_tids)))
  | _ => EMPTY

/- HOL4: set_tids_subset tids t <=> set_tids t ⊆ tids -/
def set_tids_subset (tids : set type_ident) (ty : t) := SUBSET (set_tids ty) tids

/- HOL4: (unconvert_t (Tvar_db n) = Infer_Tvar_db n) ∧
(unconvert_t (Tapp ts tc) = Infer_Tapp (MAP unconvert_t ts) tc) ∧
(unconvert_t (Tvar v) = Infer_Tuvar ARB) -/
def unconvert_t : t → infer_t
  | .Tvar_db n => .Infer_Tvar_db n
  | .Tapp ts tc => .Infer_Tapp (ts.map unconvert_t) tc
  | .Tvar _ => .Infer_Tuvar ARB

/- HOL4: (inf_set_tids (Infer_Tapp ts tn) = tn INSERT (BIGUNION (set (MAP inf_set_tids ts)))) ∧
  (inf_set_tids _ = {}) -/
def inf_set_tids : infer_t → set type_ident
  | .Infer_Tapp ts tn => INSERT tn (BIGUNION (LIST_TO_SET (ts.map inf_set_tids)))
  | _ => EMPTY

/- HOL4: inf_set_tids_subset tids t <=> inf_set_tids t ⊆ tids -/
def inf_set_tids_subset (tids : set type_ident) (ty : infer_t) := SUBSET (inf_set_tids ty) tids

/- HOL4: inf_set_tids_ienv tids (ienv:inf_env) ⇔
  nsAll (λi (ls,t). inf_set_tids_subset tids (unconvert_t t)) ienv.inf_t ∧
  nsAll (λi (ls,ts,tid). EVERY (λt. inf_set_tids_subset tids (unconvert_t t)) ts ∧ tid ∈ tids) ienv.inf_c ∧
  nsAll (λi (n,t). inf_set_tids_subset tids t) ienv.inf_v -/
def inf_set_tids_ienv (tids : set type_ident) (ienv : inf_env) : Prop :=
  nsAll (fun _ (_, t) => inf_set_tids_subset tids (unconvert_t t)) ienv.inf_t ∧
  nsAll (fun _ (_, ts, tid) => EVERY (fun t => inf_set_tids_subset tids (unconvert_t t)) ts ∧ tids tid) ienv.inf_c ∧
  nsAll (fun _ (_, t) => inf_set_tids_subset tids t) ienv.inf_v

/- HOL4: inf_set_tids_subst tids subst ⇔
  !t. t ∈ FRANGE subst ⇒ inf_set_tids_subset tids t -/
def inf_set_tids_subst {α : Type} (tids : set type_ident) (s : fmap α infer_t) : Prop :=
  ∀ t, FRANGE s t → inf_set_tids_subset tids t

/- HOL4: prim_tids contain tids ⇔
    EVERY (\x. x ∈ tids ⇔ contain) (Tlist_num::Tbool_num::prim_type_nums) -/
def prim_tids (contain : Prop) (tids : set type_ident) : Prop :=
  EVERY (fun x => tids x ↔ contain) (Tlist_num :: Tbool_num :: prim_type_nums)

/- HOL4: remap_tenv f tenv =
  <|
    t := nsMap (λ(ls,t). (ls, ts_tid_rename f t)) tenv.t;
    c := nsMap (λ(ls,ts,tid). (ls, MAP (ts_tid_rename f) ts, f tid)) tenv.c;
    v := nsMap (λ(n,t). (n,ts_tid_rename f t)) tenv.v
   |> -/
def remap_tenv (f : type_ident → type_ident) (tenv : type_env) : type_env :=
  { t := nsMap (fun (ls, t) => (ls, ts_tid_rename f t)) tenv.t
    c := nsMap (fun (ls, ts, tid) => (ls, ts.map (ts_tid_rename f), f tid)) tenv.c
    v := nsMap (fun (n, t) => (n, ts_tid_rename f t)) tenv.v }

/- HOL4: hide x = x -/
def hide (x : α) := x

/- HOL4: (ienv with inf_v := ienv.inf_v) = ienv ∧
   (ienv with inf_c := ienv.inf_c) = ienv ∧
   (ienv with inf_t := ienv.inf_t) = ienv -/
theorem ienv_unchanged :
    ∀ (ienv : infer.inf_env), { ienv with inf_v := ienv.inf_v } = ienv ∧ { ienv with inf_c := ienv.inf_c } = ienv
    ∧ { ienv with inf_t := ienv.inf_t } = ienv := by
  intro e
  exact ⟨rfl, rfl, rfl⟩

/- HOL4: !ienv.
    extend_dec_ienv ienv <| inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsEmpty |> = ienv ∧
    extend_dec_ienv <| inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsEmpty |> ienv = ienv -/
theorem extend_dec_ienv_empty :
    ∀ ienv, infer.extend_dec_ienv ienv ({ inf_v := «namespace».nsEmpty, inf_c := «namespace».nsEmpty, inf_t := «namespace».nsEmpty } : infer.inf_env) = ienv
    ∧ infer.extend_dec_ienv ({ inf_v := «namespace».nsEmpty, inf_c := «namespace».nsEmpty, inf_t := «namespace».nsEmpty } : infer.inf_env) ienv = ienv := by
  rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  simp [extend_dec_ienv, nsAppend, nsEmpty]

/- HOL4: !(n:num) t. infer_deBruijn_inc 0 t = t -/
theorem infer_deBruijn_inc0 :
    ∀ (n : Nat) t, infer.infer_deBruijn_inc 0 t = t := by
  intro _ t
  induction t using Aux.M3PartB.inferTypeInd <;> simp_all [infer_deBruijn_inc, Aux.M3PartB.mapSelf]

/- HOL4: infer_deBruijn_inc 0 = (\x.x) -/
theorem infer_deBruijn_inc0_id :
    infer.infer_deBruijn_inc 0 = (fun x => x) := by
  funext t
  exact infer_deBruijn_inc0 0 t

/- HOL4: !tvs t. t_vars (infer_deBruijn_inc tvs t) = t_vars t -/
theorem t_vars_inc :
    ∀ tvs t, unify.t_vars (infer.infer_deBruijn_inc tvs t) = unify.t_vars t := by
  intro tvs t
  induction t using Aux.M3PartB.inferTypeInd <;> simp_all [infer_deBruijn_inc, unify.t_vars_eqn.1, unify.t_vars_eqn.2.1, unify.t_vars_eqn.2.2, MAP, List.map_map, Function.comp_def, List.map_congr_left]

/- HOL4: !tvs s. t_wfs s ⇒ t_wfs (infer_deBruijn_inc tvs o_f s) -/
theorem inc_wfs :
    ∀ tvs s, unify.t_wfs s → unify.t_wfs (HOL.o_f (infer.infer_deBruijn_inc tvs) s) := by
  intro n s hw
  rw [unify.t_wfs_eqn] at hw ⊢
  have he : unify.t_vR (o_f (infer_deBruijn_inc n) s) = unify.t_vR s := by
    funext y x
    apply propext
    rw [unify.t_vR_eqn, unify.t_vR_eqn]
    cases h : s.look x <;> simp [FLOOKUP, o_f, h, t_vars_inc]
  exact he ▸ hw

/- HOL4: !s tvs n.
  t_wfs s
  ⇒
  t_vwalk (infer_deBruijn_inc tvs o_f s) n = infer_deBruijn_inc tvs (t_vwalk s n) -/
theorem vwalk_inc :
    ∀ s tvs n, unify.t_wfs s
    → unify.t_vwalk (HOL.o_f (infer.infer_deBruijn_inc tvs) s) n = infer.infer_deBruijn_inc tvs (unify.t_vwalk s n) := by
  intro s k n hw
  induction n using unify.t_vwalk_ind s hw with
  | _ n ih =>
    rw [unify.t_vwalk_eqn _ (inc_wfs k s hw), unify.t_vwalk_eqn s hw]
    cases he : s.look n with
    | none => simp [FLOOKUP,o_f,he,infer_deBruijn_inc]
    | some t =>
      cases t <;> simp [FLOOKUP,o_f,he,infer_deBruijn_inc]
      exact ih _ _ ⟨he,rfl⟩

/- HOL4: !s tvs t.
  t_wfs s
  ⇒
  t_walk (infer_deBruijn_inc tvs o_f s) (infer_deBruijn_inc tvs t) = infer_deBruijn_inc tvs (t_walk s t) -/
theorem walk_inc :
    ∀ s tvs t, unify.t_wfs s
    → unify.t_walk (HOL.o_f (infer.infer_deBruijn_inc tvs) s) (infer.infer_deBruijn_inc tvs t) = infer.infer_deBruijn_inc tvs (unify.t_walk s t) := by
  intro s n t h
  cases t <;> simp [infer_deBruijn_inc, unify.t_walk_eqn.1, unify.t_walk_eqn.2.1, unify.t_walk_eqn.2.2, vwalk_inc _ _ _ h]

/- HOL4: !tvs s t.
  t_wfs s ⇒
  (t_walkstar (infer_deBruijn_inc tvs o_f s) (infer_deBruijn_inc tvs t) =
   infer_deBruijn_inc tvs (t_walkstar s t)) -/
theorem walkstar_inc :
    ∀ tvs s t, unify.t_wfs s
    → unify.t_walkstar (HOL.o_f (infer.infer_deBruijn_inc tvs) s) (infer.infer_deBruijn_inc tvs t) = infer.infer_deBruijn_inc tvs (unify.t_walkstar s t) := by
  intro k s t hw
  induction t using unify.t_walkstar_ind s hw with
  | _ t ih =>
    rw [unify.t_walkstar_eqn _ (inc_wfs k s hw), unify.t_walkstar_eqn s hw, walk_inc _ _ _ hw]
    cases he : unify.t_walk s t <;> simp [infer_deBruijn_inc,MAP,List.map_map,Function.comp_def]
    intro x hx
    exact ih _ _ x ⟨he,hx⟩

/- HOL4: !tvs s n.
  t_wfs s ⇒
  (t_walkstar (infer_deBruijn_inc tvs o_f s) (Infer_Tuvar n) =
   infer_deBruijn_inc tvs (t_walkstar s (Infer_Tuvar n))) -/
theorem walkstar_inc2 :
    ∀ tvs s n, unify.t_wfs s
    → unify.t_walkstar (HOL.o_f (infer.infer_deBruijn_inc tvs) s) (infer_t.Infer_Tuvar n) = infer.infer_deBruijn_inc tvs (unify.t_walkstar s (infer_t.Infer_Tuvar n)) := by
  intro tvs s n h
  simpa only [infer_deBruijn_inc] using walkstar_inc tvs s (.Infer_Tuvar n) h

/- HOL4: (!t tvs s uvar.
  t_wfs s ⇒
  (t_walkstar s (infer_type_subst (ZIP (tvs, MAP (λn. Infer_Tuvar (uvar + n)) (COUNT_LIST (LENGTH tvs)))) t)
   =
   infer_type_subst (ZIP (tvs, MAP (λn. t_walkstar s (Infer_Tuvar (uvar + n))) (COUNT_LIST (LENGTH tvs)))) t)) ∧
 (!ts tvs s uvar.
  t_wfs s ⇒
  (MAP (t_walkstar s) (MAP (infer_type_subst (ZIP (tvs, MAP (λn. Infer_Tuvar (uvar + n)) (COUNT_LIST (LENGTH tvs))))) ts)
   =
   MAP (infer_type_subst (ZIP (tvs, MAP (λn. t_walkstar s (Infer_Tuvar (uvar + n))) (COUNT_LIST (LENGTH tvs))))) ts)) -/
theorem subst_infer_subst_swap :
    (∀ t tvs s uvar, unify.t_wfs s
    → unify.t_walkstar s (infer.infer_type_subst (HOL.ZIP (tvs, HOL.MAP (fun n => infer_t.Infer_Tuvar (uvar + n)) (HOL.COUNT_LIST (HOL.LENGTH tvs)))) t) = infer.infer_type_subst (HOL.ZIP (tvs, HOL.MAP (fun n => unify.t_walkstar s (infer_t.Infer_Tuvar (uvar + n))) (HOL.COUNT_LIST (HOL.LENGTH tvs)))) t)
    ∧ (∀ ts tvs s uvar, unify.t_wfs s
    → HOL.MAP (unify.t_walkstar s) (HOL.MAP (infer.infer_type_subst (HOL.ZIP (tvs, HOL.MAP (fun n => infer_t.Infer_Tuvar (uvar + n)) (HOL.COUNT_LIST (HOL.LENGTH tvs))))) ts) = HOL.MAP (infer.infer_type_subst (HOL.ZIP (tvs, HOL.MAP (fun n => unify.t_walkstar s (infer_t.Infer_Tuvar (uvar + n))) (HOL.COUNT_LIST (HOL.LENGTH tvs))))) ts) := by
  have lookupMap {α β γ : Type} (xs : List α) (ys : List β) (g : β → γ) (x : α) :
      ALOOKUP (xs.zip (ys.map g)) x = (ALOOKUP (xs.zip ys) x).map g := by
    induction xs generalizing ys with
    | nil => simp [ALOOKUP]
    | cons a as ih =>
      cases ys with
      | nil => simp [ALOOKUP]
      | cons b bs => simp only [List.map_cons,List.zip_cons_cons,Aux.ALOOKUP_cons]; split <;> simp [ih]
  have H (t) (tvs : List ast.tvarN) (s uvar) (hw : unify.t_wfs s) :
      unify.t_walkstar s (infer_type_subst (tvs.zip ((List.range tvs.length).map (fun n => Infer_Tuvar (uvar+n)))) t) =
        infer_type_subst (tvs.zip ((List.range tvs.length).map (fun n => unify.t_walkstar s (Infer_Tuvar (uvar+n))))) t := by
    induction t using Aux.M3PartB.typeInd with
    | var x =>
      simp only [infer_type_subst]
      simp only [lookupMap]
      cases ALOOKUP (tvs.zip (List.range tvs.length)) x <;> simp [(unify.t_walkstar_eqn1 s 0 [] 0 hw).1]
    | db n => exact (unify.t_walkstar_eqn1 s n [] 0 hw).1
    | app ts tc ih =>
      simp only [infer_type_subst,Aux.M3PartB.typeSubstListMap,(unify.t_walkstar_eqn1 s 0 _ tc hw).2,
        MAP,List.map_map,infer_t.infer_t.Infer_Tapp.injEq,and_true]
      exact List.map_congr_left fun t ht => ih t ht
  constructor
  · simpa only [Aux.ZIP_eq,MAP,Aux.COUNT_LIST_eq,LENGTH] using H
  · intro ts tvs s uvar hw
    simp only [Aux.ZIP_eq,MAP,Aux.COUNT_LIST_eq,LENGTH,List.map_map]
    exact List.map_congr_left fun t _ => H t tvs s uvar hw

/- HOL4: (!t. infer_subst FEMPTY t = t) ∧
 (!ts. MAP (infer_subst FEMPTY) ts = ts) -/
theorem infer_subst_FEMPTY :
    (∀ t, infer.infer_subst HOL.FEMPTY t = t) ∧ (∀ ts, HOL.MAP (infer.infer_subst HOL.FEMPTY) ts = ts) := by
  have h (t) : infer_subst FEMPTY t = t := by
    induction t using Aux.M3PartB.inferTypeInd <;> simp_all [infer_subst, FLOOKUP, FEMPTY, Aux.M3PartB.mapSelf]
  exact ⟨h,fun _ => Aux.M3PartB.mapSelf.mpr fun x _ => h x⟩

/- HOL4: (!t s1 s2 m.
    s1 SUBMAP s2 ∧
    {uv | uv ∈ t_vars t ∧ m ≤ uv} ⊆ FDOM s1 ∧
    (!uv. uv ∈ FDOM s2 DIFF FDOM s1 ⇒ m ≤ uv)
    ⇒
    (infer_subst s1 t = infer_subst s2 t)) ∧
 (!ts s1 s2 m.
    s1 SUBMAP s2 ∧
    {uv | ?s. uv ∈ s ∧ MEM s (MAP t_vars ts) ∧ m ≤ uv} ⊆ FDOM s1 ∧
    (!uv. uv ∈ FDOM s2 DIFF FDOM s1 ⇒ m ≤ uv)
    ⇒
    (MAP (infer_subst s1) ts = MAP (infer_subst s2) ts)) -/
theorem infer_subst_submap :
    (∀ t s1 s2 m, HOL.SUBMAP s1 s2
    ∧ HOL.SUBSET (HOL.equiv_class (fun (m n : Nat) => m ≤ n) (unify.t_vars t) m) (HOL.FDOM s1)
    ∧ (∀ uv, HOL.DIFF (HOL.FDOM s2) (HOL.FDOM s1) uv → m ≤ uv) → infer.infer_subst s1 t = infer.infer_subst s2 t)
    ∧ (∀ ts s1 s2 m, HOL.SUBMAP s1 s2 ∧ HOL.SUBSET (fun uv => ∃ s, s uv ∧ HOL.MEM s (HOL.MAP unify.t_vars ts)
    ∧ m ≤ uv) (HOL.FDOM s1) ∧ (∀ uv, HOL.DIFF (HOL.FDOM s2) (HOL.FDOM s1) uv → m ≤ uv)
    → HOL.MAP (infer.infer_subst s1) ts = HOL.MAP (infer.infer_subst s2) ts) := by
  have H (t s1 s2 m) (hs : SUBMAP s1 s2) (hc : ∀ x, unify.t_vars t x → m ≤ x → FDOM s1 x)
      (hd : ∀ uv, DIFF (FDOM s2) (FDOM s1) uv → m ≤ uv) : infer_subst s1 t = infer_subst s2 t := by
    induction t using Aux.M3PartB.inferTypeInd with
    | db => simp [infer_subst]
    | uv n =>
      have hv : unify.t_vars (Infer_Tuvar n) n := by simp [unify.t_vars_eqn.2.2,LIST_TO_SET]
      have hl : s1.look n = s2.look n := by
        cases h1 : s1.look n with
        | some a =>
          obtain ⟨hh,he⟩ := hs n ((Aux.FDOM_iff ..).mpr ⟨a,h1⟩)
          obtain ⟨b,h2⟩ := (Aux.FDOM_iff ..).mp hh
          rw [Aux.FAPPLY_of_look _ _ _ h1,Aux.FAPPLY_of_look _ _ _ h2] at he
          simp [h2,he]
        | none =>
          cases h2 : s2.look n with
          | none => rfl
          | some b =>
            have hnot : ¬FDOM s1 n := by simp [FDOM,h1]
            exact False.elim (hnot (hc n hv (hd n ⟨(Aux.FDOM_iff ..).mpr ⟨_,h2⟩,hnot⟩)))
      simp [infer_subst,FLOOKUP,hl]
    | app ts tc ih =>
      simp only [infer_subst,infer_t.infer_t.Infer_Tapp.injEq,and_true]
      apply List.map_congr_left
      intro t ht
      apply ih t ht
      intro x hx
      exact hc x (by rw [unify.t_vars_eqn.2.1]; exact ⟨_,List.mem_map.mpr ⟨_,ht,rfl⟩,hx⟩)
  constructor
  · rintro t s1 s2 m ⟨hs,hc,hd⟩
    exact H t s1 s2 m hs (fun x hx hm => hc x ⟨hx,hm⟩) hd
  · rintro ts s1 s2 m ⟨hs,hc,hd⟩
    apply List.map_congr_left
    intro t ht
    exact H t s1 s2 m hs (fun x hx hm => hc x ⟨_,hx,List.mem_map.mpr ⟨_,ht,rfl⟩,hm⟩) hd

/- HOL4: ∀a b c d e f g.
  generalise_list a b c d = (e,f,g) ⇒ LENGTH g = LENGTH d -/
theorem generalise_list_length :
    ∀ a b c d e f g, infer.generalise_list a b c d = (e, f, g) → HOL.LENGTH g = HOL.LENGTH d := by
  intro a b c d
  induction d generalizing b c with
  | nil => simp [generalise_list, LENGTH]
  | cons t ts ih =>
    intro e f g h
    rw [generalise_list] at h
    rcases h₁ : generalise a b c t with ⟨k, s, t'⟩
    rcases h₂ : generalise_list a (k + b) s ts with ⟨k', s', ts'⟩
    simp [h₁, h₂] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simpa [LENGTH] using ih _ _ _ _ _ h₂

/- HOL4: (!m n s t tvs s' t'.
  (generalise m n s t = (tvs, s', t'))
  ⇒
  (s SUBMAP s') ∧
  (FDOM s' = FDOM s ∪ { uv | uv ∈ t_vars t ∧ m ≤ uv }) ∧
  (!uv. uv ∈ FDOM s' DIFF FDOM s ⇒ ∃tv. (FAPPLY s' uv = tv) ∧ n ≤ tv ∧ tv < tvs + n) ∧
  (!uv. uv ∈ t_vars t' ⇒ uv < m) ∧
  (infer_subst s' t = infer_subst s t')) ∧
 (!m n s ts tvs s' ts'.
  (generalise_list m n s ts = (tvs, s', ts'))
  ⇒
  (s SUBMAP s') ∧
  (FDOM s' = FDOM s ∪ { uv | uv ∈ BIGUNION (set (MAP t_vars ts)) ∧ m ≤ uv }) ∧
  (!uv. uv ∈ FDOM s' DIFF FDOM s ⇒ ∃tv. (FAPPLY s' uv = tv) ∧ n ≤ tv ∧ tv < tvs + n) ∧
  (!uv. uv ∈  BIGUNION (set (MAP t_vars ts')) ⇒ uv < m) ∧
  (MAP (infer_subst s') ts = MAP (infer_subst s) ts')) -/
theorem generalise_subst :
    (∀ m n s t tvs s' t', infer.generalise m n s t = (tvs, s', t') → HOL.SUBMAP s s'
    ∧ HOL.FDOM s' = HOL.UNION (HOL.FDOM s) (HOL.equiv_class (fun (m n : Nat) => m ≤ n) (unify.t_vars t) m)
    ∧ (∀ uv, HOL.DIFF (HOL.FDOM s') (HOL.FDOM s) uv → (∃ tv, HOL.FAPPLY s' uv = tv ∧ n ≤ tv ∧ tv < tvs + n))
    ∧ (∀ uv, unify.t_vars t' uv → uv < m) ∧ infer.infer_subst s' t = infer.infer_subst s t')
    ∧ (∀ m n s ts tvs s' ts', infer.generalise_list m n s ts = (tvs, s', ts') → HOL.SUBMAP s s'
    ∧ HOL.FDOM s' = HOL.UNION (HOL.FDOM s) (HOL.equiv_class (fun (m n : Nat) => m ≤ n) (HOL.BIGUNION (HOL.LIST_TO_SET (HOL.MAP unify.t_vars ts))) m)
    ∧ (∀ uv, HOL.DIFF (HOL.FDOM s') (HOL.FDOM s) uv → (∃ tv, HOL.FAPPLY s' uv = tv ∧ n ≤ tv ∧ tv < tvs + n))
    ∧ (∀ uv, HOL.BIGUNION (HOL.LIST_TO_SET (HOL.MAP unify.t_vars ts')) uv → uv < m)
    ∧ HOL.MAP (infer.infer_subst s') ts = HOL.MAP (infer.infer_subst s) ts') := by
  let V (ts : List infer_t) := BIGUNION (LIST_TO_SET (MAP unify.t_vars ts))
  let F (m n : Nat) (s : fmap Nat Nat) (a : Nat) (u : fmap Nat Nat) (vs ws : set Nat) :=
    SUBMAP s u ∧ FDOM u = UNION (FDOM s) (equiv_class (fun (l r : Nat) => l ≤ r) vs m) ∧
    (∀ x, DIFF (FDOM u) (FDOM s) x → ∃ k, FAPPLY u x = k ∧ n ≤ k ∧ k < a+n) ∧ ∀ x, ws x → x < m
  have vnil : V [] = EMPTY := by funext x; simp [V,BIGUNION,LIST_TO_SET,MAP,EMPTY]
  have vcons (t ts x) : V (t::ts) x ↔ unify.t_vars t x ∨ V ts x := by
    simp [V,BIGUNION,LIST_TO_SET,MAP]
  have H (m) :
      (∀ n s t a u v, generalise m n s t = (a,u,v) →
        F m n s a u (unify.t_vars t) (unify.t_vars v) ∧ infer_subst u t = infer_subst s v) ∧
      (∀ n s ts a u vs, generalise_list m n s ts = (a,u,vs) →
        F m n s a u (V ts) (V vs) ∧ MAP (infer_subst u) ts = MAP (infer_subst s) vs) := by
    apply generalise.mutual_induct m
      (fun n s t => ∀ a u v, generalise m n s t = (a,u,v) →
        F m n s a u (unify.t_vars t) (unify.t_vars v) ∧ infer_subst u t = infer_subst s v)
      (fun n s ts => ∀ a u vs, generalise_list m n s ts = (a,u,vs) →
        F m n s a u (V ts) (V vs) ∧ MAP (infer_subst u) ts = MAP (infer_subst s) vs)
    case case1 =>
      intro n s ts tc k u vs h ih a w v hg
      rw [generalise,h] at hg
      simp only [Prod.mk.injEq] at hg
      obtain ⟨rfl,rfl,rfl⟩ := hg
      obtain ⟨hf,he⟩ := ih _ _ _ h
      exact ⟨by simpa only [unify.t_vars_eqn.2.1] using hf,by simpa [infer_subst,MAP] using congrArg (fun ts => Infer_Tapp ts tc) he⟩
    case case7 =>
      intro n s t ts a u v ha b w vs hb it il k z out h
      rw [generalise_list] at h
      simp only [ha,hb,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      obtain ⟨⟨hsub₁,hd₁,hb₁,hv₁⟩,he₁⟩ := it _ _ _ ha
      obtain ⟨⟨hsub₂,hd₂,hb₂,hv₂⟩,he₂⟩ := il _ _ _ hb
      have new₁ x (hx : DIFF (FDOM u) (FDOM s) x) : m ≤ x := by
        obtain ⟨h1,h2⟩ := hx; rw [hd₁] at h1; exact (h1.resolve_left h2).2
      have new₂ x (hx : DIFF (FDOM w) (FDOM u) x) : m ≤ x := by
        obtain ⟨h1,h2⟩ := hx; rw [hd₂] at h1; exact (h1.resolve_left h2).2
      refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
      · intro x hx
        have h1 := hsub₁ x hx
        have h2 := hsub₂ x h1.1
        exact ⟨h2.1,h1.2.trans h2.2⟩
      · funext x; apply propext
        simp only [hd₂,hd₁,UNION,equiv_class,vcons]
        grind only
      · rintro x ⟨hw,hs⟩
        by_cases hu : FDOM u x
        · obtain ⟨j,hj,hlo,hhi⟩ := hb₁ x ⟨hu,hs⟩
          exact ⟨j,(hsub₂ x hu).2.symm.trans hj,hlo,by omega⟩
        · obtain ⟨j,hj,hlo,hhi⟩ := hb₂ x ⟨hw,hu⟩
          exact ⟨j,hj,by omega,by omega⟩
      · intro x hx
        exact ((vcons _ _ x).mp hx).elim (hv₁ x) (hv₂ x)
      · have head := infer_subst_submap.1 t u w m ⟨hsub₂,fun x hx => by rw [hd₁]; exact Or.inr hx,new₂⟩
        have tail := infer_subst_submap.2 vs s u m ⟨hsub₁,by
          rintro x ⟨vs',hx,hm,hle⟩
          have hh := hv₂ x ⟨vs',hm,hx⟩
          omega,new₁⟩
        simp only [MAP,List.map_cons,List.cons.injEq] at *
        exact ⟨head.symm.trans he₁,he₂.trans tail.symm⟩
    all_goals intros
    all_goals rename_i hg
    all_goals first | rw [generalise] at hg | rw [generalise_list] at hg
    all_goals simp_all only [if_true,if_false,Prod.mk.injEq]
    all_goals obtain ⟨rfl,rfl,rfl⟩ := hg
    all_goals simp only [F] at *
    all_goals repeat' apply And.intro
    all_goals try (funext x; apply propext)
    all_goals try simp_all [unify.t_vars_eqn.1,unify.t_vars_eqn.2.2,infer_subst,LIST_TO_SET,vnil,EMPTY,DIFF,UNION,equiv_class,SUBMAP,FDOM,FAPPLY,FLOOKUP,Aux.look_FUPDATE,MAP]
    all_goals first | (funext x; apply propext; grind) | grind
  constructor
  · intro m n s t a u v h
    obtain ⟨⟨hs,hd,hk,hv⟩,he⟩ := (H m).1 _ _ _ _ _ _ h
    exact ⟨hs,hd,hk,hv,he⟩
  · intro m n s ts a u vs h
    obtain ⟨⟨hs,hd,hk,hv⟩,he⟩ := (H m).2 _ _ _ _ _ _ h
    exact ⟨hs,hd,hk,hv,he⟩

/- HOL4: !n ts tvs s ts'.
  (generalise_list 0 n FEMPTY ts = (tvs, s, ts'))
  ⇒
  (FDOM s = { uv | uv ∈ BIGUNION (set (MAP t_vars ts)) }) ∧
  (!uv. uv ∈ FDOM s ⇒ ∃tv. (FAPPLY s uv = tv) ∧ tv < tvs + n) ∧
  (BIGUNION (set (MAP t_vars ts')) = {}) ∧
  (ts' = MAP (infer_subst s) ts) -/
theorem generalise_subst_empty :
    ∀ n ts tvs s ts', infer.generalise_list 0 n HOL.FEMPTY ts = (tvs, s, ts')
    → HOL.FDOM s = (fun uv => HOL.BIGUNION (HOL.LIST_TO_SET (HOL.MAP unify.t_vars ts)) uv) ∧ (∀ uv, HOL.FDOM s uv
    → (∃ tv, HOL.FAPPLY s uv = tv ∧ tv < tvs + n))
    ∧ HOL.BIGUNION (HOL.LIST_TO_SET (HOL.MAP unify.t_vars ts')) = HOL.EMPTY ∧ ts' = HOL.MAP (infer.infer_subst s) ts := by
  intro n ts k s us h
  obtain ⟨_,hd,hv,hn,he⟩ := generalise_subst.2 0 n FEMPTY ts k s us h
  refine ⟨?_,?_,?_,?_⟩
  · rw [hd]; funext x; simp [UNION,FDOM,FEMPTY,equiv_class]
  · intro x hx; obtain ⟨y,hy,_,hlt⟩ := hv x ⟨hx,by simp [FDOM,FEMPTY]⟩; exact ⟨y,hy,hlt⟩
  · funext x; apply propext; exact ⟨fun hx => Nat.not_lt_zero _ (hn x hx),False.elim⟩
  · simpa only [infer_subst_FEMPTY.2] using he.symm

/- HOL4: (!st. (st with next_uvar := st.next_uvar) = st) ∧
 (!st. (st with subst := st.subst) = st) ∧
 (!st s. (st with subst := s).subst = s) ∧
 (!st s. (st with subst := s).next_uvar = st.next_uvar) ∧
 (!st uv. (st with next_uvar := uv).next_uvar = uv) ∧
 (!st uv. (st with next_uvar := uv).subst = st.subst) -/
theorem infer_st_rewrs :
    (∀ (st : infer.infer_st), { st with next_uvar := st.next_uvar } = st)
    ∧ (∀ (st : infer.infer_st), { st with subst := st.subst } = st)
    ∧ (∀ (st : infer.infer_st) s, { st with subst := s }.subst = s)
    ∧ (∀ (st : infer.infer_st) s, { st with subst := s }.next_uvar = st.next_uvar)
    ∧ (∀ (st : infer.infer_st) uv, { st with next_uvar := uv }.next_uvar = uv)
    ∧ (∀ (st : infer.infer_st) uv, { st with next_uvar := uv }.subst = st.subst) := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/- HOL4: !v st v' st'.
  (st_ex_return v st = (M_success v', st')) =
  ((v = v') ∧ (st = st')) -/
theorem st_ex_return_success {α β ε : Type} :
    ∀ v st v' st', ((@ml_monadBase.st_ex_return α β ε) v st = (ml_monadBase.M_success v', st')) = (v = v' ∧ st = st') := by
  intros
  simp [ml_monadBase.st_ex_return]

/- HOL4: !f g st st' v.
 (st_ex_bind f g st = (M_success v, st')) =
 ?v' st''. (f st = (M_success v', st'')) /\ (g v' st'' = (M_success v, st')) -/
theorem st_ex_bind_success {α β γ ε : Type} :
    ∀ (f : ml_monadBase.M α β ε) g st st' (v : γ), (ml_monadBase.st_ex_bind f g st = (ml_monadBase.M_success v, st')) = (∃ v' st'', f st = (ml_monadBase.M_success v', st'')
    ∧ g v' st'' = (ml_monadBase.M_success v, st')) := by
  intro f g s s' v
  rcases h : f s with ⟨r, s₁⟩
  cases r <;> simp [ml_monadBase.st_ex_bind, h] <;> grind

/- HOL4: !f g st st' v.
 (st_ex_ignore_bind f g st = (M_success v, st')) =
 ?v' st''. (f st = (M_success v', st'')) /\ (g st'' = (M_success v, st')) -/
theorem st_ex_ignore_bind_success {α β γ ε : Type} :
    ∀ (f : ml_monadBase.M α β ε) g st st' (v : γ), (ml_monadBase.st_ex_ignore_bind f g st = (ml_monadBase.M_success v, st')) = (∃ v' st'', f st = (ml_monadBase.M_success v', st'')
    ∧ g st'' = (ml_monadBase.M_success v, st')) := by
  intros
  apply st_ex_bind_success

/- HOL4: !st t st'.
  (fresh_uvar st = (M_success t, st')) =
  ((t = Infer_Tuvar st.next_uvar) ∧
   (st' = st with next_uvar := st.next_uvar + 1)) -/
theorem fresh_uvar_success {ε : Type} :
    ∀ st t st', ((@infer.fresh_uvar ε) st = (ml_monadBase.M_success t, st')) = (t = infer_t.Infer_Tuvar st.next_uvar
    ∧ st' = { st with next_uvar := st.next_uvar + 1 }) := by
  intros
  simp [fresh_uvar, eq_comm]

/- HOL4: !n st ts st'.
  (n_fresh_uvar n st = (M_success ts, st')) =
  ((ts = MAP (\n. Infer_Tuvar (st.next_uvar + n)) (COUNT_LIST n)) ∧
   (st' = st with next_uvar := st.next_uvar + n)) -/
theorem n_fresh_uvar_success {ε : Type} :
    ∀ n st ts st', (@infer.n_fresh_uvar ε) n st = (ml_monadBase.M_success ts, st')
    ↔ ts = HOL.MAP (fun n => infer_t.Infer_Tuvar (st.next_uvar + n)) (HOL.COUNT_LIST n)
    ∧ st' = { st with next_uvar := st.next_uvar + n } := by
  have h (n : Nat) (s : infer_st) : (@n_fresh_uvar ε) n s = (ml_monadBase.M_success ((COUNT_LIST n).map (fun i => infer_t.Infer_Tuvar (s.next_uvar + i))), {s with next_uvar := s.next_uvar + n}) := by
    induction n generalizing s with
    | zero => simp [n_fresh_uvar, COUNT_LIST, ml_monadBase.st_ex_return]
    | succ n ih =>
      rw [n_fresh_uvar]
      apply (Iff.of_eq (st_ex_bind_success ..)).mpr
      refine ⟨_,_,rfl,?_⟩
      apply (Iff.of_eq (st_ex_bind_success ..)).mpr
      refine ⟨_,_,ih _,?_⟩
      simp [ml_monadBase.st_ex_return, fresh_uvar, COUNT_LIST, List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rfl
  intro n s vs s'
  rw [h]
  simp [MAP, eq_comm]

/- HOL4: !t1 st1 t2 st2.
  (apply_subst t1 st1 = (M_success t2, st2))
  =
  ((st2 = st1) ∧
   (t2 = t_walkstar st1.subst t1)) -/
theorem apply_subst_success {ε : Type} :
    ∀ t1 st1 t2 st2, ((@infer.apply_subst ε) t1 st1 = (ml_monadBase.M_success t2, st2)) = (st2 = st1
    ∧ t2 = unify.t_walkstar st1.subst t1) := by
  intros
  simp [apply_subst, and_comm, eq_comm]

/- HOL4: !l t1 t2 st st' x.
  (add_constraint l t1 t2 st = (M_success x, st'))
  =
  ((x = ()) ∧ (?s. (t_unify st.subst t1 t2 = SOME s) ∧ (st' = st with subst := s))) -/
theorem add_constraint_success :
    ∀ l t1 t2 st st' x, infer.add_constraint l t1 t2 st = (ml_monadBase.M_success x, st') ↔ x = ()
    ∧ (∃ s, unify.t_unify st.subst t1 t2 = Option.some s ∧ st' = { st with subst := s }) := by
  intro l t u s s' x
  cases h : unify.t_unify s.subst t u <;> simp [add_constraint, h, eq_comm]

/- HOL4: !l ts1 ts2 st st' x.
  (add_constraints l ts1 ts2 st = (M_success x, st'))
  =
  ((LENGTH ts1 = LENGTH ts2) ∧
   ((x = ()) ∧
   (st.next_uvar = st'.next_uvar) ∧
   (st.next_id = st'.next_id) ∧
   pure_add_constraints st.subst (ZIP (ts1,ts2)) st'.subst)) -/
theorem add_constraints_success :
    ∀ l ts1 ts2 st st' x, (infer.add_constraints l ts1 ts2 st = (ml_monadBase.M_success x, st')) = (HOL.LENGTH ts1 = HOL.LENGTH ts2
    ∧ x = () ∧ st.next_uvar = st'.next_uvar ∧ st.next_id = st'.next_id
    ∧ infer.pure_add_constraints st.subst (HOL.ZIP (ts1, ts2)) st'.subst) := by
  intro l ts
  induction ts with
  | nil =>
    intro us s s' x
    cases us <;> cases s <;> cases s' <;> simp [add_constraints, pure_add_constraints, ml_monadBase.st_ex_return, failwith, LENGTH, ZIP, and_assoc, and_left_comm, and_comm]
  | cons t ts ih =>
    intro us s s' x
    cases us with
    | nil => simp [LENGTH, add_constraints, failwith]
    | cons u us =>
      simp only [add_constraints, st_ex_ignore_bind_success, add_constraint_success, ih, LENGTH, List.length_cons, Nat.add_right_cancel_iff, ZIP, List.zip_cons_cons, pure_add_constraints]
      apply propext
      constructor
      · rintro ⟨_,_,⟨_,sm,hu,rfl⟩,hl,hx,hn,hi,hp⟩
        exact ⟨hl,hx,hn,hi,sm,hu,hp⟩
      · rintro ⟨hl,hx,hn,hi,sm,hu,hp⟩
        exact ⟨(),_,⟨trivial,sm,hu,rfl⟩,hl,hx,hn,hi,hp⟩

/- HOL4: (add_constraints l ts1 [] st = (M_success x, st'))
  = (ts1 = [] /\ st = st') -/
theorem add_constraints_nil2_success :
    ∀ l ts1 st x st', (infer.add_constraints l ts1 [] st = (ml_monadBase.M_success x, st')) = (ts1 = [] ∧ st = st') := by
  intro l ts s x s'
  cases ts <;> simp [add_constraints, ml_monadBase.st_ex_return, failwith]

/- HOL4: (add_constraints l ts1 (t2 :: ts2) st = (M_success x, st'))
  = (?t1 tl1 st''. ts1 = t1 :: tl1 /\
    add_constraint l t1 t2 st = (M_success (), st'') /\
    add_constraints l tl1 ts2 st'' = (M_success x, st')) -/
theorem add_constraints_cons2_success :
    ∀ l ts1 t2 ts2 st x st', (infer.add_constraints l ts1 (t2 :: ts2) st = (ml_monadBase.M_success x, st')) = (∃ t1 tl1 st'', ts1 = t1 :: tl1
    ∧ infer.add_constraint l t1 t2 st = (ml_monadBase.M_success (), st'')
    ∧ infer.add_constraints l tl1 ts2 st'' = (ml_monadBase.M_success x, st')) := by
  intro l ts t2 ts2 s x s'
  cases ts <;> simp [add_constraints, failwith, st_ex_ignore_bind_success] <;> grind

/- HOL4: !l m st v st'. (failwith l m st = (M_success v, st')) = F -/
theorem failwith_success {α β γ : Type} :
    ∀ l (m : α) (st : β) (v : γ) st', (infer.failwith l m st = (ml_monadBase.M_success v, st')) = False := by
  intros
  simp [failwith]

/- HOL4: !loc x err l st v st'.
  (lookup_st_ex loc err x l st = (M_success v, st'))
  =
  ((nsLookup l x = SOME v) ∧ (st = st')) -/
theorem lookup_st_ex_success {α β : Type} :
    ∀ loc x err l (st : β) (v : α) st', (infer.lookup_st_ex loc err x l st = (ml_monadBase.M_success v, st')) = («namespace».nsLookup l x = Option.some v
    ∧ st = st') := by
  intro loc x err l st v st'
  cases h : nsLookup l x <;> simp [lookup_st_ex, h]

/- HOL4: UNCURRY f x y = UNCURRY (\a b. f a b y) x -/
theorem UNCURRY_rator {α β γ δ : Type} :
    ∀ (f : α → β → γ → δ) x y, HOL.UNCURRY f x y = (fun (a, b) => f a b y) x := by
  rintro f ⟨a,b⟩ y
  rfl

/- HOL4: constrain_op l op ts st = (case op of
      Opapp => let x = () in constrain_op l op ts st
    | _ => constrain_op l op ts st) -/
theorem constrain_op_op_case :
    ∀ l op ts st, infer.constrain_op l op ts st = (match op with | ast.Opapp => let x := (); infer.constrain_op l op ts st | _ => infer.constrain_op l op ts st) := by
  intro l op ts st
  cases op <;> rfl

/- HOL4: constrain_op l op ts st = (M_success v,st') ⇔
  (∃a p.
     op = Arith a p ∧
     (λ(simple,op_arg_ts,op_ret_t).
        if simple then
          if LENGTH ts ≠ LENGTH op_arg_ts then failwith l (op_n_args_msg (Arith a p) (LENGTH ts)) st
          else st_ex_bind (add_constraints l ts op_arg_ts) (λ(). st_ex_return op_ret_t) st
        else failwith l «Type mismatch» st)
       (case supported_arith a p of
          NONE => (F,[],Infer_Tapp [] Tbool_num)
        | SOME arity => (T,REPLICATE arity (Infer_Tapp [] (t_num_of p)),Infer_Tapp [] (t_num_of p))) = (M_success v,st')) ∨
  (∃p p0 t1 s.
     op = FromTo p p0 ∧ supported_conversion p p0 ∧ ts = [t1] ∧
     t_unify st.subst t1 (Infer_Tapp [] (t_num_of p)) = SOME s ∧ st' = st with subst := s ∧
     Infer_Tapp [] (t_num_of p0) = v) ∨
  (∃t1 t2 s.
     op = Equality ∧ ts = [t1; t2] ∧ t_unify st.subst t1 t2 = SOME s ∧ st' = st with subst := s ∧
     Infer_Tapp [] Tbool_num = v) ∨
  (∃t1' t2' s.
     op = PolyCompare ∧ ts = [t1'; t2'] ∧ t_unify st.subst t1' t2' = SOME s ∧ st' = st with subst := s ∧
     Infer_Tapp [] Tint_num = v) ∨
  (∃t1'' t2'' s.
     op = PtrEq ∧ ts = [t1''; t2''] ∧ t_unify st.subst t1'' t2'' = SOME s ∧ st' = st with subst := s ∧
     Infer_Tapp [] Tbool_num = v) ∨
  (∃t p t1 s t1' s'.
     op = Test t p ∧ supported_test t p ∧ ts = [t1; t1'] ∧ t_unify st.subst t1 (Infer_Tapp [] (t_num_of p)) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] (t_num_of p)) = SOME s' ∧ st' = st with subst := s' ∧ Infer_Tapp [] Tbool_num = v) ∨
  (∃t1'³' t2'³' st'' s.
     op = Opapp ∧ ts = [t1'³'; t2'³'] ∧ fresh_uvar st = (M_success v,st'') ∧
     t_unify st''.subst t1'³' (Infer_Tapp [t2'³'; v] Tfn_num) = SOME s ∧ st' = st'' with subst := s) ∨
  (∃t1'⁴' t2'⁴' s.
     op = Opassign ∧ ts = [t1'⁴'; t2'⁴'] ∧ t_unify st.subst t1'⁴' (Infer_Tapp [t2'⁴'] Tref_num) = SOME s ∧
     st' = st with subst := s ∧ Infer_Tapp [] Ttup_num = v) ∨
  (∃t. op = Opref ∧ ts = [t] ∧ Infer_Tapp [t] Tref_num = v ∧ st = st') ∨
  (∃t' st'' s.
     op = Opderef ∧ ts = [t'] ∧ fresh_uvar st = (M_success v,st'') ∧
     t_unify st''.subst t' (Infer_Tapp [v] Tref_num) = SOME s ∧ st' = st'' with subst := s) ∨
  (∃t1 s t1' s'.
     op = Aw8alloc ∧ ts = [t1; t1'] ∧ t_unify st.subst t1 (Infer_Tapp [] Tint_num) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tword8_num) = SOME s' ∧ st' = st with subst := s' ∧ Infer_Tapp [] Tword8array_num = v) ∨
  (∃t1 s t1' s'.
     op = Aw8sub ∧ ts = [t1; t1'] ∧ t_unify st.subst t1 (Infer_Tapp [] Tword8array_num) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧ st' = st with subst := s' ∧ Infer_Tapp [] Tword8_num = v) ∨
  (∃t1 s.
     op = Aw8length ∧ ts = [t1] ∧ t_unify st.subst t1 (Infer_Tapp [] Tword8array_num) = SOME s ∧
     st' = st with subst := s ∧ Infer_Tapp [] Tint_num = v) ∨
  (∃t1 s t1' s' t1'' s'' t1'³' s'³'.
     op = Aw8ScanEq ∧ ts = [t1; t1'; t1''; t1'³'] ∧ t_unify st.subst t1 v = SOME s ∧ t_unify s t1' v = SOME s' ∧
     t_unify s' t1'' (Infer_Tapp [] Tword8_num) = SOME s'' ∧
     t_unify s'' t1'³' (Infer_Tapp [] Tword8array_num) = SOME s'³' ∧ st' = st with subst := s'³' ∧
     Infer_Tapp [] Tint_num = v) ∨
  (∃t1 s t1' s' t1'' s'' t1'³' s'³'.
     op = Aw8ScanNeq ∧ ts = [t1; t1'; t1''; t1'³'] ∧ t_unify st.subst t1 v = SOME s ∧ t_unify s t1' v = SOME s' ∧
     t_unify s' t1'' (Infer_Tapp [] Tword8_num) = SOME s'' ∧
     t_unify s'' t1'³' (Infer_Tapp [] Tword8array_num) = SOME s'³' ∧ st' = st with subst := s'³' ∧
     Infer_Tapp [] Tint_num = v) ∨
  (∃t1 s t1' s' t1'' s''.
     op = Aw8update ∧ ts = [t1; t1'; t1''] ∧ t_unify st.subst t1 (Infer_Tapp [] Tword8array_num) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧ t_unify s' t1'' (Infer_Tapp [] Tword8_num) = SOME s'' ∧
     st' = st with subst := s'' ∧ Infer_Tapp [] Ttup_num = v) ∨
  (∃t1 s t1' s'.
     op = Aw8subBit ∧ ts = [t1; t1'] ∧ t_unify st.subst t1 (Infer_Tapp [] Tword8array_num) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧ st' = st with subst := s' ∧ Infer_Tapp [] Tbool_num = v) ∨
  (∃t1 s t1' s' t1'' s''.
     op = Aw8updateBit ∧ ts = [t1; t1'; t1''] ∧ t_unify st.subst t1 (Infer_Tapp [] Tword8array_num) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧ t_unify s' t1'' (Infer_Tapp [] Tbool_num) = SOME s'' ∧
     st' = st with subst := s'' ∧ Infer_Tapp [] Ttup_num = v) ∨
  (∃t1 s t1' s' t1'' s''.
     op = CopyStrStr ∧ ts = [t1; t1'; t1''] ∧ t_unify st.subst t1 v = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧ t_unify s' t1'' (Infer_Tapp [] Tint_num) = SOME s'' ∧
     st' = st with subst := s'' ∧ Infer_Tapp [] Tstring_num = v) ∨
  (∃t1 s t1' s' t1'' s'' t1'³' s'³' t1'⁴' s'⁴'.
     op = CopyStrAw8 ∧ ts = [t1; t1'; t1''; t1'³'; t1'⁴'] ∧ t_unify st.subst t1 (Infer_Tapp [] Tstring_num) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧ t_unify s' t1'' (Infer_Tapp [] Tint_num) = SOME s'' ∧
     t_unify s'' t1'³' (Infer_Tapp [] Tword8array_num) = SOME s'³' ∧
     t_unify s'³' t1'⁴' (Infer_Tapp [] Tint_num) = SOME s'⁴' ∧ st' = st with subst := s'⁴' ∧ Infer_Tapp [] Ttup_num = v) ∨
  (∃t1 s t1' s' t1'' s''.
     op = CopyAw8Str ∧ ts = [t1; t1'; t1''] ∧ t_unify st.subst t1 (Infer_Tapp [] Tword8array_num) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧ t_unify s' t1'' (Infer_Tapp [] Tint_num) = SOME s'' ∧
     st' = st with subst := s'' ∧ Infer_Tapp [] Tstring_num = v) ∨
  (∃t1 s t1' s' t1'' s'' t1'³' s'³' t1'⁴' s'⁴'.
     op = CopyAw8Aw8 ∧ ts = [t1; t1'; t1''; t1'³'; t1'⁴'] ∧
     t_unify st.subst t1 (Infer_Tapp [] Tword8array_num) = SOME s ∧ t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧
     t_unify s' t1'' (Infer_Tapp [] Tint_num) = SOME s'' ∧
     t_unify s'' t1'³' (Infer_Tapp [] Tword8array_num) = SOME s'³' ∧
     t_unify s'³' t1'⁴' (Infer_Tapp [] Tint_num) = SOME s'⁴' ∧ st' = st with subst := s'⁴' ∧ Infer_Tapp [] Ttup_num = v) ∨
  (∃t1'⁵' t2'⁵' t3 uvar st'' s s' s''.
     op = CopyVecVec ∧ ts = [t1'⁵'; t2'⁵'; t3] ∧ fresh_uvar st = (M_success uvar,st'') ∧
     t_unify st''.subst t1'⁵' v = SOME s ∧ t_unify s t2'⁵' (Infer_Tapp [] Tint_num) = SOME s' ∧
     t_unify s' t3 (Infer_Tapp [] Tint_num) = SOME s'' ∧ st' = st'' with subst := s'' ∧
     Infer_Tapp [uvar] Tvector_num = v) ∨
  (∃t1'⁶' t2'⁶' t3' t4 t5 uvar st'' s s' s'' s'³' s'⁴'.
     op = CopyVecArr ∧ ts = [t1'⁶'; t2'⁶'; t3'; t4; t5] ∧ fresh_uvar st = (M_success uvar,st'') ∧
     t_unify st''.subst t1'⁶' (Infer_Tapp [uvar] Tvector_num) = SOME s ∧
     t_unify s t2'⁶' (Infer_Tapp [] Tint_num) = SOME s' ∧ t_unify s' t3' (Infer_Tapp [] Tint_num) = SOME s'' ∧
     t_unify s'' t4 (Infer_Tapp [uvar] Tarray_num) = SOME s'³' ∧ t_unify s'³' t5 (Infer_Tapp [] Tint_num) = SOME s'⁴' ∧
     st' = st'' with subst := s'⁴' ∧ Infer_Tapp [] Ttup_num = v) ∨
  (∃t1'⁷' t2'⁷' t3'' uvar st'' s s' s''.
     op = CopyArrVec ∧ ts = [t1'⁷'; t2'⁷'; t3''] ∧ fresh_uvar st = (M_success uvar,st'') ∧
     t_unify st''.subst t1'⁷' (Infer_Tapp [uvar] Tarray_num) = SOME s ∧
     t_unify s t2'⁷' (Infer_Tapp [] Tint_num) = SOME s' ∧ t_unify s' t3'' (Infer_Tapp [] Tint_num) = SOME s'' ∧
     st' = st'' with subst := s'' ∧ Infer_Tapp [uvar] Tvector_num = v) ∨
  (∃t1'⁸' t2'⁸' t3'³' t4' t5' uvar st'' s s' s'' s'³' s'⁴'.
     op = CopyArrArr ∧ ts = [t1'⁸'; t2'⁸'; t3'³'; t4'; t5'] ∧ fresh_uvar st = (M_success uvar,st'') ∧
     t_unify st''.subst t1'⁸' (Infer_Tapp [uvar] Tarray_num) = SOME s ∧
     t_unify s t2'⁸' (Infer_Tapp [] Tint_num) = SOME s' ∧ t_unify s' t3'³' (Infer_Tapp [] Tint_num) = SOME s'' ∧
     t_unify s'' t4' (Infer_Tapp [uvar] Tarray_num) = SOME s'³' ∧
     t_unify s'³' t5' (Infer_Tapp [] Tint_num) = SOME s'⁴' ∧ st' = st'' with subst := s'⁴' ∧ Infer_Tapp [] Ttup_num = v) ∨
  (∃t1 s.
     op = Implode ∧ ts = [t1] ∧ t_unify st.subst t1 (Infer_Tapp [Infer_Tapp [] Tchar_num] Tlist_num) = SOME s ∧
     st' = st with subst := s ∧ Infer_Tapp [] Tstring_num = v) ∨
  (∃t1 s.
     op = Explode ∧ ts = [t1] ∧ t_unify st.subst t1 (Infer_Tapp [] Tstring_num) = SOME s ∧ st' = st with subst := s ∧
     Infer_Tapp [Infer_Tapp [] Tchar_num] Tlist_num = v) ∨
  (∃t1 s t1' s'.
     op = Strsub ∧ ts = [t1; t1'] ∧ t_unify st.subst t1 (Infer_Tapp [] Tstring_num) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧ st' = st with subst := s' ∧ Infer_Tapp [] Tchar_num = v) ∨
  (∃t1 s.
     op = Strlen ∧ ts = [t1] ∧ t_unify st.subst t1 (Infer_Tapp [] Tstring_num) = SOME s ∧ st' = st with subst := s ∧
     Infer_Tapp [] Tint_num = v) ∨
  (∃t1 s t1' s' t1'' s'' t1'³' s'³'.
     op = StrScanEq ∧ ts = [t1; t1'; t1''; t1'³'] ∧ t_unify st.subst t1 v = SOME s ∧ t_unify s t1' v = SOME s' ∧
     t_unify s' t1'' (Infer_Tapp [] Tchar_num) = SOME s'' ∧ t_unify s'' t1'³' (Infer_Tapp [] Tstring_num) = SOME s'³' ∧
     st' = st with subst := s'³' ∧ Infer_Tapp [] Tint_num = v) ∨
  (∃t1 s t1' s' t1'' s'' t1'³' s'³'.
     op = StrScanNeq ∧ ts = [t1; t1'; t1''; t1'³'] ∧ t_unify st.subst t1 v = SOME s ∧ t_unify s t1' v = SOME s' ∧
     t_unify s' t1'' (Infer_Tapp [] Tchar_num) = SOME s'' ∧ t_unify s'' t1'³' (Infer_Tapp [] Tstring_num) = SOME s'³' ∧
     st' = st with subst := s'³' ∧ Infer_Tapp [] Tint_num = v) ∨
  (∃t1 s.
     op = Strcat ∧ ts = [t1] ∧ t_unify st.subst t1 (Infer_Tapp [v] Tlist_num) = SOME s ∧ st' = st with subst := s ∧
     Infer_Tapp [] Tstring_num = v) ∨
  (∃t'' uvar st'' s.
     op = VfromList ∧ ts = [t''] ∧ fresh_uvar st = (M_success uvar,st'') ∧
     t_unify st''.subst t'' (Infer_Tapp [uvar] Tlist_num) = SOME s ∧ st' = st'' with subst := s ∧
     Infer_Tapp [uvar] Tvector_num = v) ∨
  (∃t1'⁹' t2'⁹' st'' s s'.
     op = Vsub ∧ ts = [t1'⁹'; t2'⁹'] ∧ fresh_uvar st = (M_success v,st'') ∧
     t_unify st''.subst t1'⁹' (Infer_Tapp [v] Tvector_num) = SOME s ∧
     t_unify s t2'⁹' (Infer_Tapp [] Tint_num) = SOME s' ∧ st' = st'' with subst := s') ∨
  (∃t'³' uvar st'' s.
     op = Vlength ∧ ts = [t'³'] ∧ fresh_uvar st = (M_success uvar,st'') ∧
     t_unify st''.subst t'³' (Infer_Tapp [uvar] Tvector_num) = SOME s ∧ st' = st'' with subst := s ∧
     Infer_Tapp [] Tint_num = v) ∨
  (∃t1'¹⁰' t2'¹⁰' s.
     op = Aalloc ∧ ts = [t1'¹⁰'; t2'¹⁰'] ∧ t_unify st.subst t1'¹⁰' (Infer_Tapp [] Tint_num) = SOME s ∧
     st' = st with subst := s ∧ Infer_Tapp [t2'¹⁰'] Tarray_num = v) ∨
  (∃t1'¹¹' uvar st'' s.
     op = AallocEmpty ∧ ts = [t1'¹¹'] ∧ fresh_uvar st = (M_success uvar,st'') ∧
     t_unify st''.subst t1'¹¹' (Infer_Tapp [] Ttup_num) = SOME s ∧ st' = st'' with subst := s ∧
     Infer_Tapp [uvar] Tarray_num = v) ∨
  (∃t1'¹²' t2'¹¹' st'' s s'.
     op = Asub ∧ ts = [t1'¹²'; t2'¹¹'] ∧ fresh_uvar st = (M_success v,st'') ∧
     t_unify st''.subst t1'¹²' (Infer_Tapp [v] Tarray_num) = SOME s ∧
     t_unify s t2'¹¹' (Infer_Tapp [] Tint_num) = SOME s' ∧ st' = st'' with subst := s') ∨
  (∃t'⁴' uvar st'' s.
     op = Alength ∧ ts = [t'⁴'] ∧ fresh_uvar st = (M_success uvar,st'') ∧
     t_unify st''.subst t'⁴' (Infer_Tapp [uvar] Tarray_num) = SOME s ∧ st' = st'' with subst := s ∧
     Infer_Tapp [] Tint_num = v) ∨
  (∃t1'¹³' t2'¹²' t3'⁴' s s'.
     op = Aupdate ∧ ts = [t1'¹³'; t2'¹²'; t3'⁴'] ∧ t_unify st.subst t1'¹³' (Infer_Tapp [t3'⁴'] Tarray_num) = SOME s ∧
     t_unify s t2'¹²' (Infer_Tapp [] Tint_num) = SOME s' ∧ st' = st with subst := s' ∧ Infer_Tapp [] Ttup_num = v) ∨
  (∃t1'¹⁴' t2'¹³' uvar st'' s s'.
     op = ListAppend ∧ ts = [t1'¹⁴'; t2'¹³'] ∧ fresh_uvar st = (M_success uvar,st'') ∧
     t_unify st''.subst t1'¹⁴' v = SOME s ∧ t_unify s t2'¹³' v = SOME s' ∧ st' = st'' with subst := s' ∧
     Infer_Tapp [uvar] Tlist_num = v) ∨
  (∃t1 s t1' s'.
     op = ConfigGC ∧ ts = [t1; t1'] ∧ t_unify st.subst t1 (Infer_Tapp [] Tint_num) = SOME s ∧
     t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' ∧ st' = st with subst := s' ∧ Infer_Tapp [] Ttup_num = v) ∨
  ∃m t1 s t1' s'.
    op = FFI m ∧ ts = [t1; t1'] ∧ t_unify st.subst t1 (Infer_Tapp [] Tstring_num) = SOME s ∧
    t_unify s t1' (Infer_Tapp [] Tword8array_num) = SOME s' ∧ st' = st with subst := s' ∧ Infer_Tapp [] Ttup_num = v -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem constrain_op_success :
    ∀ l op ts st v st', infer.constrain_op l op ts st = (ml_monadBase.M_success v, st') ↔ (∃ a p, op = ast.Arith a p
    ∧ (fun (simple, op_arg_ts, op_ret_t) => if simple then if HOL.LENGTH ts ≠ HOL.LENGTH op_arg_ts then infer.failwith l (infer.op_n_args_msg (ast.Arith a p) (HOL.LENGTH ts)) st else ml_monadBase.st_ex_bind (infer.add_constraints l ts op_arg_ts) (fun () => ml_monadBase.st_ex_return op_ret_t) st else infer.failwith l (mlstring.mlit "Type mismatch") st) (match typeSystem.supported_arith a p with | Option.none => (False, [], infer_t.Infer_Tapp [] typeSystem.Tbool_num) | Option.some arity => (True, HOL.REPLICATE arity (infer_t.Infer_Tapp [] (infer.t_num_of p)), infer_t.Infer_Tapp [] (infer.t_num_of p))) = (ml_monadBase.M_success v, st'))
    ∨ (∃ p p0 t1 s, op = ast.FromTo p p0 ∧ typeSystem.supported_conversion p p0 ∧ ts = [t1]
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] (infer.t_num_of p)) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] (infer.t_num_of p0) = v) ∨ (∃ t1 t2 s, op = ast.Equality
    ∧ ts = [t1, t2] ∧ unify.t_unify st.subst t1 t2 = Option.some s ∧ st' = { st with subst := s }
    ∧ infer_t.Infer_Tapp [] typeSystem.Tbool_num = v) ∨ (∃ t1' t2' s, op = ast.PolyCompare ∧ ts = [t1', t2']
    ∧ unify.t_unify st.subst t1' t2' = Option.some s ∧ st' = { st with subst := s }
    ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v) ∨ (∃ t1'' t2'' s, op = ast.PtrEq ∧ ts = [t1'', t2'']
    ∧ unify.t_unify st.subst t1'' t2'' = Option.some s ∧ st' = { st with subst := s }
    ∧ infer_t.Infer_Tapp [] typeSystem.Tbool_num = v) ∨ (∃ t p t1 s t1' s', op = ast.Test t p
    ∧ typeSystem.supported_test t p ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] (infer.t_num_of p)) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] (infer.t_num_of p)) = Option.some s' ∧ st' = { st with subst := s' }
    ∧ infer_t.Infer_Tapp [] typeSystem.Tbool_num = v) ∨ (∃ t1_p3 t2_p3 st'' s, op = ast.Opapp ∧ ts = [t1_p3, t2_p3]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success v, st'')
    ∧ unify.t_unify st''.subst t1_p3 (infer_t.Infer_Tapp [t2_p3, v] typeSystem.Tfn_num) = Option.some s
    ∧ st' = { st'' with subst := s }) ∨ (∃ t1_p4 t2_p4 s, op = ast.Opassign ∧ ts = [t1_p4, t2_p4]
    ∧ unify.t_unify st.subst t1_p4 (infer_t.Infer_Tapp [t2_p4] typeSystem.Tref_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v) ∨ (∃ t, op = ast.Opref ∧ ts = [t]
    ∧ infer_t.Infer_Tapp [t] typeSystem.Tref_num = v ∧ st = st') ∨ (∃ t' st'' s, op = ast.Opderef ∧ ts = [t']
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success v, st'')
    ∧ unify.t_unify st''.subst t' (infer_t.Infer_Tapp [v] typeSystem.Tref_num) = Option.some s
    ∧ st' = { st'' with subst := s }) ∨ (∃ t1 s t1' s', op = ast.Aw8alloc ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tword8_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Tword8array_num = v)
    ∨ (∃ t1 s t1' s', op = ast.Aw8sub ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Tword8_num = v) ∨ (∃ t1 s, op = ast.Aw8length
    ∧ ts = [t1] ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3, op = ast.Aw8ScanEq ∧ ts = [t1, t1', t1'', t1_p3]
    ∧ unify.t_unify st.subst t1 v = Option.some s ∧ unify.t_unify s t1' v = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tword8_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s_p3
    ∧ st' = { st with subst := s_p3 } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3, op = ast.Aw8ScanNeq ∧ ts = [t1, t1', t1'', t1_p3]
    ∧ unify.t_unify st.subst t1 v = Option.some s ∧ unify.t_unify s t1' v = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tword8_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s_p3
    ∧ st' = { st with subst := s_p3 } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'', op = ast.Aw8update ∧ ts = [t1, t1', t1'']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tword8_num) = Option.some s''
    ∧ st' = { st with subst := s'' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1 s t1' s', op = ast.Aw8subBit ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Tbool_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'', op = ast.Aw8updateBit ∧ ts = [t1, t1', t1'']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tbool_num) = Option.some s''
    ∧ st' = { st with subst := s'' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'', op = ast.CopyStrStr ∧ ts = [t1, t1', t1'']
    ∧ unify.t_unify st.subst t1 v = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ st' = { st with subst := s'' } ∧ infer_t.Infer_Tapp [] typeSystem.Tstring_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3 t1_p4 s_p4, op = ast.CopyStrAw8 ∧ ts = [t1, t1', t1'', t1_p3, t1_p4]
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s_p3
    ∧ unify.t_unify s_p3 t1_p4 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s_p4
    ∧ st' = { st with subst := s_p4 } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'', op = ast.CopyAw8Str ∧ ts = [t1, t1', t1'']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ st' = { st with subst := s'' } ∧ infer_t.Infer_Tapp [] typeSystem.Tstring_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3 t1_p4 s_p4, op = ast.CopyAw8Aw8 ∧ ts = [t1, t1', t1'', t1_p3, t1_p4]
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s_p3
    ∧ unify.t_unify s_p3 t1_p4 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s_p4
    ∧ st' = { st with subst := s_p4 } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1_p5 t2_p5 t3 uvar st'' s s' s'', op = ast.CopyVecVec ∧ ts = [t1_p5, t2_p5, t3]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p5 v = Option.some s
    ∧ unify.t_unify s t2_p5 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t3 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ st' = { st'' with subst := s'' } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num = v)
    ∨ (∃ t1_p6 t2_p6 t3' t4 t5 uvar st'' s s' s'' s_p3 s_p4, op = ast.CopyVecArr ∧ ts = [t1_p6, t2_p6, t3', t4, t5]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p6 (infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num) = Option.some s
    ∧ unify.t_unify s t2_p6 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t3' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ unify.t_unify s'' t4 (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s_p3
    ∧ unify.t_unify s_p3 t5 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s_p4
    ∧ st' = { st'' with subst := s_p4 } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1_p7 t2_p7 t3'' uvar st'' s s' s'', op = ast.CopyArrVec ∧ ts = [t1_p7, t2_p7, t3'']
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p7 (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s
    ∧ unify.t_unify s t2_p7 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t3'' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ st' = { st'' with subst := s'' } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num = v)
    ∨ (∃ t1_p8 t2_p8 t3_p3 t4' t5' uvar st'' s s' s'' s_p3 s_p4, op = ast.CopyArrArr
    ∧ ts = [t1_p8, t2_p8, t3_p3, t4', t5']
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p8 (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s
    ∧ unify.t_unify s t2_p8 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ unify.t_unify s' t3_p3 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s''
    ∧ unify.t_unify s'' t4' (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s_p3
    ∧ unify.t_unify s_p3 t5' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s_p4
    ∧ st' = { st'' with subst := s_p4 } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v) ∨ (∃ t1 s, op = ast.Implode
    ∧ ts = [t1]
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [infer_t.Infer_Tapp [] typeSystem.Tchar_num] typeSystem.Tlist_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tstring_num = v) ∨ (∃ t1 s, op = ast.Explode
    ∧ ts = [t1] ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ st' = { st with subst := s }
    ∧ infer_t.Infer_Tapp [infer_t.Infer_Tapp [] typeSystem.Tchar_num] typeSystem.Tlist_num = v)
    ∨ (∃ t1 s t1' s', op = ast.Strsub ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Tchar_num = v) ∨ (∃ t1 s, op = ast.Strlen
    ∧ ts = [t1] ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3, op = ast.StrScanEq ∧ ts = [t1, t1', t1'', t1_p3]
    ∧ unify.t_unify st.subst t1 v = Option.some s ∧ unify.t_unify s t1' v = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tchar_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s_p3
    ∧ st' = { st with subst := s_p3 } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1 s t1' s' t1'' s'' t1_p3 s_p3, op = ast.StrScanNeq ∧ ts = [t1, t1', t1'', t1_p3]
    ∧ unify.t_unify st.subst t1 v = Option.some s ∧ unify.t_unify s t1' v = Option.some s'
    ∧ unify.t_unify s' t1'' (infer_t.Infer_Tapp [] typeSystem.Tchar_num) = Option.some s''
    ∧ unify.t_unify s'' t1_p3 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s_p3
    ∧ st' = { st with subst := s_p3 } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v) ∨ (∃ t1 s, op = ast.Strcat
    ∧ ts = [t1] ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [v] typeSystem.Tlist_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tstring_num = v)
    ∨ (∃ t'' uvar st'' s, op = ast.VfromList ∧ ts = [t'']
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t'' (infer_t.Infer_Tapp [uvar] typeSystem.Tlist_num) = Option.some s
    ∧ st' = { st'' with subst := s } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num = v)
    ∨ (∃ t1_p9 t2_p9 st'' s s', op = ast.Vsub ∧ ts = [t1_p9, t2_p9]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success v, st'')
    ∧ unify.t_unify st''.subst t1_p9 (infer_t.Infer_Tapp [v] typeSystem.Tvector_num) = Option.some s
    ∧ unify.t_unify s t2_p9 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st'' with subst := s' }) ∨ (∃ t_p3 uvar st'' s, op = ast.Vlength ∧ ts = [t_p3]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t_p3 (infer_t.Infer_Tapp [uvar] typeSystem.Tvector_num) = Option.some s
    ∧ st' = { st'' with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1_p10 t2_p10 s, op = ast.Aalloc ∧ ts = [t1_p10, t2_p10]
    ∧ unify.t_unify st.subst t1_p10 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s
    ∧ st' = { st with subst := s } ∧ infer_t.Infer_Tapp [t2_p10] typeSystem.Tarray_num = v)
    ∨ (∃ t1_p11 uvar st'' s, op = ast.AallocEmpty ∧ ts = [t1_p11]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p11 (infer_t.Infer_Tapp [] typeSystem.Ttup_num) = Option.some s
    ∧ st' = { st'' with subst := s } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num = v)
    ∨ (∃ t1_p12 t2_p11 st'' s s', op = ast.Asub ∧ ts = [t1_p12, t2_p11]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success v, st'')
    ∧ unify.t_unify st''.subst t1_p12 (infer_t.Infer_Tapp [v] typeSystem.Tarray_num) = Option.some s
    ∧ unify.t_unify s t2_p11 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st'' with subst := s' }) ∨ (∃ t_p4 uvar st'' s, op = ast.Alength ∧ ts = [t_p4]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t_p4 (infer_t.Infer_Tapp [uvar] typeSystem.Tarray_num) = Option.some s
    ∧ st' = { st'' with subst := s } ∧ infer_t.Infer_Tapp [] typeSystem.Tint_num = v)
    ∨ (∃ t1_p13 t2_p12 t3_p4 s s', op = ast.Aupdate ∧ ts = [t1_p13, t2_p12, t3_p4]
    ∧ unify.t_unify st.subst t1_p13 (infer_t.Infer_Tapp [t3_p4] typeSystem.Tarray_num) = Option.some s
    ∧ unify.t_unify s t2_p12 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ t1_p14 t2_p13 uvar st'' s s', op = ast.ListAppend ∧ ts = [t1_p14, t2_p13]
    ∧ (@infer.fresh_uvar (Option ast.locs × mlstring.mlstring)) st = (ml_monadBase.M_success uvar, st'')
    ∧ unify.t_unify st''.subst t1_p14 v = Option.some s ∧ unify.t_unify s t2_p13 v = Option.some s'
    ∧ st' = { st'' with subst := s' } ∧ infer_t.Infer_Tapp [uvar] typeSystem.Tlist_num = v)
    ∨ (∃ t1 s t1' s', op = ast.ConfigGC ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tint_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v)
    ∨ (∃ m t1 s t1' s', op = ast.FFI m ∧ ts = [t1, t1']
    ∧ unify.t_unify st.subst t1 (infer_t.Infer_Tapp [] typeSystem.Tstring_num) = Option.some s
    ∧ unify.t_unify s t1' (infer_t.Infer_Tapp [] typeSystem.Tword8array_num) = Option.some s'
    ∧ st' = { st with subst := s' } ∧ infer_t.Infer_Tapp [] typeSystem.Ttup_num = v) := by
  intro l op ts st v u
  have bindEq {α β : Type} (P : α → Prop) (f : α → β) (Q : β → Prop) :
      (∃ b, (∃ a, P a ∧ b = f a) ∧ Q b) ↔ ∃ a, P a ∧ Q (f a) := by
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,hb⟩; exact ⟨a,ha,hb⟩
    · rintro ⟨a,ha,hb⟩; exact ⟨_,⟨a,ha,rfl⟩,hb⟩
  cases op <;> simp only [reduceCtorEq,false_and,true_and,exists_false,or_false,false_or,
    ast.op.Arith.injEq, ast.op.FromTo.injEq, ast.op.Test.injEq, ast.op.FFI.injEq, and_assoc,
    exists_eq_left', exists_and_left] 
  case Arith a p =>
    cases h : supported_arith a p <;> simp [constrain_op, op_simple_constraints, h, Tem, LENGTH,
      ml_monadBase.st_ex_ignore_bind] <;> split <;> simp_all
  case' FromTo p q => by_cases h : supported_conversion p q <;> simp [h, constrain_op, op_simple_constraints, Tem,failwith_success]
  case' Test t p => by_cases h : supported_test t p <;> simp [h, constrain_op, op_simple_constraints, Tem,failwith_success]
  all_goals rcases ts with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,ts⟩⟩⟩⟩⟩⟩
  all_goals simp [constrain_op,op_simple_constraints,Tem,infer.instMonadAction,bind,pure,st_ex_bind_success,
    st_ex_ignore_bind_success,st_ex_return_success,add_constraints,add_constraint_success,failwith_success,fresh_uvar_success,and_assoc]
  all_goals try simp only [bindEq]
  all_goals try simp only [← exists_and_right,and_assoc]
  all_goals constructor <;> intro hyp
  all_goals repeat' obtain ⟨w, hyp⟩ := hyp
  all_goals subst_vars
  all_goals repeat' first | assumption | rfl | refine ⟨_, by assumption, ?_⟩ | apply And.intro
  all_goals grind

/- HOL4: !st v st'.
  (get_next_uvar st = (M_success v, st'))
  =
  ((v = st.next_uvar) ∧ (st = st')) -/
theorem get_next_uvar_success {ε : Type} :
    ∀ st v st', ((@infer.get_next_uvar ε) st = (ml_monadBase.M_success v, st')) = (v = st.next_uvar ∧ st = st') := by
  intro s v s'
  simp [get_next_uvar, eq_comm]

/- HOL4: ∀P l m st v st'.
  (guard P l m st = (M_success v, st'))
  =
  (P ∧ (v = ()) ∧ (st = st')) -/
theorem guard_success {α β : Type} :
    ∀ P l (m : α) (st : β) v st', (infer.guard P l m st = (ml_monadBase.M_success v, st')) = (P ∧ v = () ∧ st = st') := by
  intro P l m st v st'
  by_cases h : P <;> simp [infer.guard, h, ml_monadBase.st_ex_return, failwith]

/- HOL4: !l f ls s r s'.
    check_dups l f ls s = (M_success r, s')
    ⇔
    s' = s ∧ ALL_DISTINCT ls -/
theorem check_dups_success {α β γ : Type} :
    ∀ l (f : α → β) ls (s : γ) r s', infer.check_dups l f ls s = (ml_monadBase.M_success r, s') ↔ s' = s
    ∧ HOL.ALL_DISTINCT ls := by
  intro l f ls s r s'
  induction ls with
  | nil => simp [check_dups, ml_monadBase.st_ex_return, ALL_DISTINCT, eq_comm]
  | cons x xs ih => by_cases h : x ∈ xs <;> simp_all [check_dups, failwith, ALL_DISTINCT, MEM, and_assoc, and_left_comm]

/- HOL4: (!l f tenvT tvs t r (s:'a) s'.
    type_name_check_subst l f tenvT tvs t s = (M_success r, s')
    ⇔
    s = s' ∧ r = type_name_subst tenvT t ∧
    check_freevars_ast tvs t ∧ check_type_names tenvT t) ∧
   (!l f tenvT tvs ts r (s:'a) s'.
    type_name_check_subst_list l f tenvT tvs ts s = (M_success r, s')
    ⇔
    s = s' ∧ r = MAP (type_name_subst tenvT) ts ∧
    EVERY (check_freevars_ast tvs) ts ∧ EVERY (check_type_names tenvT) ts) -/
end inferProps

namespace Aux.M3PartB
open HOL infer typeSystem «namespace»

theorem formattedSuccess {σ α : Type} (f : ast.tvarN → mlstring.mlstring)
    (m : ml_monadBase.M σ α (Option ast.locs × Sum mlstring.mlstring ast.tvarN)) (s u : σ) (v : α) :
    ((match m s with
      | (.M_success a, s') => (ml_monadBase.M_success a, s')
      | (.M_failure (loc, .inl msg), s') => (ml_monadBase.M_failure (loc, msg), s')
      | (.M_failure (loc, .inr tv), s') => (ml_monadBase.M_failure (loc, f tv), s')) = (.M_success v, u)) ↔
    m s = (.M_success v, u) := by
  rcases he : m s with ⟨r, st⟩
  cases r with
  | M_success => simp
  | M_failure p => rcases p with ⟨loc, msg⟩; cases msg <;> simp

theorem subSuccess {σ : Type} (l env vs) :
    (∀ t (s u : σ) r, type_name_check_sub l env vs t s = (.M_success r,u) ↔
      s = u ∧ r = type_name_subst env t ∧ check_freevars_ast vs t ∧ check_type_names env t) ∧
    (∀ ts (s u : σ) r, type_name_check_sub_list l env vs ts s = (.M_success r,u) ↔
      s = u ∧ r = MAP (type_name_subst env) ts ∧ EVERY (check_freevars_ast vs) ts ∧ EVERY (check_type_names env) ts) := by
  let T := fun t => ∀ (s u : σ) r, type_name_check_sub l env vs t s = (.M_success r,u) ↔
    s = u ∧ r = type_name_subst env t ∧ check_freevars_ast vs t ∧ check_type_names env t
  let L := fun ts => ∀ (s u : σ) r, type_name_check_sub_list l env vs ts s = (.M_success r,u) ↔
    s = u ∧ r = MAP (type_name_subst env) ts ∧ EVERY (check_freevars_ast vs) ts ∧ EVERY (check_type_names env) ts
  constructor
  all_goals intro t
  all_goals
    first
    | apply ast.ast_t.rec (motive_1 := T) (motive_2 := L) (t := t)
    | apply ast.ast_t.rec_1 (motive_1 := T) (motive_2 := L) (t := t)
  all_goals intros
  all_goals simp only [T,L] at *
  all_goals intros
  all_goals first | rw [type_name_check_sub] | rw [type_name_check_sub_list]
  all_goals try simp only [infer.instMonadAction, bind, pure, inferProps.st_ex_bind_success,
    inferProps.st_ex_return_success, inferProps.guard_success, type_name_subst, check_freevars_ast, check_type_names, MEM, LENGTH, MAP, EVERY] at *
  all_goals try simp_all only
  all_goals first | grind | (split <;> simp_all [inferProps.st_ex_bind_success, inferProps.st_ex_return_success, inferProps.guard_success, inferProps.failwith_success, infer.instMonadAction, bind, pure] <;> grind)

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

theorem type_name_check_subst_success {α : Type} :
    (∀ l f tenvT tvs t r (s : α) s', infer.type_name_check_subst l f tenvT tvs t s = (ml_monadBase.M_success r, s')
    ↔ s = s' ∧ r = typeSystem.type_name_subst tenvT t ∧ typeSystem.check_freevars_ast tvs t
    ∧ typeSystem.check_type_names tenvT t)
    ∧ (∀ l f tenvT tvs ts r (s : α) s', infer.type_name_check_subst_list l f tenvT tvs ts s = (ml_monadBase.M_success r, s')
    ↔ s = s' ∧ r = HOL.MAP (typeSystem.type_name_subst tenvT) ts ∧ HOL.EVERY (typeSystem.check_freevars_ast tvs) ts
    ∧ HOL.EVERY (typeSystem.check_type_names tenvT) ts) := by
  constructor
  · intro l f env vs t r s u
    exact (Aux.M3PartB.formattedSuccess f _ s u r).trans ((Aux.M3PartB.subSuccess l env vs).1 t s u r)
  · intro l f env vs t r s u
    exact (Aux.M3PartB.formattedSuccess f _ s u r).trans ((Aux.M3PartB.subSuccess l env vs).2 t s u r)

/- HOL4: !l tenvT tvs ts s s'.
   check_ctor_types l tenvT tvs ts s = (M_success (),s') ⇔
   s = s' ∧
   EVERY (λ(cn,ts).  EVERY (check_freevars_ast tvs) ts ∧
   EVERY (check_type_names tenvT) ts) ts -/
theorem check_ctor_types_success {α : Type} :
    ∀ l tenvT tvs ts (s : α) s', infer.check_ctor_types l tenvT tvs ts s = (ml_monadBase.M_success (), s') ↔ s = s'
    ∧ HOL.EVERY (fun (cn, ts) => HOL.EVERY (typeSystem.check_freevars_ast tvs) ts
    ∧ HOL.EVERY (typeSystem.check_type_names tenvT) ts) ts := by
  intro l env vs ts
  induction ts with
  | nil => simp [check_ctor_types,ml_monadBase.st_ex_return,EVERY]
  | cons c cs ih =>
    rcases c with ⟨n,ts⟩
    intros
    simp [check_ctor_types,infer.instMonadAction, bind, pure, st_ex_bind_success, st_ex_return_success, check_dups_success,type_name_check_subst_success.2,ih,EVERY] <;> grind

/- HOL4: check_dup_ctors (tvs,tn,condefs) = ALL_DISTINCT (MAP FST condefs) -/
theorem check_dup_ctors_thm :
    ∀ tvs tn condefs, semanticPrimitives.check_dup_ctors (tvs, tn, condefs)
    ↔ HOL.ALL_DISTINCT (HOL.MAP Prod.fst condefs) := by
  intro tvs tn cs
  unfold semanticPrimitives.check_dup_ctors
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c; simp_all [FOLDR, MAP]

/- HOL4: !l tenvT tds s s'.
   ALL_DISTINCT (MAP (FST o SND) tds) ⇒
   (check_ctors l tenvT tds s = (M_success (),s') ⇔
    s' = s ∧ check_ctor_tenv tenvT tds) -/
theorem check_ctors_success {α : Type} :
    ∀ l tenvT tds (s : α) s', HOL.ALL_DISTINCT (HOL.MAP (Prod.fst ∘ Prod.snd) tds)
    → (infer.check_ctors l tenvT tds s = (ml_monadBase.M_success (), s') ↔ s' = s
    ∧ typeSystem.check_ctor_tenv tenvT tds) := by
  intro l env ds
  induction ds with
  | nil => simp [check_ctors,check_ctor_tenv, ml_monadBase.st_ex_return,eq_comm]
  | cons d ds ih =>
    rcases d with ⟨vs,n,cs⟩
    intro s u h
    change (¬ _ ∈ _) ∧ _ at h
    have hctor (s₁ s₂ : α) (v : Unit) : check_ctor_types l env vs cs s₁ = (.M_success v,s₂) ↔ _ := check_ctor_types_success _ _ _ _ _ _
    simp only [check_ctors,infer.instMonadAction, bind, pure, st_ex_bind_success, st_ex_return_success, check_dups_success,hctor,check_ctor_tenv,check_dup_ctors_thm,ih _ _ h.2]
    have hn := h.1
    simp only [MAP,MEM,Function.comp_def] at hn ⊢
    grind

/- HOL4: !l tenvT tds s r s'.
    check_type_definition l tenvT tds s = (M_success r, s')
    ⇔
    s' = s ∧ check_ctor_tenv tenvT tds -/
theorem check_type_definition_success {α : Type} :
    ∀ l tenvT tds (s : α) r s', infer.check_type_definition l tenvT tds s = (ml_monadBase.M_success r, s') ↔ s' = s
    ∧ typeSystem.check_ctor_tenv tenvT tds := by
  intro l env ds s r u
  cases r
  simp only [check_type_definition,infer.instMonadAction, bind, pure, st_ex_bind_success, st_ex_return_success, check_dups_success]
  constructor
  · rintro ⟨_,_,⟨rfl,hd⟩,hh⟩
    exact (check_ctors_success _ _ _ _ _ hd).mp hh
  · rintro ⟨rfl,ht⟩
    have hd : ALL_DISTINCT (ds.map (fun p => p.2.1)) := by
      induction ds with
      | nil => trivial
      | cons d ds ih => rcases d with ⟨vs,n,cs⟩; exact ⟨ht.2.2.2.1,ih ht.2.2.2.2⟩
    exact ⟨(),_,⟨rfl,hd⟩,(check_ctors_success _ _ _ _ _ hd).mpr ⟨rfl,ht⟩⟩

/- HOL4: !opt f g v st st'.
  ((case opt of NONE => f | SOME x => g x) st = (M_success v, st')) =
  (((opt = NONE) ∧ (f st = (M_success v, st'))) ∨ (?x. (opt = SOME x) ∧ (g x st = (M_success v, st')))) -/
theorem option_case_eq {α β γ δ ε : Type} :
    ∀ (opt : Option α) (f : β → ml_monadBase.exc γ δ × ε) (g : α → β
    → ml_monadBase.exc γ δ × ε) v st st', ((match opt with | Option.none => f | Option.some x => g x) st = (ml_monadBase.M_success v, st')) = (opt = Option.none
    ∧ f st = (ml_monadBase.M_success v, st') ∨ (∃ x, opt = Option.some x ∧ g x st = (ml_monadBase.M_success v, st'))) := by
  intro opt
  cases opt <;> simp

/- HOL4: (∀v st v' st'. st_ex_return v st = (M_success v',st') ⇔ v = v' ∧ st = st') ∧
  (∀f g st st' v.
     st_ex_bind f g st = (M_success v,st') ⇔ ∃v' st''. f st = (M_success v',st'') ∧ g v' st'' = (M_success v,st')) ∧
  (∀f g st st' v.
     st_ex_ignore_bind f g st = (M_success v,st') ⇔ ∃v' st''. f st = (M_success v',st'') ∧ g st'' = (M_success v,st')) ∧
  (∀st t st'.
     fresh_uvar st = (M_success t,st') ⇔ t = Infer_Tuvar st.next_uvar ∧ st' = st with next_uvar := st.next_uvar + 1) ∧
  (∀t1 st1 t2 st2. apply_subst t1 st1 = (M_success t2,st2) ⇔ st2 = st1 ∧ t2 = t_walkstar st1.subst t1) ∧
  (∀l t1 t2 st st' x.
     add_constraint l t1 t2 st = (M_success x,st') ⇔
     x = () ∧ ∃s. t_unify st.subst t1 t2 = SOME s ∧ st' = st with subst := s) ∧
  (∀loc x err l st v st'. lookup_st_ex loc err x l st = (M_success v,st') ⇔ nsLookup l x = SOME v ∧ st = st') ∧
  (∀n st ts st'.
     n_fresh_uvar n st = (M_success ts,st') ⇔
     ts = MAP (λn. Infer_Tuvar (st.next_uvar + n)) (COUNT_LIST n) ∧ st' = st with next_uvar := st.next_uvar + n) ∧
  (∀l m st v st'. failwith l m st = (M_success v,st') ⇔ F) ∧
  (∀l ts1 ts2 st st' x.
     add_constraints l ts1 ts2 st = (M_success x,st') ⇔
     LENGTH ts1 = LENGTH ts2 ∧ x = () ∧ st.next_uvar = st'.next_uvar ∧ st.next_id = st'.next_id ∧
     pure_add_constraints st.subst (ZIP (ts1,ts2)) st'.subst) ∧ (∀v. v = ()) ∧
  (∀l tenvT tds s r s'. check_type_definition l tenvT tds s = (M_success r,s') ⇔ s' = s ∧ check_ctor_tenv tenvT tds) ∧
  (∀st v st'. get_next_uvar st = (M_success v,st') ⇔ v = st.next_uvar ∧ st = st') ∧
  (apply_subst_list ts st = (M_success v,st') ⇔
   st_ex_bind read (λst. st_ex_return (MAP (t_walkstar st.subst) ts)) st = (M_success v,st')) ∧
  (∀P l m st v st'. guard P l m st = (M_success v,st') ⇔ P ∧ v = () ∧ st = st') ∧ read = (λs. (M_success s,s)) ∧
  (∀opt f g v st st'.
     (case opt of NONE => f | SOME x => g x) st = (M_success v,st') ⇔
     opt = NONE ∧ f st = (M_success v,st') ∨ ∃x. opt = SOME x ∧ g x st = (M_success v,st')) ∧
  (∀l f ls s r s'. check_dups l f ls s = (M_success r,s') ⇔ s' = s ∧ ALL_DISTINCT ls) ∧
  ((∀l f tenvT tvs t r s s'.
      type_name_check_subst l f tenvT tvs t s = (M_success r,s') ⇔
      s = s' ∧ r = type_name_subst tenvT t ∧ check_freevars_ast tvs t ∧ check_type_names tenvT t) ∧
   ∀l f tenvT tvs ts r s s'.
     type_name_check_subst_list l f tenvT tvs ts s = (M_success r,s') ⇔
     s = s' ∧ r = MAP (type_name_subst tenvT) ts ∧ EVERY (check_freevars_ast tvs) ts ∧ EVERY (check_type_names tenvT) ts) ∧
  (∀l tenvT tvs ts s s'.
     check_ctor_types l tenvT tvs ts s = (M_success (),s') ⇔
     s = s' ∧ EVERY (λ(cn,ts). EVERY (check_freevars_ast tvs) ts ∧ EVERY (check_type_names tenvT) ts) ts) ∧
  (∀l tenvT tds s s'.
     ALL_DISTINCT (MAP (FST ∘ SND) tds) ⇒
     (check_ctors l tenvT tds s = (M_success (),s') ⇔ s' = s ∧ check_ctor_tenv tenvT tds)) ∧
  (infer_open l path ienv st = (M_success opened,st') ⇔ open_ienv path ienv = SOME opened ∧ st' = st) -/
theorem success_eqns {α β γ δ ε : Type} :
    ∀ ts st v st' l path ienv (openedState : α) opened openedStateNext, (∀ v st v' st', (ml_monadBase.st_ex_return (α := α) (σ := β) (ε := γ)) v st = (ml_monadBase.M_success v', st')
    ↔ v = v' ∧ st = st') ∧ (∀ f g st st' v, (ml_monadBase.st_ex_bind (σ := α) (α := β) (ε := γ) (β := δ)) f g st = (ml_monadBase.M_success v, st')
    ↔ (∃ v' st'', f st = (ml_monadBase.M_success v', st'') ∧ g v' st'' = (ml_monadBase.M_success v, st')))
    ∧ (∀ f g st st' v, (ml_monadBase.st_ex_ignore_bind (σ := α) (α := β) (ε := γ) (β := δ)) f g st = (ml_monadBase.M_success v, st')
    ↔ (∃ v' st'', f st = (ml_monadBase.M_success v', st'') ∧ g st'' = (ml_monadBase.M_success v, st')))
    ∧ (∀ st t st', (@infer.fresh_uvar α) st = (ml_monadBase.M_success t, st') ↔ t = infer_t.Infer_Tuvar st.next_uvar
    ∧ st' = { st with next_uvar := st.next_uvar + 1 })
    ∧ (∀ t1 st1 t2 st2, (@infer.apply_subst α) t1 st1 = (ml_monadBase.M_success t2, st2) ↔ st2 = st1
    ∧ t2 = unify.t_walkstar st1.subst t1)
    ∧ (∀ l t1 t2 st st' x, infer.add_constraint l t1 t2 st = (ml_monadBase.M_success x, st') ↔ x = ()
    ∧ (∃ s, unify.t_unify st.subst t1 t2 = Option.some s ∧ st' = { st with subst := s }))
    ∧ (∀ loc x err l st v st', (infer.lookup_st_ex (α := α) (σ := β)) loc err x l st = (ml_monadBase.M_success v, st')
    ↔ «namespace».nsLookup l x = Option.some v ∧ st = st')
    ∧ (∀ n st ts st', (@infer.n_fresh_uvar α) n st = (ml_monadBase.M_success ts, st')
    ↔ ts = HOL.MAP (fun n => infer_t.Infer_Tuvar (st.next_uvar + n)) (HOL.COUNT_LIST n)
    ∧ st' = { st with next_uvar := st.next_uvar + n })
    ∧ (∀ l m st v st', (infer.failwith (α := α) (σ := β) (β := γ)) l m st = (ml_monadBase.M_success v, st') ↔ False)
    ∧ (∀ l ts1 ts2 st st' x, infer.add_constraints l ts1 ts2 st = (ml_monadBase.M_success x, st')
    ↔ HOL.LENGTH ts1 = HOL.LENGTH ts2 ∧ x = () ∧ st.next_uvar = st'.next_uvar ∧ st.next_id = st'.next_id
    ∧ infer.pure_add_constraints st.subst (HOL.ZIP (ts1, ts2)) st'.subst) ∧ (∀ v, v = ())
    ∧ (∀ l tenvT tds s r s', (infer.check_type_definition (σ := α)) l tenvT tds s = (ml_monadBase.M_success r, s')
    ↔ s' = s ∧ typeSystem.check_ctor_tenv tenvT tds)
    ∧ (∀ st v st', (@infer.get_next_uvar α) st = (ml_monadBase.M_success v, st') ↔ v = st.next_uvar ∧ st = st')
    ∧ ((infer.apply_subst_list (ε := α)) ts st = (ml_monadBase.M_success v, st')
    ↔ ml_monadBase.st_ex_bind (infer.read (ε := α)) (fun st => ml_monadBase.st_ex_return (HOL.MAP (unify.t_walkstar st.subst) ts)) st = (ml_monadBase.M_success v, st'))
    ∧ (∀ P l m st v st', (infer.guard (α := α) (σ := β)) P l m st = (ml_monadBase.M_success v, st') ↔ P ∧ v = ()
    ∧ st = st') ∧ (infer.read (σ := α) (ε := β)) = (fun s => (ml_monadBase.M_success s, s)) ∧ (∀ (opt : Option α) (f : β
    → ml_monadBase.exc γ δ × ε) (g : α → β
    → ml_monadBase.exc γ δ × ε) v st st', (match opt with | Option.none => f | Option.some x => g x) st = (ml_monadBase.M_success v, st')
    ↔ opt = Option.none ∧ f st = (ml_monadBase.M_success v, st') ∨ (∃ x, opt = Option.some x
    ∧ g x st = (ml_monadBase.M_success v, st')))
    ∧ (∀ l f ls s r s', (infer.check_dups (α := α) (β := β) (σ := γ)) l f ls s = (ml_monadBase.M_success r, s')
    ↔ s' = s ∧ HOL.ALL_DISTINCT ls)
    ∧ ((∀ l f tenvT tvs t r s s', (infer.type_name_check_subst (σ := α)) l f tenvT tvs t s = (ml_monadBase.M_success r, s')
    ↔ s = s' ∧ r = typeSystem.type_name_subst tenvT t ∧ typeSystem.check_freevars_ast tvs t
    ∧ typeSystem.check_type_names tenvT t)
    ∧ (∀ l f tenvT tvs ts r s s', (infer.type_name_check_subst_list (σ := α)) l f tenvT tvs ts s = (ml_monadBase.M_success r, s')
    ↔ s = s' ∧ r = HOL.MAP (typeSystem.type_name_subst tenvT) ts ∧ HOL.EVERY (typeSystem.check_freevars_ast tvs) ts
    ∧ HOL.EVERY (typeSystem.check_type_names tenvT) ts))
    ∧ (∀ l tenvT tvs ts s s', (infer.check_ctor_types (σ := α)) l tenvT tvs ts s = (ml_monadBase.M_success (), s')
    ↔ s = s' ∧ HOL.EVERY (fun (cn, ts) => HOL.EVERY (typeSystem.check_freevars_ast tvs) ts
    ∧ HOL.EVERY (typeSystem.check_type_names tenvT) ts) ts)
    ∧ (∀ l tenvT tds s s', HOL.ALL_DISTINCT (HOL.MAP (Prod.fst ∘ Prod.snd) tds)
    → ((infer.check_ctors (σ := α)) l tenvT tds s = (ml_monadBase.M_success (), s') ↔ s' = s
    ∧ typeSystem.check_ctor_tenv tenvT tds))
    ∧ (infer.infer_open l path ienv openedState = (ml_monadBase.M_success opened, openedStateNext)
    ↔ infer.open_ienv path ienv = Option.some opened ∧ openedStateNext = openedState) := by
  intro ts st v st' l path ienv openedState opened openedStateNext
  simp only [st_ex_return_success, st_ex_bind_success, st_ex_ignore_bind_success, fresh_uvar_success, apply_subst_success, add_constraint_success, lookup_st_ex_success, n_fresh_uvar_success, failwith_success, add_constraints_success, check_type_definition_success, get_next_uvar_success, guard_success, option_case_eq, check_dups_success, type_name_check_subst_success.1, type_name_check_subst_success.2, check_ctor_types_success, check_ctors_success, iff_self, implies_true, true_and, and_true]
  refine ⟨?_,rfl,check_ctors_success,?_⟩
  · simp [apply_subst_list, infer.read] <;> grind
  · cases h : open_ienv path ienv <;> simp [infer_open,h,failwith,ml_monadBase.st_ex_return] <;> grind

/- HOL4: (!f v. (\(x,y). f x y) v = f (FST v) (SND v)) ∧
 (!f v. (\(x,y,z). f x y z) v = f (FST v) (FST (SND v)) (SND (SND v))) -/
theorem remove_pair_lem {α β γ δ ε ζ η : Type} :
    (∀ (f : α → β → γ) v, (fun (x, y) => f x y) v = f (Prod.fst v) (Prod.snd v)) ∧ (∀ (f : δ → ε → ζ
    → η) v, (fun (x, y, z) => f x y z) v = f (Prod.fst v) (Prod.fst (Prod.snd v)) (Prod.snd (Prod.snd v))) := by
  constructor <;> intros <;> rfl

/- HOL4: !l ienv funs ts st1 st2.
  (infer_funs l ienv funs st1 = (M_success ts, st2)) ⇒
  (LENGTH funs = LENGTH ts) -/
theorem infer_funs_length :
    ∀ l ienv funs ts st1 st2, infer.infer_funs l ienv funs st1 = (ml_monadBase.M_success ts, st2)
    → HOL.LENGTH funs = HOL.LENGTH ts := by
  intro l ie fs
  induction fs with
  | nil => intros; simp [infer_funs, st_ex_return_success] at *; grind
  | cons f fs ih =>
    rcases f with ⟨fn,x,e⟩
    intro ts st u h
    rw [infer_funs] at h
    simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success] at h
    obtain ⟨_,_,_,_,_,_,rs,_,hr,rfl,_⟩ := h
    simp [LENGTH,ih _ _ _ hr]

/- HOL4: (!l err tenvT fvs t (st:'a) r st'. type_name_check_subst l err tenvT fvs t st = (r,st') ⇒ st = st') ∧
  (!l err tenvT fvs ts (st:'a) r st'. type_name_check_subst_list l err tenvT fvs ts st = (r,st') ⇒ st = st') -/
theorem type_name_check_subst_state {α : Type} :
    (∀ l err tenvT fvs t (st : α) r st', infer.type_name_check_subst l err tenvT fvs t st = (r, st') → st = st')
    ∧ (∀ l err tenvT fvs ts (st : α) r st', infer.type_name_check_subst_list l err tenvT fvs ts st = (r, st')
    → st = st') := by
  let keeps {β ε : Type} (a : ml_monadBase.M α β ε) := ∀ s, (a s).2 = s
  have ret {β ε : Type} (v : β) : keeps (ml_monadBase.st_ex_return (ε := ε) v) := fun _ => rfl
  have fail {β ε : Type} l (v : ε) : keeps (infer.failwith (β := β) l v) := fun _ => rfl
  have guardK {ε : Type} (p : Prop) l (msg : ε) : keeps (infer.guard p l msg) := by
    unfold infer.guard
    split <;> intro s <;> rfl
  have bindK {β γ ε : Type} {a : ml_monadBase.M α β ε} {f : β → ml_monadBase.M α γ ε}
      (ha : keeps a) (hf : ∀ v, keeps (f v)) : keeps (ml_monadBase.st_ex_bind a f) := by
    intro s
    have hh := ha s
    rcases he : a s with ⟨r,u⟩
    simp [he] at hh
    cases r <;> simp [ml_monadBase.st_ex_bind,he,hh] <;> apply hf
  have raw (l env vs) : (∀ t, keeps (type_name_check_sub l env vs t)) ∧ (∀ ts, keeps (type_name_check_sub_list l env vs ts)) := by
    let P := fun t => keeps (type_name_check_sub l env vs t)
    let L := fun ts => keeps (type_name_check_sub_list l env vs ts)
    constructor <;> intro t
    all_goals first | apply ast.ast_t.rec (motive_1 := P) (motive_2 := L) (t := t) | apply ast.ast_t.rec_1 (motive_1 := P) (motive_2 := L) (t := t)
    all_goals intros
    all_goals simp only [P,L] at *
    all_goals first | rw [type_name_check_sub] | rw [type_name_check_sub_list]
    all_goals try simp only [infer.instMonadAction,bind,pure]
    all_goals repeat first | assumption | exact ret _ | exact guardK _ _ _ | exact fail _ _ | apply bindK | split | intro v
  have fmt {β : Type} (f : ast.tvarN → mlstring.mlstring)
      (a : ml_monadBase.M α β (Option ast.locs × Sum mlstring.mlstring ast.tvarN)) (ha : keeps a) (s : α) :
      ((match a s with
        | (.M_success v, u) => (ml_monadBase.M_success v,u)
        | (.M_failure (loc,.inl msg),u) => (ml_monadBase.M_failure (loc,msg),u)
        | (.M_failure (loc,.inr tv),u) => (ml_monadBase.M_failure (loc,f tv),u))).2 = s := by
    have hh := ha s
    rcases he : a s with ⟨r,u⟩
    rw [he] at hh
    cases r with
    | M_success => exact hh
    | M_failure p => rcases p with ⟨loc,msg⟩; cases msg <;> exact hh
  constructor <;> intro l f env vs t s r u h
  · exact (fmt f _ ((raw l env vs).1 t) s).symm.trans (congrArg Prod.snd h)
  · exact (fmt f _ ((raw l env vs).2 t) s).symm.trans (congrArg Prod.snd h)

/- HOL4: (!l cenv p st t env st'.
    (infer_p l cenv p st = (M_success (t,env), st'))
    ⇒
    (pat_bindings p = MAP FST env)) ∧
 (!l cenv ps st ts env st'.
    (infer_ps l cenv ps st = (M_success (ts,env), st'))
    ⇒
    (pats_bindings ps = MAP FST env)) -/
end inferProps

namespace Aux.M3PartB
open HOL infer infer_t

def advances (s u : infer_st) : Prop :=
  s.next_id = u.next_id ∧ s.next_uvar ≤ u.next_uvar ∧ ∃ cs, pure_add_constraints s.subst cs u.subst

theorem appendConstraints {s m u} (xs ys) (hx : pure_add_constraints s xs m)
    (hy : pure_add_constraints m ys u) : pure_add_constraints s (xs ++ ys) u := by
  induction xs generalizing s with
  | nil => cases hx; exact hy
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    obtain ⟨v,hv,ht⟩ := hx
    exact ⟨v,hv,ih ht⟩

theorem advancesTrans {s m u} (h : advances s m) (h' : advances m u) : advances s u := by
  obtain ⟨hi,hn,xs,hx⟩ := h
  obtain ⟨hi',hn',ys,hy⟩ := h'
  exact ⟨hi.trans hi',Nat.le_trans hn hn',_,appendConstraints xs ys hx hy⟩

theorem advancesSame (s : infer_st) : advances s s := ⟨rfl,Nat.le_refl _,[],rfl⟩

theorem advancesFresh (s : infer_st) (n : Nat) :
    advances s {s with next_uvar := s.next_uvar + n} := ⟨rfl,Nat.le_add_right _ _,[],rfl⟩

theorem advancesAdd {s : infer_st} {t v m} (h : unify.t_unify s.subst t v = some m) :
    advances s {s with subst := m} := ⟨rfl,Nat.le_refl _,[(t,v)],m,h,rfl⟩

theorem patternFacts (l ie) :
    (∀ p st t bs u, infer_p l ie p st = (.M_success (t,bs),u) →
      ast.pat_bindings p = bs.map Prod.fst ∧ advances st u) ∧
    (∀ ps st ts bs u, infer_ps l ie ps st = (.M_success (ts,bs),u) →
      ast.pats_bindings ps = bs.map Prod.fst ∧ advances st u) := by
  let P := fun p => ∀ st t bs u, infer_p l ie p st = (.M_success (t,bs),u) →
    ast.pat_bindings p = bs.map Prod.fst ∧ advances st u
  let L := fun ps => ∀ st ts bs u, infer_ps l ie ps st = (.M_success (ts,bs),u) →
    ast.pats_bindings ps = bs.map Prod.fst ∧ advances st u
  constructor
  all_goals intro t
  all_goals first | apply infer.infer_p.induct P L | apply infer.infer_ps.induct P L
  all_goals intros
  all_goals simp only [P,L] at *
  all_goals intro st ty bs u h
  all_goals first | rw [infer_p] at h | rw [infer_ps] at h
  all_goals simp only [infer.instMonadAction, bind, pure, inferProps.st_ex_bind_success, inferProps.st_ex_return_success,
    inferProps.lookup_st_ex_success, inferProps.fresh_uvar_success, inferProps.n_fresh_uvar_success,
    inferProps.add_constraint_success, inferProps.add_constraints_success, inferProps.guard_success,
    inferProps.type_name_check_subst_success.1, inferProps.failwith_success, Prod.exists, Prod.mk.injEq] at h
  all_goals simp only [ast.pat_bindings,ast.pats_bindings]
  all_goals grind [advancesSame, advancesFresh, advancesAdd, advancesTrans, advances]

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

theorem infer_p_bindings :
    (∀ l cenv p st t env st', infer.infer_p l cenv p st = (ml_monadBase.M_success (t, env), st')
    → ast.pat_bindings p = HOL.MAP Prod.fst env)
    ∧ (∀ l cenv ps st ts env st', infer.infer_ps l cenv ps st = (ml_monadBase.M_success (ts, env), st')
    → ast.pats_bindings ps = HOL.MAP Prod.fst env) := by
  constructor
  · intro l ie p st t bs u h
    exact ((Aux.M3PartB.patternFacts l ie).1 p st t bs u h).1
  · intro l ie p st t bs u h
    exact ((Aux.M3PartB.patternFacts l ie).2 p st t bs u h).1

/- HOL4: !s1 ts s2 t1 t2.
  t_wfs s1 ∧
  pure_add_constraints s1 ts s2 ∧
  (t_walkstar s1 t1 = t_walkstar s1 t2)
  ⇒
  (t_walkstar s2 t1 = t_walkstar s2 t2) -/
theorem pure_add_constraints_append2 :
    ∀ s1 ts s2 t1 t2, unify.t_wfs s1 ∧ infer.pure_add_constraints s1 ts s2
    ∧ unify.t_walkstar s1 t1 = unify.t_walkstar s1 t2 → unify.t_walkstar s2 t1 = unify.t_walkstar s2 t2 := by
  intro s ts
  induction ts generalizing s with
  | nil => rintro s' t u ⟨_, rfl, h⟩; exact h
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    rintro s' t u ⟨hw, ⟨sm,hu,hp⟩, he⟩
    exact ih sm s' t u ⟨unify.t_unify_wfs _ _ _ _ ⟨hw,hu⟩, hp, unify.t_unify_apply2 _ _ _ _ _ _ ⟨hw,hu,he⟩⟩

/- HOL4: !s1 ts s2.
  t_wfs s1 ∧
  pure_add_constraints s1 ts s2
  ⇒
  MAP (t_walkstar s2 o FST) ts = MAP (t_walkstar s2 o SND) ts -/
theorem pure_add_constraints_apply :
    ∀ s1 ts s2, unify.t_wfs s1 ∧ infer.pure_add_constraints s1 ts s2
    → HOL.MAP (unify.t_walkstar s2 ∘ Prod.fst) ts = HOL.MAP (unify.t_walkstar s2 ∘ Prod.snd) ts := by
  intro s ts
  induction ts generalizing s with
  | nil => intros; rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    rintro s' ⟨hw,⟨sm,hu,hp⟩⟩
    have hm := unify.t_unify_wfs _ _ _ _ ⟨hw,hu⟩
    simp only [MAP,List.map_cons,Function.comp_apply,Prod.fst,Prod.snd]
    rw [pure_add_constraints_append2 sm ps s' a b ⟨hm,hp,unify.t_unify_apply _ _ _ _ ⟨hw,hu⟩⟩]
    exact congrArg (List.cons _) (ih sm s' ⟨hm,hp⟩)

/- HOL4: !s1 ts1 s3 ts2.
  pure_add_constraints s1 (ts1 ++ ts2) s3
  =
  (?s2. pure_add_constraints s1 ts1 s2 ∧ pure_add_constraints s2 ts2 s3) -/
theorem pure_add_constraints_append :
    ∀ s1 ts1 s3 ts2, infer.pure_add_constraints s1 (ts1 ++ ts2) s3 ↔ (∃ s2, infer.pure_add_constraints s1 ts1 s2
    ∧ infer.pure_add_constraints s2 ts2 s3) := by
  intro s ts
  induction ts generalizing s with
  | nil => simp [pure_add_constraints]
  | cons p ps ih =>
    rcases p with ⟨t,u⟩
    simp only [List.cons_append, pure_add_constraints, ih]
    grind

/- HOL4: (!l cenv p st t env st'.
    (infer_p l cenv p st = (M_success (t,env), st'))
    ⇒
    (?ts. pure_add_constraints st.subst ts st'.subst)) ∧
 (!l cenv ps st ts env st'.
    (infer_ps l cenv ps st = (M_success (ts,env), st'))
    ⇒
    (?ts'. pure_add_constraints st.subst ts' st'.subst)) -/
theorem infer_p_constraints :
    (∀ l cenv p st t env st', infer.infer_p l cenv p st = (ml_monadBase.M_success (t, env), st')
    → (∃ ts, infer.pure_add_constraints st.subst ts st'.subst))
    ∧ (∀ l cenv ps st ts env st', infer.infer_ps l cenv ps st = (ml_monadBase.M_success (ts, env), st')
    → (∃ ts', infer.pure_add_constraints st.subst ts' st'.subst)) := by
  constructor
  · intro l ie p st t bs u h
    exact ((Aux.M3PartB.patternFacts l ie).1 p st t bs u h).2.2.2
  · intro l ie p st t bs u h
    exact ((Aux.M3PartB.patternFacts l ie).2 p st t bs u h).2.2.2

/- HOL4: t_of ty = Tapp [] (t_num_of ty) -/
theorem t_of_t_num_of :
    ∀ ty, typeSystem.t_of ty = typeSystem.Tapp [] (infer.t_num_of ty) := by
  intro ty
  cases ty <;> first | rfl | (rename_i w; cases w <;> rfl)

/- HOL4: (!l ienv sa t st st'.
    (infer_shape l ienv sa t st = (M_success (), st'))
    ⇒
    (?ts. pure_add_constraints st.subst ts st'.subst)) ∧
 (!l ienv sas ts st st'.
    (infer_shapes l ienv sas ts st = (M_success (), st'))
    ⇒
    (?ts'. pure_add_constraints st.subst ts' st'.subst)) -/
end inferProps

namespace Aux.M3PartB
open HOL infer infer_t

theorem shapeFacts (l ie) :
    (∀ sa t st u, infer_shape l ie sa t st = (.M_success (),u) → advances st u) ∧
    (∀ sas ts st u, infer_shapes l ie sas ts st = (.M_success (),u) → advances st u) := by
  let P := fun sa t => ∀ st u, infer_shape l ie sa t st = (.M_success (),u) → advances st u
  let L := fun sas ts => ∀ st u, infer_shapes l ie sas ts st = (.M_success (),u) → advances st u
  constructor
  all_goals intro sa t
  all_goals first | apply infer.infer_shape.induct P L | apply infer.infer_shapes.induct P L
  all_goals intros
  all_goals simp only [P,L] at *
  all_goals intro st u h
  all_goals first | rw [infer_shape] at h | rw [infer_shapes] at h
  all_goals simp only [infer.instMonadAction, bind, pure, inferProps.st_ex_ignore_bind_success,
    inferProps.st_ex_bind_success, inferProps.st_ex_return_success, inferProps.fresh_uvar_success,
    inferProps.n_fresh_uvar_success, inferProps.add_constraint_success, inferProps.failwith_success,
    Prod.exists, Prod.mk.injEq] at h
  all_goals have hp := (patternFacts l ie).1
  all_goals grind [advancesSame, advancesFresh, advancesAdd, advancesTrans, advances]

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

theorem infer_shape_constraints :
    (∀ l ienv sa t st st', infer.infer_shape l ienv sa t st = (ml_monadBase.M_success (), st')
    → (∃ ts, infer.pure_add_constraints st.subst ts st'.subst))
    ∧ (∀ l ienv sas ts st st', infer.infer_shapes l ienv sas ts st = (ml_monadBase.M_success (), st')
    → (∃ ts', infer.pure_add_constraints st.subst ts' st'.subst)) := by
  constructor
  · intro l ie sa t st u h
    exact ((Aux.M3PartB.shapeFacts l ie).1 sa t st u h).2.2
  · intro l ie sa t st u h
    exact ((Aux.M3PartB.shapeFacts l ie).2 sa t st u h).2.2

/- HOL4: (!l ienv e st st' t.
    (infer_e l ienv e st = (M_success t, st'))
    ⇒
    (?ts. pure_add_constraints st.subst ts st'.subst)) ∧
 (!l ienv es st st' ts.
    (infer_es l ienv es st = (M_success ts, st'))
    ⇒
    (?ts. pure_add_constraints st.subst ts st'.subst)) ∧
 (!l ienv pes t1 t2 st st'.
    (infer_pes l ienv pes t1 t2 st = (M_success (), st'))
    ⇒
    (?ts. pure_add_constraints st.subst ts st'.subst)) ∧
 (!l ienv funs st st' ts'.
    (infer_funs l ienv funs st = (M_success ts', st'))
    ⇒
    (?ts. pure_add_constraints st.subst ts st'.subst)) -/
end inferProps

namespace Aux.M3PartB
open HOL infer infer_t ml_monadBase

set_option maxHeartbeats 1500000 in
theorem opAdvances {l op ts st t u} (h : constrain_op l op ts st = (.M_success t,u)) : advances st u := by
  unfold constrain_op at h
  generalize hb : op_simple_constraints op = z at h
  rcases z with ⟨b,ar,rt⟩
  dsimp only at h
  · split at h
    · split at h
      · simp [inferProps.failwith_success] at h
      · simp only [inferProps.st_ex_ignore_bind_success, inferProps.st_ex_return_success,
          inferProps.add_constraints_success] at h
        grind [advances]
    · split at h <;> simp only [infer.instMonadAction, bind, pure, inferProps.st_ex_bind_success,
        inferProps.st_ex_return_success, inferProps.fresh_uvar_success, inferProps.add_constraint_success,
        inferProps.failwith_success] at h
      all_goals have hf := advancesFresh st 1
      all_goals grind [advancesSame, advancesAdd, → advancesTrans]

theorem openState {l path ie st t u} (h : @infer_open infer_st l path ie st = (.M_success t,u)) : st = u := by
  unfold infer_open at h
  cases hopt : open_ienv path ie <;> simp_all [inferProps.failwith_success, inferProps.st_ex_return_success]

def advancing {β : Type} (a : infer_st → ml_monadBase.exc β (Option ast.locs × mlstring.mlstring) × infer_st) : Prop :=
  ∀ st t u, a st = (.M_success t,u) → advances st u

set_option maxHeartbeats 1800000 in
theorem exprAdvances :
    (∀ l ie e, advancing (infer_e l ie e)) ∧
    (∀ l ie fs, advancing (infer_funs l ie fs)) ∧
    (∀ l ie es, advancing (infer_es l ie es)) ∧
    (∀ l ie pes t1 t2, advancing (infer_pes l ie pes t1 t2)) := by
  apply infer.infer_e.mutual_induct
    (fun l ie e => advancing (infer_e l ie e)) (fun l ie fs => advancing (infer_funs l ie fs))
    (fun l ie es => advancing (infer_es l ie es)) (fun l ie pes a b => advancing (infer_pes l ie pes a b))
  all_goals intros
  all_goals simp only [advancing] at *
  all_goals intro st t u h
  all_goals first | rw [infer_e] at h | rw [infer_es] at h | rw [infer_funs] at h | rw [infer_pes] at h
  all_goals try simp only [*, Bool.false_eq_true, if_true, if_false, infer.instMonadAction, bind, pure,
    inferProps.st_ex_ignore_bind_success, inferProps.st_ex_bind_success, inferProps.st_ex_return_success,
    inferProps.lookup_st_ex_success, inferProps.fresh_uvar_success, inferProps.n_fresh_uvar_success,
    inferProps.add_constraint_success, inferProps.add_constraints_success, inferProps.check_dups_success,
    inferProps.guard_success, inferProps.type_name_check_subst_success.1, inferProps.failwith_success,
    Prod.exists, Prod.mk.injEq] at h
  case case20 =>
    rename_i l ie fs e ihf ihe
    obtain ⟨_,_,⟨rfl,_⟩,vs,_,⟨_,rfl⟩,ts,v,hf,_,w,⟨_,_,hn,hi,hc⟩,he⟩ := h
    exact advancesTrans (advancesFresh _ _) (advancesTrans (ihf vs _ _ _ hf)
      (advancesTrans (show advances v w from ⟨hi,Nat.le_of_eq hn,_,hc⟩) (ihe vs _ _ _ he)))
  all_goals try solve | grind [advancesSame, advancesFresh, advancesAdd, advancesTrans, opAdvances, openState]
  all_goals have hp := fun l ie => (patternFacts l ie).1
  all_goals have hs := fun l ie => (shapeFacts l ie).1
  all_goals grind [advancesSame, advancesFresh, advancesAdd, advancesTrans, advances]

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

theorem infer_e_constraints :
    (∀ l ienv e st st' t, infer.infer_e l ienv e st = (ml_monadBase.M_success t, st')
    → (∃ ts, infer.pure_add_constraints st.subst ts st'.subst))
    ∧ (∀ l ienv es st st' ts, infer.infer_es l ienv es st = (ml_monadBase.M_success ts, st')
    → (∃ ts, infer.pure_add_constraints st.subst ts st'.subst))
    ∧ (∀ l ienv pes t1 t2 st st', infer.infer_pes l ienv pes t1 t2 st = (ml_monadBase.M_success (), st')
    → (∃ ts, infer.pure_add_constraints st.subst ts st'.subst))
    ∧ (∀ l ienv funs st st' ts', infer.infer_funs l ienv funs st = (ml_monadBase.M_success ts', st')
    → (∃ ts, infer.pure_add_constraints st.subst ts st'.subst)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro l ie e st u t h
    exact (Aux.M3PartB.exprAdvances.1 l ie e st t u h).2.2
  · intro l ie es st u t h
    exact (Aux.M3PartB.exprAdvances.2.2.1 l ie es st t u h).2.2
  · intro l ie pes a b st u h
    exact (Aux.M3PartB.exprAdvances.2.2.2 l ie pes a b st () u h).2.2
  · intro l ie fs st u t h
    exact (Aux.M3PartB.exprAdvances.2.1 l ie fs st t u h).2.2

/- HOL4: !s1 ts s2.
  pure_add_constraints s1 ts s2 ∧
  t_wfs s1
  ⇒
  t_wfs s2 -/
theorem pure_add_constraints_wfs :
    ∀ s1 ts s2, infer.pure_add_constraints s1 ts s2 ∧ unify.t_wfs s1 → unify.t_wfs s2 := by
  intro s ts
  induction ts generalizing s with
  | nil => rintro s' ⟨rfl, h⟩; exact h
  | cons p ps ih =>
    rcases p with ⟨t,u⟩
    rintro s' ⟨⟨sm, hu, hp⟩, h⟩
    exact ih sm s' ⟨hp, unify.t_unify_wfs _ _ _ _ ⟨h, hu⟩⟩

/- HOL4: (!l cenv p st t env st'.
    (infer_p l cenv p st = (M_success (t,env), st'))
    ⇒
    st.next_uvar ≤ st'.next_uvar) ∧
 (!l cenv ps st ts env st'.
    (infer_ps l cenv ps st = (M_success (ts,env), st'))
    ⇒
    st.next_uvar ≤ st'.next_uvar) -/
theorem infer_p_next_uvar_mono :
    (∀ l cenv p st t env st', infer.infer_p l cenv p st = (ml_monadBase.M_success (t, env), st')
    → st.next_uvar ≤ st'.next_uvar)
    ∧ (∀ l cenv ps st ts env st', infer.infer_ps l cenv ps st = (ml_monadBase.M_success (ts, env), st')
    → st.next_uvar ≤ st'.next_uvar) := by
  constructor
  · intro l ie p st t bs u h
    exact ((Aux.M3PartB.patternFacts l ie).1 p st t bs u h).2.2.1
  · intro l ie p st t bs u h
    exact ((Aux.M3PartB.patternFacts l ie).2 p st t bs u h).2.2.1

/- HOL4: (!l ienv sa t st st'.
    (infer_shape l ienv sa t st = (M_success (), st'))
    ⇒
    st.next_uvar ≤ st'.next_uvar) ∧
 (!l ienv sas ts st st'.
    (infer_shapes l ienv sas ts st = (M_success (), st'))
    ⇒
    st.next_uvar ≤ st'.next_uvar) -/
theorem infer_shape_next_uvar_mono :
    (∀ l ienv sa t st st', infer.infer_shape l ienv sa t st = (ml_monadBase.M_success (), st')
    → st.next_uvar ≤ st'.next_uvar)
    ∧ (∀ l ienv sas ts st st', infer.infer_shapes l ienv sas ts st = (ml_monadBase.M_success (), st')
    → st.next_uvar ≤ st'.next_uvar) := by
  constructor
  · intro l ie sa t st u h
    exact ((Aux.M3PartB.shapeFacts l ie).1 sa t st u h).2.1
  · intro l ie sa t st u h
    exact ((Aux.M3PartB.shapeFacts l ie).2 sa t st u h).2.1

/- HOL4: (!l ienv e st st' t.
    (infer_e l ienv e st = (M_success t, st'))
    ⇒
    st.next_uvar ≤ st'.next_uvar) ∧
 (!l ienv es st st' ts.
    (infer_es l ienv es st = (M_success ts, st'))
    ⇒
    st.next_uvar ≤ st'.next_uvar) ∧
 (!l ienv pes t1 t2 st st'.
    (infer_pes l ienv pes t1 t2 st = (M_success (), st'))
    ⇒
    st.next_uvar ≤ st'.next_uvar) ∧
 (!l ienv funs st st' ts.
    (infer_funs l ienv funs st = (M_success ts, st'))
    ⇒
    st.next_uvar ≤ st'.next_uvar) -/
theorem infer_e_next_uvar_mono :
    (∀ l ienv e st st' t, infer.infer_e l ienv e st = (ml_monadBase.M_success t, st') → st.next_uvar ≤ st'.next_uvar)
    ∧ (∀ l ienv es st st' ts, infer.infer_es l ienv es st = (ml_monadBase.M_success ts, st')
    → st.next_uvar ≤ st'.next_uvar)
    ∧ (∀ l ienv pes t1 t2 st st', infer.infer_pes l ienv pes t1 t2 st = (ml_monadBase.M_success (), st')
    → st.next_uvar ≤ st'.next_uvar)
    ∧ (∀ l ienv funs st st' ts, infer.infer_funs l ienv funs st = (ml_monadBase.M_success ts, st')
    → st.next_uvar ≤ st'.next_uvar) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro l ie e st u t h
    exact (Aux.M3PartB.exprAdvances.1 l ie e st t u h).2.1
  · intro l ie es st u t h
    exact (Aux.M3PartB.exprAdvances.2.2.1 l ie es st t u h).2.1
  · intro l ie pes a b st u h
    exact (Aux.M3PartB.exprAdvances.2.2.2 l ie pes a b st () u h).2.1
  · intro l ie fs st u t h
    exact (Aux.M3PartB.exprAdvances.2.1 l ie fs st t u h).2.1

/- HOL4: (!l cenv p st t env st'.
    t_wfs st.subst ∧
    (infer_p l cenv p st = (M_success (t,env), st'))
    ⇒
    t_wfs st'.subst) ∧
 (!l cenv ps st ts env st'.
    t_wfs st.subst ∧
    (infer_ps l cenv ps st = (M_success (ts,env), st'))
    ⇒
   t_wfs st'.subst) -/
theorem infer_p_wfs :
    (∀ l cenv p st t env st', unify.t_wfs st.subst
    ∧ infer.infer_p l cenv p st = (ml_monadBase.M_success (t, env), st') → unify.t_wfs st'.subst)
    ∧ (∀ l cenv ps st ts env st', unify.t_wfs st.subst
    ∧ infer.infer_ps l cenv ps st = (ml_monadBase.M_success (ts, env), st') → unify.t_wfs st'.subst) := by
  repeat' apply And.intro
  · rintro l env p st t vs st' ⟨hw, he⟩
    obtain ⟨_, hc⟩ := infer_p_constraints.1 _ _ _ _ _ _ _ he
    exact pure_add_constraints_wfs _ _ _ ⟨hc, hw⟩
  · rintro l env ps st ts vs st' ⟨hw, he⟩
    obtain ⟨_, hc⟩ := infer_p_constraints.2 _ _ _ _ _ _ _ he
    exact pure_add_constraints_wfs _ _ _ ⟨hc, hw⟩

/- HOL4: (!l ienv sa t st st'.
    infer_shape l ienv sa t st = (M_success (), st') ∧
    t_wfs st.subst
    ⇒
    t_wfs st'.subst) ∧
 (!l ienv sas ts st st'.
    infer_shapes l ienv sas ts st = (M_success (), st') ∧
    t_wfs st.subst
    ⇒
    t_wfs st'.subst) -/
theorem infer_shape_wfs :
    (∀ l ienv sa t st st', infer.infer_shape l ienv sa t st = (ml_monadBase.M_success (), st') ∧ unify.t_wfs st.subst
    → unify.t_wfs st'.subst)
    ∧ (∀ l ienv sas ts st st', infer.infer_shapes l ienv sas ts st = (ml_monadBase.M_success (), st')
    ∧ unify.t_wfs st.subst → unify.t_wfs st'.subst) := by
  repeat' apply And.intro
  · rintro l env sa t st st' ⟨he, hw⟩
    obtain ⟨_, hc⟩ := infer_shape_constraints.1 _ _ _ _ _ _ he
    exact pure_add_constraints_wfs _ _ _ ⟨hc, hw⟩
  · rintro l env sas ts st st' ⟨he, hw⟩
    obtain ⟨_, hc⟩ := infer_shape_constraints.2 _ _ _ _ _ _ he
    exact pure_add_constraints_wfs _ _ _ ⟨hc, hw⟩

/- HOL4: (!l ienv e st st' t.
    infer_e l ienv e st = (M_success t, st') ∧
    t_wfs st.subst
    ⇒
    t_wfs st'.subst) ∧
 (!l ienv es st st' ts.
    infer_es l ienv es st = (M_success ts, st') ∧
    t_wfs st.subst
    ⇒
    t_wfs st'.subst) ∧
 (!l ienv pes t1 t2 st st'.
    infer_pes l ienv pes t1 t2 st = (M_success (), st') ∧
    t_wfs st.subst
    ⇒
    t_wfs st'.subst) ∧
 (!l ienv funs st st' ts'.
    infer_funs l ienv funs st = (M_success ts', st') ∧
    t_wfs st.subst
    ⇒
    t_wfs st'.subst) -/
theorem infer_e_wfs :
    (∀ l ienv e st st' t, infer.infer_e l ienv e st = (ml_monadBase.M_success t, st') ∧ unify.t_wfs st.subst
    → unify.t_wfs st'.subst) ∧ (∀ l ienv es st st' ts, infer.infer_es l ienv es st = (ml_monadBase.M_success ts, st')
    ∧ unify.t_wfs st.subst → unify.t_wfs st'.subst)
    ∧ (∀ l ienv pes t1 t2 st st', infer.infer_pes l ienv pes t1 t2 st = (ml_monadBase.M_success (), st')
    ∧ unify.t_wfs st.subst → unify.t_wfs st'.subst)
    ∧ (∀ l ienv funs st st' ts', infer.infer_funs l ienv funs st = (ml_monadBase.M_success ts', st')
    ∧ unify.t_wfs st.subst → unify.t_wfs st'.subst) := by
  repeat' apply And.intro
  · rintro l env e st st' t ⟨he, hw⟩
    obtain ⟨_, hc⟩ := infer_e_constraints.1 _ _ _ _ _ _ he
    exact pure_add_constraints_wfs _ _ _ ⟨hc, hw⟩
  · rintro l env es st st' ts ⟨he, hw⟩
    obtain ⟨_, hc⟩ := infer_e_constraints.2.1 _ _ _ _ _ _ he
    exact pure_add_constraints_wfs _ _ _ ⟨hc, hw⟩
  · rintro l env ps t u st st' ⟨he, hw⟩
    obtain ⟨_, hc⟩ := infer_e_constraints.2.2.1 _ _ _ _ _ _ _ he
    exact pure_add_constraints_wfs _ _ _ ⟨hc, hw⟩
  · rintro l env fs st st' ts ⟨he, hw⟩
    obtain ⟨_, hc⟩ := infer_e_constraints.2.2.2 _ _ _ _ _ _ he
    exact pure_add_constraints_wfs _ _ _ ⟨hc, hw⟩

/- HOL4: (!t tvs. check_t tvs {} t ⇒ !uvs. check_t tvs uvs t) ∧
 (!ts tvs. EVERY (check_t tvs {}) ts ⇒ !uvs. EVERY (check_t tvs uvs) ts) -/
theorem check_t_more :
    (∀ t tvs, infer.check_t tvs HOL.EMPTY t → (∀ uvs, infer.check_t tvs uvs t))
    ∧ (∀ ts tvs, HOL.EVERY (infer.check_t tvs HOL.EMPTY) ts → (∀ uvs, HOL.EVERY (infer.check_t tvs uvs) ts)) := by
  constructor
  · intros
    apply Aux.M3PartB.checkMono _ _ _ ‹_›
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption
  · simp only [Aux.EVERY_iff]
    intros
    apply Aux.M3PartB.checkMono _ _ _ (by solve_by_elim)
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption

/- HOL4: (!t tvs uvs. check_t tvs uvs t ⇒ !tvs'. check_t (tvs' + tvs) uvs t) ∧
 (!ts tvs uvs. EVERY (check_t tvs uvs) ts ⇒ !tvs'. EVERY (check_t (tvs' + tvs) uvs) ts) -/
theorem check_t_more2 :
    (∀ t tvs uvs, infer.check_t tvs uvs t → (∀ tvs', infer.check_t (tvs' + tvs) uvs t))
    ∧ (∀ ts tvs uvs, HOL.EVERY (infer.check_t tvs uvs) ts → (∀ tvs', HOL.EVERY (infer.check_t (tvs' + tvs) uvs) ts)) := by
  constructor
  · intros
    apply Aux.M3PartB.checkMono _ _ _ ‹_›
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption
  · simp only [Aux.EVERY_iff]
    intros
    apply Aux.M3PartB.checkMono _ _ _ (by solve_by_elim)
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption

/- HOL4: (!t uvs tvs. check_t tvs (count uvs) t ⇒ !uvs'. check_t tvs (count (uvs + uvs')) t) ∧
 (!ts uvs tvs. EVERY (check_t tvs (count uvs)) ts ⇒ !uvs'. EVERY (check_t tvs (count (uvs + uvs'))) ts) -/
theorem check_t_more3 :
    (∀ t uvs tvs, infer.check_t tvs (HOL.count uvs) t → (∀ uvs', infer.check_t tvs (HOL.count (uvs + uvs')) t))
    ∧ (∀ ts uvs tvs, HOL.EVERY (infer.check_t tvs (HOL.count uvs)) ts
    → (∀ uvs', HOL.EVERY (infer.check_t tvs (HOL.count (uvs + uvs'))) ts)) := by
  constructor
  · intros
    apply Aux.M3PartB.checkMono _ _ _ ‹_›
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption
  · simp only [Aux.EVERY_iff]
    intros
    apply Aux.M3PartB.checkMono _ _ _ (by solve_by_elim)
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption

/- HOL4: (!t uvs tvs. check_t tvs (count uvs) t ⇒ !uvs'. uvs ≤ uvs' ⇒ check_t tvs (count uvs') t) ∧
 (!ts uvs tvs. EVERY (check_t tvs (count uvs)) ts ⇒ !uvs'. uvs ≤ uvs' ⇒ EVERY (check_t tvs (count uvs')) ts) -/
theorem check_t_more4 :
    (∀ t uvs tvs, infer.check_t tvs (HOL.count uvs) t → (∀ uvs', uvs ≤ uvs' → infer.check_t tvs (HOL.count uvs') t))
    ∧ (∀ ts uvs tvs, HOL.EVERY (infer.check_t tvs (HOL.count uvs)) ts → (∀ uvs', uvs ≤ uvs'
    → HOL.EVERY (infer.check_t tvs (HOL.count uvs')) ts)) := by
  constructor
  · intros
    apply Aux.M3PartB.checkMono _ _ _ ‹_›
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption
  · simp only [Aux.EVERY_iff]
    intros
    apply Aux.M3PartB.checkMono _ _ _ (by solve_by_elim)
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption

/- HOL4: (!t uvs tvs. check_t tvs uvs t ⇒ !uvs'. uvs ⊆ uvs' ⇒ check_t tvs uvs' t) ∧
 (!ts uvs tvs. EVERY (check_t tvs uvs) ts ⇒ !uvs'. uvs ⊆ uvs' ⇒ EVERY (check_t tvs uvs') ts) -/
theorem check_t_more5 :
    (∀ t uvs tvs, infer.check_t tvs uvs t → (∀ uvs', HOL.SUBSET uvs uvs' → infer.check_t tvs uvs' t))
    ∧ (∀ ts uvs tvs, HOL.EVERY (infer.check_t tvs uvs) ts → (∀ uvs', HOL.SUBSET uvs uvs'
    → HOL.EVERY (infer.check_t tvs uvs') ts)) := by
  constructor
  · intros
    apply Aux.M3PartB.checkMono _ _ _ ‹_›
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption
  · simp only [Aux.EVERY_iff]
    intros
    apply Aux.M3PartB.checkMono _ _ _ (by solve_by_elim)
    all_goals first | omega | (intro x hx; exact hx) | (intro x hx; exact False.elim hx) | (intro x hx; change x < _ at hx ⊢; omega) | assumption

/- HOL4: !tvs uvs t.
  check_t tvs uvs t ⇒ t_vars t ⊆ uvs -/
theorem check_t_t_vars :
    ∀ tvs uvs t, infer.check_t tvs uvs t → HOL.SUBSET (unify.t_vars t) uvs := by
  intro k u t
  induction t using Aux.M3PartB.inferTypeInd with
  | db n => simp [unify.t_vars_eqn.1, SUBSET, EMPTY]
  | uv n => simp [check_t, unify.t_vars_eqn.2.2, SUBSET, LIST_TO_SET]
  | app ts tc ih =>
    simp only [check_t, unify.t_vars_eqn.2.1, SUBSET, BIGUNION, LIST_TO_SET, MAP, List.mem_map]
    rintro h x ⟨_,⟨t,ht,rfl⟩,hx⟩
    exact ih t ht (h t ht) x hx

/- HOL4: !s tvs uvs. check_s tvs (count uvs) s ⇒ check_s tvs (count (uvs + 1)) s -/
theorem check_s_more {α : Type} :
    ∀ (s : HOL.fmap α infer_t.infer_t) tvs uvs, infer.check_s tvs (HOL.count uvs) s
    → infer.check_s tvs (HOL.count (uvs + 1)) s := by
  intro s tvs u h x hx
  exact check_t_more3.1 _ _ _ (h x hx) 1

/- HOL4: !s uvs. check_s tvs (count uvs) s ⇒ !uvs'. uvs ≤ uvs' ⇒ check_s tvs (count uvs') s -/
theorem check_s_more2 {α : Type} :
    ∀ tvs, ∀ (s : HOL.fmap α infer_t.infer_t) uvs, infer.check_s tvs (HOL.count uvs) s → (∀ uvs', uvs ≤ uvs'
    → infer.check_s tvs (HOL.count uvs') s) := by
  intro tvs s u h v hle x hx
  exact check_t_more4.1 _ _ _ (h x hx) _ hle

/- HOL4: !s uvs. check_s tvs uvs s ⇒ !uvs'. uvs ⊆ uvs' ⇒ check_s tvs uvs' s -/
theorem check_s_more3 {α : Type} :
    ∀ tvs, ∀ (s : HOL.fmap α infer_t.infer_t) uvs, infer.check_s tvs uvs s → (∀ uvs', HOL.SUBSET uvs uvs'
    → infer.check_s tvs uvs' s) := by
  intro tvs s u h v hsub x hx
  exact check_t_more5.1 _ _ _ (h x hx) _ hsub

/- HOL4: !s uvs tvs uvs'. check_s tvs uvs s ∧ uvs ⊆ uvs' ⇒ check_s tvs uvs' s -/
theorem check_s_more5 {α : Type} :
    ∀ (s : HOL.fmap α infer_t.infer_t) uvs tvs uvs', infer.check_s tvs uvs s ∧ HOL.SUBSET uvs uvs'
    → infer.check_s tvs uvs' s := by
  rintro s u k v ⟨hs, h⟩
  exact check_s_more3 k s u hs v h

/- HOL4: !inc t s. check_t tvs s t ⇒ check_t (inc + tvs) s (infer_deBruijn_inc inc t) -/
theorem check_t_deBruijn_inc2 :
    ∀ tvs, ∀ inc t s, infer.check_t tvs s t → infer.check_t (inc + tvs) s (infer.infer_deBruijn_inc inc t) := by
  intro tvs inc t s
  induction t using Aux.M3PartB.inferTypeInd <;> simp_all [infer_deBruijn_inc, check_t] <;> first | omega | grind

/- HOL4: !inc t. check_t 0 UNIV t ⇒ (infer_deBruijn_inc inc t = t) -/
theorem check_t_deBruijn_inc :
    ∀ inc t, infer.check_t 0 HOL.UNIV t → infer.infer_deBruijn_inc inc t = t := by
  intro inc t
  induction t using Aux.M3PartB.inferTypeInd <;> simp_all [infer_deBruijn_inc, check_t, Aux.M3PartB.mapSelf]

/- HOL4: (∀t.
    check_t (LENGTH subst2) uvs t ⇒
    (infer_deBruijn_subst subst1 (infer_deBruijn_subst subst2 t) =
     infer_deBruijn_subst (MAP (infer_deBruijn_subst subst1) subst2) t)) ∧
   (∀ts.
    EVERY (check_t (LENGTH subst2) uvs) ts ⇒
    MAP ((infer_deBruijn_subst subst1) o (infer_deBruijn_subst subst2)) ts =
    MAP (infer_deBruijn_subst(MAP(infer_deBruijn_subst subst1) subst2)) ts) -/
theorem infer_deBruijn_subst_twice :
    ∀ subst2 uvs subst1, (∀ t, infer.check_t (HOL.LENGTH subst2) uvs t
    → infer.infer_deBruijn_subst subst1 (infer.infer_deBruijn_subst subst2 t) = infer.infer_deBruijn_subst (HOL.MAP (infer.infer_deBruijn_subst subst1) subst2) t)
    ∧ (∀ ts, HOL.EVERY (infer.check_t (HOL.LENGTH subst2) uvs) ts
    → HOL.MAP (infer.infer_deBruijn_subst subst1 ∘ infer.infer_deBruijn_subst subst2) ts = HOL.MAP (infer.infer_deBruijn_subst (HOL.MAP (infer.infer_deBruijn_subst subst1) subst2)) ts) := by
  intro s u a
  have h (t) : check_t (LENGTH s) u t → infer_deBruijn_subst a (infer_deBruijn_subst s t) = infer_deBruijn_subst (MAP (infer_deBruijn_subst a) s) t := by
    induction t using Aux.M3PartB.inferTypeInd with
    | uv n => simp [infer_deBruijn_subst]
    | db n =>
      intro hn
      simp only [check_t,LENGTH] at hn
      simp [infer_deBruijn_subst,MAP,hn,Aux.EL_eq n s hn,Aux.EL_eq n _ (show n < (s.map (infer_deBruijn_subst a)).length by simpa using hn)]
    | app ts tc ih =>
      simp only [check_t,infer_deBruijn_subst,Aux.M3PartB.substListMap,List.map_map,Function.comp_def]
      intro hc; congr 1; exact List.map_congr_left fun x hx => ih x hx (hc x hx)
  exact ⟨h,fun ts ht => List.map_congr_left fun x hx => h x ((Aux.EVERY_iff _ _).mp ht x hx)⟩

/- HOL4: !tvs (tvs':num set) t s.
  t_wfs s ∧
  check_t tvs {} t
  ⇒
  (t = (t_walkstar (infer_deBruijn_inc tvs o_f s) t)) -/
theorem check_t_subst :
    ∀ tvs (tvs' : HOL.set Nat) t s, unify.t_wfs s ∧ infer.check_t tvs HOL.EMPTY t
    → t = unify.t_walkstar (HOL.o_f (infer.infer_deBruijn_inc tvs) s) t := by
  rintro k _ t s ⟨hw,hc⟩
  have hw' := inc_wfs k s hw
  induction t using Aux.M3PartB.inferTypeInd with
  | uv n => simp [check_t, EMPTY] at hc
  | db n => rw [unify.t_walkstar_eqn _ hw', unify.t_walk_eqn.2.2]
  | app ts tc ih =>
    rw [unify.t_walkstar_eqn _ hw', unify.t_walk_eqn.2.1]
    simp only [check_t] at hc
    exact congrArg (fun xs => infer_t.Infer_Tapp xs tc) (Aux.M3PartB.mapSelf.mpr fun t ht => (ih t ht (hc t ht)).symm).symm

/- HOL4: !s. t_wfs s ⇒
  !n tvs uvs t.
    n ∈ uvs ∧
    check_s tvs uvs s
    ⇒
    check_t tvs uvs (t_vwalk s n) -/
theorem t_vwalk_check {α : Type} :
    ∀ s, unify.t_wfs s → (∀ n tvs uvs (t : α), uvs n ∧ infer.check_s tvs uvs s
    → infer.check_t tvs uvs (unify.t_vwalk s n)) := by
  intro s hw n
  induction n using unify.t_vwalk_ind s hw with
  | _ n ih =>
    rintro k u extra ⟨hn, hs⟩
    rw [unify.t_vwalk_eqn s hw]
    cases he : FLOOKUP s n with
    | none => simpa [check_t] using hn
    | some t =>
      have ht := hs n ((Aux.FDOM_iff _ _).mpr ⟨t,he⟩)
      rw [Aux.FAPPLY_of_look _ _ _ he] at ht
      cases t with
      | Infer_Tvar_db => exact ht
      | Infer_Tapp => exact ht
      | Infer_Tuvar m => exact ih _ m ⟨he,rfl⟩ k u extra ⟨by simpa [check_t] using ht,hs⟩

/- HOL4: !s. t_wfs s ⇒
  !t tvs uvs.
    check_s tvs (uvs ∪ FDOM s) s ∧
    check_t tvs (uvs ∪ FDOM s) t
    ⇒
    check_t tvs uvs (t_walkstar s t) -/
theorem t_walkstar_check' :
    ∀ s, unify.t_wfs s → (∀ t tvs uvs, infer.check_s tvs (HOL.UNION uvs (HOL.FDOM s)) s
    ∧ infer.check_t tvs (HOL.UNION uvs (HOL.FDOM s)) t → infer.check_t tvs uvs (unify.t_walkstar s t)) := by
  intro s hw t
  induction t using unify.t_walkstar_ind s hw with
  | _ t ih =>
    rintro k u ⟨hs,ht⟩
    have hh : check_t k (UNION u (FDOM s)) (unify.t_walk s t) := by
      cases t with
      | Infer_Tapp => simpa only [unify.t_walk_eqn.2.1] using ht
      | Infer_Tvar_db => simpa only [unify.t_walk_eqn.2.2] using ht
      | Infer_Tuvar n => rw [unify.t_walk_eqn.1]; exact t_vwalk_check s hw n k _ () ⟨by simpa [check_t] using ht,hs⟩
    have eq := unify.t_walkstar_eqn s hw t
    cases he : unify.t_walk s t with
    | Infer_Tvar_db n => rw [he] at eq hh; rw [eq]; simpa [check_t] using hh
    | Infer_Tapp ts tc =>
      rw [he] at eq hh
      rw [eq,check_t]
      simp only [MAP,List.forall_mem_map]
      simp only [check_t] at hh
      exact fun x hx => ih ts tc x ⟨he,hx⟩ k u ⟨hs,hh x hx⟩
    | Infer_Tuvar x =>
      rw [he] at eq hh
      rw [eq,check_t]
      have hx : ¬ FDOM s x := unify.t_walkstar_vars_notin s hw t x (by rw [eq,unify.t_vars_eqn.2.2]; exact List.mem_cons_self)
      simp only [check_t,UNION] at hh
      exact hh.resolve_right hx

/- HOL4: !s t tvs uvs.
    t_wfs s ∧
    check_s tvs (uvs ∪ FDOM s) s ∧
    check_t tvs (uvs ∪ FDOM s) t
    ⇒
    check_t tvs uvs (t_walkstar s t) -/
theorem t_walkstar_check :
    ∀ s t tvs uvs, unify.t_wfs s ∧ infer.check_s tvs (HOL.UNION uvs (HOL.FDOM s)) s
    ∧ infer.check_t tvs (HOL.UNION uvs (HOL.FDOM s)) t → infer.check_t tvs uvs (unify.t_walkstar s t) := by
  rintro s t k u ⟨hw, h⟩
  exact t_walkstar_check' s hw t k u h

/- HOL4: !s. t_wfs s ⇒
    ∀t max_tvs uvs.
    check_t max_tvs uvs (t_walkstar s t) ⇒
    check_t max_tvs (uvs ∪ FDOM s) t -/
theorem t_walkstar_uncheck_lem :
    ∀ s, unify.t_wfs s → (∀ t max_tvs uvs, infer.check_t max_tvs uvs (unify.t_walkstar s t)
    → infer.check_t max_tvs (HOL.UNION uvs (HOL.FDOM s)) t) := by
  intro s hw t
  induction t using Aux.M3PartB.inferTypeInd with
  | db n => intro k u; rw [(unify.t_walkstar_eqn1 s n [] 0 hw).1]; simp [check_t]
  | uv n =>
    intro k u ht
    rw [check_t]
    by_cases hd : FDOM s n
    · exact Or.inr hd
    · rw [(unify.t_walkstar_tuvar_props s n hw).mp hd,check_t] at ht
      exact Or.inl ht
  | app ts tc ih =>
    intro k u ht
    rw [(unify.t_walkstar_eqn1 s 0 ts tc hw).2] at ht
    simp only [check_t,MAP,List.forall_mem_map] at ht ⊢
    exact fun t hx => ih t hx k u (ht t hx)

/- HOL4: !s t max_tvs uvs.
    check_t max_tvs uvs (t_walkstar s t) ∧
    t_wfs s ⇒
    check_t max_tvs (uvs ∪ FDOM s) t -/
theorem t_walkstar_uncheck :
    ∀ s t max_tvs uvs, infer.check_t max_tvs uvs (unify.t_walkstar s t) ∧ unify.t_wfs s
    → infer.check_t max_tvs (HOL.UNION uvs (HOL.FDOM s)) t := by
  rintro s t k u ⟨hc, hw⟩
  exact t_walkstar_uncheck_lem s hw t k u hc

/- HOL4: (!s t1 t2. t_wfs s ⇒
    !tvs uvs s'. check_s tvs uvs s ∧
           check_t tvs uvs t1 ∧
           check_t tvs uvs t2 ∧
           (t_unify s t1 t2 = SOME s')
           ⇒
           check_s tvs uvs s') ∧
 (!s ts1 ts2. t_wfs s ⇒
    !tvs uvs s'. check_s tvs uvs s ∧
           EVERY (check_t tvs uvs) ts1 ∧
           EVERY (check_t tvs uvs) ts2 ∧
           (ts_unify s ts1 ts2 = SOME s')
           ⇒
           check_s tvs uvs s') -/
end inferProps

namespace Aux.M3PartB
open HOL infer infer_t

theorem rangeUpdate {P : infer_t → Prop} {s : fmap Nat infer_t} {n t}
    (hs : ∀ x, FDOM s x → P (FAPPLY s x)) (ht : P t) :
    ∀ x, FDOM (FUPDATE s (n,t)) x → P (FAPPLY (FUPDATE s (n,t)) x) := by
  intro x
  simp only [FDOM,FAPPLY,Aux.look_FUPDATE]
  split
  · simp [ht]
  · exact hs x

theorem unifyPreserves (P : infer_t → Prop) (S : fmap Nat infer_t → Prop)
    (walk : ∀ s t, unify.t_wfs s → S s → P t → P (unify.t_walk s t))
    (update : ∀ s n t, S s → P t → S (FUPDATE s (n,t)))
    (children : ∀ ts tc, P (Infer_Tapp ts tc) → EVERY P ts) :
    (∀ s a b, unify.t_wfs s → ∀ u, S s → P a → P b → unify.t_unify s a b = some u → S u) ∧
    (∀ s as' bs, unify.t_wfs s → ∀ u, S s → EVERY P as' → EVERY P bs → unify.ts_unify s as' bs = some u → S u) := by
  apply unify.t_unify_strongind
    (fun s a b => ∀ u, S s → P a → P b → unify.t_unify s a b = some u → S u)
    (fun s as' bs => ∀ u, S s → EVERY P as' → EVERY P bs → unify.ts_unify s as' bs = some u → S u)
  constructor
  · rintro s a b ⟨hw,ih⟩ u hs ha hb h
    have hl := walk s a hw hs ha
    have hr := walk s b hw hs hb
    rw [unify.t_unify_eqn _ _ _ hw] at h
    cases he : unify.t_walk s a <;> cases hf : unify.t_walk s b <;>
      simp only [he,hf,unify.t_ext_s_check_eqn] at h hl hr <;> grind
  · rintro s as' bs ⟨hw,il,it⟩ u hs ha hb h
    cases as' with
    | nil => cases bs <;> simp_all [unify.ts_unify]
    | cons a as' =>
      cases bs with
      | nil => simp [unify.ts_unify] at h
      | cons b bs =>
        rw [unify.ts_unify] at h
        cases he : unify.t_unify s a b with
        | none => simp [he] at h
        | some m =>
          simp only [he, Option.bind_some] at h
          exact il a as' b bs m ⟨⟨rfl,rfl⟩,he⟩ u
            (it a as' b bs ⟨rfl,rfl⟩ m hs ha.1 hb.1 he) ha.2 hb.2 h

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

theorem t_unify_check_s_help :
    (∀ s t1 t2, unify.t_wfs s → (∀ tvs uvs s', infer.check_s tvs uvs s ∧ infer.check_t tvs uvs t1
    ∧ infer.check_t tvs uvs t2 ∧ unify.t_unify s t1 t2 = Option.some s' → infer.check_s tvs uvs s'))
    ∧ (∀ s ts1 ts2, unify.t_wfs s → (∀ tvs uvs s', infer.check_s tvs uvs s ∧ HOL.EVERY (infer.check_t tvs uvs) ts1
    ∧ HOL.EVERY (infer.check_t tvs uvs) ts2 ∧ unify.ts_unify s ts1 ts2 = Option.some s' → infer.check_s tvs uvs s')) := by
  have H k uv := Aux.M3PartB.unifyPreserves (check_t k uv) (check_s k uv)
    (by
      intro s t hw hs ht
      cases t with
      | Infer_Tuvar n => rw [unify.t_walk_eqn.1]; exact t_vwalk_check s hw n k uv () ⟨by simpa [check_t] using ht,hs⟩
      | Infer_Tapp => rwa [unify.t_walk_eqn.2.1]
      | Infer_Tvar_db => rwa [unify.t_walk_eqn.2.2])
    (fun _ _ _ hs ht => Aux.M3PartB.rangeUpdate hs ht)
    (fun ts tc h => (Aux.EVERY_iff ..).mpr (by simpa [check_t] using h))
  constructor <;> rintro s a b hw k uv u ⟨hs,ha,hb,h⟩
  · exact (H k uv).1 s a b hw u hs ha hb h
  · exact (H k uv).2 s a b hw u hs ha hb h

/- HOL4: (!t tvs s.
    t_wfs s ∧
    check_t tvs (FDOM s) t ∧
    (∀uv. uv ∈ FDOM s ⇒ check_t tvs ∅ (t_walkstar s (Infer_Tuvar uv)))
    ⇒
    check_t tvs {} (t_walkstar s t)) ∧
 (!ts tvs s.
    t_wfs s ∧
    EVERY (check_t tvs (FDOM s)) ts ∧
    (∀uv. uv ∈ FDOM s ⇒ check_t tvs ∅ (t_walkstar s (Infer_Tuvar uv)))
    ⇒
    EVERY (check_t tvs {} o t_walkstar s) ts) -/
theorem check_t_walkstar :
    (∀ t tvs s, unify.t_wfs s ∧ infer.check_t tvs (HOL.FDOM s) t ∧ (∀ uv, HOL.FDOM s uv
    → infer.check_t tvs HOL.EMPTY (unify.t_walkstar s (infer_t.Infer_Tuvar uv)))
    → infer.check_t tvs HOL.EMPTY (unify.t_walkstar s t)) ∧ (∀ ts tvs s, unify.t_wfs s
    ∧ HOL.EVERY (infer.check_t tvs (HOL.FDOM s)) ts ∧ (∀ uv, HOL.FDOM s uv
    → infer.check_t tvs HOL.EMPTY (unify.t_walkstar s (infer_t.Infer_Tuvar uv)))
    → HOL.EVERY (infer.check_t tvs HOL.EMPTY ∘ unify.t_walkstar s) ts) := by
  have h (t k s) (hw : unify.t_wfs s) (ht : check_t k (FDOM s) t) (hu : ∀ x, FDOM s x → check_t k EMPTY (unify.t_walkstar s (.Infer_Tuvar x))) : check_t k EMPTY (unify.t_walkstar s t) := by
    induction t using Aux.M3PartB.inferTypeInd with
    | db n => rw [(unify.t_walkstar_eqn1 s n [] 0 hw).1]; simpa [check_t] using ht
    | uv n => exact hu n (by simpa [check_t] using ht)
    | app ts tc ih =>
      rw [(unify.t_walkstar_eqn1 s 0 ts tc hw).2]
      simp only [check_t, MAP, List.forall_mem_map] at ht ⊢
      exact fun t hx => ih t hx (ht t hx)
  constructor
  · rintro t k s ⟨hw,ht,hu⟩; exact h t k s hw ht hu
  · simp only [Aux.EVERY_iff, Function.comp_apply]
    rintro ts k s ⟨hw,ht,hu⟩ t hx; exact h t k s hw (ht t hx) hu

/- HOL4: !tvs uvs t s.
  t_wfs s ∧
  uvs = {} ∧
  check_t tvs uvs t
  ⇒
  t_walkstar s t = t -/
theorem t_walkstar_no_vars_local :
    ∀ tvs uvs t s, unify.t_wfs s ∧ uvs = HOL.EMPTY ∧ infer.check_t tvs uvs t → unify.t_walkstar s t = t := by
  rintro k _ t s ⟨hw,rfl,hc⟩
  induction t using Aux.M3PartB.inferTypeInd with
  | uv n => simp [check_t, EMPTY] at hc
  | db n => rw [unify.t_walkstar_eqn s hw, unify.t_walk_eqn.2.2]
  | app ts tc ih =>
    rw [unify.t_walkstar_eqn s hw, unify.t_walk_eqn.2.1]
    simp only [check_t] at hc
    simp [MAP, Aux.M3PartB.mapSelf, fun t ht => ih t ht (hc t ht)]
    exact fun x hx => ih x hx (hc x hx)

/- HOL4: !tvs t s.
  t_wfs s ∧
  check_t tvs {} t
  ⇒
  t_walkstar s t = t -/
theorem t_walkstar_no_vars :
    ∀ tvs t s, unify.t_wfs s ∧ infer.check_t tvs HOL.EMPTY t → unify.t_walkstar s t = t := by
  rintro tvs t s ⟨hw, hc⟩
  exact t_walkstar_no_vars_local tvs _ t s ⟨hw, rfl, hc⟩

/- HOL4: !s1 tvs uvs t1 t2 s2.
  t_unify s1 t1 t2 = SOME s2 ∧
  t_wfs s1 ∧
  check_s tvs uvs s1 ∧
  check_t tvs uvs t1 ∧
  check_t tvs uvs t2
  ⇒
  check_s tvs uvs s2 -/
theorem t_unify_check_s :
    ∀ s1 tvs uvs t1 t2 s2, unify.t_unify s1 t1 t2 = Option.some s2 ∧ unify.t_wfs s1 ∧ infer.check_s tvs uvs s1
    ∧ infer.check_t tvs uvs t1 ∧ infer.check_t tvs uvs t2 → infer.check_s tvs uvs s2 := by
  rintro s k u t v s' ⟨he, hw, hs, ht, hv⟩
  exact t_unify_check_s_help.1 s t v hw k u s' ⟨hs, ht, hv, he⟩

/- HOL4: !s1 tvs uvs ts s2.
  pure_add_constraints s1 ts s2 ∧
  t_wfs s1 ∧
  EVERY (\(t1,t2). check_t tvs (count uvs) t1 ∧ check_t tvs (count uvs) t2) ts ∧
  check_s tvs (count uvs) s1
  ⇒
  check_s tvs (count uvs) s2 -/
theorem pure_add_constraints_check_s :
    ∀ s1 tvs uvs ts s2, infer.pure_add_constraints s1 ts s2 ∧ unify.t_wfs s1
    ∧ HOL.EVERY (fun (t1, t2) => infer.check_t tvs (HOL.count uvs) t1 ∧ infer.check_t tvs (HOL.count uvs) t2) ts
    ∧ infer.check_s tvs (HOL.count uvs) s1 → infer.check_s tvs (HOL.count uvs) s2 := by
  intro s k u ts
  induction ts generalizing s with
  | nil => rintro _ ⟨rfl,_,_,hs⟩; exact hs
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    rintro s' ⟨⟨sm,hu,hp⟩,hw,⟨⟨ha,hb⟩,ht⟩,hs⟩
    exact ih sm s' ⟨hp,unify.t_unify_wfs _ _ _ _ ⟨hw,hu⟩,ht,t_unify_check_s _ _ _ _ _ _ ⟨hu,hw,hs,ha,hb⟩⟩

/- HOL4: (!l cenv p st t env st'.
    (infer_p l cenv p st = (M_success (t,env), st'))
    ⇒
    EVERY (\(x,t). check_t 0 (count st'.next_uvar) t) env ∧
    check_t 0 (count st'.next_uvar) t) ∧
 (!l cenv ps st ts env st'.
    (infer_ps l cenv ps st = (M_success (ts,env), st'))
    ⇒
    EVERY (\(x,t). check_t 0 (count st'.next_uvar) t) env ∧
    EVERY (check_t 0 (count st'.next_uvar)) ts) -/
end inferProps

namespace Aux.M3PartB
open HOL infer infer_t inferProps

set_option maxHeartbeats 1200000 in
theorem patternChecks (l ie) :
    (∀ p st t bs u, infer_p l ie p st = (.M_success (t,bs),u) → ∀ k, u.next_uvar ≤ k →
      (∀ b ∈ bs, check_t 0 (count k) b.2) ∧ check_t 0 (count k) t) ∧
    (∀ ps st ts bs u, infer_ps l ie ps st = (.M_success (ts,bs),u) → ∀ k, u.next_uvar ≤ k →
      (∀ b ∈ bs, check_t 0 (count k) b.2) ∧ ∀ t ∈ ts, check_t 0 (count k) t) := by
  apply infer_p.mutual_induct
    (fun p => ∀ st t bs u, infer_p l ie p st = (.M_success (t,bs),u) → ∀ k, u.next_uvar ≤ k →
      (∀ b ∈ bs, check_t 0 (count k) b.2) ∧ check_t 0 (count k) t)
    (fun ps => ∀ st ts bs u, infer_ps l ie ps st = (.M_success (ts,bs),u) → ∀ k, u.next_uvar ≤ k →
      (∀ b ∈ bs, check_t 0 (count k) b.2) ∧ ∀ t ∈ ts, check_t 0 (count k) t)
  all_goals intros
  all_goals rename_i st t bs u h k hk
  all_goals first | rw [infer_p] at h | rw [infer_ps] at h
  all_goals simp only [infer.instMonadAction,bind,pure,inferProps.st_ex_bind_success,inferProps.st_ex_return_success,
    inferProps.lookup_st_ex_success,inferProps.fresh_uvar_success,inferProps.n_fresh_uvar_success,
    inferProps.add_constraint_success,inferProps.add_constraints_success,inferProps.guard_success,
    inferProps.type_name_check_subst_success.1,inferProps.failwith_success,Prod.exists,Prod.mk.injEq] at h
  all_goals have hp := infer_p_next_uvar_mono.1 l ie
  all_goals have hl := infer_p_next_uvar_mono.2 l ie
  all_goals try simp only [MAP,Aux.COUNT_LIST_eq] at h
  case case10 =>
    rename_i ih
    obtain ⟨vs,tys,tc,_,⟨_,rfl⟩,args,bindings,m,hr,_,_,⟨rfl,rfl⟩,_,_,⟨_,_,rfl⟩,
      _,_,⟨_,_,hn,_,_⟩,⟨rfl,rfl⟩,rfl⟩ := h
    change m.next_uvar + vs.length = _ at hn
    refine ⟨(ih _ _ _ _ hr k (by omega)).1,?_⟩
    simp only [check_t,List.forall_mem_map,List.mem_range,count]
    omega
  all_goals grind [check_t,count,List.mem_map,List.mem_range]

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

theorem infer_p_check_t :
    (∀ l cenv p st t env st', infer.infer_p l cenv p st = (ml_monadBase.M_success (t, env), st')
    → HOL.EVERY (fun (x, t) => infer.check_t 0 (HOL.count st'.next_uvar) t) env
    ∧ infer.check_t 0 (HOL.count st'.next_uvar) t)
    ∧ (∀ l cenv ps st ts env st', infer.infer_ps l cenv ps st = (ml_monadBase.M_success (ts, env), st')
    → HOL.EVERY (fun (x, t) => infer.check_t 0 (HOL.count st'.next_uvar) t) env
    ∧ HOL.EVERY (infer.check_t 0 (HOL.count st'.next_uvar)) ts) := by
  constructor
  · intro l ie p st t bs u h
    obtain ⟨hb,ht⟩ := (Aux.M3PartB.patternChecks l ie).1 p st t bs u h _ (Nat.le_refl _)
    exact ⟨(Aux.EVERY_iff ..).mpr hb,ht⟩
  · intro l ie ps st ts bs u h
    obtain ⟨hb,ht⟩ := (Aux.M3PartB.patternChecks l ie).2 ps st ts bs u h _ (Nat.le_refl _)
    exact ⟨(Aux.EVERY_iff ..).mpr hb,(Aux.EVERY_iff ..).mpr ht⟩

/- HOL4: (!t tvs uvs.
  check_freevars 0 tvs t
  ⇒
  check_t 0 (count (LENGTH tvs + uvs)) (infer_type_subst (ZIP (tvs, MAP (λn. Infer_Tuvar (uvs + n)) (COUNT_LIST (LENGTH tvs)))) t)) ∧
 (!ts tvs uvs.
  EVERY (check_freevars 0 tvs) ts
  ⇒
  EVERY (\t. check_t 0 (count (LENGTH tvs + uvs)) (infer_type_subst (ZIP (tvs, MAP (λn. Infer_Tuvar (uvs + n)) (COUNT_LIST (LENGTH tvs)))) t)) ts) -/
theorem check_infer_type_subst :
    (∀ t tvs uvs, typeSystem.check_freevars 0 tvs t
    → infer.check_t 0 (HOL.count (HOL.LENGTH tvs + uvs)) (infer.infer_type_subst (HOL.ZIP (tvs, HOL.MAP (fun n => infer_t.Infer_Tuvar (uvs + n)) (HOL.COUNT_LIST (HOL.LENGTH tvs)))) t))
    ∧ (∀ ts tvs uvs, HOL.EVERY (typeSystem.check_freevars 0 tvs) ts
    → HOL.EVERY (fun t => infer.check_t 0 (HOL.count (HOL.LENGTH tvs + uvs)) (infer.infer_type_subst (HOL.ZIP (tvs, HOL.MAP (fun n => infer_t.Infer_Tuvar (uvs + n)) (HOL.COUNT_LIST (HOL.LENGTH tvs)))) t)) ts) := by
  have H (t tvs n) (ht : check_freevars 0 tvs t) :
      check_t 0 (count (tvs.length+n)) (infer_type_subst (tvs.zip ((List.range tvs.length).map (fun k => Infer_Tuvar (n+k)))) t) := by
    induction t using Aux.M3PartB.typeInd with
    | var v =>
      rw [infer_type_subst]
      cases he : ALOOKUP _ v with
      | none =>
        have hn := (Aux.ALOOKUP_none_iff _ _).mp he
        rw [List.map_fst_zip (by simp)] at hn
        exact False.elim (hn (by simpa [check_freevars,MEM] using ht))
      | some a =>
        have hm := (List.of_mem_zip (Aux.ALOOKUP_some_mem _ _ _ he)).2
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
        simp only [List.mem_range] at hk
        simp [check_t,count]; omega
    | db k => simp [check_freevars] at ht
    | app ts tc ih =>
      rw [infer_type_subst,Aux.M3PartB.typeSubstListMap,check_t]
      simp only [MAP,List.mem_map]
      rintro _ ⟨t,hm,rfl⟩
      simp only [check_freevars, Aux.EVERY_iff, List.mem_attach, forall_const, Subtype.forall] at ht
      exact ih t hm (ht t hm)
  constructor
  · simpa only [Aux.ZIP_eq,MAP,Aux.COUNT_LIST_eq,LENGTH] using H
  · intro ts tvs n ht
    apply (Aux.EVERY_iff ..).mpr
    intro t hm
    simpa only [Aux.ZIP_eq,MAP,Aux.COUNT_LIST_eq,LENGTH] using H t tvs n ((Aux.EVERY_iff ..).mp ht t hm)

/- HOL4: (∀t.
  check_freevars 0 [] t ⇒
  check_t 0 {} (infer_type_subst [] t)) ∧
∀ts.
EVERY (check_freevars 0 []) ts ⇒
EVERY (check_t 0 {}) (MAP (infer_type_subst []) ts) -/
theorem infer_type_subst_empty_check :
    (∀ t, typeSystem.check_freevars 0 [] t → infer.check_t 0 HOL.EMPTY (infer.infer_type_subst [] t))
    ∧ (∀ ts, HOL.EVERY (typeSystem.check_freevars 0 []) ts
    → HOL.EVERY (infer.check_t 0 HOL.EMPTY) (HOL.MAP (infer.infer_type_subst []) ts)) := by
  have h (t) : check_freevars 0 [] t → check_t 0 EMPTY (infer_type_subst [] t) := by
    induction t using Aux.M3PartB.typeInd <;> simp_all [check_freevars,check_t,infer_type_subst,Aux.M3PartB.typeSubstListMap, Aux.EVERY_iff,MEM] <;> grind
  exact ⟨h, by simp [Aux.EVERY_iff,MAP]; grind⟩

/- HOL4: (!t l err tenvT fvs (st:'a) r st'.
    type_name_check_subst l err tenvT fvs t st = (M_success r,st') ⇒
    check_freevars_ast fvs t ∧ check_type_names tenvT t ∧
    r = type_name_subst tenvT t) ∧
  (!ts l err tenvT fvs (st:'a) rs st'.
    type_name_check_subst_list l err tenvT fvs ts st = (M_success rs,st') ⇒
    EVERY (check_freevars_ast fvs) ts ∧ EVERY (check_type_names tenvT) ts ∧
    rs = MAP (type_name_subst tenvT) ts) -/
theorem type_name_check_subst_thm {α : Type} :
    (∀ t l err tenvT fvs (st : α) r st', infer.type_name_check_subst l err tenvT fvs t st = (ml_monadBase.M_success r, st')
    → typeSystem.check_freevars_ast fvs t ∧ typeSystem.check_type_names tenvT t
    ∧ r = typeSystem.type_name_subst tenvT t)
    ∧ (∀ ts l err tenvT fvs (st : α) rs st', infer.type_name_check_subst_list l err tenvT fvs ts st = (ml_monadBase.M_success rs, st')
    → HOL.EVERY (typeSystem.check_freevars_ast fvs) ts ∧ HOL.EVERY (typeSystem.check_type_names tenvT) ts
    ∧ rs = HOL.MAP (typeSystem.type_name_subst tenvT) ts) := by
  constructor
  · intro t l e env v st r st' h
    obtain ⟨_, eq, ha, hb⟩ := (type_name_check_subst_success.1 _ _ _ _ _ _ _ _).mp h
    exact ⟨ha, hb, eq⟩
  · intro ts l e env v st r st' h
    obtain ⟨_, eq, ha, hb⟩ := (type_name_check_subst_success.2 _ _ _ _ _ _ _ _).mp h
    exact ⟨ha, hb, eq⟩

/- HOL4: (!t l err tenvT fvs (st:'a) r.
    check_freevars_ast fvs t ∧ check_type_names tenvT t
    ⇒
    type_name_check_subst l err tenvT fvs t st =
      (M_success (type_name_subst tenvT t), st)) ∧
  (!ts l err tenvT fvs (st:'a) rs st'.
    EVERY (check_freevars_ast fvs) ts ∧ EVERY (check_type_names tenvT) ts
    ⇒
    type_name_check_subst_list l err tenvT fvs ts st =
      (M_success (MAP (type_name_subst tenvT) ts),st)) -/
theorem type_name_check_subst_comp_thm {α β γ δ : Type} :
    (∀ t l err tenvT fvs (st : α) (r : β), typeSystem.check_freevars_ast fvs t ∧ typeSystem.check_type_names tenvT t
    → infer.type_name_check_subst l err tenvT fvs t st = (ml_monadBase.M_success (typeSystem.type_name_subst tenvT t), st))
    ∧ (∀ ts l err tenvT fvs (st : α) (rs : γ) (st' : δ), HOL.EVERY (typeSystem.check_freevars_ast fvs) ts
    ∧ HOL.EVERY (typeSystem.check_type_names tenvT) ts
    → infer.type_name_check_subst_list l err tenvT fvs ts st = (ml_monadBase.M_success (HOL.MAP (typeSystem.type_name_subst tenvT) ts), st)) := by
  constructor
  · rintro t l e env vs st r ⟨ha, hb⟩
    exact (type_name_check_subst_success.1 _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, ha, hb⟩
  · rintro ts l e env vs st rs s' ⟨ha, hb⟩
    exact (type_name_check_subst_success.2 _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, ha, hb⟩

/- HOL4: (!l ienv p st t env st' tvs.
  infer_p l ienv p st = (M_success (t,env), st') ∧
  t_wfs st.subst ∧
  tenv_ctor_ok ienv.inf_c ∧
  tenv_abbrev_ok ienv.inf_t ∧
  check_s tvs (count st.next_uvar) st.subst
  ⇒
  check_s tvs (count st'.next_uvar) st'.subst) ∧
 (!l ienv ps st ts env st' tvs.
  infer_ps l ienv ps st = (M_success (ts,env), st') ∧
  t_wfs st.subst ∧
  tenv_ctor_ok ienv.inf_c ∧
  tenv_abbrev_ok ienv.inf_t ∧
  check_s tvs (count st.next_uvar) st.subst
  ⇒
  check_s tvs (count st'.next_uvar) st'.subst) -/
theorem infer_p_check_s :
    (∀ l ienv p st t env st' tvs, infer.infer_p l ienv p st = (ml_monadBase.M_success (t, env), st')
    ∧ unify.t_wfs st.subst ∧ typeSoundInvariants.tenv_ctor_ok ienv.inf_c
    ∧ typeSoundInvariants.tenv_abbrev_ok ienv.inf_t ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst
    → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst)
    ∧ (∀ l ienv ps st ts env st' tvs, infer.infer_ps l ienv ps st = (ml_monadBase.M_success (ts, env), st')
    ∧ unify.t_wfs st.subst ∧ typeSoundInvariants.tenv_ctor_ok ienv.inf_c
    ∧ typeSoundInvariants.tenv_abbrev_ok ienv.inf_t ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst
    → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst) := by
  have H (l ie k) (hc : tenv_ctor_ok ie.inf_c) (ha : tenv_abbrev_ok ie.inf_t) :
      (∀ p st t bs u, infer_p l ie p st = (.M_success (t,bs),u) → unify.t_wfs st.subst →
        check_s k (count st.next_uvar) st.subst → check_s k (count u.next_uvar) u.subst) ∧
      (∀ ps st ts bs u, infer_ps l ie ps st = (.M_success (ts,bs),u) → unify.t_wfs st.subst →
        check_s k (count st.next_uvar) st.subst → check_s k (count u.next_uvar) u.subst) := by
    apply infer_p.mutual_induct
    all_goals intros
    all_goals rename_i st t bs u h hw hs
    all_goals first | rw [infer_p] at h | rw [infer_ps] at h
    all_goals simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
      lookup_st_ex_success,fresh_uvar_success,n_fresh_uvar_success,add_constraint_success,
      add_constraints_success,guard_success,type_name_check_subst_success.1,failwith_success,Prod.exists,Prod.mk.injEq] at h
    case case10 =>
      rename_i ih
      obtain ⟨vs,tys,tc,_,⟨hl,rfl⟩,args,bindings,m,hr,_,_,⟨rfl,rfl⟩,_,_,⟨_,_,rfl⟩,
        _,z,⟨_,_,hn,_,hcs⟩,⟨rfl,rfl⟩,rfl⟩ := h
      change m.next_uvar + vs.length = _ at hn
      have hsm := ih _ _ _ _ hr hw hs
      have hwm := infer_p_wfs.2 _ _ _ _ _ _ _ ⟨hw,hr⟩
      have hargs := (infer_p_check_t.2 _ _ _ _ _ _ _ hr).2
      have htys : EVERY (check_freevars 0 vs) tys := hc _ _ hl
      have le : m.next_uvar ≤ z.next_uvar := by omega
      apply pure_add_constraints_check_s _ _ _ _ _ ⟨hcs,hwm,?_,check_s_more2 _ _ _ hsm _ le⟩
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨a,b⟩ hp
      rw [Aux.ZIP_eq] at hp
      have h₁ := (List.of_mem_zip hp).1
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.of_mem_zip hp).2
      refine ⟨Aux.M3PartB.checkMono (Nat.zero_le _) (fun x hx => Nat.lt_of_lt_of_le hx le) _ ((Aux.EVERY_iff ..).mp hargs a h₁),?_⟩
      have cv := check_infer_type_subst.1 v vs m.next_uvar ((Aux.EVERY_iff ..).mp htys v hv)
      apply Aux.M3PartB.checkMono (Nat.zero_le k) _ _ cv
      intro x hx
      change x < vs.length + m.next_uvar at hx
      change x < z.next_uvar
      omega
    case case13 =>
      rename_i ih
      obtain ⟨v,bindings,m,hr,_,_,⟨rfl,rfl,hfv,hn⟩,_,_,⟨_,z,hz,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := h
      have wm := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨hw,hr⟩
      have sm := ih _ _ _ _ hr hw hs
      apply t_unify_check_s _ _ _ _ _ _ ⟨hz,wm,sm,?_,?_⟩
      · exact Aux.M3PartB.checkMono (Nat.zero_le k) (fun _ h => h) _ (infer_p_check_t.1 _ _ _ _ _ _ _ hr).2
      · exact Aux.M3PartB.checkMono (Nat.zero_le k) (fun _ h => False.elim h) _
          (infer_type_subst_empty_check.1 _ (typeSysProps.check_freevars_type_name_subst _ _ _ _ ⟨ha,hn,hfv⟩))
    all_goals have wf := infer_p_wfs.1
    all_goals grind [check_s_more]
  constructor
  · rintro l ie p st t bs u k ⟨h,hw,hc,ha,hs⟩
    exact (H l ie k hc ha).1 _ _ _ _ _ h hw hs
  · rintro l ie ps st ts bs u k ⟨h,hw,hc,ha,hs⟩
    exact (H l ie k hc ha).2 _ _ _ _ _ h hw hs

/- HOL4: !uvs e.
  nsAll (λx (tvs,t). check_t tvs (count uvs) t) e
  ⇒
  !uvs'. uvs ≤ uvs' ⇒ nsAll (λx (tvs,t). check_t tvs (count uvs') t) e -/
theorem check_env_more {α β : Type} :
    ∀ uvs (e : «namespace».«namespace» α β (Nat × infer_t.infer_t)), «namespace».nsAll (fun x (tvs, t) => infer.check_t tvs (HOL.count uvs) t) e
    → (∀ uvs', uvs ≤ uvs' → «namespace».nsAll (fun x (tvs, t) => infer.check_t tvs (HOL.count uvs') t) e) := by
  rintro u e h v hle x ⟨k,t⟩ hx
  exact check_t_more4.1 t u k (h _ _ hx) _ hle

/- HOL4: ∀uvs funs uvs'.
  ((funs = []) ∨ (uvs' + LENGTH funs ≤ uvs))
  ⇒
  nsAll (λx (tvs,t). check_t tvs (count uvs) t)
    (alist_to_ns (MAP2 (λ(f,x,e) uvar. (f,0,uvar)) funs (MAP (λn. Infer_Tuvar (n+uvs')) (COUNT_LIST (LENGTH funs))))) -/
theorem check_env_letrec_lem {α β γ δ : Type} :
    ∀ uvs (funs : List (α × β × γ)) uvs', funs = [] ∨ uvs' + HOL.LENGTH funs ≤ uvs
    → «namespace».nsAll (fun x (tvs, t) => infer.check_t tvs (HOL.count uvs) t) ((«namespace».alist_to_ns (m := δ)) (HOL.MAP2 (fun (f, x, e) uvar => (f, 0, uvar)) funs (HOL.MAP (fun n => infer_t.Infer_Tuvar (n + uvs')) (HOL.COUNT_LIST (HOL.LENGTH funs))))) := by
  intro u fs lo h
  apply namespaceProps.nsAll_alist_to_ns
  apply Aux.M3PartB.map2Every
  rintro ⟨f,x,e⟩ hf t ht
  simp [MAP,Aux.COUNT_LIST_eq] at ht
  obtain ⟨n,hn,rfl⟩ := ht
  simp only [check_t, count]
  rcases h with rfl | h <;> simp [LENGTH] at * <;> omega

/- HOL4: (!t uvs tvs.
   check_t 0 (count (uvs + tvs)) (infer_deBruijn_subst (MAP (\n. Infer_Tuvar (uvs + n)) (COUNT_LIST tvs)) t)
   =
   check_t tvs (count (uvs + tvs)) t) ∧
 (!ts uvs tvs.
   EVERY (check_t 0 (count (uvs + tvs)) o infer_deBruijn_subst (MAP (\n. Infer_Tuvar (uvs + n)) (COUNT_LIST tvs))) ts
   =
   EVERY (check_t tvs (count (uvs + tvs))) ts) -/
theorem check_t_infer_db_subst :
    (∀ t uvs tvs, infer.check_t 0 (HOL.count (uvs + tvs)) (infer.infer_deBruijn_subst (HOL.MAP (fun n => infer_t.Infer_Tuvar (uvs + n)) (HOL.COUNT_LIST tvs)) t) = infer.check_t tvs (HOL.count (uvs + tvs)) t)
    ∧ (∀ ts uvs tvs, HOL.EVERY (infer.check_t 0 (HOL.count (uvs + tvs)) ∘ infer.infer_deBruijn_subst (HOL.MAP (fun n => infer_t.Infer_Tuvar (uvs + n)) (HOL.COUNT_LIST tvs))) ts = HOL.EVERY (infer.check_t tvs (HOL.count (uvs + tvs))) ts) := by
  have h (t : infer_t) (u b : Nat) : check_t 0 (count (u+b)) (infer_deBruijn_subst (MAP (fun n => infer_t.Infer_Tuvar (u+n)) (COUNT_LIST b)) t) ↔ check_t b (count (u+b)) t := by
    induction t using Aux.M3PartB.inferTypeInd with
    | uv n => simp [infer_deBruijn_subst,check_t]
    | db n =>
      simp only [infer_deBruijn_subst,check_t,MAP,Aux.COUNT_LIST_eq,List.length_map,List.length_range]
      split <;> rename_i hn
      · rw [Aux.EL_eq _ _ (by simpa using hn)]
        simp [check_t,count,hn]
      · simp [check_t,hn]
    | app ts tc ih => simp [infer_deBruijn_subst,Aux.M3PartB.substListMap,check_t]; grind
  exact ⟨fun t u b => propext (h t u b), by simp [Aux.EVERY_iff,Function.comp_def,h]⟩

/- HOL4: (!t tvs1 tvs2.
   check_t tvs1  (count tvs2) (infer_deBruijn_subst (MAP (\n. Infer_Tuvar n) (COUNT_LIST tvs2)) t)
   =
   check_t (tvs1 + tvs2) (count tvs2) t) ∧
 (!ts tvs1 tvs2.
   EVERY (check_t tvs1 (count tvs2) o infer_deBruijn_subst (MAP (\n. Infer_Tuvar n) (COUNT_LIST tvs2))) ts
   =
   EVERY (check_t (tvs1 + tvs2) (count tvs2)) ts) -/
theorem check_t_infer_db_subst2 :
    (∀ t tvs1 tvs2, infer.check_t tvs1 (HOL.count tvs2) (infer.infer_deBruijn_subst (HOL.MAP (fun n => infer_t.Infer_Tuvar n) (HOL.COUNT_LIST tvs2)) t)
    ↔ infer.check_t (tvs1 + tvs2) (HOL.count tvs2) t)
    ∧ (∀ ts tvs1 tvs2, HOL.EVERY (infer.check_t tvs1 (HOL.count tvs2) ∘ infer.infer_deBruijn_subst (HOL.MAP (fun n => infer_t.Infer_Tuvar n) (HOL.COUNT_LIST tvs2))) ts
    ↔ HOL.EVERY (infer.check_t (tvs1 + tvs2) (HOL.count tvs2)) ts) := by
  have h (t : infer_t) (a b : Nat) : check_t a (count b) (infer_deBruijn_subst (MAP infer_t.Infer_Tuvar (COUNT_LIST b)) t) ↔ check_t (a+b) (count b) t := by
    induction t using Aux.M3PartB.inferTypeInd with
    | uv n => simp [infer_deBruijn_subst,check_t]
    | db n =>
      simp only [infer_deBruijn_subst,check_t,MAP,Aux.COUNT_LIST_eq,List.length_map,List.length_range]
      split <;> rename_i hn
      · rw [Aux.EL_eq _ _ (by simpa using hn)]
        simp [check_t,count,hn]; omega
      · simp only [check_t]; omega
    | app ts tc ih => simp [infer_deBruijn_subst,Aux.M3PartB.substListMap,check_t]; grind
  exact ⟨h, by simp [Aux.EVERY_iff,Function.comp_def,h]⟩

/- HOL4: open_ienv path ienv = SOME opened ∧
  ienv_val_ok uvars ienv.inf_v ⇒
  ienv_val_ok uvars (extend_dec_ienv opened ienv).inf_v -/
theorem ienv_val_ok_open_extend :
    ∀ path ienv opened uvars, infer.open_ienv path ienv = Option.some opened ∧ infer.ienv_val_ok uvars ienv.inf_v
    → infer.ienv_val_ok uvars (infer.extend_dec_ienv opened ienv).inf_v := by
  rintro path env op u ⟨ho,hv⟩
  exact namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_after_nsOpen _ _ _ _ ⟨(Aux.M3PartB.openComponents ho).1,hv⟩,hv⟩

/- HOL4: (∀l ienv e st st' t.
     infer_e l ienv e st = (M_success t, st') ∧
     ienv_val_ok (count st.next_uvar) ienv.inf_v
     ⇒
    check_t 0 (count st'.next_uvar) t) ∧
  (∀l ienv es st st' ts.
     infer_es l ienv es st = (M_success ts, st') ∧
     ienv_val_ok (count st.next_uvar) ienv.inf_v
     ⇒
     EVERY (check_t 0 (count st'.next_uvar)) ts) ∧
  (∀l ienv pes t1 t2 st st'.
     infer_pes l ienv pes t1 t2 st = (M_success (), st') ∧
    ienv_val_ok (count st.next_uvar) ienv.inf_v
     ⇒
     T) ∧
  (∀l ienv funs st st' ts'.
     infer_funs l ienv funs st = (M_success ts', st') ∧
     ienv_val_ok (count st.next_uvar) ienv.inf_v
     ⇒
     EVERY (check_t 0 (count st'.next_uvar)) ts') -/
end inferProps

namespace Aux.M3PartB
open HOL inferProps infer infer_t typeSystem
theorem opChecks {α : Type} :
    ∀ l (tvs : α) op ts t st st', infer.constrain_op l op ts st = (ml_monadBase.M_success t, st')
    ∧ HOL.EVERY (infer.check_t 0 (HOL.count st.next_uvar)) ts → infer.check_t 0 (HOL.count st'.next_uvar) t := by
  rintro l tvs op ts t st u ⟨h,ht⟩
  have simple (op : ast.op) : check_t 0 (count u.next_uvar) (op_simple_constraints op).2.2 := by
    cases op <;> simp [op_simple_constraints,Tem,check_t] <;>
      split <;> simp [Tem,check_t]
  unfold constrain_op at h
  generalize he : op_simple_constraints op = z at h
  rcases z with ⟨b,ar,rt⟩
  dsimp only at h
  split at h
  · split at h
    · simp [failwith_success] at h
    · simp only [st_ex_ignore_bind_success,st_ex_return_success] at h
      obtain ⟨_,_,_,rfl,_⟩ := h
      simpa [he] using simple op
  · have mono := (Aux.M3PartB.opAdvances (l := l) (op := op) (ts := ts) (st := st) (t := t) (u := u))
    have more (t) (h : check_t 0 (count st.next_uvar) t) (hu : st.next_uvar ≤ u.next_uvar) :
        check_t 0 (count u.next_uvar) t := check_t_more5.1 t _ _ h _ (fun _ hx => Nat.lt_of_lt_of_le hx hu)
    split at h <;> simp only [infer.instMonadAction, bind, pure, st_ex_bind_success,
      st_ex_return_success, fresh_uvar_success, add_constraint_success,failwith_success] at h
    all_goals simp only [EVERY] at ht
    all_goals grind [check_t,count]
end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

set_option maxHeartbeats 1800000 in
theorem infer_e_check_t :
    (∀ l ienv e st st' t, infer.infer_e l ienv e st = (ml_monadBase.M_success t, st')
    ∧ infer.ienv_val_ok (HOL.count st.next_uvar) ienv.inf_v → infer.check_t 0 (HOL.count st'.next_uvar) t)
    ∧ (∀ l ienv es st st' ts, infer.infer_es l ienv es st = (ml_monadBase.M_success ts, st')
    ∧ infer.ienv_val_ok (HOL.count st.next_uvar) ienv.inf_v
    → HOL.EVERY (infer.check_t 0 (HOL.count st'.next_uvar)) ts)
    ∧ (∀ l ienv pes t1 t2 st st', infer.infer_pes l ienv pes t1 t2 st = (ml_monadBase.M_success (), st')
    ∧ infer.ienv_val_ok (HOL.count st.next_uvar) ienv.inf_v → True)
    ∧ (∀ l ienv funs st st' ts', infer.infer_funs l ienv funs st = (ml_monadBase.M_success ts', st')
    ∧ infer.ienv_val_ok (HOL.count st.next_uvar) ienv.inf_v
    → HOL.EVERY (infer.check_t 0 (HOL.count st'.next_uvar)) ts') := by
  let E {α : Type} (P : Nat → α → Prop) (ie : inf_env) (m : infer_st → ml_monadBase.exc α (Option ast.locs × mlstring.mlstring) × infer_st) := ∀ st t u,
    m st = (.M_success t,u) → ienv_val_ok (count st.next_uvar) ie.inf_v → P u.next_uvar t
  let T := fun n => check_t 0 (count n)
  let L := fun n => EVERY (T n)
  have H : (∀ l ie e, E T ie (infer_e l ie e)) ∧ (∀ l ie fs, E L ie (infer_funs l ie fs)) ∧
      (∀ l ie es, E L ie (infer_es l ie es)) ∧ (∀ l ie ps a b, E (fun _ _ => True) ie (infer_pes l ie ps a b)) := by
    apply infer_e.mutual_induct
    all_goals intros
    all_goals simp only [E,T,L] at *
    all_goals intro st t u h ok
    all_goals try trivial
    all_goals first | rw [infer_e] at h | rw [infer_funs] at h | rw [infer_es] at h
    all_goals try simp only [*,Bool.false_eq_true,if_true,if_false,infer.instMonadAction,bind,pure,st_ex_ignore_bind_success,
      st_ex_bind_success,st_ex_return_success,lookup_st_ex_success,fresh_uvar_success,n_fresh_uvar_success,
      add_constraint_success,add_constraints_success,check_dups_success,guard_success,type_name_check_subst_success.1,
      failwith_success,Prod.exists,Prod.mk.injEq] at h
    all_goals have me := infer_e_next_uvar_mono.1
    all_goals have ml := infer_e_next_uvar_mono.2.1
    all_goals have mp := infer_e_next_uvar_mono.2.2.1
    all_goals have mf := infer_e_next_uvar_mono.2.2.2
    all_goals have ms := infer_shape_next_uvar_mono.1
    all_goals have more (n m : Nat) (ie : inf_env) (h : ienv_val_ok (count n) ie.inf_v) (le : n ≤ m) :
      ienv_val_ok (count m) ie.inf_v := check_env_more _ _ h _ le
    all_goals have bindok (n : Nat) (ie : inf_env) (x v) (ht : check_t 0 (count n) v) (h : ienv_val_ok (count n) ie.inf_v) :
      ienv_val_ok (count n) (nsBind x (0,v) ie.inf_v) := namespaceProps.nsAll_nsBind _ _ _ _ ⟨ht,h⟩
    all_goals have grow (n m k : Nat) (v : infer_t) (ht : check_t k (count n) v) (le : n ≤ m) : check_t k (count m) v := check_t_more4.1 _ _ _ ht _ le
    case case10 =>
      obtain ⟨k,v,_,⟨hl,rfl⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := h
      apply (check_t_infer_db_subst.1 ..).mpr
      exact grow _ _ _ _ (ok _ _ hl) (Nat.le_add_right ..)
    case case12 =>
      obtain ⟨vs,tys,tc,_,⟨hl,rfl⟩,args,m,hr,_,_,⟨rfl,rfl⟩,_,_,⟨_,_,rfl⟩,_,z,⟨_,_,hn,_,_⟩,rfl,rfl⟩ := h
      simp only [check_t,MAP,Aux.COUNT_LIST_eq,List.forall_mem_map,List.mem_range,count]
      change m.next_uvar + vs.length = _ at hn
      omega
    case case11 =>
      rename_i ih
      obtain ⟨ts,m,hv,rfl,rfl⟩ := h
      simpa only [check_t] using (Aux.EVERY_iff ..).mp (ih _ _ _ hv ok)
    case case13 =>
      rename_i l ie x e ih
      obtain ⟨_,_,⟨rfl,rfl⟩,v,m,hv,rfl,rfl⟩ := h
      have hle : st.next_uvar + 1 ≤ m.next_uvar := me _ _ _ _ _ _ hv
      have harg : check_t 0 (count (st.next_uvar+1)) (Infer_Tuvar st.next_uvar) := by simp [check_t,count]
      have hres := ih _ _ _ _ hv (bindok _ ie _ _ harg (more _ _ ie ok (Nat.le_succ _)))
      simp [check_t,hres,count]; omega
    case case14 =>
      rename_i ih
      obtain ⟨ts,m,hr,hop⟩ := h
      exact Aux.M3PartB.opChecks _ () _ _ _ _ _ ⟨hop,ih _ _ _ hr ok⟩
    case case19 =>
      rename_i l ie name a b i1 i2
      obtain ⟨v,m,ha,hb⟩ := h
      apply i2 _ _ _ _ hb
      have hm := more _ _ _ ok (me _ _ _ _ _ _ ha)
      have ht := i1 _ _ _ ha ok
      cases name <;> simp [nsOptBind] <;> first | exact hm | exact bindok _ _ _ _ ht hm
    case case20 =>
      rename_i l ie fs b ihf ihe
      obtain ⟨_,st₀,⟨rfl,_⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨_,_,hn,_,hc⟩,hb⟩ := h
      apply ihe _ _ _ _ hb
      apply namespaceProps.nsAll_nsAppend
      have hm := mf _ _ _ _ _ _ hf
      have hz : st₀.next_uvar + fs.length ≤ z.next_uvar := Nat.le_trans hm (Nat.le_of_eq hn)
      refine ⟨?_,more _ _ _ ok (by omega)⟩
      simpa only [Nat.add_comm] using check_env_letrec_lem z.next_uvar fs st₀.next_uvar (Or.inr hz)
    case case23 =>
      rename_i l ie path e ih
      obtain ⟨op,m,ho,he⟩ := h
      cases hopt : open_ienv path ie <;> simp [infer_open,hopt,failwith_success,st_ex_return_success] at ho
      obtain ⟨rfl,rfl⟩ := ho
      exact ih _ _ _ _ he (ienv_val_ok_open_extend _ _ _ _ ⟨hopt,ok⟩)
    case case30 =>
      rename_i l ie f x e fs ihe ihf
      obtain ⟨_,_,⟨rfl,rfl⟩,v,m,hv,vs,z,hvs,rfl,rfl⟩ := h
      have hm : st.next_uvar + 1 ≤ m.next_uvar := me _ _ _ _ _ _ hv
      have hz := mf _ _ _ _ _ _ hvs
      have harg : check_t 0 (count (st.next_uvar+1)) (Infer_Tuvar st.next_uvar) := by simp [check_t,count]
      have cv := ihe _ _ _ _ hv (bindok _ ie _ _ harg (more _ _ ie ok (Nat.le_succ _)))
      have cvs := ihf _ _ _ hvs (more _ _ ie ok (by omega))
      refine ⟨?_,cvs⟩
      have cv' := grow _ _ _ _ cv hz
      simp [check_t,count,cv']; omega
    all_goals grind [check_t,EVERY,count]
  exact ⟨fun l ie e s u t h => H.1 l ie e s t u h.1 h.2,
    fun l ie es s u ts h => H.2.2.1 l ie es s ts u h.1 h.2,
    fun _ _ _ _ _ _ _ _ => trivial,fun l ie fs s u ts h => H.2.1 l ie fs s ts u h.1 h.2⟩

/- HOL4: !l tvs op ts t st st'.
    constrain_op l op ts st = (M_success t, st') ∧
    t_wfs st.subst
    ⇒
    t_wfs st'.subst -/
theorem constrain_op_wfs {α : Type} :
    ∀ l (tvs : α) op ts t st st', infer.constrain_op l op ts st = (ml_monadBase.M_success t, st')
    ∧ unify.t_wfs st.subst → unify.t_wfs st'.subst := by
  rintro l tvs op ts t st u ⟨h,hw⟩
  obtain ⟨cs,hc⟩ := (Aux.M3PartB.opAdvances h).2.2
  exact pure_add_constraints_wfs _ cs _ ⟨hc,hw⟩

/- HOL4: !l tvs op ts t st st'.
    constrain_op l op ts st = (M_success t, st') ∧
    EVERY (check_t 0 (count st.next_uvar)) ts
    ⇒
    check_t 0 (count st'.next_uvar) t -/
theorem constrain_op_check_t {α : Type} :
    ∀ l (tvs : α) op ts t st st', infer.constrain_op l op ts st = (ml_monadBase.M_success t, st')
    ∧ HOL.EVERY (infer.check_t 0 (HOL.count st.next_uvar)) ts → infer.check_t 0 (HOL.count st'.next_uvar) t := by
  exact Aux.M3PartB.opChecks

/- HOL4: !l tvs op ts t st st'.
    constrain_op l op ts st = (M_success t, st') ∧
    t_wfs st.subst ∧
    EVERY (check_t 0 (count st.next_uvar)) ts ∧
    check_s tvs (count st.next_uvar) st.subst
    ⇒
    check_s tvs (count st'.next_uvar) st'.subst -/
end inferProps

namespace Aux.M3PartB
open HOL infer infer_t inferProps

set_option maxHeartbeats 1000000 in
theorem checkOpSubst :
    ∀ l tvs op ts t st st', infer.constrain_op l op ts st = (ml_monadBase.M_success t, st') ∧ unify.t_wfs st.subst
    ∧ HOL.EVERY (infer.check_t 0 (HOL.count st.next_uvar)) ts ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst
    → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst := by
  rintro l k op ts t st u ⟨h,hw,ht,hs⟩
  have hm := (Aux.M3PartB.opAdvances h).2.1
  have hsub : SUBSET (count st.next_uvar) (count u.next_uvar) := fun _ hx => Nat.lt_of_lt_of_le hx hm
  have hs' := check_s_more5 _ _ _ _ ⟨hs,hsub⟩
  have ht' : EVERY (check_t k (count u.next_uvar)) ts := (Aux.EVERY_iff ..).mpr fun a ha => by
    have hv := check_t_more5.1 a _ _ ((Aux.EVERY_iff ..).mp ht a ha) _ hsub
    simpa using check_t_more2.1 a _ _ hv k
  have simple (op : ast.op) : EVERY (check_t k (count u.next_uvar)) (op_simple_constraints op).2.1 := by
    cases op <;> simp [op_simple_constraints,Tem,check_t,Aux.EVERY_iff] <;>
      split <;> simp [Tem,check_t,Aux.EVERY_iff,Aux.REPLICATE_eq] <;> grind
  have step {s a b m} (he : unify.t_unify s a b = some m) (hw : unify.t_wfs s)
      (hs : check_s k (count u.next_uvar) s) (ha : check_t k (count u.next_uvar) a)
      (hb : check_t k (count u.next_uvar) b) : check_s k (count u.next_uvar) m :=
    t_unify_check_s _ _ _ _ _ _ ⟨he,hw,hs,ha,hb⟩
  unfold constrain_op at h
  generalize he : op_simple_constraints op = z at h
  rcases z with ⟨b,ar,rt⟩
  dsimp only at h
  split at h
  · split at h
    · simp [failwith_success] at h
    · simp only [st_ex_ignore_bind_success,st_ex_return_success,add_constraints_success] at h
      obtain ⟨_,_,⟨_,_,_,_,hc⟩,_,rfl⟩ := h
      apply pure_add_constraints_check_s _ _ _ _ _ ⟨hc,hw,?_,hs'⟩
      have har := simple op
      rw [he] at har
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨a,b⟩ hp
      rw [Aux.ZIP_eq] at hp
      exact ⟨(Aux.EVERY_iff ..).mp ht' _ (List.of_mem_zip hp).1,(Aux.EVERY_iff ..).mp har _ (List.of_mem_zip hp).2⟩
  · split at h <;> simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
      fresh_uvar_success, add_constraint_success,failwith_success] at h
    all_goals simp only [EVERY] at ht'
    all_goals clear simple he ht hm hsub hs
    all_goals have wf {s a b m} (h : unify.t_unify s a b = some m) (w : unify.t_wfs s) := unify.t_unify_wfs _ _ _ _ ⟨w,h⟩
    all_goals first
    | obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,_,h0,rfl⟩,_,_,⟨_,_,h1,rfl⟩,_,_,⟨_,_,h2,rfl⟩,_,_,⟨_,_,h3,rfl⟩,_,_,⟨_,_,h4,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,_,h0,rfl⟩,_,_,⟨_,_,h1,rfl⟩,_,_,⟨_,_,h2,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,_,h0,rfl⟩,_,_,⟨_,_,h1,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨_,_,h0,rfl⟩,_,_,⟨_,_,h1,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,_,h0,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨_,_,h0,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨rfl,rfl⟩ := h
    all_goals try dsimp only at *
    all_goals try have q0 := step h0 hw hs' (by first | (solve | grind only) | (simp [check_t,count] <;> grind only)) (by first | (solve | grind only) | (simp [check_t,count] <;> grind only))
    all_goals try have w0 := wf h0 hw
    all_goals try have q1 := step h1 w0 q0 (by first | (solve | grind only) | (simp [check_t,count] <;> grind only)) (by first | (solve | grind only) | (simp [check_t,count] <;> grind only))
    all_goals try have w1 := wf h1 w0
    all_goals try have q2 := step h2 w1 q1 (by first | (solve | grind only) | (simp [check_t,count] <;> grind only)) (by first | (solve | grind only) | (simp [check_t,count] <;> grind only))
    all_goals try have w2 := wf h2 w1
    all_goals try have q3 := step h3 w2 q2 (by first | (solve | grind only) | (simp [check_t,count] <;> grind only)) (by first | (solve | grind only) | (simp [check_t,count] <;> grind only))
    all_goals try have w3 := wf h3 w2
    all_goals try have q4 := step h4 w3 q3 (by first | (solve | grind only) | (simp [check_t,count] <;> grind only)) (by first | (solve | grind only) | (simp [check_t,count] <;> grind only))
    all_goals try have w4 := wf h4 w3
    all_goals assumption

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

theorem constrain_op_check_s :
    ∀ l tvs op ts t st st', infer.constrain_op l op ts st = (ml_monadBase.M_success t, st') ∧ unify.t_wfs st.subst
    ∧ HOL.EVERY (infer.check_t 0 (HOL.count st.next_uvar)) ts ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst
    → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst := by
  exact Aux.M3PartB.checkOpSubst

/- HOL4: !uv uv' ienv. ienv_ok (count uv) ienv ∧ uv ≤ uv' ⇒ ienv_ok (count uv') ienv -/
theorem ienv_ok_more :
    ∀ uv uv' ienv, inferProps.ienv_ok (HOL.count uv) ienv ∧ uv ≤ uv' → inferProps.ienv_ok (HOL.count uv') ienv := by
  rintro u v e ⟨⟨h, h'⟩, hle⟩
  exact ⟨check_env_more _ _ h _ hle, h'⟩

/- HOL4: nsOpen path env = SOME opened ∧
  nsAll P env ∧
  (∀id1 id2 v. P id1 v ⇔ P id2 v) ⇒
  nsAll P opened -/
theorem nsAll_after_nsOpen_id_invariant {α β γ : Type} :
    ∀ path (env : «namespace».«namespace» α β γ) opened P, «namespace».nsOpen path env = Option.some opened
    ∧ «namespace».nsAll P env ∧ (∀ id1 id2 v, P id1 v ↔ P id2 v) → «namespace».nsAll P opened := by
  rintro path env opened P ⟨ho, hp, hi⟩ id x hx
  exact (hi _ id x).mp (namespaceProps.nsAll_after_nsOpen path env opened P ⟨ho, hp⟩ id x hx)

/- HOL4: !e1 e2 n. ienv_ok n e1 ∧ ienv_ok n e2 ⇒ ienv_ok n (extend_dec_ienv e1 e2) -/
theorem ienv_ok_extend_dec_ienv :
    ∀ e1 e2 n, inferProps.ienv_ok n e1 ∧ inferProps.ienv_ok n e2 → inferProps.ienv_ok n (infer.extend_dec_ienv e1 e2) := by
  rintro a b n ⟨⟨av, ac, at'⟩, bv, bc, bt⟩
  exact ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨av, bv⟩, namespaceProps.nsAll_nsAppend _ _ _ ⟨ac, bc⟩, namespaceProps.nsAll_nsAppend _ _ _ ⟨at', bt⟩⟩

/- HOL4: !uvars ienv path opened.
    ienv_ok uvars ienv ∧ open_ienv path ienv = SOME opened ⇒
    ienv_ok uvars opened -/
theorem ienv_ok_open_ienv :
    ∀ uvars ienv path opened, inferProps.ienv_ok uvars ienv ∧ infer.open_ienv path ienv = Option.some opened
    → inferProps.ienv_ok uvars opened := by
  rintro u ie path op ⟨⟨hv, hc, ht⟩, ho⟩
  obtain ⟨v,c,t⟩ := Aux.M3PartB.openComponents ho
  exact ⟨namespaceProps.nsAll_after_nsOpen _ _ _ _ ⟨v,hv⟩,namespaceProps.nsAll_after_nsOpen _ _ _ _ ⟨c,hc⟩,namespaceProps.nsAll_after_nsOpen _ _ _ _ ⟨t,ht⟩⟩

/- HOL4: (!l ienv sa t st st' tvs.
  infer_shape l ienv sa t st = (M_success (), st') ∧
  t_wfs st.subst ∧
  tenv_ctor_ok ienv.inf_c ∧
  tenv_abbrev_ok ienv.inf_t ∧
  check_t tvs (count st.next_uvar) t ∧
  check_s tvs (count st.next_uvar) st.subst
  ⇒
  check_s tvs (count st'.next_uvar) st'.subst) ∧
 (!l ienv sas ts st st' tvs.
  infer_shapes l ienv sas ts st = (M_success (), st') ∧
  t_wfs st.subst ∧
  tenv_ctor_ok ienv.inf_c ∧
  tenv_abbrev_ok ienv.inf_t ∧
  EVERY (check_t tvs (count st.next_uvar)) ts ∧
  check_s tvs (count st.next_uvar) st.subst
  ⇒
  check_s tvs (count st'.next_uvar) st'.subst) -/
end inferProps

namespace Aux.M3PartB
open HOL infer infer_t typeSystem inferProps unify

theorem shapeInvariant (l ie) (P : Nat → infer_t → Prop) (S : Nat → fmap Nat infer_t → Prop)
    (more : ∀ n m, n ≤ m → ∀ t, P n t → P m t)
    (grow : ∀ n m, n ≤ m → ∀ s, S n s → S m s)
    (prim : ∀ n p, P n (Tem (t_num_of p)))
    (uv : ∀ n x, x < n → P n (Infer_Tuvar x))
    (tuple : ∀ n ts, EVERY (P n) ts → P n (Infer_Tapp ts Ttup_num))
    (list : ∀ n t, P n t → P n (Infer_Tapp [t] Tlist_num))
    (add : ∀ n s t v z, t_wfs s → S n s → P n t → P n v → t_unify s t v = some z → S n z)
    (pat : ∀ p st t bs u, infer_p l ie p st = (.M_success (t,bs),u) →
      t_wfs st.subst → S st.next_uvar st.subst → P u.next_uvar t ∧ S u.next_uvar u.subst) :
    (∀ sa t st u, infer_shape l ie sa t st = (.M_success (),u) →
      t_wfs st.subst → S st.next_uvar st.subst → P st.next_uvar t → S u.next_uvar u.subst) ∧
    (∀ sas ts st u, infer_shapes l ie sas ts st = (.M_success (),u) →
      t_wfs st.subst → S st.next_uvar st.subst → EVERY (P st.next_uvar) ts → S u.next_uvar u.subst) := by
  apply infer_shape.mutual_induct
  all_goals intros
  all_goals rename_i st u h hw hs ht
  all_goals first | rw [infer_shape] at h | rw [infer_shapes] at h
  all_goals try simp only [infer.instMonadAction,bind,pure,st_ex_ignore_bind_success,st_ex_bind_success,
    st_ex_return_success,fresh_uvar_success,n_fresh_uvar_success,add_constraint_success,failwith_success,
    Prod.exists,Prod.mk.injEq] at h
  case case3 =>
    obtain ⟨v,bs,m,hp,_,z,hz,rfl⟩ := h
    have hm := infer_p_next_uvar_mono.1 _ _ _ _ _ _ _ hp
    obtain ⟨pv,ps⟩ := pat _ _ _ _ _ hp hw hs
    exact add _ _ _ _ _ (infer_p_wfs.1 _ _ _ _ _ _ _ ⟨hw,hp⟩) ps (more _ _ hm _ ht) pv hz
  case case4 =>
    rename_i sas t ih
    obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,z,hz,rfl⟩,hl⟩ := h
    let m := st.next_uvar + sas.length
    have hm : st.next_uvar ≤ m := Nat.le_add_right _ _
    have fresh : EVERY (P m) (MAP (fun n => Infer_Tuvar (st.next_uvar+n)) (COUNT_LIST sas.length)) := by
      apply (Aux.EVERY_iff ..).mpr
      simp only [MAP,Aux.COUNT_LIST_eq,List.forall_mem_map,List.mem_range]
      intro n hn
      exact uv _ _ (Nat.add_lt_add_left hn _)
    exact ih _ _ _ hl (t_unify_wfs _ _ _ _ ⟨hw,hz⟩)
      (add m _ _ _ _ hw (grow _ _ hm _ hs) (more _ _ hm _ ht) (tuple _ _ fresh) hz) fresh
  case case5 =>
    rename_i sa t ih
    obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,z,hz,rfl⟩,hl⟩ := h
    have hm := Nat.le_succ st.next_uvar
    have hv := uv _ _ (Nat.lt_succ_self st.next_uvar)
    exact ih _ _ _ hl (t_unify_wfs _ _ _ _ ⟨hw,hz⟩)
      (add _ _ _ _ _ hw (grow _ _ hm _ hs) (more _ _ hm _ ht) (list _ _ hv) hz) hv
  case case7 =>
    rename_i i1 i2
    obtain ⟨_,m,hp,hq⟩ := h
    have hm := infer_shape_next_uvar_mono.1 _ _ _ _ _ _ hp
    exact i2 _ _ hq (infer_shape_wfs.1 _ _ _ _ _ _ ⟨hp,hw⟩) (i1 _ _ hp hw hs ht.1)
      ((Aux.EVERY_iff ..).mpr (fun x hx => more _ _ hm x ((Aux.EVERY_iff ..).mp ht.2 x hx)))
  all_goals grind

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

theorem infer_shape_check_s :
    (∀ l ienv sa t st st' tvs, infer.infer_shape l ienv sa t st = (ml_monadBase.M_success (), st')
    ∧ unify.t_wfs st.subst ∧ typeSoundInvariants.tenv_ctor_ok ienv.inf_c
    ∧ typeSoundInvariants.tenv_abbrev_ok ienv.inf_t ∧ infer.check_t tvs (HOL.count st.next_uvar) t
    ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst)
    ∧ (∀ l ienv sas ts st st' tvs, infer.infer_shapes l ienv sas ts st = (ml_monadBase.M_success (), st')
    ∧ unify.t_wfs st.subst ∧ typeSoundInvariants.tenv_ctor_ok ienv.inf_c
    ∧ typeSoundInvariants.tenv_abbrev_ok ienv.inf_t ∧ HOL.EVERY (infer.check_t tvs (HOL.count st.next_uvar)) ts
    ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst) := by
  have H (l ie k) (hc : tenv_ctor_ok ie.inf_c) (ha : tenv_abbrev_ok ie.inf_t) :=
    Aux.M3PartB.shapeInvariant l ie (fun n => check_t k (count n)) (fun n => check_s k (count n))
      (fun _ _ h t ht => check_t_more4.1 _ _ _ ht _ h)
      (fun _ _ h s hs => check_s_more2 _ _ _ hs _ h)
      (by intros; simp [Tem,check_t]) (by intros; simpa [check_t,count])
      (fun _ _ h => by simpa only [check_t] using (Aux.EVERY_iff ..).mp h) (by intros; simp_all [check_t])
      (fun _ _ _ _ _ hw hs ht hv hu => t_unify_check_s _ _ _ _ _ _ ⟨hu,hw,hs,ht,hv⟩)
      (fun p st t bs u h hw hs => ⟨by
        have ht := (infer_p_check_t.1 _ _ _ _ _ _ _ h).2
        exact Aux.M3PartB.checkMono (Nat.zero_le _) (fun _ h => h) _ ht,
        infer_p_check_s.1 _ _ _ _ _ _ _ _ ⟨h,hw,hc,ha,hs⟩⟩)
  constructor
  · rintro l ie sa t st u k ⟨h,hw,hc,ha,ht,hs⟩
    exact (H l ie k hc ha).1 _ _ _ _ h hw hs ht
  · rintro l ie sas ts st u k ⟨h,hw,hc,ha,ht,hs⟩
    exact (H l ie k hc ha).2 _ _ _ _ h hw hs ht

/- HOL4: (!l ienv e st st' t tvs.
    infer_e l ienv e st = (M_success t, st') ∧
    t_wfs st.subst ∧
    ienv_ok (count st.next_uvar) ienv ∧
    check_s tvs (count st.next_uvar) st.subst
    ⇒
    check_s tvs (count st'.next_uvar) st'.subst) ∧
 (!l ienv es st st' ts tvs.
    infer_es l ienv es st = (M_success ts, st') ∧
    t_wfs st.subst ∧
    ienv_ok (count st.next_uvar) ienv ∧
    check_s tvs (count st.next_uvar) st.subst
    ⇒
    check_s tvs (count st'.next_uvar) st'.subst) ∧
 (!l ienv pes t1 t2 st st' tvs.
    infer_pes l ienv pes t1 t2 st = (M_success (), st') ∧
    t_wfs st.subst ∧
    ienv_ok (count st.next_uvar) ienv ∧
    check_t 0 (count st.next_uvar) t1 ∧
    check_t 0 (count st.next_uvar) t2 ∧
    check_s tvs (count st.next_uvar) st.subst
    ⇒
    check_s tvs (count st'.next_uvar) st'.subst) ∧
 (!l ienv funs st st' ts' tvs.
    infer_funs l ienv funs st = (M_success ts', st') ∧
    t_wfs st.subst ∧
    ienv_ok (count st.next_uvar) ienv ∧
    check_s tvs (count st.next_uvar) st.subst
    ⇒
    check_s tvs (count st'.next_uvar) st'.subst) -/
set_option maxHeartbeats 2500000 in
theorem infer_e_check_s :
    (∀ l ienv e st st' t tvs, infer.infer_e l ienv e st = (ml_monadBase.M_success t, st') ∧ unify.t_wfs st.subst
    ∧ inferProps.ienv_ok (HOL.count st.next_uvar) ienv ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst
    → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst)
    ∧ (∀ l ienv es st st' ts tvs, infer.infer_es l ienv es st = (ml_monadBase.M_success ts, st')
    ∧ unify.t_wfs st.subst ∧ inferProps.ienv_ok (HOL.count st.next_uvar) ienv
    ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst)
    ∧ (∀ l ienv pes t1 t2 st st' tvs, infer.infer_pes l ienv pes t1 t2 st = (ml_monadBase.M_success (), st')
    ∧ unify.t_wfs st.subst ∧ inferProps.ienv_ok (HOL.count st.next_uvar) ienv
    ∧ infer.check_t 0 (HOL.count st.next_uvar) t1 ∧ infer.check_t 0 (HOL.count st.next_uvar) t2
    ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst)
    ∧ (∀ l ienv funs st st' ts' tvs, infer.infer_funs l ienv funs st = (ml_monadBase.M_success ts', st')
    ∧ unify.t_wfs st.subst ∧ inferProps.ienv_ok (HOL.count st.next_uvar) ienv
    ∧ infer.check_s tvs (HOL.count st.next_uvar) st.subst → infer.check_s tvs (HOL.count st'.next_uvar) st'.subst) := by
  let T := fun n => check_t 0 (count n)
  let E {α : Type} (k : Nat) (ie : inf_env) (P : Nat → Prop)
      (act : infer_st → ml_monadBase.exc α (Option ast.locs × mlstring.mlstring) × infer_st) :=
    ∀ st t u, act st = (.M_success t,u) → ienv_ok (count st.next_uvar) ie →
    unify.t_wfs st.subst → check_s k (count st.next_uvar) st.subst → P st.next_uvar →
    check_s k (count u.next_uvar) u.subst
  have H (k) : (∀ l ie e, E k ie (fun _ => True) (infer_e l ie e)) ∧
      (∀ l ie fs, E k ie (fun _ => True) (infer_funs l ie fs)) ∧
      (∀ l ie es, E k ie (fun _ => True) (infer_es l ie es)) ∧
      (∀ l ie ps a b, E k ie (fun n => T n a ∧ T n b) (infer_pes l ie ps a b)) := by
    have more (n m : Nat) ie (h : ienv_ok (count n) ie) (le : n ≤ m) := ienv_ok_more _ _ _ ⟨h,le⟩
    have grow (n m : Nat) t (h : T n t) (le : n ≤ m) : T m t := check_t_more4.1 _ _ _ h _ le
    have add (n s a b z) (hu : unify.t_unify s a b = some z) (hw : unify.t_wfs s)
        (hc : check_s k (count n) s) (ha : T n a) (hb : T n b) : check_s k (count n) z :=
      t_unify_check_s _ _ _ _ _ _ ⟨hu,hw,hc,Aux.M3PartB.checkMono (Nat.zero_le _) (fun _ h => h) _ ha,
        Aux.M3PartB.checkMono (Nat.zero_le _) (fun _ h => h) _ hb⟩
    have ex (l ie e st t u) (h : infer_e l ie e st = (.M_success t,u)) (ok : ienv_ok (count st.next_uvar) ie)
        (hw : unify.t_wfs st.subst) : st.next_uvar ≤ u.next_uvar ∧ T u.next_uvar t ∧ unify.t_wfs u.subst ∧ ienv_ok (count u.next_uvar) ie :=
      ⟨infer_e_next_uvar_mono.1 _ _ _ _ _ _ h,infer_e_check_t.1 _ _ _ _ _ _ ⟨h,ok.1⟩,
       infer_e_wfs.1 _ _ _ _ _ _ ⟨h,hw⟩,more _ _ ie ok (infer_e_next_uvar_mono.1 _ _ _ _ _ _ h)⟩
    have es (l ie e st ts u) (h : infer_es l ie e st = (.M_success ts,u)) (ok : ienv_ok (count st.next_uvar) ie)
        (hw : unify.t_wfs st.subst) : st.next_uvar ≤ u.next_uvar ∧ EVERY (T u.next_uvar) ts ∧ unify.t_wfs u.subst ∧ ienv_ok (count u.next_uvar) ie :=
      ⟨infer_e_next_uvar_mono.2.1 _ _ _ _ _ _ h,infer_e_check_t.2.1 _ _ _ _ _ _ ⟨h,ok.1⟩,
       infer_e_wfs.2.1 _ _ _ _ _ _ ⟨h,hw⟩,more _ _ ie ok (infer_e_next_uvar_mono.2.1 _ _ _ _ _ _ h)⟩
    have bindok (n ie x v) (ht : T n v) (ok : ienv_ok (count n) ie) :
        ienv_ok (count n) {ie with inf_v := nsBind x (0,v) ie.inf_v} :=
      ⟨namespaceProps.nsAll_nsBind _ _ _ _ ⟨ht,ok.1⟩,ok.2⟩
    have prim (n tc) : T n (Infer_Tapp [] tc) := by simp [T,check_t]
    have uv (n m) (h : m < n) : T n (Infer_Tuvar m) := by simpa [T,check_t,count]
    apply infer_e.mutual_induct
    all_goals intros
    all_goals simp only [E] at *
    all_goals intro st t u h ok hw hs hpre
    all_goals first | rw [infer_e] at h | rw [infer_es] at h | rw [infer_funs] at h | rw [infer_pes] at h
    all_goals try simp only [*,Bool.false_eq_true,if_true,if_false,infer.instMonadAction,bind,pure,st_ex_ignore_bind_success,
      st_ex_bind_success,st_ex_return_success,lookup_st_ex_success,fresh_uvar_success,n_fresh_uvar_success,
      add_constraint_success,add_constraints_success,check_dups_success,guard_success,type_name_check_subst_success.1,
      failwith_success,Prod.exists,Prod.mk.injEq] at h
    case case12 =>
      rename_i l ie cn terms ih
      obtain ⟨vs,tys,tc,_,⟨hl,rfl⟩,args,m,hr,_,_,⟨rfl,rfl⟩,_,_,⟨_,_,rfl⟩,_,z,⟨_,_,hn,_,hcs⟩,rfl,rfl⟩ := h
      change m.next_uvar + vs.length = _ at hn
      obtain ⟨_,hargs,wm,_⟩ := es _ _ _ _ _ _ hr ok hw
      have hsm := ih _ _ _ hr ok hw hs trivial
      have htys : EVERY (check_freevars 0 vs) tys := ok.2.1 _ _ hl
      have le : m.next_uvar ≤ z.next_uvar := by omega
      apply pure_add_constraints_check_s _ _ _ _ _ ⟨hcs,wm,?_,check_s_more2 _ _ _ hsm _ le⟩
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨a,b⟩ hp
      rw [Aux.ZIP_eq] at hp
      have h₁ := (List.of_mem_zip hp).1
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.of_mem_zip hp).2
      refine ⟨Aux.M3PartB.checkMono (Nat.zero_le _) (fun x hx => Nat.lt_of_lt_of_le hx le) _ ((Aux.EVERY_iff ..).mp hargs a h₁),?_⟩
      have cv := check_infer_type_subst.1 v vs m.next_uvar ((Aux.EVERY_iff ..).mp htys v hv)
      apply Aux.M3PartB.checkMono (Nat.zero_le k) _ _ cv
      intro x hx
      change x < vs.length + m.next_uvar at hx
      change x < z.next_uvar
      omega
    case case14 =>
      rename_i ih
      obtain ⟨ts,m,hr,hop⟩ := h
      obtain ⟨_,ht,wm,_⟩ := es _ _ _ _ _ _ hr ok hw
      exact constrain_op_check_s _ _ _ _ _ _ _ ⟨hop,wm,ht,ih _ _ _ hr ok hw hs trivial⟩
    case case19 =>
      rename_i l ie name a b i1 i2
      obtain ⟨v,m,ha,hb⟩ := h
      obtain ⟨_,ht,wm,om⟩ := ex _ _ _ _ _ _ ha ok hw
      apply i2 _ _ _ _ hb _ wm (i1 _ _ _ ha ok hw hs trivial) trivial
      cases name <;> simp [nsOptBind] <;> first | exact om | exact bindok _ _ _ _ ht om
    case case20 =>
      rename_i l ie fs b ihf ihe
      obtain ⟨_,st₀,⟨rfl,_⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨_,_,hn,_,hc⟩,hb⟩ := h
      let vars := MAP (fun i => Infer_Tuvar (st₀.next_uvar + i)) (COUNT_LIST fs.length)
      have ok₀ := more _ _ ie ok (Nat.le_add_right st₀.next_uvar fs.length)
      have newok : ienv_ok (count (st₀.next_uvar + fs.length)) {ie with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f,x,e) v => (f,0,v)) fs vars)) ie.inf_v} := by
        refine ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨?_,ok₀.1⟩,ok.2⟩
        simpa only [vars,Nat.add_comm] using check_env_letrec_lem (st₀.next_uvar + fs.length) fs st₀.next_uvar (Or.inr (Nat.le_refl _))
      have hsm := ihf _ _ _ _ hf newok hw (check_s_more2 _ _ _ hs _ (Nat.le_add_right ..)) trivial
      have wm := infer_e_wfs.2.2.2 _ _ _ _ _ _ ⟨hf,hw⟩
      have ht := infer_e_check_t.2.2.2 _ _ _ _ _ _ ⟨hf,newok.1⟩
      have le : st₀.next_uvar + fs.length ≤ m.next_uvar := infer_e_next_uvar_mono.2.2.2 _ _ _ _ _ _ hf
      apply ihe _ _ _ _ hb (more _ _ _ newok (Nat.le_trans le (Nat.le_of_eq hn)))
        (pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩) _ trivial
      rw [← hn]
      apply pure_add_constraints_check_s _ _ _ _ _ ⟨hc,wm,?_,hsm⟩
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨a,b⟩ hp
      rw [Aux.ZIP_eq] at hp
      have h₁ := (List.of_mem_zip hp).1
      have h₂ := (Aux.EVERY_iff ..).mp ht _ (List.of_mem_zip hp).2
      refine ⟨?_,Aux.M3PartB.checkMono (Nat.zero_le _) (fun _ h => h) _ h₂⟩
      simp only [MAP,Aux.COUNT_LIST_eq,List.mem_map,List.mem_range] at h₁
      obtain ⟨i,hi,rfl⟩ := h₁
      simp only [check_t,count]
      omega
    case case21 =>
      rename_i ih
      obtain ⟨v,m,hr,ty,_,⟨rfl,rfl,hfv,hn⟩,_,_,⟨_,z,hz,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨_,ht,wm,_⟩ := ex _ _ _ _ _ _ hr ok hw
      exact add _ _ _ _ _ hz wm (ih _ _ _ hr ok hw hs trivial) ht
        (Aux.M3PartB.checkMono (Nat.le_refl _) (fun _ h => False.elim h) _
          (infer_type_subst_empty_check.1 _ (typeSysProps.check_freevars_type_name_subst _ _ _ _ ⟨ok.2.2,hn,hfv⟩)))
    case case23 =>
      rename_i l ie path e ih
      obtain ⟨op,m,ho,he⟩ := h
      cases hopt : open_ienv path ie <;> simp [infer_open,hopt,failwith_success,st_ex_return_success] at ho
      obtain ⟨rfl,rfl⟩ := ho
      exact ih _ _ _ _ he (ienv_ok_extend_dec_ienv _ _ _ ⟨ienv_ok_open_ienv _ _ _ _ ⟨ok,hopt⟩,ok⟩) hw hs trivial
    case case24 =>
      rename_i ih
      obtain ⟨v,m,hr,_,z,hshape,rfl,rfl⟩ := h
      obtain ⟨_,ht,wm,_⟩ := ex _ _ _ _ _ _ hr ok hw
      exact infer_shape_check_s.1 _ _ _ _ _ _ _ ⟨hshape,wm,ok.2.1,ok.2.2,
        Aux.M3PartB.checkMono (Nat.zero_le k) (fun _ h => h) _ ht,ih _ _ _ hr ok hw hs trivial⟩
    case case16 =>
      rename_i i1 i2 i3
      obtain ⟨a,m,ha,_,_,⟨_,s₁,h₁,rfl⟩,b,n,hb,c,z,hc,_,_,⟨_,s₂,h₂,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨_,ca,wm,om⟩ := ex _ _ _ _ _ _ ha ok hw
      have w₁ := unify.t_unify_wfs _ _ _ _ ⟨wm,h₁⟩
      have cs₁ := add _ _ _ _ _ h₁ wm (i1 _ _ _ ha ok hw hs trivial) ca (prim ..)
      obtain ⟨_,cb,wn,on⟩ := ex _ _ _ _ _ _ hb om w₁
      have csn := i2 _ _ _ hb om w₁ cs₁ trivial
      obtain ⟨le,cc,wz,_⟩ := ex _ _ _ _ _ _ hc on wn
      exact add _ _ _ _ _ h₂ wz (i3 _ _ _ hc on wn csn trivial) (grow _ _ _ cb le) cc
    case case26 =>
      rename_i l ie p e ps a b ihe ihp
      obtain ⟨v,bs,_,hp,_,m,⟨rfl,_⟩,_,_,⟨_,s₁,h₁,rfl⟩,v',z,he,_,_,⟨_,s₂,h₂,rfl⟩,hr⟩ := h
      obtain ⟨cbs,cv⟩ := infer_p_check_t.1 _ _ _ _ _ _ _ hp
      have sm := infer_p_check_s.1 _ _ _ _ _ _ _ _ ⟨hp,hw,ok.2.1,ok.2.2,hs⟩
      have wm := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨hw,hp⟩
      have lm := infer_p_next_uvar_mono.1 _ _ _ _ _ _ _ hp
      have om := more _ _ _ ok lm
      have oe : ienv_ok (count m.next_uvar) {ie with inf_v := nsAppend (alist_to_ns (bs.map (fun x => (x.1,0,x.2)))) ie.inf_v} := by
        refine ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,om.1⟩,om.2⟩
        apply (Aux.EVERY_iff ..).mpr
        intro q hq
        obtain ⟨⟨x,t⟩,hm,rfl⟩ := List.mem_map.mp hq
        exact (Aux.EVERY_iff ..).mp cbs (x,t) hm
      have w₁ := unify.t_unify_wfs _ _ _ _ ⟨wm,h₁⟩
      have cs₁ := add _ _ _ _ _ h₁ wm sm (grow _ _ _ hpre.1 lm) cv
      obtain ⟨lz,cv',wz,_⟩ := ex _ _ _ _ _ _ he oe w₁
      change m.next_uvar ≤ z.next_uvar at lz
      have le := Nat.le_trans lm lz
      have cs₂ := add _ _ _ _ _ h₂ wz (ihe _ _ _ _ he oe w₁ cs₁ trivial) (grow _ _ _ hpre.2 le) cv'
      exact ihp _ _ _ hr (more _ _ _ ok le) (unify.t_unify_wfs _ _ _ _ ⟨wz,h₂⟩) cs₂
        ⟨grow _ _ _ hpre.1 le,grow _ _ _ hpre.2 le⟩
    all_goals grind (gen := 5) [check_s_more2, unify.t_unify_wfs]
  exact ⟨fun l ie e st u t k ⟨h,hw,ok,hs⟩ => (H k).1 l ie e st t u h ok hw hs trivial,
    fun l ie es st u t k ⟨h,hw,ok,hs⟩ => (H k).2.2.1 l ie es st t u h ok hw hs trivial,
    fun l ie ps a b st u k ⟨h,hw,ok,ha,hb,hs⟩ => (H k).2.2.2 l ie ps a b st () u h ok hw hs ⟨ha,hb⟩,
    fun l ie fs st u t k ⟨h,hw,ok,hs⟩ => (H k).2.1 l ie fs st t u h ok hw hs trivial⟩

/- HOL4: !tvs ts.
  (∀uv. uv ∈ FDOM (FEMPTY |++ ts) ⇒ ∃tv. (FEMPTY |++ ts) ' uv = tv ∧ tv < tvs)
  ⇒
  (∀uv. uv ∈ FDOM (FEMPTY |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) ts) ⇒ ∃tv. (FEMPTY |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) ts) ' uv = Infer_Tvar_db tv ∧ tv < tvs) -/
theorem generalise_complete_lemma {α : Type} :
    ∀ tvs (ts : List (α × Nat)), (∀ uv, HOL.FDOM (HOL.FUPDATE_LIST HOL.FEMPTY ts) uv
    → (∃ tv, HOL.FAPPLY (HOL.FUPDATE_LIST HOL.FEMPTY ts) uv = tv ∧ tv < tvs))
    → (∀ uv, HOL.FDOM (HOL.FUPDATE_LIST HOL.FEMPTY (HOL.MAP (fun (uv, tv) => (uv, infer_t.Infer_Tvar_db tv)) ts)) uv
    → (∃ tv, HOL.FAPPLY (HOL.FUPDATE_LIST HOL.FEMPTY (HOL.MAP (fun (uv, tv) => (uv, infer_t.Infer_Tvar_db tv)) ts)) uv = infer_t.Infer_Tvar_db tv
    ∧ tv < tvs)) := by
  rintro tvs ts h x hx
  have mapLook {β γ : Type} (f : β → γ) (ls : List (α × β)) :
      ALOOKUP (ls.map (fun p => (p.1,f p.2))) x = (ALOOKUP ls x).map f := by
    induction ls with
    | nil => simp [ALOOKUP]
    | cons p ps ih => rcases p with ⟨a,b⟩; simp only [List.map_cons,Aux.ALOOKUP_cons]; split <;> simp [ih]
  have hl : (FUPDATE_LIST FEMPTY (MAP (fun (uv,tv) => (uv,Infer_Tvar_db tv)) ts)).look x =
      ((FUPDATE_LIST FEMPTY ts).look x).map Infer_Tvar_db := by
    simp [Aux.look_FUPDATE_LIST,FEMPTY,MAP,← List.map_reverse,mapLook]
  obtain ⟨v,hv⟩ := (Aux.FDOM_iff ..).mp hx
  rw [hl] at hv
  cases he : (FUPDATE_LIST FEMPTY ts).look x with
  | none => simp [he] at hv
  | some k =>
    obtain ⟨tv,heq,hlt⟩ := h x ((Aux.FDOM_iff ..).mpr ⟨k,he⟩)
    rw [Aux.FAPPLY_of_look _ _ _ he] at heq
    subst tv
    exact ⟨k,Aux.FAPPLY_of_look _ _ _ (by rw [hl,he]; rfl),hlt⟩

/- HOL4: !s ts.
  t_wfs s ∧
  ALL_DISTINCT (MAP FST ts) ∧
  EVERY (\t. t = Infer_Tapp [] TC_unit ∨ ?tvs. t = Infer_Tvar_db tvs) (MAP SND ts) ∧
  DISJOINT (FDOM s) (FDOM (FEMPTY |++ ts))
  ⇒
  pure_add_constraints s (MAP (\(uv,t). (Infer_Tuvar uv, t)) ts) (s |++ ts) -/
theorem generalise_complete_lemma2 :
    ∀ TC_unit, ∀ s ts, unify.t_wfs s ∧ HOL.ALL_DISTINCT (HOL.MAP Prod.fst ts)
    ∧ HOL.EVERY (fun t => t = infer_t.Infer_Tapp [] TC_unit
    ∨ (∃ tvs, t = infer_t.Infer_Tvar_db tvs)) (HOL.MAP Prod.snd ts)
    ∧ HOL.DISJOINT (HOL.FDOM s) (HOL.FDOM (HOL.FUPDATE_LIST HOL.FEMPTY ts))
    → infer.pure_add_constraints s (HOL.MAP (fun (uv, t) => (infer_t.Infer_Tuvar uv, t)) ts) (HOL.FUPDATE_LIST s ts) := by
  intro tc s ts
  have dom (ls : List (Nat × infer_t)) x : FDOM (FUPDATE_LIST FEMPTY ls) x ↔ x ∈ ls.map Prod.fst := by
    simp only [FDOM,Aux.look_FUPDATE_LIST,FEMPTY,Option.or_none]
    rw [Option.isSome_iff_ne_none]
    simp [Aux.ALOOKUP_none_iff,← List.map_reverse]
  induction ts generalizing s with
  | nil => intros; rfl
  | cons xy ts ih =>
    rcases xy with ⟨x,t⟩
    rintro ⟨hw,hd,ht,hs⟩
    simp only [MAP,List.map_cons,ALL_DISTINCT] at hd
    simp only [MAP,List.map_cons,EVERY] at ht
    have hdom := (Aux.DISJOINT_iff ..).mp hs
    have hnone : s.look x = none := by
      cases h : s.look x with
      | none => rfl
      | some v => exact False.elim (hdom x ⟨(Aux.FDOM_iff ..).mpr ⟨v,h⟩,(dom ..).mpr (by simp)⟩)
    have walk : unify.t_walk s (Infer_Tuvar x) = Infer_Tuvar x := by
      rw [unify.t_walk_eqn.1,unify.t_vwalk_eqn s hw]
      simp [FLOOKUP,hnone]
    have hu : unify.t_unify s (Infer_Tuvar x) t = some (FUPDATE s (x,t)) := by
      rcases ht.1 with rfl | ⟨db,rfl⟩
      all_goals rw [unify.t_unify_eqn _ _ _ hw,walk]
      all_goals simp [unify.t_walk_eqn.2.1,unify.t_walk_eqn.2.2,unify.t_ext_s_check_eqn,unify.t_oc_eqn s hw,EXISTS]
    refine ⟨_,hu,ih _ ⟨unify.t_unify_wfs _ _ _ _ ⟨hw,hu⟩,hd.2,ht.2,?_⟩⟩
    apply (Aux.DISJOINT_iff ..).mpr
    rintro y ⟨hy,hmem⟩
    have hm := (dom ..).mp hmem
    have hne : y ≠ x := by rintro rfl; exact hd.1 hm
    apply hdom y
    exact ⟨by simpa [FDOM,Aux.look_FUPDATE,hne] using hy,(dom ..).mpr (by simp [hm])⟩

/- HOL4: !s. t_wfs s ⇒
  !t s'. t_wfs (s |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s') ∧
         ALL_DISTINCT (MAP FST s') ∧
         DISJOINT (FDOM s) (FDOM (FEMPTY |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s')) ⇒
         infer_subst_var (FEMPTY |++ s') (t_vwalk s t) = t_vwalk (s |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s') t -/
theorem generalise_complete_lemma4 :
    ∀ s, unify.t_wfs s
    → (∀ t s', unify.t_wfs (HOL.FUPDATE_LIST s (HOL.MAP (fun (uv, tv) => (uv, infer_t.Infer_Tvar_db tv)) s'))
    ∧ HOL.ALL_DISTINCT (HOL.MAP Prod.fst s')
    ∧ HOL.DISJOINT (HOL.FDOM s) (HOL.FDOM (HOL.FUPDATE_LIST HOL.FEMPTY (HOL.MAP (fun (uv, tv) => (uv, infer_t.Infer_Tvar_db tv)) s')))
    → inferProps.infer_subst_var (HOL.FUPDATE_LIST HOL.FEMPTY s') (unify.t_vwalk s t) = unify.t_vwalk (HOL.FUPDATE_LIST s (HOL.MAP (fun (uv, tv) => (uv, infer_t.Infer_Tvar_db tv)) s')) t) := by
  rintro s hw t xs ⟨hw',_,hd⟩
  let ys := MAP (fun (x,n) => (x,Infer_Tvar_db n)) xs
  let b : fmap Nat Nat := FUPDATE_LIST FEMPTY xs
  have hl x : ALOOKUP ys.reverse x = (b.look x).map Infer_Tvar_db := by
    have mapLook (ls : List (Nat × Nat)) :
        ALOOKUP (ls.map (fun p => (p.1,Infer_Tvar_db p.2))) x = (ALOOKUP ls x).map Infer_Tvar_db := by
      induction ls with
      | nil => simp [ALOOKUP]
      | cons p ps ih => rcases p with ⟨a,n⟩; simp only [List.map_cons,Aux.ALOOKUP_cons]; split <;> simp [ih]
    simp [ys,b,Aux.look_FUPDATE_LIST,FEMPTY,MAP,← List.map_reverse,mapLook]
  change infer_subst_var b (unify.t_vwalk s t) = unify.t_vwalk (FUPDATE_LIST s ys) t
  induction t using unify.t_vwalk_ind s hw with
  | _ x ih =>
    rw [unify.t_vwalk_eqn s hw,unify.t_vwalk_eqn (FUPDATE_LIST s ys) hw']
    simp only [FLOOKUP,Aux.look_FUPDATE_LIST,hl]
    cases he : s.look x with
    | none => cases hb : b.look x <;> simp [he,hb,infer_subst_var,FLOOKUP]
    | some v =>
      have hb : b.look x = none := by
        cases h : b.look x with
        | none => rfl
        | some n =>
          have hy : FDOM (FUPDATE_LIST FEMPTY ys) x := by simp [FDOM,Aux.look_FUPDATE_LIST,hl,h]
          exact False.elim ((Aux.DISJOINT_iff ..).mp hd x ⟨(Aux.FDOM_iff ..).mpr ⟨_,he⟩,hy⟩)
      cases v with
      | Infer_Tapp => simp [hb,infer_subst_var]
      | Infer_Tvar_db => simp [hb,infer_subst_var]
      | Infer_Tuvar n => simpa [hb] using ih _ n ⟨he,rfl⟩

/- HOL4: !s. t_wfs s ⇒
  !t s'. t_wfs (s |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s') ⇒
         ALL_DISTINCT (MAP FST s') ∧
         DISJOINT (FDOM s) (FDOM (FEMPTY |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s')) ⇒
         infer_subst (FEMPTY |++ s') (t_walkstar s t) = t_walkstar (s |++ MAP (λ(uv,tv). (uv,Infer_Tvar_db tv)) s') t -/
theorem generalise_complete_lemma5 :
    ∀ s, unify.t_wfs s
    → (∀ t s', unify.t_wfs (HOL.FUPDATE_LIST s (HOL.MAP (fun (uv, tv) => (uv, infer_t.Infer_Tvar_db tv)) s'))
    → HOL.ALL_DISTINCT (HOL.MAP Prod.fst s')
    ∧ HOL.DISJOINT (HOL.FDOM s) (HOL.FDOM (HOL.FUPDATE_LIST HOL.FEMPTY (HOL.MAP (fun (uv, tv) => (uv, infer_t.Infer_Tvar_db tv)) s')))
    → infer.infer_subst (HOL.FUPDATE_LIST HOL.FEMPTY s') (unify.t_walkstar s t) = unify.t_walkstar (HOL.FUPDATE_LIST s (HOL.MAP (fun (uv, tv) => (uv, infer_t.Infer_Tvar_db tv)) s')) t) := by
  rintro s hw t xs hw' ⟨ha,hd⟩
  let b : fmap Nat Nat := FUPDATE_LIST FEMPTY xs
  let u := FUPDATE_LIST s (MAP (fun (x,n) => (x,Infer_Tvar_db n)) xs)
  have walk (t) : unify.t_walk u t = infer_subst_var b (unify.t_walk s t) := by
    cases t with
    | Infer_Tuvar n =>
      rw [unify.t_walk_eqn.1,unify.t_walk_eqn.1]
      exact (generalise_complete_lemma4 s hw n xs ⟨hw',ha,hd⟩).symm
    | Infer_Tapp => simp [unify.t_walk_eqn.2.1,infer_subst_var]
    | Infer_Tvar_db => simp [unify.t_walk_eqn.2.2,infer_subst_var]
  change infer_subst b (unify.t_walkstar s t) = unify.t_walkstar u t
  induction t using unify.t_walkstar_ind s hw with
  | _ t ih =>
    rw [unify.t_walkstar_eqn s hw,unify.t_walkstar_eqn u hw',walk]
    cases he : unify.t_walk s t with
    | Infer_Tvar_db => simp [infer_subst,infer_subst_var]
    | Infer_Tuvar n => cases hb : FLOOKUP b n <;> simp [infer_subst,infer_subst_var,hb]
    | Infer_Tapp ts tc =>
      simp only [infer_subst,infer_subst_var,MAP,List.map_map,infer_t.infer_t.Infer_Tapp.injEq,and_true]
      exact List.map_congr_left fun t ht => ih ts tc t ⟨he,ht⟩

/- HOL4: FST = (\(x,y).x) -/
theorem fst_lem {α β : Type} :
    (@Prod.fst α β) = (fun (x, y) => x) := by
  rfl

/- HOL4: ts_tid_rename I = I -/
theorem ts_tid_rename_I :
    inferProps.ts_tid_rename HOL.I = HOL.I := by
  funext t
  induction t using Aux.M3PartB.typeInd <;> simp_all [ts_tid_rename, I, Aux.M3PartB.mapSelf]

/- HOL4: ∀f t. set_tids (ts_tid_rename f t) = IMAGE f (set_tids t) -/
theorem set_tids_ts_tid_rename :
    ∀ f t, inferProps.set_tids (inferProps.ts_tid_rename f t) = HOL.IMAGE f (inferProps.set_tids t) := by
  intro f t
  induction t using Aux.M3PartB.typeInd with
  | var n => funext x; simp [ts_tid_rename,set_tids,IMAGE,EMPTY]
  | db n => funext x; simp [ts_tid_rename,set_tids,IMAGE,EMPTY]
  | app ts tc ih =>
    funext x
    apply propext
    simp only [ts_tid_rename,set_tids,INSERT,BIGUNION,LIST_TO_SET,List.map_map,Function.comp_def,List.mem_map,IMAGE]
    constructor
    · rintro (rfl | ⟨_,⟨t,ht,rfl⟩,hx⟩)
      · exact ⟨tc,rfl,Or.inl rfl⟩
      · rw [ih t ht] at hx
        obtain ⟨y,he,hy⟩ := hx
        exact ⟨y,he,Or.inr ⟨_,⟨t,ht,rfl⟩,hy⟩⟩
    · rintro ⟨y,rfl,rfl | ⟨_,⟨t,ht,rfl⟩,hy⟩⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨_,⟨t,ht,rfl⟩,?_⟩
        rw [ih t ht]
        exact ⟨_,rfl,hy⟩

/- HOL4: ∀s t tids.
  FEVERY (set_tids_subset tids o SND) s ∧
  set_tids_subset tids t ⇒
  set_tids_subset tids (type_subst s t) -/
theorem set_tids_subset_type_subst :
    ∀ s t tids, HOL.FEVERY (inferProps.set_tids_subset tids ∘ Prod.snd) s ∧ inferProps.set_tids_subset tids t
    → inferProps.set_tids_subset tids (typeSystem.type_subst s t) := by
  intro s t tids
  induction t using Aux.M3PartB.typeInd with
  | var v =>
    rintro ⟨hs,ht⟩
    rw [type_subst]
    cases h : FLOOKUP s v with
    | none => exact ht
    | some u =>
      have hh := hs v ((Aux.FDOM_iff _ _).mpr ⟨u,h⟩)
      simpa [Function.comp_def, Aux.FAPPLY_of_look _ _ _ h] using hh
  | db n => simp [type_subst]
  | app ts tc ih =>
    rintro ⟨hs,ht⟩
    simp only [type_subst,set_tids_subset,set_tids,INSERT,BIGUNION,LIST_TO_SET,MAP,List.mem_map,SUBSET,List.map_map,Function.comp_def] at ht ⊢
    rintro x (h | ⟨_,⟨t,hmem,rfl⟩,hx⟩)
    · exact ht _ (Or.inl h)
    · apply ih t hmem ⟨hs,fun y hy => ht y (Or.inr ⟨_,⟨t,hmem,rfl⟩,hy⟩)⟩ _ hx

/- HOL4: (∀tv. P (Tvar tv)) ∧ (∀n. P (Tvar_db n)) ∧ (∀ts' tn. (∀a. MEM a ts' ⇒ P a) ⇒ P (Tapp ts' tn)) ⇒ ∀v2. P v2 -/
theorem typeSystem_t_ind :
    ∀ (P : typeSystem.t → Prop), (∀ tv, P (typeSystem.Tvar tv)) ∧ (∀ n, P (typeSystem.Tvar_db n))
    ∧ (∀ ts' tn, (∀ a, HOL.MEM a ts' → P a) → P (typeSystem.Tapp ts' tn)) → (∀ v2, P v2) := by
  rintro P ⟨hv,hd,ha⟩
  exact Aux.M3PartB.typeInd P hv hd ha

/- HOL4: ∀subst (t:typeSystem$t).
    inf_set_tids (infer_type_subst subst t) ⊆
    set_tids t ∪ BIGUNION (IMAGE inf_set_tids (set (MAP SND subst))) -/
theorem inf_set_tids_infer_type_subst_SUBSET :
    ∀ subst t, HOL.SUBSET (inferProps.inf_set_tids (infer.infer_type_subst subst t)) (HOL.UNION (inferProps.set_tids t) (HOL.BIGUNION (HOL.IMAGE inferProps.inf_set_tids (HOL.LIST_TO_SET (HOL.MAP Prod.snd subst))))) := by
  intro s t
  induction t using Aux.M3PartB.typeInd with
  | var v =>
    rw [infer_type_subst]
    cases he : ALOOKUP s v with
    | none => simp [inf_set_tids,SUBSET,EMPTY]
    | some u =>
      intro x hx
      exact Or.inr ⟨_,⟨u,rfl,List.mem_map.mpr ⟨(v,u),Aux.ALOOKUP_some_mem _ _ _ he,rfl⟩⟩,hx⟩
  | db n => simp [infer_type_subst,inf_set_tids,SUBSET,EMPTY]
  | app ts tc ih =>
    simp only [infer_type_subst,Aux.M3PartB.typeSubstListMap,inf_set_tids,set_tids,INSERT,BIGUNION,LIST_TO_SET,MAP,List.mem_map,SUBSET,List.map_map,Function.comp_def,UNION] at *
    rintro x (hx | ⟨_,⟨t,ht,rfl⟩,hx⟩)
    · exact Or.inl (Or.inl hx)
    · rcases ih t ht x hx with hp | hp
      · exact Or.inl (Or.inr ⟨_,⟨t,ht,rfl⟩,hp⟩)
      · exact Or.inr hp

/- HOL4: ∀subst t.
    inf_set_tids (infer_deBruijn_subst subst t) ⊆
    inf_set_tids t ∪ BIGUNION (IMAGE inf_set_tids (set subst)) -/
theorem inf_set_tids_infer_deBruijn_subst_SUBSET :
    ∀ subst t, HOL.SUBSET (inferProps.inf_set_tids (infer.infer_deBruijn_subst subst t)) (HOL.UNION (inferProps.inf_set_tids t) (HOL.BIGUNION (HOL.IMAGE inferProps.inf_set_tids (HOL.LIST_TO_SET subst)))) := by
  intro s t
  induction t using Aux.M3PartB.inferTypeInd with
  | db n =>
    rw [infer_deBruijn_subst]
    split <;> rename_i h
    · rw [Aux.EL_eq n s h]
      exact fun x hx => Or.inr ⟨_,⟨s[n],rfl,List.getElem_mem _⟩,hx⟩
    · simp [inf_set_tids,SUBSET,EMPTY]
  | uv n => simp [infer_deBruijn_subst,inf_set_tids,SUBSET,EMPTY]
  | app ts tc ih =>
    simp only [infer_deBruijn_subst,Aux.M3PartB.substListMap,inf_set_tids,INSERT,BIGUNION,LIST_TO_SET,MAP,List.mem_map,SUBSET,List.map_map,Function.comp_def,UNION] at *
    rintro x (hx | ⟨_,⟨t,ht,rfl⟩,hx⟩)
    · exact Or.inl (Or.inl hx)
    · rcases ih t ht x hx with hp | hp
      · exact Or.inl (Or.inr ⟨_,⟨t,ht,rfl⟩,hp⟩)
      · exact Or.inr hp

/- HOL4: ∀t. inf_set_tids (unconvert_t t) = set_tids t -/
theorem inf_set_tids_unconvert :
    ∀ t, inferProps.inf_set_tids (inferProps.unconvert_t t) = inferProps.set_tids t := by
  intro t
  induction t using Aux.M3PartB.typeInd <;> simp_all [inf_set_tids, unconvert_t, set_tids, List.map_map, Function.comp_def, List.map_congr_left]

/- HOL4: inf_set_tids_ienv tids added ∧ inf_set_tids_ienv tids base ⇒
  inf_set_tids_ienv tids (extend_dec_ienv added base) -/
theorem inf_set_tids_ienv_extend_dec_ienv :
    ∀ tids added base, inferProps.inf_set_tids_ienv tids added ∧ inferProps.inf_set_tids_ienv tids base
    → inferProps.inf_set_tids_ienv tids (infer.extend_dec_ienv added base) := by
  rintro n a b ⟨⟨at', ac, av⟩, bt, bc, bv⟩
  exact ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨at', bt⟩, namespaceProps.nsAll_nsAppend _ _ _ ⟨ac, bc⟩, namespaceProps.nsAll_nsAppend _ _ _ ⟨av, bv⟩⟩

/- HOL4: inf_set_tids_ienv tids ienv ∧
  open_ienv path ienv = SOME opened ⇒
  inf_set_tids_ienv tids opened -/
theorem inf_set_tids_ienv_open_ienv :
    ∀ tids ienv path opened, inferProps.inf_set_tids_ienv tids ienv ∧ infer.open_ienv path ienv = Option.some opened
    → inferProps.inf_set_tids_ienv tids opened := by
  rintro tids ie path op ⟨⟨ht,hc,hv⟩,ho⟩
  obtain ⟨v,c,t⟩ := Aux.M3PartB.openComponents ho
  exact ⟨namespaceProps.nsAll_after_nsOpen _ _ _ _ ⟨t,ht⟩,namespaceProps.nsAll_after_nsOpen _ _ _ _ ⟨c,hc⟩,namespaceProps.nsAll_after_nsOpen _ _ _ _ ⟨v,hv⟩⟩

/- HOL4: (nsAll (λi (ls,t). inf_set_tids_subset tids (unconvert_t t)) ienv.inf_t ∧
   nsAll (λi (ls,ts,tid). EVERY (λt. inf_set_tids_subset tids (unconvert_t t)) ts ∧ tid ∈ tids) ienv.inf_c ∧
   nsAll (λi (n,t). inf_set_tids_subset tids t) ienv.inf_v) ∧ open_ienv path ienv = SOME opened ⇒
  nsAll (λi (ls,t). inf_set_tids_subset tids (unconvert_t t)) opened.inf_t ∧
  nsAll (λi (ls,ts,tid). EVERY (λt. inf_set_tids_subset tids (unconvert_t t)) ts ∧ tid ∈ tids) opened.inf_c ∧
  nsAll (λi (n,t). inf_set_tids_subset tids t) opened.inf_v -/
theorem inf_set_tids_ienv_open_ienv_components :
    ∀ tids ienv path opened, («namespace».nsAll (fun i (ls, t) => inferProps.inf_set_tids_subset tids (inferProps.unconvert_t t)) ienv.inf_t
    ∧ «namespace».nsAll (fun i (ls, ts, tid) => HOL.EVERY (fun t => inferProps.inf_set_tids_subset tids (inferProps.unconvert_t t)) ts
    ∧ tids tid) ienv.inf_c ∧ «namespace».nsAll (fun i (n, t) => inferProps.inf_set_tids_subset tids t) ienv.inf_v)
    ∧ infer.open_ienv path ienv = Option.some opened
    → «namespace».nsAll (fun i (ls, t) => inferProps.inf_set_tids_subset tids (inferProps.unconvert_t t)) opened.inf_t
    ∧ «namespace».nsAll (fun i (ls, ts, tid) => HOL.EVERY (fun t => inferProps.inf_set_tids_subset tids (inferProps.unconvert_t t)) ts
    ∧ tids tid) opened.inf_c ∧ «namespace».nsAll (fun i (n, t) => inferProps.inf_set_tids_subset tids t) opened.inf_v := by
  exact inf_set_tids_ienv_open_ienv

/- HOL4: ∀tenvt t tids.
  prim_tids T tids ∧
  nsAll (λi (ls,t). set_tids_subset tids t) tenvt ==>
  set_tids_subset tids (type_name_subst tenvt t) -/
theorem set_tids_subset_type_name_subst :
    ∀ tenvt t tids, inferProps.prim_tids True tids
    ∧ «namespace».nsAll (fun i (ls, t) => inferProps.set_tids_subset tids t) tenvt
    → inferProps.set_tids_subset tids (typeSystem.type_name_subst tenvt t) := by
  rintro env t tids ⟨hp,he⟩
  have prim (x) (hx : x ∈ prim_type_nums) : tids x := ((Aux.EVERY_iff ..).mp hp x (by simp [hx])).mpr trivial
  have app (ts tc) (hc : tids tc) (hs : ∀ t ∈ ts, set_tids_subset tids t) : set_tids_subset tids (Tapp ts tc) := by
    simp only [set_tids_subset,set_tids,SUBSET,INSERT,BIGUNION,LIST_TO_SET,List.mem_map] at *
    rintro x (rfl | ⟨_,⟨t,ht,rfl⟩,hx⟩)
    · exact hc
    · exact hs t ht x hx
  have htup := prim Ttup_num (by simp [prim_type_nums])
  induction t using type_name_subst.induct env with
  | case1 v => simp [type_name_subst,set_tids_subset,set_tids,EMPTY,SUBSET]
  | case2 ts ih =>
    rw [type_name_subst]
    apply app _ _ htup
    simpa using ih
  | case3 a b ha hb =>
    rw [type_name_subst]
    apply app _ _ (prim Tfn_num (by simp [prim_type_nums]))
    simpa using And.intro ha hb
  | case4 ts tc vs t h ih =>
    rw [type_name_subst]
    simp only [h]
    apply set_tids_subset_type_subst
    refine ⟨?_,he tc _ h⟩
    intro x hx
    obtain ⟨v,hv⟩ := (Aux.FDOM_iff ..).mp hx
    simp only [Function.comp_apply,Aux.FAPPLY_of_look _ _ _ hv]
    rw [Aux.look_alist_to_fmap] at hv
    have hm := Aux.ALOOKUP_some_mem _ _ _ hv
    rw [Aux.ZIP_eq] at hm
    have hp := (List.of_mem_zip hm).2
    simp at hp
    obtain ⟨a,ha,rfl⟩ := hp
    exact ih a ha
  | case5 ts tc h ih =>
    rw [type_name_subst]
    simp only [h]
    apply app _ _ htup
    simpa using ih

end inferProps

namespace Aux.M3PartB
open HOL infer infer_t inferProps unify

theorem fillFree (s : fmap Nat infer_t) (hw : t_wfs s) (tc : typeSystem.type_ident)
    (f : Nat → infer_t) (hf : ∀ x, f x = Infer_Tapp [] tc ∨ ∃ j, f x = Infer_Tvar_db j) (N : Nat) :
    ∃ cs u, pure_add_constraints s cs u ∧ t_wfs u ∧
      ∀ x, u.look x = (s.look x).or (if x < N then some (f x) else none) := by
  induction N with
  | zero => exact ⟨[],s,rfl,hw,by simp⟩
  | succ n ih =>
    obtain ⟨cs,u,hc,hu,look⟩ := ih
    cases hn : s.look n with
    | some t =>
      refine ⟨cs,u,hc,hu,?_⟩
      intro x
      rw [look]
      by_cases he : x = n
      · simp [he,hn]
      · by_cases hx : x < n <;> simp [hx,show (x < n+1) ↔ x < n by omega]
    | none =>
      have miss : FLOOKUP u n = none := by simp [FLOOKUP,look,hn]
      have hwalk : t_walk u (Infer_Tuvar n) = Infer_Tuvar n := by rw [t_walk_eqn.1,t_vwalk_eqn u hu]; simp [miss]
      have add : t_unify u (Infer_Tuvar n) (f n) = some (FUPDATE u (n,f n)) := by
        rcases hf n with h | ⟨j,h⟩
        all_goals rw [h,t_unify_eqn _ _ _ hu,hwalk]
        all_goals simp [t_walk_eqn.2.1,t_walk_eqn.2.2,t_ext_s_check_eqn,t_oc_eqn u hu,EXISTS]
      refine ⟨cs ++ [(Infer_Tuvar n,f n)],_,appendConstraints _ _ hc ⟨_,add,rfl⟩,t_unify_wfs _ _ _ _ ⟨hu,add⟩,?_⟩
      intro x
      by_cases he : x = n
      · simp [he,Aux.look_FUPDATE,hn]
      · simp [Aux.look_FUPDATE,he,look,show (x < n+1) ↔ x < n by omega]

theorem fillCompletion {s u : fmap Nat infer_t} {N k cs} {f : Nat → infer_t}
    (hc : pure_add_constraints s cs u) (hw : t_wfs u)
    (look : ∀ x, u.look x = (s.look x).or (if x < N then some (f x) else none))
    (hs : check_s k (count N) s) (hf : ∀ x, check_t k (count N) (f x)) :
    sub_completion k N s cs u := by
  have dom : SUBSET (count N) (FDOM u) := by
    intro x hx
    change x < N at hx
    simp only [FDOM,look,if_pos hx]
    cases s.look x <;> rfl
  refine ⟨hc,dom,?_⟩
  intro x hx
  apply t_walkstar_check _ _ _ _ ⟨hw,?_,?_⟩
  · intro y hy
    apply checkMono (Nat.le_refl _) (fun a ha => Or.inr (dom a ha))
    obtain ⟨v,hv⟩ := (Aux.FDOM_iff ..).mp hy
    rw [Aux.FAPPLY_of_look _ _ _ hv]
    rw [look] at hv
    cases he : s.look y with
    | some w =>
      have h := hs y ((Aux.FDOM_iff ..).mpr ⟨w,he⟩)
      rw [Aux.FAPPLY_of_look _ _ _ he] at h
      simpa [he] using (show v = w by simpa [he,eq_comm] using hv) ▸ h
    | none =>
      by_cases h : y < N
      · simpa [show v = f y by simpa [he,h,eq_comm] using hv] using hf y
      · simp [he,h] at hv
  · simpa [check_t,UNION,EMPTY] using hx

end Aux.M3PartB

namespace inferProps
open HOL infer infer_t «namespace» typeSystem typeSoundInvariants

/- HOL4: !n s l tvs s' ts next_uvar.
  generalise_list 0 n FEMPTY (MAP (t_walkstar s) l) = (tvs,s',ts) ∧
  t_wfs s ∧
  check_s 0 (count next_uvar) s ∧
  EVERY (\t. check_t 0 (count next_uvar) t) l
  ⇒
  ?ec1 last_sub.
    (ts = MAP (t_walkstar last_sub) l) ∧
    [HOL4 proof text removed]
    sub_completion (tvs + n) next_uvar s ec1 last_sub ∧
    (TC_unit ∈ tids ∧ inf_set_tids_subst tids s ⇒ inf_set_tids_subst tids last_sub) -/
theorem generalise_complete :
    ∀ tids TC_unit, ∀ n s l tvs s' ts next_uvar, infer.generalise_list 0 n HOL.FEMPTY (HOL.MAP (unify.t_walkstar s) l) = (tvs, s', ts)
    ∧ unify.t_wfs s ∧ infer.check_s 0 (HOL.count next_uvar) s
    ∧ HOL.EVERY (fun t => infer.check_t 0 (HOL.count next_uvar) t) l
    → (∃ ec1 last_sub, ts = HOL.MAP (unify.t_walkstar last_sub) l ∧ unify.t_wfs last_sub
    ∧ infer.sub_completion (tvs + n) next_uvar s ec1 last_sub ∧ (tids TC_unit ∧ inferProps.inf_set_tids_subst tids s
    → inferProps.inf_set_tids_subst tids last_sub)) := by
  rintro tids tc n s ls k b vs N ⟨hg,hw,hs,ht⟩
  obtain ⟨domB,bounds,_,out⟩ := generalise_subst_empty _ _ _ _ _ hg
  let f (x : Nat) := match b.look x with
    | some i => Infer_Tvar_db i
    | none => Infer_Tapp [] tc
  have shape x : f x = Infer_Tapp [] tc ∨ ∃ j, f x = Infer_Tvar_db j := by
    cases he : b.look x <;> simp [f,he]
  obtain ⟨cs,u,hc,wu,look⟩ := Aux.M3PartB.fillFree s hw tc f shape N
  have bound (x j) (h : b.look x = some j) : j < k+n := by
    obtain ⟨i,he,hi⟩ := bounds x ((Aux.FDOM_iff ..).mpr ⟨j,h⟩)
    rwa [← he,Aux.FAPPLY_of_look _ _ _ h] at hi
  have fc x : check_t (k+n) (count N) (f x) := by
    cases he : b.look x with
    | none => simp [f,he,check_t]
    | some j => simpa [f,he,check_t] using bound x j he
  have hs' : check_s (k+n) (count N) s := fun x hx =>
    Aux.M3PartB.checkMono (Nat.zero_le _) (fun _ h => h) _ (hs x hx)
  have comp := Aux.M3PartB.fillCompletion hc wu look hs' fc
  have sub : SUBMAP s u := by
    intro x hx
    obtain ⟨v,hv⟩ := (Aux.FDOM_iff ..).mp hx
    have hu : u.look x = some v := by simp [look,hv]
    exact ⟨(Aux.FDOM_iff ..).mpr ⟨v,hu⟩,(Aux.FAPPLY_of_look _ _ _ hv).trans (Aux.FAPPLY_of_look _ _ _ hu).symm⟩
  refine ⟨cs,u,?_,wu,comp,?_⟩
  · rw [out]
    simp only [MAP,List.map_map]
    apply List.map_congr_left
    intro t hmem
    rw [Function.comp_apply,unify.t_walkstar_SUBMAP s u t ⟨sub,wu⟩]
    have norm := t_walkstar_check s t 0 (count N) ⟨hw,check_s_more5 _ _ _ _ ⟨hs,fun _ h => Or.inl h⟩,
      Aux.M3PartB.checkMono (Nat.le_refl _) (fun _ h => Or.inl h) _ ((Aux.EVERY_iff ..).mp ht _ hmem)⟩
    have onvar x (hx : unify.t_vars (unify.t_walkstar s t) x) :
        ∃ j, b.look x = some j ∧ u.look x = some (Infer_Tvar_db j) := by
      have hb : FDOM b x := by
        rw [domB]
        refine ⟨_,?_,hx⟩
        exact List.mem_map_of_mem (List.mem_map_of_mem hmem)
      obtain ⟨j,hj⟩ := (Aux.FDOM_iff ..).mp hb
      have hlt : x < N := check_t_t_vars _ _ _ norm x hx
      have hn := unify.t_walkstar_vars_notin s hw t x hx
      have hnone : s.look x = none := by
        cases h : s.look x with
        | none => rfl
        | some a => exact False.elim (hn ((Aux.FDOM_iff ..).mpr ⟨a,h⟩))
      exact ⟨j,hj,by simp [look,hnone,hlt,f,hj]⟩
    generalize he : unify.t_walkstar s t = v at onvar ⊢
    clear he
    induction v using Aux.M3PartB.inferTypeInd with
    | db j => simp [infer_subst,(unify.t_walkstar_eqn1 u j [] tc wu).1]
    | uv x =>
      obtain ⟨j,hj,hu⟩ := onvar x (by simp [unify.t_vars_eqn.2.2,LIST_TO_SET])
      rw [unify.t_walkstar_eqn u wu,unify.t_walk_eqn.1,unify.t_vwalk_eqn u wu]
      simp [infer_subst,FLOOKUP,hj,hu]
    | app xs d ih =>
      rw [(unify.t_walkstar_eqn1 u 0 xs d wu).2]
      simp only [infer_subst,MAP,infer_t.infer_t.Infer_Tapp.injEq,and_true]
      apply List.map_congr_left
      intro v hv
      apply ih v hv
      intro x hx
      apply onvar
      rw [unify.t_vars_eqn.2.1]
      exact ⟨_,List.mem_map_of_mem hv,hx⟩
  · rintro ⟨htc,hss⟩ v ⟨x,hx,rfl⟩
    obtain ⟨w,hv⟩ := (Aux.FDOM_iff ..).mp hx
    rw [Aux.FAPPLY_of_look _ _ _ hv]
    rw [look] at hv
    cases he : s.look x with
    | some a =>
      have eq : a = w := by simpa [he] using hv
      subst w
      exact hss _ ⟨x,(Aux.FDOM_iff ..).mpr ⟨a,he⟩,Aux.FAPPLY_of_look _ _ _ he⟩
    | none =>
      by_cases hl : x < N
      · have eq : f x = w := by simpa [he,hl] using hv
        rcases shape x with hh | ⟨j,hh⟩ <;> rw [← eq,hh] <;>
          simpa [inf_set_tids_subset,inf_set_tids,SUBSET,INSERT,BIGUNION,LIST_TO_SET,EMPTY]
      · simp [he,hl] at hv

/- HOL4: t_wfs (init_infer_state st).subst ∧
   check_s 0 ∅ (init_infer_state st).subst -/
theorem init_infer_state_wfs :
    ∀ st, unify.t_wfs (infer.init_infer_state st).subst ∧ infer.check_s 0 HOL.EMPTY (infer.init_infer_state st).subst := by
  intro st
  exact ⟨Aux.M3PartB.emptyWfs, fun _ h => False.elim (by simp [init_infer_state, FDOM, FEMPTY] at h)⟩

/- HOL4: (init_infer_state st).next_uvar = 0 -/
theorem init_infer_state_next_uvar :
    ∀ st, (infer.init_infer_state st).next_uvar = 0 := by
  intro st
  rfl

/- HOL4: (init_infer_state st).subst = FEMPTY -/
theorem init_infer_state_subst :
    ∀ st, (infer.init_infer_state st).subst = HOL.FEMPTY := by
  intro st
  rfl

/- HOL4: t_wfs FEMPTY -/
theorem t_wfs_FEMPTY :
    unify.t_wfs HOL.FEMPTY := by
  exact Aux.M3PartB.emptyWfs

/- HOL4: t_wfs (init_infer_state s).subst -/
theorem t_wfs_init_infer_state :
    ∀ s, unify.t_wfs (infer.init_infer_state s).subst := by
  intro s
  exact t_wfs_FEMPTY

/- HOL4: (\x. f a b x) = f a b -/
theorem eta2_thm {α β γ δ : Type} :
    ∀ (f : α → β → γ → δ) a b, (fun x => f a b x) = f a b := by
  intros
  rfl

/- HOL4: ∀funs.
    nsAll (λx (tvs,t). check_t tvs (count (LENGTH funs)) t)
      (alist_to_ns (MAP2 (λ(f,x,e) uvar. (f,0,uvar))
                      funs
                      (MAP (λn. Infer_Tuvar n) (COUNT_LIST (LENGTH funs))))) -/
theorem check_env_letrec_lem2 {α β γ δ : Type} :
    ∀ (funs : List (α × β × γ)), «namespace».nsAll (fun x (tvs, t) => infer.check_t tvs (HOL.count (HOL.LENGTH funs)) t) ((«namespace».alist_to_ns (m := δ)) (HOL.MAP2 (fun (f, x, e) uvar => (f, 0, uvar)) funs (HOL.MAP (fun n => infer_t.Infer_Tuvar n) (HOL.COUNT_LIST (HOL.LENGTH funs))))) := by
  intro fs
  simpa using (check_env_letrec_lem (δ := δ) (LENGTH fs) fs 0 (Or.inr (by omega)))

/- HOL4: (!ienv d st1 st2 ienv'.
  infer_d ienv d st1 = (M_success ienv', st2) ∧
  ienv_ok {} ienv
  ⇒
  ienv_ok {} ienv') ∧
 (!ienv ds st1 st2 ienv'.
  infer_ds ienv ds st1 = (M_success ienv', st2) ∧
  ienv_ok {} ienv
  ⇒
  ienv_ok {} ienv') -/
set_option maxHeartbeats 1800000 in
theorem infer_d_check :
    (∀ ienv d st1 st2 ienv', infer.infer_d ienv d st1 = (ml_monadBase.M_success ienv', st2)
    ∧ inferProps.ienv_ok HOL.EMPTY ienv → inferProps.ienv_ok HOL.EMPTY ienv')
    ∧ (∀ ienv ds st1 st2 ienv', infer.infer_ds ienv ds st1 = (ml_monadBase.M_success ienv', st2)
    ∧ inferProps.ienv_ok HOL.EMPTY ienv → inferProps.ienv_ok HOL.EMPTY ienv') := by
  have generalized {s ts n out b N}
      (h : generalise_list 0 0 FEMPTY (MAP (unify.t_walkstar s) ts) = (n,b,out)) (hw : unify.t_wfs s)
      (hs : check_s 0 (count N) s) (hts : EVERY (check_t 0 (count N)) ts) : EVERY (check_t n EMPTY) out := by
    obtain ⟨ec,z,rfl,wz,comp,_⟩ := generalise_complete (fun _ => True) Ttup_num _ _ _ _ _ _ _ ⟨h,hw,hs,hts⟩
    have complete (t) (ht : check_t 0 (count N) t) : check_t n EMPTY (unify.t_walkstar z t) := by
      induction t using Aux.M3PartB.inferTypeInd with
      | uv j => exact comp.2.2 _ (comp.2.1 _ (by simpa [check_t] using ht))
      | db j => simp [check_t] at ht
      | app ts tc ih =>
        rw [(unify.t_walkstar_eqn1 z 0 ts tc wz).2]
        simp only [check_t] at ht
        simpa [check_t,MAP] using fun t h => ih t h (ht t h)
    apply (Aux.EVERY_iff ..).mpr
    rintro v hv
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hv
    exact complete _ ((Aux.EVERY_iff ..).mp hts t hm)
  have empty {m : Type} : ienv_val_ok EMPTY (nsEmpty (m := m) (n := ast.varN)) := namespaceProps.nsAll_nsEmpty _
  have zero : count 0 = EMPTY := by funext x; apply propext; simp [count,EMPTY]
  have clean (n) : check_s 0 (count n) (FEMPTY : fmap Nat infer_t) := by simp [check_s,FDOM,FEMPTY]
  apply infer.infer_d.mutual_induct
    (fun ie d => ∀ st u v, infer_d ie d st = (.M_success v,u) ∧ ienv_ok EMPTY ie → ienv_ok EMPTY v)
    (fun ie ds => ∀ st u v, infer_ds ie ds st = (.M_success v,u) ∧ ienv_ok EMPTY ie → ienv_ok EMPTY v)
  all_goals intros
  all_goals rename_i hh
  all_goals obtain ⟨h,ok⟩ := hh
  all_goals first | rw [infer_d] at h | rw [infer_ds] at h
  all_goals try simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,failwith_success,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and] at h
  case case1 =>
    rename_i ie loc p e st u v
    obtain ⟨_,_,rfl,_,_,⟨rfl,rfl⟩,a,m,he,b,bs,_,hp,_,n,⟨rfl,_⟩,_,_,⟨s,hu,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨_,rfl⟩,rfl,rfl⟩ := h
    have wi := (init_infer_state_wfs st).1
    have oi : ienv_ok (count (init_infer_state st).next_uvar) ie := by
      simpa only [init_infer_state_next_uvar,zero] using ok
    have sm := infer_e_check_s.1 _ _ _ _ _ _ 0 ⟨he,wi,oi,clean _⟩
    have ca := infer_e_check_t.1 _ _ _ _ _ _ ⟨he,oi.1⟩
    have wm := infer_e_wfs.1 _ _ _ _ _ _ ⟨he,wi⟩
    have sn := infer_p_check_s.1 _ _ _ _ _ _ _ 0 ⟨hp,wm,ok.2.1,ok.2.2,sm⟩
    have wn := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨wm,hp⟩
    obtain ⟨cbs,cb⟩ := infer_p_check_t.1 _ _ _ _ _ _ _ hp
    have le := infer_p_next_uvar_mono.1 _ _ _ _ _ _ _ hp
    have cs := t_unify_check_s _ _ _ _ _ _ ⟨hu,wn,sn,check_t_more4.1 _ _ _ ca _ le,cb⟩
    let ts := bs.map Prod.snd
    let g := generalise_list 0 0 FEMPTY (ts.map (unify.t_walkstar s))
    have hg : generalise_list 0 0 FEMPTY (MAP (unify.t_walkstar s) ts) = (g.1,g.2.1,g.2.2) := rfl
    have cts : EVERY (check_t 0 (count n.next_uvar)) ts := by
      apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨⟨x,t⟩,hm,rfl⟩ := List.mem_map.mp ht
      exact (Aux.EVERY_iff ..).mp cbs (x,t) hm
    have cg := generalized hg (unify.t_unify_wfs _ _ _ _ ⟨wn,hu⟩) cs cts
    refine ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,typeSysProps.tenv_ctor_ok_nsEmpty,typeSysProps.tenv_abbrev_ok_nsEmpty⟩
    apply (Aux.EVERY_iff ..).mpr
    rintro ⟨x,k,t⟩ ht
    rw [Aux.ZIP_eq] at ht
    obtain ⟨v,hv,heq⟩ := List.mem_map.mp (List.of_mem_zip ht).2
    cases heq
    exact (Aux.EVERY_iff ..).mp cg _ hv
  case case2 =>
    rename_i ie loc fs st u v
    obtain ⟨_,_,⟨rfl,_⟩,_,_,rfl,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨_,hn,_,hc⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := h
    let vars := MAP (fun i => Infer_Tuvar (0 + i)) (COUNT_LIST fs.length)
    have oi : ienv_ok (count fs.length) ie := ienv_ok_more 0 _ _ ⟨by rwa [zero],Nat.zero_le _⟩
    have okf : ienv_ok (count fs.length) {ie with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f,x,e) t => (f,0,t)) fs vars)) ie.inf_v} := by
      refine ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨?_,oi.1⟩,oi.2⟩
      simpa [vars] using check_env_letrec_lem2 (δ := ast.modN) fs
    simp only [init_infer_state, Nat.zero_add] at hf hn hc ⊢
    simp only [vars,Nat.zero_add] at okf
    have cts := infer_e_check_t.2.2.2 _ _ _ _ _ _ ⟨hf,okf.1⟩
    have wm := infer_e_wfs.2.2.2 _ _ _ _ _ _ ⟨hf,Aux.M3PartB.emptyWfs⟩
    have sm := infer_e_check_s.2.2.2 _ _ _ _ _ _ 0 ⟨hf,Aux.M3PartB.emptyWfs,okf,clean _⟩
    have le : fs.length ≤ m.next_uvar := infer_e_next_uvar_mono.2.2.2 _ _ _ _ _ _ hf
    have cvs : EVERY (check_t 0 (count m.next_uvar)) (MAP Infer_Tuvar (COUNT_LIST fs.length)) := by
      apply (Aux.EVERY_iff ..).mpr
      simp only [MAP,Aux.COUNT_LIST_eq,List.forall_mem_map,List.mem_range,check_t,count]
      omega
    have sz := pure_add_constraints_check_s _ _ _ _ _ ⟨hc,wm,by
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨a,b⟩ hab
      rw [Aux.ZIP_eq] at hab
      exact ⟨(Aux.EVERY_iff ..).mp cvs _ (List.of_mem_zip hab).1,(Aux.EVERY_iff ..).mp cts _ (List.of_mem_zip hab).2⟩,sm⟩
    let xs := MAP Infer_Tuvar (COUNT_LIST fs.length)
    let g := generalise_list 0 0 FEMPTY (MAP (unify.t_walkstar z.subst) xs)
    have hg : generalise_list 0 0 FEMPTY (MAP (unify.t_walkstar z.subst) xs) = (g.1,g.2.1,g.2.2) := rfl
    have cg := generalized hg (pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩) sz cvs
    refine ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,typeSysProps.tenv_ctor_ok_nsEmpty,typeSysProps.tenv_abbrev_ok_nsEmpty⟩
    apply Aux.M3PartB.map2Every
    rintro ⟨f,x,e⟩ _ t ht
    exact (Aux.EVERY_iff ..).mp cg t ht
  case case3 =>
    rename_i ie loc ds st u v
    obtain ⟨ids,_,⟨rfl,rfl⟩,_,_,⟨rfl,hc⟩,rfl,rfl⟩ := h
    let ids := GENLIST (fun x => st.next_id + x) ds.length
    let newT := alist_to_ns (m := ast.modN) (MAP2 (fun (vs,tn,_) i => (tn,vs,Tapp (vs.map Tvar) i)) ds ids)
    have ht : tenv_abbrev_ok newT := by
      apply namespaceProps.nsAll_alist_to_ns
      apply Aux.M3PartB.map2Every
      rintro ⟨vs,tn,cs⟩ _ i _
      simp [check_freevars,Aux.EVERY_iff,MEM]
    exact ⟨empty,typeSysProps.check_ctor_tenv_ok _ _ _ ⟨by simp [LENGTH,Aux.GENLIST_eq],hc,
      namespaceProps.nsAll_nsAppend _ _ _ ⟨ht,ok.2.2⟩⟩,ht⟩
  case case4 =>
    obtain ⟨_,_,_,_,_,⟨_,rfl,hfv,hn⟩,rfl,_⟩ := h
    exact ⟨empty,typeSysProps.tenv_ctor_ok_nsEmpty,(namespaceProps.nsAll_nsSing ..).mpr
      (typeSysProps.check_freevars_type_name_subst _ _ _ _ ⟨ok.2.2,hn,hfv⟩)⟩
  case case5 =>
    obtain ⟨_,_,⟨_,rfl,hfv,hn⟩,rfl,_⟩ := h
    refine ⟨empty,(namespaceProps.nsAll_nsSing ..).mpr ?_,typeSysProps.tenv_abbrev_ok_nsEmpty⟩
    apply (Aux.EVERY_iff ..).mpr
    rintro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact typeSysProps.check_freevars_type_name_subst _ _ _ _ ⟨ok.2.2,(Aux.EVERY_iff ..).mp hn _ hx,(Aux.EVERY_iff ..).mp hfv _ hx⟩
  case case6 =>
    rename_i ie loc path st u v
    cases ho : open_ienv path ie <;> simp [infer_open,ho,st_ex_return_success,failwith_success] at h
    exact h.1 ▸ ienv_ok_open_ienv _ _ _ _ ⟨ok,ho⟩
  case case8 =>
    rename_i ih st u out
    obtain ⟨v,m,hr,rfl,_⟩ := h
    obtain ⟨cv,cc,ct⟩ := ih _ _ _ ⟨hr,ok⟩
    exact ⟨(namespaceProps.nsAll_nsLift _ _ _).mpr cv,(namespaceProps.nsAll_nsLift _ _ _).mpr cc,(namespaceProps.nsAll_nsLift _ _ _).mpr ct⟩
  case case10 =>
    obtain ⟨rfl,_⟩ := h
    exact ⟨empty,typeSysProps.tenv_ctor_ok_nsEmpty,typeSysProps.tenv_abbrev_ok_nsEmpty⟩
  all_goals grind [ienv_ok_extend_dec_ienv]

/- HOL4: (!l cenv p st t env st'.
    (infer_p l cenv p st = (M_success (t,env), st'))
    ⇒
    st.next_id = st'.next_id) ∧
 (!l cenv ps st ts env st'.
    (infer_ps l cenv ps st = (M_success (ts,env), st'))
    ⇒
    st.next_id = st'.next_id) -/
theorem infer_p_next_id_const :
    (∀ l cenv p st t env st', infer.infer_p l cenv p st = (ml_monadBase.M_success (t, env), st')
    → st.next_id = st'.next_id)
    ∧ (∀ l cenv ps st ts env st', infer.infer_ps l cenv ps st = (ml_monadBase.M_success (ts, env), st')
    → st.next_id = st'.next_id) := by
  constructor
  · intro l ie p st t bs u h
    exact ((Aux.M3PartB.patternFacts l ie).1 p st t bs u h).2.1
  · intro l ie p st t bs u h
    exact ((Aux.M3PartB.patternFacts l ie).2 p st t bs u h).2.1

/- HOL4: (!l ienv sa t st st'.
    (infer_shape l ienv sa t st = (M_success (), st'))
    ⇒
    st.next_id = st'.next_id) ∧
 (!l ienv sas ts st st'.
    (infer_shapes l ienv sas ts st = (M_success (), st'))
    ⇒
    st.next_id = st'.next_id) -/
theorem infer_shape_next_id_const :
    (∀ l ienv sa t st st', infer.infer_shape l ienv sa t st = (ml_monadBase.M_success (), st')
    → st.next_id = st'.next_id)
    ∧ (∀ l ienv sas ts st st', infer.infer_shapes l ienv sas ts st = (ml_monadBase.M_success (), st')
    → st.next_id = st'.next_id) := by
  constructor
  · intro l ie sa t st u h
    exact ((Aux.M3PartB.shapeFacts l ie).1 sa t st u h).1
  · intro l ie sa t st u h
    exact ((Aux.M3PartB.shapeFacts l ie).2 sa t st u h).1

/- HOL4: (!l ienv e st st' t.
    (infer_e l ienv e st = (M_success t, st'))
    ⇒
    st.next_id = st'.next_id) ∧
 (!l ienv es st st' ts.
    (infer_es l ienv es st = (M_success ts, st'))
    ⇒
    st.next_id = st'.next_id) ∧
 (!l ienv pes t1 t2 st st'.
    (infer_pes l ienv pes t1 t2 st = (M_success (), st'))
    ⇒
    st.next_id = st'.next_id) ∧
 (!l ienv funs st st' ts.
    (infer_funs l ienv funs st = (M_success ts, st'))
    ⇒
    st.next_id = st'.next_id) -/
theorem infer_e_next_id_const :
    (∀ l ienv e st st' t, infer.infer_e l ienv e st = (ml_monadBase.M_success t, st') → st.next_id = st'.next_id)
    ∧ (∀ l ienv es st st' ts, infer.infer_es l ienv es st = (ml_monadBase.M_success ts, st')
    → st.next_id = st'.next_id)
    ∧ (∀ l ienv pes t1 t2 st st', infer.infer_pes l ienv pes t1 t2 st = (ml_monadBase.M_success (), st')
    → st.next_id = st'.next_id)
    ∧ (∀ l ienv funs st st' ts, infer.infer_funs l ienv funs st = (ml_monadBase.M_success ts, st')
    → st.next_id = st'.next_id) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro l ie e st u t h
    exact (Aux.M3PartB.exprAdvances.1 l ie e st t u h).1
  · intro l ie es st u t h
    exact (Aux.M3PartB.exprAdvances.2.2.1 l ie es st t u h).1
  · intro l ie pes a b st u h
    exact (Aux.M3PartB.exprAdvances.2.2.2 l ie pes a b st () u h).1
  · intro l ie fs st u t h
    exact (Aux.M3PartB.exprAdvances.2.1 l ie fs st t u h).1

/- HOL4: (!ienv d st t st'.
  infer_d ienv d st = (M_success t, st') ⇒
  st.next_id ≤ st'.next_id) ∧
 (!ienv ds st ts st'.
  (infer_ds ienv ds st = (M_success ts, st') ⇒
  st.next_id ≤ st'.next_id)) -/
theorem infer_d_next_id_mono :
    (∀ ienv d st t st', infer.infer_d ienv d st = (ml_monadBase.M_success t, st') → st.next_id ≤ st'.next_id)
    ∧ (∀ ienv ds st ts st', infer.infer_ds ienv ds st = (ml_monadBase.M_success ts, st') → st.next_id ≤ st'.next_id) := by
  apply infer.infer_d.mutual_induct
    (fun ie d => ∀ st v u, infer_d ie d st = (ml_monadBase.M_success v,u) → st.next_id ≤ u.next_id)
    (fun ie ds => ∀ st v u, infer_ds ie ds st = (ml_monadBase.M_success v,u) → st.next_id ≤ u.next_id)
  all_goals intros
  all_goals rename_i h
  all_goals first | rw [infer_d] at h | rw [infer_ds] at h
  all_goals try simp only [infer.instMonadAction, bind, pure, st_ex_bind_success, st_ex_return_success,
    init_state, get_next_uvar_success, check_dups_success, add_constraint_success, add_constraints_success,
    apply_subst_list, guard_success, n_fresh_uvar_success, n_fresh_id, check_type_definition_success,
    type_name_check_subst_success.1, type_name_check_subst_success.2, failwith_success, Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq, true_and] at h
  all_goals have he := infer_e_next_id_const.1
  all_goals have hf := infer_e_next_id_const.2.2.2
  all_goals have hp := infer_p_next_id_const.1
  all_goals grind [Aux.M3PartB.openState,init_infer_state]

/- HOL4: COUNT_LIST 1 = [0] -/
theorem count_list_one :
    HOL.COUNT_LIST 1 = [0] := by
  rfl

/- HOL4: (!t x fvs1 fvs2.
  check_freevars x fvs1 t ⇒
  check_freevars x (fvs2++fvs1) t ∧
  check_freevars x (fvs1++fvs2) t) ∧
 (!ts x fvs1 fvs2.
  EVERY (check_freevars x fvs1) ts ⇒
  EVERY (check_freevars x (fvs2++fvs1)) ts ∧
  EVERY (check_freevars x (fvs1++fvs2)) ts) -/
theorem check_freevars_more_append :
    (∀ t x fvs1 fvs2, typeSystem.check_freevars x fvs1 t → typeSystem.check_freevars x (fvs2 ++ fvs1) t
    ∧ typeSystem.check_freevars x (fvs1 ++ fvs2) t)
    ∧ (∀ ts x fvs1 fvs2, HOL.EVERY (typeSystem.check_freevars x fvs1) ts
    → HOL.EVERY (typeSystem.check_freevars x (fvs2 ++ fvs1)) ts
    ∧ HOL.EVERY (typeSystem.check_freevars x (fvs1 ++ fvs2)) ts) := by
  constructor
  · intro t k vs ws h
    exact ⟨Aux.M3PartB.freevarsMono (fun _ hm => List.mem_append_right _ hm) t h, Aux.M3PartB.freevarsMono (fun _ hm => List.mem_append_left _ hm) t h⟩
  · simp only [Aux.EVERY_iff]
    intro ts k vs ws h
    exact ⟨fun t ht => Aux.M3PartB.freevarsMono (fun _ hm => List.mem_append_right _ hm) t (h t ht), fun t ht => Aux.M3PartB.freevarsMono (fun _ hm => List.mem_append_left _ hm) t (h t ht)⟩

/- HOL4: ∀a b c. check_freevars a b c ⇒ ∀b'. set b ⊆ set b' ⇒ check_freevars a b' c -/
theorem check_freevars_more :
    ∀ a b c, typeSystem.check_freevars a b c → (∀ b', HOL.SUBSET (HOL.LIST_TO_SET b) (HOL.LIST_TO_SET b')
    → typeSystem.check_freevars a b' c) := by
  intro a b c h b' hs
  exact Aux.M3PartB.freevarsMono hs c h

/- HOL4: ∀m w t n u ls.
    check_freevars m w t ∧
    m + LENGTH ls ≤ n ∧
    (ls = [] ⇒ 0 < m)
    ⇒
    check_t n u (infer_type_subst (ZIP(ls,MAP Infer_Tvar_db (COUNT_LIST (LENGTH ls)))) t) -/
theorem check_t_infer_type_subst_dbs :
    ∀ m w t n u ls, typeSystem.check_freevars m w t ∧ m + HOL.LENGTH ls ≤ n ∧ (ls = [] → 0 < m)
    → infer.check_t n u (infer.infer_type_subst (HOL.ZIP (ls, HOL.MAP infer_t.Infer_Tvar_db (HOL.COUNT_LIST (HOL.LENGTH ls)))) t) := by
  rintro m w t n u ls ⟨ht,hn,hl⟩
  simp only [Aux.ZIP_eq,MAP,Aux.COUNT_LIST_eq,LENGTH] at *
  have hpos : 0 < n := by cases ls <;> simp_all <;> omega
  induction t using Aux.M3PartB.typeInd with
  | var v =>
    rw [infer_type_subst]
    cases he : ALOOKUP _ v with
    | none => simpa [check_t] using hpos
    | some a =>
      have hm := (List.of_mem_zip (Aux.ALOOKUP_some_mem _ _ _ he)).2
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
      simp only [List.mem_range] at hk
      simp [check_t]; omega
  | db k => simp [check_freevars] at ht; simp [infer_type_subst,check_t]; omega
  | app ts tc ih =>
    rw [infer_type_subst,Aux.M3PartB.typeSubstListMap,check_t]
    simp only [MAP,List.mem_map]
    rintro _ ⟨t,hm,rfl⟩
    simp only [check_freevars, Aux.EVERY_iff, List.mem_attach, forall_const, Subtype.forall] at ht
    exact ih t hm (ht t hm)

/- HOL4: ∀ls. nub ls = [] ⇔ ls = [] -/
theorem nub_eq_nil {α : Type} :
    ∀ (ls : List α), HOL.nub ls = [] ↔ ls = [] := by
  intro ls
  induction ls with
  | nil => simp [nub]
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [nub, h, ih] <;> grind

/- HOL4: !mn ienv n. ienv_ok n ienv ⇒ ienv_ok n (lift_ienv mn ienv) -/
theorem ienv_ok_lift :
    ∀ mn ienv n, inferProps.ienv_ok n ienv → inferProps.ienv_ok n (infer.lift_ienv mn ienv) := by
  rintro mn env n ⟨hv,hc,ht⟩
  exact ⟨(namespaceProps.nsAll_nsLift _ _ _).mpr hv,(namespaceProps.nsAll_nsLift _ _ _).mpr hc,(namespaceProps.nsAll_nsLift _ _ _).mpr ht⟩

/- HOL4: !n uvars s1 ts s2.
  t_wfs s1 ∧
  sub_completion n uvars s1 ts s2
  ⇒
  t_wfs s2 -/
theorem sub_completion_wfs :
    ∀ n uvars s1 ts s2, unify.t_wfs s1 ∧ infer.sub_completion n uvars s1 ts s2 → unify.t_wfs s2 := by
  rintro n u s ts s' ⟨h, hc⟩
  exact pure_add_constraints_wfs _ _ _ ⟨hc.1, h⟩

/- HOL4: (!t. infer_deBruijn_subst [] t = t) ∧
  (!ts. MAP (infer_deBruijn_subst []) ts = ts) -/
theorem infer_deBruijn_subst_id :
    (∀ t, infer.infer_deBruijn_subst [] t = t) ∧ (∀ ts, HOL.MAP (infer.infer_deBruijn_subst []) ts = ts) := by
  have h (t) : infer_deBruijn_subst [] t = t := by
    induction t using Aux.M3PartB.inferTypeInd <;> simp_all [infer_deBruijn_subst, Aux.M3PartB.substListMap, Aux.M3PartB.mapSelf]
  exact ⟨h,fun _ => Aux.M3PartB.mapSelf.mpr fun x _ => h x⟩

/- HOL4: (∀t.
  deBruijn_subst 0 [] t = t )∧
  ∀ts.
  MAP (deBruijn_subst 0 []) ts = ts -/
theorem deBruijn_subst_nothing :
    (∀ t, typeSystem.deBruijn_subst 0 [] t = t) ∧ (∀ ts, HOL.MAP (typeSystem.deBruijn_subst 0 []) ts = ts) := by
  have h (t) : deBruijn_subst 0 [] t = t := by
    induction t using Aux.M3PartB.typeInd <;> simp_all [deBruijn_subst, LENGTH, MAP, Aux.M3PartB.mapSelf]
  exact ⟨h,fun _ => Aux.M3PartB.mapSelf.mpr fun x _ => h x⟩

/- HOL4: (∀t.
  check_t tvs {} t ⇒
  infer_deBruijn_subst (GENLIST (Infer_Tvar_db) tvs) t = t) ∧
  (∀ts.
  EVERY (check_t tvs {}) ts ⇒
  MAP (infer_deBruijn_subst (GENLIST (Infer_Tvar_db) tvs)) ts = ts) -/
theorem infer_deBruijn_subst_id2 :
    ∀ tvs, (∀ t, infer.check_t tvs HOL.EMPTY t
    → infer.infer_deBruijn_subst (HOL.GENLIST infer_t.Infer_Tvar_db tvs) t = t)
    ∧ (∀ ts, HOL.EVERY (infer.check_t tvs HOL.EMPTY) ts
    → HOL.MAP (infer.infer_deBruijn_subst (HOL.GENLIST infer_t.Infer_Tvar_db tvs)) ts = ts) := by
  intro b
  have h (t : infer_t) : check_t b EMPTY t → infer_deBruijn_subst (GENLIST infer_t.Infer_Tvar_db b) t = t := by
    induction t using Aux.M3PartB.inferTypeInd with
    | uv n => simp [infer_deBruijn_subst]
    | db n =>
      intro hn
      simp only [check_t] at hn
      simp [infer_deBruijn_subst, Aux.GENLIST_eq, hn, Aux.EL_eq _ _ (show n < ((List.range b).map infer_t.Infer_Tvar_db).length by simpa using hn)]
    | app ts tc ih =>
      simp only [check_t,infer_deBruijn_subst,Aux.M3PartB.substListMap]
      intro hc
      congr 1
      exact Aux.M3PartB.mapSelf.mpr fun x hx => ih x hx (hc x hx)
  exact ⟨h,fun ts hs => Aux.M3PartB.mapSelf.mpr fun x hx => h x ((Aux.EVERY_iff _ _).mp hs x hx)⟩

/- HOL4: !subst t tvs uvs.
    check_t (tvs + LENGTH subst) uvs t ∧
    EVERY (check_t tvs uvs) subst
    ⇒
    check_t tvs uvs (infer_deBruijn_subst subst t) -/
theorem check_t_infer_deBruijn_subst :
    ∀ subst t tvs uvs, infer.check_t (tvs + HOL.LENGTH subst) uvs t ∧ HOL.EVERY (infer.check_t tvs uvs) subst
    → infer.check_t tvs uvs (infer.infer_deBruijn_subst subst t) := by
  intro s t k u
  induction t using Aux.M3PartB.inferTypeInd with
  | uv n => exact fun h => by simpa [check_t, infer_deBruijn_subst] using h.1
  | db n =>
    rintro ⟨hd,hs⟩
    simp only [check_t, LENGTH] at hd
    rw [infer_deBruijn_subst]
    split <;> rename_i hn
    · rw [Aux.EL_eq _ _ hn]
      exact (Aux.EVERY_iff _ _).mp hs _ (List.getElem_mem _)
    · simp only [check_t]; omega
  | app ts tc ih =>
    simp only [infer_deBruijn_subst, Aux.M3PartB.substListMap, check_t, List.forall_mem_map]
    exact fun ⟨h,hs⟩ x hx => ih x hx ⟨h x hx,hs⟩

/- HOL4: !s t max_tvs uvs.
    check_t max_tvs uvs (infer_deBruijn_subst s t)
    ⇒
    check_t (max_tvs + LENGTH s) uvs t -/
theorem infer_deBruijn_subst_uncheck :
    ∀ s t max_tvs uvs, infer.check_t max_tvs uvs (infer.infer_deBruijn_subst s t)
    → infer.check_t (max_tvs + HOL.LENGTH s) uvs t := by
  intro s t k u
  induction t using Aux.M3PartB.inferTypeInd with
  | uv => simp [check_t, infer_deBruijn_subst]
  | db n => simp [check_t, infer_deBruijn_subst, LENGTH]; split <;> intro h <;> (try simp only [check_t] at *) <;> omega
  | app ts tc ih => simp only [infer_deBruijn_subst, Aux.M3PartB.substListMap, check_t, List.forall_mem_map]; exact fun h x hx => ih x hx (h x hx)

/- HOL4: !inst t.
    infer_deBruijn_subst inst (infer_deBruijn_inc (LENGTH inst) t) = t -/
theorem db_subst_inc_id :
    ∀ inst t, infer.infer_deBruijn_subst inst (infer.infer_deBruijn_inc (HOL.LENGTH inst) t) = t := by
  intro inst t
  induction t using Aux.M3PartB.inferTypeInd <;> simp_all [infer_deBruijn_inc, infer_deBruijn_subst, Aux.M3PartB.substListMap, LENGTH, List.map_map, Function.comp_def, Aux.M3PartB.mapSelf] <;> omega

/- HOL4: !inst t s.
    t_wfs s ⇒
    t_walkstar s (infer_deBruijn_subst inst t)
    =
    infer_deBruijn_subst (MAP (t_walkstar s) inst)
               (t_walkstar (infer_deBruijn_inc (LENGTH inst) o_f s) t) -/
theorem t_walkstar_db_subst :
    ∀ inst t s, unify.t_wfs s
    → unify.t_walkstar s (infer.infer_deBruijn_subst inst t) = infer.infer_deBruijn_subst (HOL.MAP (unify.t_walkstar s) inst) (unify.t_walkstar (HOL.o_f (infer.infer_deBruijn_inc (HOL.LENGTH inst)) s) t) := by
  intro inst t s hw
  have hw' := inc_wfs inst.length s hw
  induction t using Aux.M3PartB.inferTypeInd with
  | uv n =>
    rw [infer_deBruijn_subst,walkstar_inc2 _ _ _ hw]
    simpa only [LENGTH,MAP,List.length_map] using (db_subst_inc_id (MAP (unify.t_walkstar s) inst) (unify.t_walkstar s (.Infer_Tuvar n))).symm
  | db n =>
    rw [(unify.t_walkstar_eqn1 _ n [] 0 hw').1]
    by_cases hn : n < inst.length
    · simp [infer_deBruijn_subst,MAP,hn,Aux.EL_eq _ _ hn,Aux.EL_eq n _ (show n < (inst.map (unify.t_walkstar s)).length by simpa using hn)]
    · simp [infer_deBruijn_subst,MAP,hn,(unify.t_walkstar_eqn1 s (n-inst.length) [] 0 hw).1]
  | app ts tc ih =>
    rw [(unify.t_walkstar_eqn1 _ 0 ts tc hw').2,infer_deBruijn_subst,(unify.t_walkstar_eqn1 s 0 _ tc hw).2,infer_deBruijn_subst]
    simp [Aux.M3PartB.substListMap,MAP,List.map_map,Function.comp_def,ih]
    exact ih

/- HOL4: (t_wfs s ∧
  (∀uv. uv ∈ FDOM s ⇒ check_t tvs {} (t_walkstar s (Infer_Tuvar uv))))
  ⇒
  (∀t subst n smap a b t'.
  LENGTH subst = n ∧
  FRANGE smap ⊆ count n ∧
  [HOL4 proof text removed]
  t_vars t ⊆ FDOM s ∧
  check_t 0 (FDOM s) t ∧
  [HOL4 proof text removed]
  generalise 0 n smap t = (a,b,t') ⇒
  ∃subst'.
    LENGTH subst' = a ∧
    (∀x. MEM x subst' ⇒ check_t tvs {} x) ∧
    [HOL4 proof text removed]
  (∀ts subst n smap a b ts'.
  LENGTH subst = n ∧
  FRANGE smap ⊆ count n ∧
  [HOL4 proof text removed]
  EVERY (λt. t_vars t ⊆ FDOM s) ts ∧
  EVERY (check_t 0 (FDOM s)) ts ∧
  [HOL4 proof text removed]
  generalise_list 0 n smap ts = (a,b,ts') ⇒
  ∃subst'.
    LENGTH subst' = a ∧
    (∀x. MEM x subst' ⇒ check_t tvs {} x) ∧
    (∀x. x ∈ FDOM b ⇒  EL (b ' x) (subst++subst') = t_walkstar s (Infer_Tuvar x))) -/
theorem generalise_subst_exist :
    ∀ s tvs, unify.t_wfs s ∧ (∀ uv, HOL.FDOM s uv
    → infer.check_t tvs HOL.EMPTY (unify.t_walkstar s (infer_t.Infer_Tuvar uv)))
    → (∀ t subst n smap a b t', HOL.LENGTH subst = n ∧ HOL.SUBSET (HOL.FRANGE smap) (HOL.count n)
    ∧ (∀ x, HOL.MEM x subst → infer.check_t tvs HOL.EMPTY x) ∧ HOL.SUBSET (unify.t_vars t) (HOL.FDOM s)
    ∧ infer.check_t 0 (HOL.FDOM s) t ∧ (∀ x, HOL.FDOM smap x
    → HOL.EL (HOL.FAPPLY smap x) subst = unify.t_walkstar s (infer_t.Infer_Tuvar x))
    ∧ infer.generalise 0 n smap t = (a, b, t') → (∃ subst', HOL.LENGTH subst' = a ∧ (∀ x, HOL.MEM x subst'
    → infer.check_t tvs HOL.EMPTY x) ∧ (∀ x, HOL.FDOM b x
    → HOL.EL (HOL.FAPPLY b x) (subst ++ subst') = unify.t_walkstar s (infer_t.Infer_Tuvar x))))
    ∧ (∀ ts subst n smap a b ts', HOL.LENGTH subst = n ∧ HOL.SUBSET (HOL.FRANGE smap) (HOL.count n)
    ∧ (∀ x, HOL.MEM x subst → infer.check_t tvs HOL.EMPTY x)
    ∧ HOL.EVERY (fun t => HOL.SUBSET (unify.t_vars t) (HOL.FDOM s)) ts ∧ HOL.EVERY (infer.check_t 0 (HOL.FDOM s)) ts
    ∧ (∀ x, HOL.FDOM smap x → HOL.EL (HOL.FAPPLY smap x) subst = unify.t_walkstar s (infer_t.Infer_Tuvar x))
    ∧ infer.generalise_list 0 n smap ts = (a, b, ts') → (∃ subst', HOL.LENGTH subst' = a ∧ (∀ x, HOL.MEM x subst'
    → infer.check_t tvs HOL.EMPTY x) ∧ (∀ x, HOL.FDOM b x
    → HOL.EL (HOL.FAPPLY b x) (subst ++ subst') = unify.t_walkstar s (infer_t.Infer_Tuvar x)))) := by
  rintro s tvs ⟨_,closed⟩
  let W (x : Nat) := unify.t_walkstar s (Infer_Tuvar x)
  let ok (b : fmap Nat Nat) (ls : List infer_t) := ∀ x, FDOM b x →
    ls[FAPPLY b x]? = some (W x)
  let R (n : Nat) (b : fmap Nat Nat) (k : Nat) (u : fmap Nat Nat) :=
    ∀ ls : List infer_t, ls.length = n → ok b ls → ∃ more : List infer_t,
      more.length = k ∧ (∀ t ∈ more, check_t tvs EMPTY t) ∧ ok u (ls ++ more)
  have same (n b) : R n b 0 b := by
    intro ls _ h
    exact ⟨[], rfl, by simp, by simpa using h⟩
  have H :
      (∀ n b t, SUBSET (unify.t_vars t) (FDOM s) →
        R n b (generalise 0 n b t).1 (generalise 0 n b t).2.1) ∧
      (∀ n b ts, EVERY (fun t => SUBSET (unify.t_vars t) (FDOM s)) ts →
        R n b (generalise_list 0 n b ts).1 (generalise_list 0 n b ts).2.1) := by
    apply generalise.mutual_induct 0
    case case1 =>
      intro n b ts tc k u vs hg ih hv
      rw [generalise,hg]
      rw [hg] at ih
      apply ih
      apply (Aux.EVERY_iff ..).mpr
      intro t ht x hx
      apply hv
      rw [unify.t_vars_eqn.2.1]
      exact ⟨unify.t_vars t,by simpa [LIST_TO_SET,MAP] using List.mem_map_of_mem ht (f := unify.t_vars),hx⟩
    case case2 =>
      intro n b uv k h _
      simpa [generalise,h] using same n b
    case case3 =>
      intro n b uv h _ hv
      simp only [generalise,h,Nat.zero_le,if_true]
      intro ls hlen hlook
      have hu : FDOM s uv := hv uv (by simp [unify.t_vars_eqn.2.2,LIST_TO_SET])
      refine ⟨[W uv],rfl,by simpa using closed uv hu,?_⟩
      intro x hx
      by_cases he : x = uv
      · subst x
        have heq := Aux.FAPPLY_of_look (FUPDATE b (uv,n)) uv n (by simp [Aux.look_FUPDATE])
        rw [heq,← hlen]
        simp
      · have hl : (FUPDATE b (uv,n)).look x = b.look x := by simp [Aux.look_FUPDATE,he]
        obtain ⟨v,hv'⟩ := (Aux.FDOM_iff ..).mp hx
        have hb := hl.symm.trans hv'
        have eqv := hlook x ((Aux.FDOM_iff ..).mpr ⟨v,hb⟩)
        rw [Aux.FAPPLY_of_look _ _ _ hb] at eqv
        rw [Aux.FAPPLY_of_look _ _ _ hv',List.getElem?_append_left (List.getElem?_eq_some_iff.mp eqv).choose]
        exact eqv
    case case4 => intros; omega
    case case5 => intro n b k _; simpa [generalise] using same n b
    case case6 => intro n b _; simpa [generalise_list] using same n b
    case case7 =>
      intro n b t ts k u v hg j z vs hl it il hv
      simp only [generalise_list,hg,hl]
      rw [hg] at it
      rw [hl] at il
      intro ls hn hok
      obtain ⟨xs,hx,px,ox⟩ := it hv.1 ls hn hok
      obtain ⟨ys,hy,py,oy⟩ := il hv.2 (ls ++ xs) (by simp [hn,hx,Nat.add_comm]) ox
      refine ⟨xs ++ ys,by simp [hx,hy],?_,by simpa [List.append_assoc] using oy⟩
      intro t ht
      exact (List.mem_append.mp ht).elim (px t) (py t)
  have finish {n b k u} {ls : List infer_t} (h : R n b k u)
      (hn : LENGTH ls = n) (hb : SUBSET (FRANGE b) (count n))
      (he : ∀ x, FDOM b x → EL (FAPPLY b x) ls = W x) :
      ∃ more : List infer_t, LENGTH more = k ∧ (∀ x, MEM x more → check_t tvs EMPTY x) ∧
      ∀ x, FDOM u x → EL (FAPPLY u x) (ls ++ more) = W x := by
    obtain ⟨more,hlen,hgood,hlook⟩ := h ls hn (by
      intro x hx
      have bound : FAPPLY b x < ls.length := by
        change FAPPLY b x < LENGTH ls
        rw [hn]
        exact hb _ ⟨x,hx,rfl⟩
      rw [List.getElem?_eq_getElem bound,← Aux.EL_eq _ _ bound,he x hx])
    refine ⟨more,hlen,hgood,?_⟩
    intro x hx
    obtain ⟨bound,heq⟩ := List.getElem?_eq_some_iff.mp (hlook x hx)
    exact (Aux.EL_eq _ _ bound).trans heq
  constructor
  · rintro t ls n b k u v ⟨hn,hb,_,hv,_,he,hg⟩
    have h := H.1 n b t hv
    rw [hg] at h
    exact finish h hn hb he
  · rintro ts ls n b k u vs ⟨hn,hb,_,hv,_,he,hg⟩
    have h := H.2 n b ts hv
    rw [hg] at h
    exact finish h hn hb he

/- HOL4: ∀b subst n m.
  FRANGE b ⊆ count (LENGTH subst) ∧
  t_wfs s
  ⇒
  ((∀t.
  (∀x. x ∈ t_vars t ⇒  EL (b ' x) subst = t_walkstar s (Infer_Tuvar x)) ∧
  check_t 0 m t ∧
  t_vars t ⊆ FDOM b
  ⇒
  infer_deBruijn_subst subst (infer_subst b t) =
  t_walkstar s t) ∧
  (∀ts.
  EVERY (λt.(∀x. x ∈ t_vars t ⇒  EL (b ' x) subst = t_walkstar s (Infer_Tuvar x))) ts ∧
  EVERY (check_t 0 m) ts ∧
  EVERY (λt.t_vars t ⊆ FDOM b) ts
  ⇒
  MAP ((infer_deBruijn_subst subst) o (infer_subst b)) ts =
  MAP (t_walkstar s) ts)) -/
theorem infer_deBruijn_subst_infer_subst_walkstar {α : Type} :
    ∀ s, ∀ b subst (n : α) m, HOL.SUBSET (HOL.FRANGE b) (HOL.count (HOL.LENGTH subst)) ∧ unify.t_wfs s
    → (∀ t, (∀ x, unify.t_vars t x → HOL.EL (HOL.FAPPLY b x) subst = unify.t_walkstar s (infer_t.Infer_Tuvar x))
    ∧ infer.check_t 0 m t ∧ HOL.SUBSET (unify.t_vars t) (HOL.FDOM b)
    → infer.infer_deBruijn_subst subst (infer.infer_subst b t) = unify.t_walkstar s t)
    ∧ (∀ ts, HOL.EVERY (fun t => ∀ x, unify.t_vars t x
    → HOL.EL (HOL.FAPPLY b x) subst = unify.t_walkstar s (infer_t.Infer_Tuvar x)) ts
    ∧ HOL.EVERY (infer.check_t 0 m) ts ∧ HOL.EVERY (fun t => HOL.SUBSET (unify.t_vars t) (HOL.FDOM b)) ts
    → HOL.MAP (infer.infer_deBruijn_subst subst ∘ infer.infer_subst b) ts = HOL.MAP (unify.t_walkstar s) ts) := by
  rintro s b inst n m ⟨hb,hw⟩
  have H (t) (hv : ∀ x, unify.t_vars t x → EL (FAPPLY b x) inst = unify.t_walkstar s (Infer_Tuvar x))
      (ht : check_t 0 m t) (hd : SUBSET (unify.t_vars t) (FDOM b)) :
      infer_deBruijn_subst inst (infer_subst b t) = unify.t_walkstar s t := by
    induction t using Aux.M3PartB.inferTypeInd with
    | db k => simp [check_t] at ht
    | uv k =>
      have hk : unify.t_vars (Infer_Tuvar k) k := by simp [unify.t_vars_eqn.2.2,LIST_TO_SET]
      have hm := hd k hk
      obtain ⟨i,hi⟩ := (Aux.FDOM_iff ..).mp hm
      have he := Aux.FAPPLY_of_look _ _ _ hi
      have hl := hb i ⟨k,hm,he⟩
      change i < inst.length at hl
      simpa [infer_subst,FLOOKUP,hi,infer_deBruijn_subst,hl,he] using (show EL i inst = _ from he ▸ hv k hk)
    | app ts tc ih =>
      rw [infer_subst,infer_deBruijn_subst,(unify.t_walkstar_eqn1 s 0 ts tc hw).2,Aux.M3PartB.substListMap]
      simp only [MAP,List.map_map,infer_t.infer_t.Infer_Tapp.injEq,and_true]
      apply List.map_congr_left
      intro a ha
      have sub : SUBSET (unify.t_vars a) (unify.t_vars (Infer_Tapp ts tc)) := by
        rw [unify.t_vars_eqn.2.1]
        exact fun x hx => ⟨_,List.mem_map.mpr ⟨_,ha,rfl⟩,hx⟩
      exact ih a ha (fun x hx => hv x (sub x hx)) (by rw [check_t] at ht; exact ht _ ha) (fun x hx => hd x (sub x hx))
  constructor
  · rintro t ⟨hv,ht,hd⟩; exact H t hv ht hd
  · rintro ts ⟨hv,ht,hd⟩
    apply List.map_congr_left
    exact fun t hm => H t ((Aux.EVERY_iff ..).mp hv t hm) ((Aux.EVERY_iff ..).mp ht t hm) ((Aux.EVERY_iff ..).mp hd t hm)

/- HOL4: open_tenv path tenv = SOME opened ⇒
  open_tenv path (remap_tenv f tenv) = SOME (remap_tenv f opened) -/
theorem remap_tenv_open_tenv :
    ∀ path tenv opened f, typeSystem.open_tenv path tenv = Option.some opened
    → typeSystem.open_tenv path (inferProps.remap_tenv f tenv) = Option.some (inferProps.remap_tenv f opened) := by
  intro path env op f h
  cases v : nsOpen path env.v <;> cases c : nsOpen path env.c <;> cases t : nsOpen path env.t <;> simp [open_tenv,v,c,t] at h
  subst op
  simp [remap_tenv,open_tenv,namespaceProps.nsOpen_nsMap,v,c,t]
  rfl

/- HOL4: remap_tenv I = I -/
theorem remap_tenv_I :
    inferProps.remap_tenv HOL.I = HOL.I := by
  funext env
  have hm : (fun (p : List ast.tvarN × List typeSystem.t × type_ident) => (p.1,p.2.1.map I,p.2.2)) = I := by
    funext p
    rcases p with ⟨vs,ts,n⟩
    simp [I, Aux.M3PartB.mapSelf]
  simp only [remap_tenv,ts_tid_rename_I]
  change {t := nsMap I env.t,c := nsMap (fun p => (p.1,p.2.1.map I,p.2.2)) env.c,v := nsMap I env.v} = env
  rw [hm]
  simp only [namespaceProps.nsMap_I]

/- HOL4: ∀s.  t_wfs s ⇒
   ∀v. inf_set_tids_subst tids s
   ⇒
   inf_set_tids (t_vwalk s v) ⊆ tids -/
theorem t_vwalk_set_tids :
    ∀ tids, ∀ s, unify.t_wfs s → (∀ v, inferProps.inf_set_tids_subst tids s
    → HOL.SUBSET (inferProps.inf_set_tids (unify.t_vwalk s v)) tids) := by
  intro tids s hw v
  induction v using unify.t_vwalk_ind s hw with
  | _ n ih =>
    intro hs
    rw [unify.t_vwalk_eqn s hw]
    cases he : FLOOKUP s n with
    | none => simp [inf_set_tids,SUBSET,EMPTY]
    | some t =>
      have ht := hs t ⟨n,(Aux.FDOM_iff _ _).mpr ⟨t,he⟩,Aux.FAPPLY_of_look _ _ _ he⟩
      cases t with
      | Infer_Tvar_db => exact ht
      | Infer_Tapp => exact ht
      | Infer_Tuvar m => exact ih _ m ⟨he,rfl⟩ hs

/- HOL4: ∀s t t'.
   t_wfs s ∧
   inf_set_tids_subst tids s ∧
   inf_set_tids_subset tids t ∧
   t_walk s t = t' ⇒
   inf_set_tids_subset tids t' -/
theorem t_walk_set_tids :
    ∀ tids, ∀ s t t', unify.t_wfs s ∧ inferProps.inf_set_tids_subst tids s ∧ inferProps.inf_set_tids_subset tids t
    ∧ unify.t_walk s t = t' → inferProps.inf_set_tids_subset tids t' := by
  rintro tids s t _ ⟨hw, hs, ht, rfl⟩
  cases t <;> simp only [unify.t_walk_eqn.1, unify.t_walk_eqn.2.1, unify.t_walk_eqn.2.2] <;> first | exact ht | exact t_vwalk_set_tids tids s hw _ hs

/- HOL4: ∀s t t'.
   t_wfs s ∧
   inf_set_tids_subst tids s ∧
   inf_set_tids_subset tids t ∧
   t_walkstar s t = t' ⇒
   inf_set_tids_subset tids t' -/
theorem t_walkstar_set_tids :
    ∀ tids, ∀ s t t', unify.t_wfs s ∧ inferProps.inf_set_tids_subst tids s ∧ inferProps.inf_set_tids_subset tids t
    ∧ unify.t_walkstar s t = t' → inferProps.inf_set_tids_subset tids t' := by
  rintro tids s t _ ⟨hw,hs,ht,rfl⟩
  induction t using unify.t_walkstar_ind s hw with
  | _ t ih =>
    have h := t_walk_set_tids tids s t _ ⟨hw,hs,ht,rfl⟩
    rw [unify.t_walkstar_eqn s hw]
    cases he : unify.t_walk s t with
    | Infer_Tvar_db n => simp [inf_set_tids_subset,inf_set_tids,SUBSET,EMPTY]
    | Infer_Tuvar n => simp [inf_set_tids_subset,inf_set_tids,SUBSET,EMPTY]
    | Infer_Tapp ts tc =>
      rw [he] at h
      simp only [inf_set_tids_subset,inf_set_tids,SUBSET,INSERT,BIGUNION,LIST_TO_SET,MAP,List.mem_map,List.map_map,Function.comp_def] at h ⊢
      rintro x (hx | ⟨_,⟨t,hm,rfl⟩,hx⟩)
      · exact h x (Or.inl hx)
      · exact ih ts tc t ⟨he,hm⟩ (fun y hy => h y (Or.inr ⟨_,⟨t,hm,rfl⟩,hy⟩)) x hx

/- HOL4: (∀s t1 t2. t_wfs s ==>
   ∀s'.
   inf_set_tids_subst tids s ∧
   inf_set_tids_subset tids t1 ∧
   inf_set_tids_subset tids t2 ∧
   t_unify s t1 t2 = SOME s' ⇒
   inf_set_tids_subst tids s') ∧
   (∀s ts1 ts2. t_wfs s ==>
   ∀s'.
   inf_set_tids_subst tids s ∧
   EVERY (inf_set_tids_subset tids) ts1 ∧
   EVERY (inf_set_tids_subset tids) ts2 ∧
   ts_unify s ts1 ts2 = SOME s' ⇒
   inf_set_tids_subst tids s') -/
theorem t_unify_set_tids :
    ∀ tids, (∀ s t1 t2, unify.t_wfs s → (∀ s', inferProps.inf_set_tids_subst tids s
    ∧ inferProps.inf_set_tids_subset tids t1 ∧ inferProps.inf_set_tids_subset tids t2
    ∧ unify.t_unify s t1 t2 = Option.some s' → inferProps.inf_set_tids_subst tids s')) ∧ (∀ s ts1 ts2, unify.t_wfs s
    → (∀ s', inferProps.inf_set_tids_subst tids s ∧ HOL.EVERY (inferProps.inf_set_tids_subset tids) ts1
    ∧ HOL.EVERY (inferProps.inf_set_tids_subset tids) ts2 ∧ unify.ts_unify s ts1 ts2 = Option.some s'
    → inferProps.inf_set_tids_subst tids s')) := by
  intro tids
  have H := Aux.M3PartB.unifyPreserves (inf_set_tids_subset tids) (inf_set_tids_subst tids)
    (fun s t hw hs ht => t_walk_set_tids tids s t _ ⟨hw,hs,ht,rfl⟩)
    (by
      rintro s n t hs ht v ⟨x,hx,rfl⟩
      exact Aux.M3PartB.rangeUpdate (fun x hd => hs _ ⟨x,hd,rfl⟩) ht x hx)
    (by
      intro ts tc ht
      apply (Aux.EVERY_iff ..).mpr
      intro t hm x hx
      apply ht x
      simp only [inf_set_tids,INSERT,BIGUNION,LIST_TO_SET,List.mem_map]
      exact Or.inr ⟨_,⟨_,hm,rfl⟩,hx⟩)
  constructor <;> rintro s a b hw u ⟨hs,ha,hb,h⟩
  · exact H.1 s a b hw u hs ha hb h
  · exact H.2 s a b hw u hs ha hb h

/- HOL4: ∀s1 ls s2.
   t_wfs s1 ∧
   EVERY (inf_set_tids_subset tids) (MAP FST ls) ∧
   EVERY (inf_set_tids_subset tids) (MAP SND ls) ∧
   inf_set_tids_subst tids s1 ∧
   pure_add_constraints s1 ls s2 ⇒
   inf_set_tids_subst tids s2 -/
theorem pure_add_constraints_set_tids :
    ∀ tids, ∀ s1 ls s2, unify.t_wfs s1 ∧ HOL.EVERY (inferProps.inf_set_tids_subset tids) (HOL.MAP Prod.fst ls)
    ∧ HOL.EVERY (inferProps.inf_set_tids_subset tids) (HOL.MAP Prod.snd ls) ∧ inferProps.inf_set_tids_subst tids s1
    ∧ infer.pure_add_constraints s1 ls s2 → inferProps.inf_set_tids_subst tids s2 := by
  intro tids s ts
  induction ts generalizing s with
  | nil => rintro _ ⟨_,_,_,hs,rfl⟩; exact hs
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    rintro s' ⟨hw,⟨ha,ht⟩,⟨hb,ht'⟩,hs,⟨sm,hu,hp⟩⟩
    exact ih sm s' ⟨unify.t_unify_wfs _ _ _ _ ⟨hw,hu⟩,ht,ht',(t_unify_set_tids tids).1 _ _ _ hw _ ⟨hs,ha,hb,hu⟩,hp⟩

/- HOL4: (!l cenv p st t env st'.
  (infer_p l cenv p st = (M_success (t,env), st'))
  ⇒
  prim_tids T tids ∧ inf_set_tids_ienv tids cenv ∧ inf_set_tids_subst tids st.subst
  ∧ t_wfs st.subst
  ⇒
  inf_set_tids_subset tids t ∧
  EVERY (inf_set_tids_subset tids o SND) env ∧
  inf_set_tids_subst tids st'.subst) ∧
  (!l cenv ps st ts env st'.
  (infer_ps l cenv ps st = (M_success (ts,env), st'))
  ⇒
  prim_tids T tids ∧ inf_set_tids_ienv tids cenv ∧ inf_set_tids_subst tids st.subst
  ∧ t_wfs st.subst
  ⇒
  EVERY (inf_set_tids_subset tids) ts ∧
  EVERY (inf_set_tids_subset tids o SND) env ∧
  inf_set_tids_subst tids st'.subst) -/
theorem infer_p_inf_set_tids :
    ∀ tids, (∀ l cenv p st t env st', infer.infer_p l cenv p st = (ml_monadBase.M_success (t, env), st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst → inferProps.inf_set_tids_subset tids t
    ∧ HOL.EVERY (inferProps.inf_set_tids_subset tids ∘ Prod.snd) env ∧ inferProps.inf_set_tids_subst tids st'.subst)
    ∧ (∀ l cenv ps st ts env st', infer.infer_ps l cenv ps st = (ml_monadBase.M_success (ts, env), st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst
    → HOL.EVERY (inferProps.inf_set_tids_subset tids) ts
    ∧ HOL.EVERY (inferProps.inf_set_tids_subset tids ∘ Prod.snd) env ∧ inferProps.inf_set_tids_subst tids st'.subst) := by
  intro tids
  let P := inf_set_tids_subset tids
  have uv n : P (Infer_Tuvar n) := by simp [P,inf_set_tids_subset,inf_set_tids,SUBSET,EMPTY]
  have app (xs tc) : P (Infer_Tapp xs tc) ↔ tids tc ∧ ∀ x ∈ xs, P x := by
    simp [P,inf_set_tids_subset,inf_set_tids,SUBSET,INSERT,BIGUNION,LIST_TO_SET]; grind
  have subst (ls t) (ht : set_tids_subset tids t) (hls : ∀ a ∈ ls, P a.2) : P (infer_type_subst ls t) := by
    intro x hx
    rcases inf_set_tids_infer_type_subst_SUBSET ls t x hx with h | ⟨_,⟨v,rfl,hm⟩,hv⟩
    · exact ht x h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact hls a ha x hv
  have H (l ie) (hp : prim_tids True tids) (hi : inf_set_tids_ienv tids ie) :
      (∀ p st t bs u, infer_p l ie p st = (.M_success (t,bs),u) → inf_set_tids_subst tids st.subst →
        unify.t_wfs st.subst → P t ∧ (∀ b ∈ bs, P b.2) ∧ inf_set_tids_subst tids u.subst) ∧
      (∀ ps st ts bs u, infer_ps l ie ps st = (.M_success (ts,bs),u) → inf_set_tids_subst tids st.subst →
        unify.t_wfs st.subst → (∀ t ∈ ts, P t) ∧ (∀ b ∈ bs, P b.2) ∧ inf_set_tids_subst tids u.subst) := by
    have prim (tc) (h : tc ∈ Tlist_num :: Tbool_num :: prim_type_nums) : tids tc := ((Aux.EVERY_iff ..).mp hp tc h).mpr trivial
    apply infer_p.mutual_induct
    all_goals intros
    all_goals rename_i st t bs u h hs hw
    all_goals first | rw [infer_p] at h | rw [infer_ps] at h
    all_goals simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
      lookup_st_ex_success,fresh_uvar_success,n_fresh_uvar_success,add_constraint_success,
      add_constraints_success,guard_success,type_name_check_subst_success.1,failwith_success,Prod.exists,Prod.mk.injEq] at h
    case case10 =>
      rename_i ih
      obtain ⟨vs,tys,tc,_,⟨hl,rfl⟩,args,bindings,m,hr,_,_,⟨rfl,rfl⟩,_,_,⟨_,_,rfl⟩,
        _,_,⟨_,_,hn,_,hcs⟩,⟨rfl,rfl⟩,rfl⟩ := h
      obtain ⟨pa,pb,ps⟩ := ih _ _ _ _ hr hs hw
      obtain ⟨ptys,ptc⟩ := hi.2.1 _ _ hl
      refine ⟨(app ..).mpr ⟨ptc,by simp [MAP,uv]⟩,pb,?_⟩
      apply pure_add_constraints_set_tids _ _ _ _ ⟨infer_p_wfs.2 _ _ _ _ _ _ _ ⟨hw,hr⟩,?_,?_,ps,hcs⟩
      · apply (Aux.EVERY_iff ..).mpr
        rintro v hv
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
        rw [Aux.ZIP_eq] at ha
        exact pa _ (List.of_mem_zip ha).1
      · apply (Aux.EVERY_iff ..).mpr
        rintro v hv
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
        rw [Aux.ZIP_eq] at ha
        obtain ⟨w,hm,he⟩ := List.mem_map.mp (List.of_mem_zip ha).2
        rw [← he]
        refine subst _ _ ?_ ?_
        · simpa [set_tids_subset,inf_set_tids_subset,inf_set_tids_unconvert] using (Aux.EVERY_iff ..).mp ptys w hm
        · intro a ha
          rw [Aux.ZIP_eq] at ha
          obtain ⟨x,_,hx⟩ := List.mem_map.mp (List.of_mem_zip ha).2
          rw [← hx]
          exact uv _
    case case13 =>
      rename_i ih
      obtain ⟨v,bindings,m,hr,_,_,⟨rfl,rfl,hfv,hn⟩,_,_,⟨_,z,hz,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := h
      obtain ⟨pv,pb,ps⟩ := ih _ _ _ _ hr hs hw
      refine ⟨pv,pb,(t_unify_set_tids tids).1 _ _ _ (infer_p_wfs.1 _ _ _ _ _ _ _ ⟨hw,hr⟩) _ ⟨ps,pv,?_,hz⟩⟩
      apply subst _ _ (set_tids_subset_type_name_subst _ _ _ ⟨hp,?_⟩) (by simp)
      intro x ⟨vs,t⟩ hl
      simpa [inf_set_tids_subset,inf_set_tids_unconvert,set_tids_subset] using hi.1 x (vs,t) hl
    all_goals have wf := infer_p_wfs.1
    all_goals have pint := prim Tint_num (by simp [prim_type_nums])
    all_goals have pchar := prim Tchar_num (by simp [prim_type_nums])
    all_goals have pstr := prim Tstring_num (by simp [prim_type_nums])
    all_goals have p8 := prim Tword8_num (by simp [prim_type_nums])
    all_goals have p64 := prim Tword64_num (by simp [prim_type_nums])
    all_goals have ptup := prim Ttup_num (by simp [prim_type_nums])
    all_goals have pref := prim Tref_num (by simp [prim_type_nums])
    all_goals grind
  constructor
  · rintro l ie p st t bs u h ⟨hp,hi,hs,hw⟩
    obtain ⟨pt,pb,ps⟩ := (H l ie hp hi).1 _ _ _ _ _ h hs hw
    exact ⟨pt,(Aux.EVERY_iff ..).mpr pb,ps⟩
  · rintro l ie ps st ts bs u h ⟨hp,hi,hs,hw⟩
    obtain ⟨pt,pb,ps⟩ := (H l ie hp hi).2 _ _ _ _ _ h hs hw
    exact ⟨(Aux.EVERY_iff ..).mpr pt,(Aux.EVERY_iff ..).mpr pb,ps⟩

/- HOL4: constrain_op l op ts st = (M_success t, st') ∧
   EVERY (inf_set_tids_subset tids) ts ∧
   inf_set_tids_subst tids st.subst ∧
   t_wfs st.subst ∧ prim_tids T tids
   ⇒
   inf_set_tids_subset tids t ∧ inf_set_tids_subst tids st'.subst -/
set_option maxHeartbeats 1500000 in
theorem constrain_op_set_tids :
    ∀ l op ts st t st' tids, infer.constrain_op l op ts st = (ml_monadBase.M_success t, st')
    ∧ HOL.EVERY (inferProps.inf_set_tids_subset tids) ts ∧ inferProps.inf_set_tids_subst tids st.subst
    ∧ unify.t_wfs st.subst ∧ inferProps.prim_tids True tids → inferProps.inf_set_tids_subset tids t
    ∧ inferProps.inf_set_tids_subst tids st'.subst := by
  rintro l op ts st t u tids ⟨h,ht,hs,hw,hprim⟩
  have prim (n) (hn : n ∈ Tlist_num :: Tbool_num :: prim_type_nums) : tids n :=
    ((Aux.EVERY_iff ..).mp hprim n hn).mpr trivial
  have harray : tids Tarray_num := prim _ (by simp [prim_type_nums])
  have hbool : tids Tbool_num := prim _ (by simp [prim_type_nums])
  have hchar : tids Tchar_num := prim _ (by simp [prim_type_nums])
  have hexn : tids Texn_num := prim _ (by simp [prim_type_nums])
  have hfn : tids Tfn_num := prim _ (by simp [prim_type_nums])
  have hint : tids Tint_num := prim _ (by simp [prim_type_nums])
  have hlist : tids Tlist_num := prim _ (by simp [prim_type_nums])
  have href : tids Tref_num := prim _ (by simp [prim_type_nums])
  have hstring : tids Tstring_num := prim _ (by simp [prim_type_nums])
  have htup : tids Ttup_num := prim _ (by simp [prim_type_nums])
  have hvector : tids Tvector_num := prim _ (by simp [prim_type_nums])
  have hword64 : tids Tword64_num := prim _ (by simp [prim_type_nums])
  have hword8 : tids Tword8_num := prim _ (by simp [prim_type_nums])
  have hword8array : tids Tword8array_num := prim _ (by simp [prim_type_nums])
  have hdouble : tids Tdouble_num := prim _ (by simp [prim_type_nums])
  have num (p) : tids (t_num_of p) := by
    apply prim
    cases p <;> simp [prim_type_nums,t_num_of] <;> rename_i w <;> cases w <;> simp [word_tc,prim_type_nums]
  have app (xs tc) : inf_set_tids_subset tids (Infer_Tapp xs tc) ↔ tids tc ∧ ∀ x ∈ xs, inf_set_tids_subset tids x := by
    simp [inf_set_tids_subset,inf_set_tids,SUBSET,INSERT,BIGUNION,LIST_TO_SET]; grind
  have uv (x) : inf_set_tids_subset tids (Infer_Tuvar x) := by simp [inf_set_tids_subset,inf_set_tids,EMPTY,SUBSET]
  have simple (op : ast.op) : EVERY (inf_set_tids_subset tids) (op_simple_constraints op).2.1 ∧
      inf_set_tids_subset tids (op_simple_constraints op).2.2 := by
    cases op <;> simp [op_simple_constraints,Tem,app,num,Aux.EVERY_iff,
      *] <;>
      first | (split <;> simp [Tem,app,num,Aux.REPLICATE_eq] <;> grind [prim_type_nums]) | grind [prim_type_nums]
  have step {s a b m} (he : unify.t_unify s a b = some m) (hw : unify.t_wfs s)
      (hs : inf_set_tids_subst tids s) (ha : inf_set_tids_subset tids a)
      (hb : inf_set_tids_subset tids b) := (t_unify_set_tids tids).1 _ _ _ hw _ ⟨hs,ha,hb,he⟩
  unfold constrain_op at h
  generalize he : op_simple_constraints op = z at h
  rcases z with ⟨b,ar,rt⟩
  dsimp only at h
  split at h
  · split at h
    · simp [failwith_success] at h
    · simp only [st_ex_ignore_bind_success,st_ex_return_success,add_constraints_success] at h
      obtain ⟨_,_,⟨_,_,_,_,hc⟩,rfl,rfl⟩ := h
      obtain ⟨har,hrt⟩ := simple op
      rw [he] at har hrt
      refine ⟨hrt,pure_add_constraints_set_tids _ _ _ _ ⟨hw,?_,?_,hs,hc⟩⟩
      · apply (Aux.EVERY_iff ..).mpr
        intro a ha
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
        rw [Aux.ZIP_eq] at hp
        exact (Aux.EVERY_iff ..).mp ht _ (List.of_mem_zip hp).1
      · apply (Aux.EVERY_iff ..).mpr
        intro a ha
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
        rw [Aux.ZIP_eq] at hp
        exact (Aux.EVERY_iff ..).mp har _ (List.of_mem_zip hp).2
  · split at h <;> simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
      fresh_uvar_success, add_constraint_success,failwith_success] at h
    all_goals simp only [EVERY] at ht
    all_goals clear simple he
    all_goals have wf {s a b m} (h : unify.t_unify s a b = some m) (w : unify.t_wfs s) := unify.t_unify_wfs _ _ _ _ ⟨w,h⟩
    all_goals first
    | obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,_,h0,rfl⟩,_,_,⟨_,_,h1,rfl⟩,_,_,⟨_,_,h2,rfl⟩,_,_,⟨_,_,h3,rfl⟩,_,_,⟨_,_,h4,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,_,h0,rfl⟩,_,_,⟨_,_,h1,rfl⟩,_,_,⟨_,_,h2,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,_,h0,rfl⟩,_,_,⟨_,_,h1,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨_,_,h0,rfl⟩,_,_,⟨_,_,h1,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨_,_,h0,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨_,_,⟨_,_,h0,rfl⟩,rfl,rfl⟩ := h
    | obtain ⟨rfl,rfl⟩ := h
    all_goals subst_vars
    all_goals try dsimp only at *
    all_goals repeat' obtain ⟨_,ht⟩ := ht
    all_goals try have q0 := step h0 hw hs (by first | assumption | (solve | simp [app,uv, *])) (by first | assumption | (solve | simp [app,uv, *]))
    all_goals try have w0 := wf h0 hw
    all_goals try have q1 := step h1 w0 q0 (by first | assumption | (solve | simp [app,uv, *])) (by first | assumption | (solve | simp [app,uv, *]))
    all_goals try have w1 := wf h1 w0
    all_goals try have q2 := step h2 w1 q1 (by first | assumption | (solve | simp [app,uv, *])) (by first | assumption | (solve | simp [app,uv, *]))
    all_goals try have w2 := wf h2 w1
    all_goals try have q3 := step h3 w2 q2 (by first | assumption | (solve | simp [app,uv, *])) (by first | assumption | (solve | simp [app,uv, *]))
    all_goals try have w3 := wf h3 w2
    all_goals try have q4 := step h4 w3 q3 (by first | assumption | (solve | simp [app,uv, *])) (by first | assumption | (solve | simp [app,uv, *]))
    all_goals try have w4 := wf h4 w3
    all_goals constructor
    all_goals first | assumption | (solve | simp [app,uv, *])

/- HOL4: (!l ienv sa t st st'.
    infer_shape l ienv sa t st = (M_success (), st') ⇒
    prim_tids T tids ∧ inf_set_tids_ienv tids ienv ∧
    inf_set_tids_subst tids st.subst ∧ t_wfs st.subst ∧
    inf_set_tids_subset tids t
    ⇒
    inf_set_tids_subst tids st'.subst) ∧
  (!l ienv sas ts st st'.
    infer_shapes l ienv sas ts st = (M_success (), st') ⇒
    prim_tids T tids ∧ inf_set_tids_ienv tids ienv ∧
    inf_set_tids_subst tids st.subst ∧ t_wfs st.subst ∧
    EVERY (inf_set_tids_subset tids) ts
    ⇒
    inf_set_tids_subst tids st'.subst) -/
theorem infer_shape_inf_set_tids :
    ∀ tids, (∀ l ienv sa t st st', infer.infer_shape l ienv sa t st = (ml_monadBase.M_success (), st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids ienv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst ∧ inferProps.inf_set_tids_subset tids t
    → inferProps.inf_set_tids_subst tids st'.subst)
    ∧ (∀ l ienv sas ts st st', infer.infer_shapes l ienv sas ts st = (ml_monadBase.M_success (), st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids ienv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst
    ∧ HOL.EVERY (inferProps.inf_set_tids_subset tids) ts → inferProps.inf_set_tids_subst tids st'.subst) := by
  intro tids
  have H (l ie) (hp : prim_tids True tids) (hi : inf_set_tids_ienv tids ie) :
      (∀ sa t st u, infer_shape l ie sa t st = (.M_success (),u) → unify.t_wfs st.subst →
        inf_set_tids_subst tids st.subst → inf_set_tids_subset tids t → inf_set_tids_subst tids u.subst) ∧
      (∀ sas ts st u, infer_shapes l ie sas ts st = (.M_success (),u) → unify.t_wfs st.subst →
        inf_set_tids_subst tids st.subst → EVERY (inf_set_tids_subset tids) ts → inf_set_tids_subst tids u.subst) := by
    have prim (tc) (h : tc ∈ Tlist_num :: Tbool_num :: prim_type_nums) : tids tc := ((Aux.EVERY_iff ..).mp hp tc h).mpr trivial
    have tapp (ts tc) (h : tids tc) (hs : ∀ v ∈ ts, inf_set_tids_subset tids v) : inf_set_tids_subset tids (Infer_Tapp ts tc) := by
      simp only [inf_set_tids_subset,inf_set_tids,SUBSET,INSERT,BIGUNION,LIST_TO_SET] at ⊢
      rintro x (rfl | ⟨_,hm,hx⟩)
      · exact h
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
        exact hs _ hv _ hx
    exact Aux.M3PartB.shapeInvariant l ie (fun _ => inf_set_tids_subset tids) (fun _ => inf_set_tids_subst tids)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ p => tapp _ _ (by apply prim; cases p <;> simp [prim_type_nums,t_num_of] <;> rename_i w <;> cases w <;> simp [word_tc,prim_type_nums]) (by simp))
      (by intros; simp [inf_set_tids_subset,inf_set_tids,SUBSET,EMPTY])
      (fun _ ts h => tapp ts _ (prim _ (by simp [prim_type_nums])) ((Aux.EVERY_iff ..).mp h))
      (fun _ t h => tapp [t] _ (prim _ (by simp)) (by simpa using h))
      (fun _ _ _ _ _ hw hs ht hv hu => (t_unify_set_tids tids).1 _ _ _ hw _ ⟨hs,ht,hv,hu⟩)
      (fun _ _ _ _ _ h hw hs => by
        obtain ⟨ht,_,hu⟩ := (infer_p_inf_set_tids tids).1 _ _ _ _ _ _ _ h ⟨hp,hi,hs,hw⟩
        exact ⟨ht,hu⟩)
  constructor
  · rintro l ie sa t st u h ⟨hp,hi,hs,hw,ht⟩
    exact (H l ie hp hi).1 _ _ _ _ h hw hs ht
  · rintro l ie sas ts st u h ⟨hp,hi,hs,hw,ht⟩
    exact (H l ie hp hi).2 _ _ _ _ h hw hs ht

/- HOL4: (!l cenv p st t st'.
    (infer_e l cenv p st = (M_success t, st'))
    ⇒
    prim_tids T tids ∧ inf_set_tids_ienv tids cenv ∧ inf_set_tids_subst tids st.subst
    ∧ t_wfs st.subst
    ⇒
    inf_set_tids_subset tids t ∧
    inf_set_tids_subst tids st'.subst) ∧
  (!l cenv ps st ts st'.
    (infer_es l cenv ps st = (M_success ts, st'))
    ⇒
    prim_tids T tids ∧ inf_set_tids_ienv tids cenv ∧ inf_set_tids_subst tids st.subst
    ∧ t_wfs st.subst
    ⇒
    EVERY (inf_set_tids_subset tids) ts ∧
    inf_set_tids_subst tids st'.subst) ∧
  (!l cenv ps t1 t2 st st'.
    (infer_pes l cenv ps t1 t2 st = (M_success (), st'))
    ⇒
    prim_tids T tids ∧ inf_set_tids_ienv tids cenv ∧ inf_set_tids_subst tids st.subst
    ∧ inf_set_tids_subset tids t1
    ∧ inf_set_tids_subset tids t2
    ∧ t_wfs st.subst
    ⇒
    inf_set_tids_subst tids st'.subst) ∧
  (!l cenv funs st ts st'.
    (infer_funs l cenv funs st = (M_success ts, st'))
    ⇒
    prim_tids T tids ∧ inf_set_tids_ienv tids cenv ∧ inf_set_tids_subst tids st.subst
    ∧ t_wfs st.subst
    ⇒
    EVERY (inf_set_tids_subset tids) ts ∧
    inf_set_tids_subst tids st'.subst) -/
set_option maxHeartbeats 2500000 in
theorem infer_e_inf_set_tids :
    ∀ tids, (∀ l cenv p st t st', infer.infer_e l cenv p st = (ml_monadBase.M_success t, st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst → inferProps.inf_set_tids_subset tids t
    ∧ inferProps.inf_set_tids_subst tids st'.subst)
    ∧ (∀ l cenv ps st ts st', infer.infer_es l cenv ps st = (ml_monadBase.M_success ts, st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst
    → HOL.EVERY (inferProps.inf_set_tids_subset tids) ts ∧ inferProps.inf_set_tids_subst tids st'.subst)
    ∧ (∀ l cenv ps t1 t2 st st', infer.infer_pes l cenv ps t1 t2 st = (ml_monadBase.M_success (), st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ inferProps.inf_set_tids_subset tids t1
    ∧ inferProps.inf_set_tids_subset tids t2 ∧ unify.t_wfs st.subst → inferProps.inf_set_tids_subst tids st'.subst)
    ∧ (∀ l cenv funs st ts st', infer.infer_funs l cenv funs st = (ml_monadBase.M_success ts, st')
    → inferProps.prim_tids True tids ∧ inferProps.inf_set_tids_ienv tids cenv
    ∧ inferProps.inf_set_tids_subst tids st.subst ∧ unify.t_wfs st.subst
    → HOL.EVERY (inferProps.inf_set_tids_subset tids) ts ∧ inferProps.inf_set_tids_subst tids st'.subst) := by
  intro tids
  let P := inf_set_tids_subset tids
  have uv n : P (Infer_Tuvar n) := by simp [P,inf_set_tids_subset,inf_set_tids,SUBSET,EMPTY]
  have app (xs tc) : P (Infer_Tapp xs tc) ↔ tids tc ∧ ∀ x ∈ xs, P x := by
    simp [P,inf_set_tids_subset,inf_set_tids,SUBSET,INSERT,BIGUNION,LIST_TO_SET]; grind
  have subst (ls t) (ht : set_tids_subset tids t) (hls : ∀ a ∈ ls, P a.2) : P (infer_type_subst ls t) := by
    intro x hx
    rcases inf_set_tids_infer_type_subst_SUBSET ls t x hx with h | ⟨_,⟨v,rfl,hm⟩,hv⟩
    · exact ht x h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact hls a ha x hv
  let E {α : Type} (ie : inf_env) (pre : Prop) (post : α → Prop)
      (act : infer_st → ml_monadBase.exc α (Option ast.locs × mlstring.mlstring) × infer_st) :=
    ∀ st t u, act st = (.M_success t,u) → inf_set_tids_ienv tids ie → unify.t_wfs st.subst →
      inf_set_tids_subst tids st.subst → pre → post t ∧ inf_set_tids_subst tids u.subst
  have H (hp : prim_tids True tids) :
      (∀ l ie e, E ie True P (infer_e l ie e)) ∧
      (∀ l ie fs, E ie True (EVERY P) (infer_funs l ie fs)) ∧
      (∀ l ie es, E ie True (EVERY P) (infer_es l ie es)) ∧
      (∀ l ie ps a b, E ie (P a ∧ P b) (fun _ => True) (infer_pes l ie ps a b)) := by
    have prim (tc) (h : tc ∈ Tlist_num :: Tbool_num :: prim_type_nums) : tids tc := ((Aux.EVERY_iff ..).mp hp tc h).mpr trivial
    have db (vs t) (ht : P t) (hvs : ∀ v ∈ vs, P v) : P (infer_deBruijn_subst vs t) := by
      intro x hx
      rcases inf_set_tids_infer_deBruijn_subst_SUBSET vs t x hx with h | ⟨_,⟨v,rfl,hm⟩,hv⟩
      · exact ht _ h
      · exact hvs _ hm _ hv
    have bindok (ie : inf_env) (x t) (ht : P t) (hi : inf_set_tids_ienv tids ie) :
        inf_set_tids_ienv tids {ie with inf_v := nsBind x (0,t) ie.inf_v} :=
      ⟨hi.1,hi.2.1,namespaceProps.nsAll_nsBind _ _ _ _ ⟨ht,hi.2.2⟩⟩
    have add (s a b z) (hu : unify.t_unify s a b = some z) (hw : unify.t_wfs s) (hs : inf_set_tids_subst tids s) (ha : P a) (hb : P b) :=
      (t_unify_set_tids tids).1 _ _ _ hw _ ⟨hs,ha,hb,hu⟩
    have addList (s xs ys z) (hu : pure_add_constraints s (ZIP (xs,ys)) z) (hw : unify.t_wfs s)
        (hs : inf_set_tids_subst tids s) (ha : EVERY P xs) (hb : EVERY P ys) : inf_set_tids_subst tids z := by
      refine pure_add_constraints_set_tids tids s (ZIP (xs,ys)) z ⟨hw,?_,?_,hs,hu⟩
      all_goals apply (Aux.EVERY_iff ..).mpr
      all_goals rintro t ht
      all_goals obtain ⟨a,hm,rfl⟩ := List.mem_map.mp ht
      all_goals rw [Aux.ZIP_eq] at hm
      · exact (Aux.EVERY_iff ..).mp ha _ (List.of_mem_zip hm).1
      · exact (Aux.EVERY_iff ..).mp hb _ (List.of_mem_zip hm).2
    have wf := infer_e_wfs.1
    have wfs := infer_e_wfs.2.1
    have wff := infer_e_wfs.2.2.2
    have prims : tids Texn_num ∧ tids Tbool_num ∧ tids Tint_num ∧ tids Tchar_num ∧ tids Tstring_num ∧ tids Tword8_num ∧ tids Tword64_num ∧ tids Tdouble_num ∧ tids Tfn_num ∧ tids Ttup_num := by
      repeat' apply And.intro
      all_goals apply prim <;> simp [prim_type_nums]
    have simple (tc) (ht : tids tc) : P (Tem tc) := (app ..).mpr ⟨ht,by simp⟩
    have func (a b) (ha : P a) (hb : P b) : P (Infer_Tapp [a,b] Tfn_num) :=
      (app ..).mpr ⟨prim _ (by simp [prim_type_nums]),by simp [ha,hb]⟩
    have tuple (xs) (h : EVERY P xs) : P (Infer_Tapp xs Ttup_num) :=
      (app ..).mpr ⟨prim _ (by simp [prim_type_nums]),(Aux.EVERY_iff ..).mp h⟩
    have nil : EVERY P [] := trivial
    have cons (t ts) (h : P t) (ht : EVERY P ts) : EVERY P (t :: ts) := ⟨h,ht⟩
    apply infer_e.mutual_induct
    all_goals intros
    all_goals simp only [E] at *
    all_goals intro st t u h ok hw hs hpre
    all_goals first | rw [infer_e] at h | rw [infer_es] at h | rw [infer_funs] at h | rw [infer_pes] at h
    all_goals try simp only [*,Bool.false_eq_true,if_true,if_false,infer.instMonadAction,bind,pure,
      st_ex_bind_success,st_ex_return_success,lookup_st_ex_success,fresh_uvar_success,n_fresh_uvar_success,
      add_constraint_success,add_constraints_success,check_dups_success,guard_success,type_name_check_subst_success.1,
      failwith_success,Prod.exists] at h
    case case10 =>
      obtain ⟨k,v,_,⟨hl,rfl⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := h
      exact ⟨db _ _ (ok.2.2 _ _ hl) (by simp [MAP,uv]),hs⟩
    case case12 =>
      rename_i ih
      obtain ⟨vs,tys,tc,_,⟨hl,rfl⟩,args,m,hr,_,_,⟨rfl,rfl⟩,_,_,⟨_,_,rfl⟩,_,z,⟨_,_,hn,_,hcs⟩,rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := ih _ _ _ hr ok hw hs trivial
      obtain ⟨ptys,ptc⟩ := ok.2.1 _ _ hl
      have wm := wfs _ _ _ _ _ _ ⟨hr,hw⟩
      refine ⟨(app ..).mpr ⟨ptc,by simp [MAP,uv]⟩, addList _ _ _ _ hcs wm sm pa ?_⟩
      apply (Aux.EVERY_iff ..).mpr
      rintro v hv
      obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hv
      apply subst _ _ _ _
      · simpa [set_tids_subset,inf_set_tids_subset,inf_set_tids_unconvert] using (Aux.EVERY_iff ..).mp ptys w hm
      · intro a ha
        rw [Aux.ZIP_eq] at ha
        obtain ⟨x,_,hx⟩ := List.mem_map.mp (List.of_mem_zip ha).2
        rw [← hx]
        exact uv _
    case case14 =>
      rename_i ih
      obtain ⟨ts,m,hr,hop⟩ := h
      obtain ⟨ht,sm⟩ := ih _ _ _ hr ok hw hs trivial
      exact constrain_op_set_tids _ _ _ _ _ _ _ ⟨hop,ht,sm,wfs _ _ _ _ _ _ ⟨hr,hw⟩,hp⟩
    case case19 =>
      rename_i l ie name a b i1 i2
      obtain ⟨v,m,ha,hb⟩ := h
      obtain ⟨pv,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      apply i2 _ _ _ _ hb _ (wf _ _ _ _ _ _ ⟨ha,hw⟩) sm trivial
      cases name <;> simp [nsOptBind] <;> first | exact ok | exact bindok _ _ _ pv ok
    case case20 =>
      rename_i l ie fs b ihf ihe
      obtain ⟨_,st₀,⟨rfl,_⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨_,_,hn,_,hc⟩,hb⟩ := h
      let vars := MAP (fun i => Infer_Tuvar (st₀.next_uvar + i)) (COUNT_LIST fs.length)
      have newok : inf_set_tids_ienv tids {ie with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f,x,e) v => (f,0,v)) fs vars)) ie.inf_v} := by
        refine ⟨ok.1,ok.2.1,namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,ok.2.2⟩⟩
        apply Aux.M3PartB.map2Every
        rintro ⟨f,x,e⟩ _ v hv
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
        exact uv _
      obtain ⟨ht,sm⟩ := ihf _ _ _ _ hf newok hw hs trivial
      have wm := wff _ _ _ _ _ _ ⟨hf,hw⟩
      apply ihe _ _ _ _ hb newok (pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩)
        (addList _ _ _ _ hc wm sm _ ht) trivial
      apply (Aux.EVERY_iff ..).mpr
      simp [MAP,uv]
    case case21 =>
      rename_i ih
      obtain ⟨v,m,hr,ty,_,⟨rfl,rfl,hfv,hn⟩,_,_,⟨_,z,hz,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := ih _ _ _ hr ok hw hs trivial
      refine ⟨pv,add _ _ _ _ hz (wf _ _ _ _ _ _ ⟨hr,hw⟩) sm pv ?_⟩
      apply subst _ _ (set_tids_subset_type_name_subst _ _ _ ⟨hp,?_⟩) (by simp)
      intro x ⟨vs,t⟩ hl
      simpa [inf_set_tids_subset,inf_set_tids_unconvert,set_tids_subset] using ok.1 x (vs,t) hl
    case case23 =>
      rename_i l ie path e ih
      obtain ⟨op,m,ho,he⟩ := h
      cases hopt : open_ienv path ie <;> simp [infer_open,hopt,failwith_success,st_ex_return_success] at ho
      obtain ⟨rfl,rfl⟩ := ho
      exact ih _ _ _ _ he (inf_set_tids_ienv_extend_dec_ienv _ _ _ ⟨inf_set_tids_ienv_open_ienv _ _ _ _ ⟨ok,hopt⟩,ok⟩) hw hs trivial
    case case24 =>
      rename_i ih
      obtain ⟨v,m,hr,_,z,hshape,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := ih _ _ _ hr ok hw hs trivial
      exact ⟨pv,(infer_shape_inf_set_tids tids).1 _ _ _ _ _ _ hshape ⟨hp,ok,sm,wf _ _ _ _ _ _ ⟨hr,hw⟩,pv⟩⟩
    case case26 =>
      rename_i l ie p e ps a b ihe ihp
      obtain ⟨v,bs,_,hp',_,m,⟨rfl,_⟩,_,_,⟨_,s₁,h₁,rfl⟩,v',z,he,_,_,⟨_,s₂,h₂,rfl⟩,hr⟩ := h
      obtain ⟨cv,cbs,sm⟩ := (infer_p_inf_set_tids tids).1 _ _ _ _ _ _ _ hp' ⟨hp,ok,hs,hw⟩
      have wm := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨hw,hp'⟩
      have oe : inf_set_tids_ienv tids {ie with inf_v := nsAppend (alist_to_ns (bs.map (fun x => (x.1,0,x.2)))) ie.inf_v} := by
        refine ⟨ok.1,ok.2.1,namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,ok.2.2⟩⟩
        apply (Aux.EVERY_iff ..).mpr
        intro q hq
        obtain ⟨⟨x,t⟩,hm,rfl⟩ := List.mem_map.mp hq
        exact (Aux.EVERY_iff ..).mp cbs (x,t) hm
      have w₁ := unify.t_unify_wfs _ _ _ _ ⟨wm,h₁⟩
      obtain ⟨cv',sz⟩ := ihe _ _ _ _ he oe w₁ (add _ _ _ _ h₁ wm sm hpre.1 cv) trivial
      have wz := wf _ _ _ _ _ _ ⟨he,w₁⟩
      exact ihp _ _ _ hr ok (unify.t_unify_wfs _ _ _ _ ⟨wz,h₂⟩) (add _ _ _ _ h₂ wz sz hpre.2 cv') hpre
    case case1 =>
      rename_i ih
      obtain ⟨a,m,ha,_,_,⟨_,s,hu,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := ih _ _ _ ha ok hw hs trivial
      exact ⟨uv _,add _ _ _ _ hu (wf _ _ _ _ _ _ ⟨ha,hw⟩) sm pa (simple _ prims.1)⟩
    case case3 =>
      rename_i i1 i2
      obtain ⟨a,m,ha,_,z,hp',rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      exact ⟨pa,(i2 _ _ _ _ hp' ok (wf _ _ _ _ _ _ ⟨ha,hw⟩) sm ⟨simple _ prims.1,pa⟩).2⟩
    case case11 =>
      rename_i ih
      obtain ⟨ts,m,hr,rfl,rfl⟩ := h
      obtain ⟨pts,sm⟩ := ih _ _ _ hr ok hw hs trivial
      exact ⟨tuple _ pts,sm⟩
    case case13 =>
      rename_i ih
      obtain ⟨_,_,⟨rfl,rfl⟩,v,m,hv,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := ih _ _ _ _ hv (bindok _ _ _ (uv _) ok) hw hs trivial
      exact ⟨func _ _ (uv _) pv,sm⟩
    case case15 =>
      rename_i i1 i2
      obtain ⟨a,m,ha,b,n,hb,_,_,⟨_,s₁,h₁,rfl⟩,_,_,⟨_,s₂,h₂,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      have wm := wf _ _ _ _ _ _ ⟨ha,hw⟩
      obtain ⟨pb,sn⟩ := i2 _ _ _ hb ok wm sm trivial
      have wn := wf _ _ _ _ _ _ ⟨hb,wm⟩
      have pbool := simple _ prims.2.1
      exact ⟨pbool,add _ _ _ _ h₂ (unify.t_unify_wfs _ _ _ _ ⟨wn,h₁⟩) (add _ _ _ _ h₁ wn sn pa pbool) pb pbool⟩
    case case16 =>
      rename_i i1 i2 i3
      obtain ⟨a,m,ha,_,_,⟨_,s₁,h₁,rfl⟩,b,n,hb,c,z,hc,_,_,⟨_,s₂,h₂,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      have wm := wf _ _ _ _ _ _ ⟨ha,hw⟩
      have w₁ := unify.t_unify_wfs _ _ _ _ ⟨wm,h₁⟩
      obtain ⟨pb,sn⟩ := i2 _ _ _ hb ok w₁ (add _ _ _ _ h₁ wm sm pa (simple _ prims.2.1)) trivial
      have wn := wf _ _ _ _ _ _ ⟨hb,w₁⟩
      obtain ⟨pc,sz⟩ := i3 _ _ _ hc ok wn sn trivial
      exact ⟨pb,add _ _ _ _ h₂ (wf _ _ _ _ _ _ ⟨hc,wn⟩) sz pb pc⟩
    case case18 =>
      rename_i i1 i2
      obtain ⟨a,m,ha,_,_,⟨rfl,rfl⟩,_,z,hp',rfl,rfl⟩ := h
      obtain ⟨pa,sm⟩ := i1 _ _ _ ha ok hw hs trivial
      have wm := wf _ _ _ _ _ _ ⟨ha,hw⟩
      exact ⟨uv _,(i2 _ _ _ _ _ hp' ok wm sm ⟨pa,uv _⟩).2⟩
    case case28 =>
      rename_i i1 i2
      obtain ⟨v,m,hv,vs,z,hvs,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := i1 _ _ _ hv ok hw hs trivial
      obtain ⟨pvs,sz⟩ := i2 _ _ _ hvs ok (wf _ _ _ _ _ _ ⟨hv,hw⟩) sm trivial
      exact ⟨cons _ _ pv pvs,sz⟩
    case case30 =>
      rename_i i1 i2
      obtain ⟨_,_,⟨rfl,rfl⟩,v,m,hv,vs,z,hvs,rfl,rfl⟩ := h
      obtain ⟨pv,sm⟩ := i1 _ _ _ _ hv (bindok _ _ _ (uv _) ok) hw hs trivial
      obtain ⟨pvs,sz⟩ := i2 _ _ _ hvs ok (wf _ _ _ _ _ _ ⟨hv,hw⟩) sm trivial
      exact ⟨cons _ _ (func _ _ (uv _) pv) pvs,sz⟩
    all_goals grind (gen := 7) [unify.t_unify_wfs]
  refine ⟨?_,?_,?_,?_⟩
  · rintro l ie e st t u h ⟨hp,hi,hs,hw⟩
    exact (H hp).1 _ _ _ _ _ _ h hi hw hs trivial
  · rintro l ie es st ts u h ⟨hp,hi,hs,hw⟩
    exact (H hp).2.2.1 _ _ _ _ _ _ h hi hw hs trivial
  · rintro l ie ps a b st u h ⟨hp,hi,hs,ha,hb,hw⟩
    exact ((H hp).2.2.2 _ _ _ _ _ _ _ _ h hi hw hs ⟨ha,hb⟩).2
  · rintro l ie fs st ts u h ⟨hp,hi,hs,hw⟩
    exact (H hp).2.1 _ _ _ _ _ _ h hi hw hs trivial

/- HOL4: (∀a b c d e f g. generalise a b c d = (e,f,g) ⇒
                    inf_set_tids g = inf_set_tids d) ∧
   (∀a b c d e f g. generalise_list a b c d = (e,f,g) ⇒
                    EVERY2 (inv_image $= inf_set_tids) d g) -/
theorem generalise_inf_set_tids :
    (∀ a b c d e f g, infer.generalise a b c d = (e, f, g) → inferProps.inf_set_tids g = inferProps.inf_set_tids d)
    ∧ (∀ a b c d e f g, infer.generalise_list a b c d = (e, f, g)
    → HOL.LIST_REL (HOL.inv_image Eq inferProps.inf_set_tids) d g) := by
  have H (m) :
      (∀ n s t k u v, generalise m n s t = (k,u,v) → inf_set_tids v = inf_set_tids t) ∧
      (∀ n s ts k u vs, generalise_list m n s ts = (k,u,vs) → vs.map inf_set_tids = ts.map inf_set_tids) := by
    apply generalise.mutual_induct
      m (fun n s t => ∀ k u v, generalise m n s t = (k,u,v) → inf_set_tids v = inf_set_tids t)
        (fun n s ts => ∀ k u vs, generalise_list m n s ts = (k,u,vs) → vs.map inf_set_tids = ts.map inf_set_tids)
    all_goals intros
    all_goals rename_i h
    all_goals first | rw [generalise] at h | rw [generalise_list] at h
    all_goals simp_all only [if_true, if_false, Prod.mk.injEq]
    all_goals obtain ⟨rfl,rfl,rfl⟩ := h
    all_goals simp_all [inf_set_tids,MAP]
  refine ⟨fun m => (H m).1,?_⟩
  intro m n s ts k u vs h
  have he := (H m).2 n s ts k u vs h
  clear h
  induction ts generalizing vs with
  | nil => cases vs <;> simp_all [LIST_REL]
  | cons t ts ih => cases vs <;> simp_all [LIST_REL,inv_image]

/- HOL4: start_type_id ≤ n ⇒ prim_tids T (count n) -/
theorem start_type_id_prim_tids_count :
    ∀ n, infer.start_type_id ≤ n → inferProps.prim_tids True (HOL.count n) := by
  intro n hn
  change 15 ≤ n at hn
  simp [prim_tids, prim_type_nums, EVERY, count, Tarray_num, Tchar_num, Texn_num, Tfn_num, Tint_num, Tref_num, Tstring_num, Ttup_num, Tvector_num, Tword64_num, Tword8_num, Tword8array_num, Tdouble_num, Tlist_num, Tbool_num]
  omega

/- HOL4: inf_set_tids_subst tids FEMPTY -/
theorem inf_set_tids_subst_FEMPTY {α : Type} :
    ∀ tids, inferProps.inf_set_tids_subst tids (HOL.FEMPTY : HOL.fmap α infer_t.infer_t) := by
  intro tids t h
  obtain ⟨x, hx, _⟩ := h
  simp [FDOM, FEMPTY] at hx

/- HOL4: ∀tenvT tds ids.
     LENGTH tds = LENGTH ids ⇒
     build_ctor_tenv tenvT tds ids =
       FOLDR (combin$C nsAppend) (alist_to_ns [])
       (MAP (alist_to_ns o REVERSE)
          (MAP2 (λ(tvs,tn,ctors) id. (MAP (λ(cn,ts). (cn,tvs,MAP (type_name_subst tenvT) ts,id)) ctors))
              tds ids)) -/
theorem build_ctor_tenv_FOLDR {α β γ δ ε : Type} :
    ∀ tenvT tds ids, HOL.LENGTH tds = HOL.LENGTH ids
    → (@typeSystem.build_ctor_tenv α β γ δ ε) tenvT tds ids = HOL.FOLDR (HOL.C «namespace».nsAppend) («namespace».alist_to_ns []) (HOL.MAP («namespace».alist_to_ns ∘ HOL.REVERSE) (HOL.MAP2 (fun (tvs, tn, ctors) id => HOL.MAP (fun (cn, ts) => (cn, tvs, HOL.MAP (typeSystem.type_name_subst tenvT) ts, id)) ctors) tds ids)) := by
  intro tenv ds
  induction ds with
  | nil => intro ids h; cases ids <;> simp_all [build_ctor_tenv, LENGTH, MAP2, FOLDR, MAP]
  | cons d ds ih =>
    rcases d with ⟨vs,n,cs⟩
    intro ids h
    cases ids with
    | nil => simp [LENGTH] at h
    | cons i ids =>
      simp only [LENGTH, List.length_cons, Nat.add_right_cancel_iff] at h
      simp [build_ctor_tenv, ih _ h, MAP2, MAP, FOLDR, C]

/- HOL4: ∀tenvT tds ids.
     LENGTH tds = LENGTH ids ⇒
     build_ctor_tenv tenvT tds ids =
       FOLDL nsAppend (alist_to_ns [])
       (REVERSE
       (MAP (alist_to_ns o REVERSE)
          (MAP2 (λ(tvs,tn,ctors) id. (MAP (λ(cn,ts). (cn,tvs,MAP (type_name_subst tenvT) ts,id)) ctors))
              tds ids))) -/
theorem build_ctor_tenv_FOLDL {α β γ δ ε : Type} :
    ∀ tenvT tds ids, HOL.LENGTH tds = HOL.LENGTH ids
    → (@typeSystem.build_ctor_tenv α β γ δ ε) tenvT tds ids = HOL.FOLDL «namespace».nsAppend («namespace».alist_to_ns []) (HOL.REVERSE (HOL.MAP («namespace».alist_to_ns ∘ HOL.REVERSE) (HOL.MAP2 (fun (tvs, tn, ctors) id => HOL.MAP (fun (cn, ts) => (cn, tvs, HOL.MAP (typeSystem.type_name_subst tenvT) ts, id)) ctors) tds ids))) := by
  intro env ds ids h
  rw [build_ctor_tenv_FOLDR _ _ _ h]
  simp [FOLDL, List.foldl_reverse, FOLDR, C, REVERSE]
  rfl

/- HOL4: ∀ls ns. nsMap f (FOLDL nsAppend ns ls) =
   FOLDL nsAppend (nsMap f ns) (MAP (nsMap f) ls) -/
theorem nsMap_FOLDL_nsAppend {α β γ δ : Type} :
    ∀ (f : γ
    → δ), ∀ ls (ns : «namespace».«namespace» α β γ), «namespace».nsMap f (HOL.FOLDL «namespace».nsAppend ns ls) = HOL.FOLDL «namespace».nsAppend («namespace».nsMap f ns) (HOL.MAP («namespace».nsMap f) ls) := by
  intro f ls
  induction ls with
  | nil => intro ns; rfl
  | cons x xs ih => intro ns; simpa [FOLDL, MAP, namespaceProps.nsMap_nsAppend] using ih (nsAppend ns x)

/- HOL4: ∀ls ns.
   nsAll P ns ∧ EVERY (nsAll P) ls
   ⇒ nsAll P (FOLDL nsAppend ns ls) -/
theorem nsAll_FOLDL_nsAppend {α β γ : Type} :
    ∀ P, ∀ ls (ns : «namespace».«namespace» α β γ), «namespace».nsAll P ns ∧ HOL.EVERY («namespace».nsAll P) ls
    → «namespace».nsAll P (HOL.FOLDL «namespace».nsAppend ns ls) := by
  intro P ls
  induction ls with
  | nil => exact fun _ h => h.1
  | cons x xs ih =>
    intro ns h
    exact ih _ ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨h.1, h.2.1⟩, h.2.2⟩

/- HOL4: (∀ienv d st ienv' st'.
     infer_d ienv d st = (M_success ienv', st') ∧
     start_type_id ≤ st.next_id ∧
     inf_set_tids_ienv (count st.next_id) ienv
     ⇒
     inf_set_tids_ienv (count st'.next_id) ienv') ∧
  (∀ienv ds st ienv' st'.
     infer_ds ienv ds st = (M_success ienv', st') ∧
     start_type_id ≤ st.next_id ∧
     inf_set_tids_ienv (count st.next_id) ienv
     ⇒
     inf_set_tids_ienv (count st'.next_id) ienv') -/
set_option maxHeartbeats 1800000 in
theorem infer_d_inf_set_tids :
    (∀ ienv d st ienv' st', infer.infer_d ienv d st = (ml_monadBase.M_success ienv', st')
    ∧ infer.start_type_id ≤ st.next_id ∧ inferProps.inf_set_tids_ienv (HOL.count st.next_id) ienv
    → inferProps.inf_set_tids_ienv (HOL.count st'.next_id) ienv')
    ∧ (∀ ienv ds st ienv' st', infer.infer_ds ienv ds st = (ml_monadBase.M_success ienv', st')
    ∧ infer.start_type_id ≤ st.next_id ∧ inferProps.inf_set_tids_ienv (HOL.count st.next_id) ienv
    → inferProps.inf_set_tids_ienv (HOL.count st'.next_id) ienv') := by
  let P := fun n => inf_set_tids_subset (count n)
  let Env := fun n => inf_set_tids_ienv (count n)
  have more {n m e} (le : n ≤ m) (ok : Env n e) : Env m e := by
    have grow (t) (h : P n t) : P m t := fun _ hx => Nat.lt_of_lt_of_le (h _ hx) le
    refine ⟨fun x ⟨vs,t⟩ hl => grow _ (ok.1 _ _ hl),?_,fun x ⟨k,v⟩ hl => grow _ (ok.2.2 _ _ hl)⟩
    rintro x ⟨vs,ts,id⟩ hl
    obtain ⟨ht,hi⟩ := ok.2.1 _ _ hl
    exact ⟨(Aux.EVERY_iff ..).mpr (fun t hm => grow _ ((Aux.EVERY_iff ..).mp ht _ hm)),Nat.lt_of_lt_of_le hi le⟩
  have uv n i : P n (Infer_Tuvar i) := by simp [P,inf_set_tids_subset,inf_set_tids,SUBSET,EMPTY]
  have general {s xs n k out b} (h : generalise_list 0 0 FEMPTY (MAP (unify.t_walkstar s) xs) = (k,b,out))
      (ws : unify.t_wfs s) (hs : inf_set_tids_subst (count n) s) (hx : EVERY (P n) xs) : EVERY (P n) out := by
    have hr := generalise_inf_set_tids.2 _ _ _ _ _ _ _ h
    have trans (xs ys) (h : LIST_REL (inv_image Eq inf_set_tids) xs ys) (hx : EVERY (P n) xs) : EVERY (P n) ys := by
      induction xs generalizing ys with
      | nil => cases ys <;> simp_all [LIST_REL,EVERY]
      | cons t ts ih =>
        cases ys with
        | nil => trivial
        | cons v vs =>
          have eq : inf_set_tids t = inf_set_tids v := h.1
          refine ⟨?_,ih vs h.2 hx.2⟩
          simpa only [P,inf_set_tids_subset,← eq] using hx.1
    apply trans _ _ hr
    apply (Aux.EVERY_iff ..).mpr
    rintro t ht
    obtain ⟨x,hm,rfl⟩ := List.mem_map.mp ht
    exact t_walkstar_set_tids _ _ _ _ ⟨ws,hs,(Aux.EVERY_iff ..).mp hx x hm,rfl⟩
  have tname {n env} (hn : start_type_id ≤ n)
      (ok : nsAll (fun _ (p : List ast.tvarN × typeSystem.t) => P n (unconvert_t p.2)) env) (at' : ast.ast_t) :
      P n (unconvert_t (type_name_subst env at')) := by
    simp only [P,inf_set_tids_subset,inf_set_tids_unconvert] at *
    exact set_tids_subset_type_name_subst _ _ _ ⟨start_type_id_prim_tids_count _ hn,ok⟩
  have ctors (n env ds ids) (hn : start_type_id ≤ n)
      (ok : nsAll (fun _ (p : List ast.tvarN × typeSystem.t) => P n (unconvert_t p.2)) env)
      (hi : ∀ i ∈ ids, i < n) :
      nsAll (fun (_ : «namespace».id ast.modN ast.conN) (p : List ast.tvarN × List typeSystem.t × Nat) =>
        EVERY (fun t => P n (unconvert_t t)) p.2.1 ∧ count n p.2.2)
        (build_ctor_tenv env (ds : ast.type_def) ids) := by
    induction ds generalizing ids with
    | nil => cases ids <;> exact namespaceProps.nsAll_alist_to_ns _ _ trivial
    | cons d ds ih =>
      rcases d with ⟨vs,tn,cs⟩
      cases ids with
      | nil => exact namespaceProps.nsAll_alist_to_ns _ _ trivial
      | cons i ids =>
        apply namespaceProps.nsAll_nsAppend
        refine ⟨ih _ (fun _ h => hi _ (List.mem_cons_of_mem _ h)),namespaceProps.nsAll_alist_to_ns _ _ ?_⟩
        apply (Aux.EVERY_iff ..).mpr
        intro q hq
        simp only [REVERSE,MAP,List.mem_reverse,List.mem_map] at hq
        obtain ⟨⟨c,ats⟩,_,rfl⟩ := hq
        refine ⟨(Aux.EVERY_iff ..).mpr ?_,hi i (by simp)⟩
        intro t ht
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
        exact tname hn ok _
  apply infer.infer_d.mutual_induct
    (fun ie d => ∀ st v u, infer_d ie d st = (.M_success v,u) ∧ start_type_id ≤ st.next_id ∧ Env st.next_id ie → Env u.next_id v)
    (fun ie ds => ∀ st v u, infer_ds ie ds st = (.M_success v,u) ∧ start_type_id ≤ st.next_id ∧ Env st.next_id ie → Env u.next_id v)
  all_goals intros
  all_goals rename_i hh
  all_goals obtain ⟨h,hn,ok⟩ := hh
  all_goals first | rw [infer_d] at h | rw [infer_ds] at h
  all_goals try simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,failwith_success,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and] at h
  case case1 =>
    rename_i ie loc p e st v u
    obtain ⟨_,_,rfl,_,_,⟨rfl,rfl⟩,a,m,he,b,bs,_,hp,_,n,⟨rfl,_⟩,_,_,⟨s,hu,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨_,rfl⟩,rfl,rfl⟩ := h
    let I := count st.next_id
    have pi := start_type_id_prim_tids_count _ hn
    have wi := (init_infer_state_wfs st).1
    obtain ⟨ca,sm⟩ := (infer_e_inf_set_tids I).1 _ _ _ _ _ _ he ⟨pi,ok,inf_set_tids_subst_FEMPTY _,wi⟩
    have wm := infer_e_wfs.1 _ _ _ _ _ _ ⟨he,wi⟩
    obtain ⟨cb,cbs,sn⟩ := (infer_p_inf_set_tids I).1 _ _ _ _ _ _ _ hp ⟨pi,ok,sm,wm⟩
    have wn := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨wm,hp⟩
    have hs := (t_unify_set_tids I).1 _ _ _ wn _ ⟨sn,ca,cb,hu⟩
    have id₁ := infer_e_next_id_const.1 _ _ _ _ _ _ he
    change st.next_id = m.next_id at id₁
    have id₂ := infer_p_next_id_const.1 _ _ _ _ _ _ _ hp
    change Env n.next_id _
    rw [← id₂,← id₁]
    let ts := bs.map Prod.snd
    let g := generalise_list 0 0 FEMPTY (ts.map (unify.t_walkstar s))
    have hg : generalise_list 0 0 FEMPTY (MAP (unify.t_walkstar s) ts) = (g.1,g.2.1,g.2.2) := rfl
    have cts : EVERY (P st.next_id) ts := by
      apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨⟨x,t⟩,hm,rfl⟩ := List.mem_map.mp ht
      exact (Aux.EVERY_iff ..).mp cbs (x,t) hm
    have cg := general hg (unify.t_unify_wfs _ _ _ _ ⟨wn,hu⟩) hs cts
    refine ⟨namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_alist_to_ns _ _ ?_⟩
    apply (Aux.EVERY_iff ..).mpr
    rintro ⟨x,k,t⟩ ht
    rw [Aux.ZIP_eq] at ht
    obtain ⟨v,hv,heq⟩ := List.mem_map.mp (List.of_mem_zip ht).2
    cases heq
    exact (Aux.EVERY_iff ..).mp cg _ hv
  case case2 =>
    rename_i ie loc fs st v u
    obtain ⟨_,st,⟨rfl,_⟩,_,_,rfl,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨_,_,hid,hc⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := h
    simp only [init_infer_state,Nat.zero_add] at hf hc ⊢
    let xs := MAP Infer_Tuvar (COUNT_LIST fs.length)
    have cvs : EVERY (P st.next_id) xs := (Aux.EVERY_iff ..).mpr (by simp [xs,MAP,uv])
    have okf : Env st.next_id {ie with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f,x,e) t => (f,0,t)) fs xs)) ie.inf_v} := by
      refine ⟨ok.1,ok.2.1,namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,ok.2.2⟩⟩
      apply Aux.M3PartB.map2Every
      rintro ⟨f,x,e⟩ _ t ht
      exact (Aux.EVERY_iff ..).mp cvs t ht
    have hp := start_type_id_prim_tids_count _ hn
    obtain ⟨ct,sm⟩ := (infer_e_inf_set_tids (count st.next_id)).2.2.2 _ _ _ _ _ _ hf ⟨hp,okf,inf_set_tids_subst_FEMPTY _,Aux.M3PartB.emptyWfs⟩
    have wm := infer_e_wfs.2.2.2 _ _ _ _ _ _ ⟨hf,Aux.M3PartB.emptyWfs⟩
    have sz := pure_add_constraints_set_tids _ _ _ _ ⟨wm,by
      apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ht
      rw [Aux.ZIP_eq] at hm
      exact (Aux.EVERY_iff ..).mp cvs _ (List.of_mem_zip hm).1,by
      apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ht
      rw [Aux.ZIP_eq] at hm
      exact (Aux.EVERY_iff ..).mp ct _ (List.of_mem_zip hm).2,sm,hc⟩
    have id₁ := infer_e_next_id_const.2.2.2 _ _ _ _ _ _ hf
    change st.next_id = m.next_id at id₁
    rw [← hid,← id₁]
    let g := generalise_list 0 0 FEMPTY (MAP (unify.t_walkstar z.subst) xs)
    have hg : generalise_list 0 0 FEMPTY (MAP (unify.t_walkstar z.subst) xs) = (g.1,g.2.1,g.2.2) := rfl
    have cg := general hg (pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩) sz cvs
    refine ⟨namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_alist_to_ns _ _ ?_⟩
    apply Aux.M3PartB.map2Every
    rintro ⟨f,x,e⟩ _ t ht
    exact (Aux.EVERY_iff ..).mp cg t ht
  case case3 =>
    rename_i ie loc ds st v u
    obtain ⟨ids,_,⟨rfl,rfl⟩,_,_,⟨rfl,_⟩,rfl,rfl⟩ := h
    let ids := GENLIST (fun x => st.next_id + x) ds.length
    let n := st.next_id + ds.length
    have le : st.next_id ≤ n := Nat.le_add_right .. 
    have hi (i) (h : i ∈ ids) : i < n := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (by simpa only [ids,Aux.GENLIST_eq] using h)
      exact Nat.add_lt_add_left (List.mem_range.mp hj) _
    let newT := alist_to_ns (m := ast.modN) (MAP2 (fun (vs,tn,_) i => (tn,vs,Tapp (vs.map Tvar) i)) ds ids)
    have ht : nsAll (fun _ (p : List ast.tvarN × typeSystem.t) => P n (unconvert_t p.2)) newT := by
      apply namespaceProps.nsAll_alist_to_ns
      apply Aux.M3PartB.map2Every
      rintro ⟨vs,tn,cs⟩ _ i hm
      have := hi i hm
      simp [P,inf_set_tids_subset,inf_set_tids_unconvert,set_tids,SUBSET,EMPTY,INSERT,BIGUNION,LIST_TO_SET,count,Function.comp_def, *]
    exact ⟨ht,ctors _ _ _ _ (Nat.le_trans hn le) (namespaceProps.nsAll_nsAppend _ _ _ ⟨ht,(more le ok).1⟩) hi,namespaceProps.nsAll_nsEmpty _⟩
  case case4 =>
    obtain ⟨_,_,⟨rfl,_⟩,_,_,⟨rfl,rfl,_,_⟩,rfl,rfl⟩ := h
    exact ⟨(namespaceProps.nsAll_nsSing ..).mpr (tname hn ok.1 _),namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _⟩
  case case5 =>
    obtain ⟨_,_,⟨rfl,rfl,_,_⟩,rfl,rfl⟩ := h
    refine ⟨namespaceProps.nsAll_nsEmpty _,(namespaceProps.nsAll_nsSing ..).mpr ⟨?_,?_⟩,namespaceProps.nsAll_nsEmpty _⟩
    · apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact tname hn ok.1 _
    · have hp := start_type_id_prim_tids_count _ hn
      exact ((Aux.EVERY_iff ..).mp hp Texn_num (by simp [prim_type_nums])).2 trivial
  case case6 =>
    rename_i ie loc path st v u
    cases ho : open_ienv path ie <;> simp [infer_open,ho,st_ex_return_success,failwith_success] at h
    obtain ⟨rfl,rfl⟩ := h
    exact inf_set_tids_ienv_open_ienv _ _ _ _ ⟨ok,ho⟩
  case case8 =>
    rename_i ih st out u
    obtain ⟨v,m,hr,rfl,rfl⟩ := h
    obtain ⟨ct,cc,cv⟩ := ih _ _ _ ⟨hr,hn,ok⟩
    exact ⟨(namespaceProps.nsAll_nsLift _ _ _).mpr ct,(namespaceProps.nsAll_nsLift _ _ _).mpr cc,(namespaceProps.nsAll_nsLift _ _ _).mpr cv⟩
  case case10 =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _,namespaceProps.nsAll_nsEmpty _⟩
  all_goals have md := infer_d_next_id_mono.1
  all_goals have ms := infer_d_next_id_mono.2
  all_goals grind [inf_set_tids_ienv_extend_dec_ienv]

/- HOL4: (∀ienv d st ienv' st'.
     infer_d ienv d st = (M_success ienv', st') ∧
     t_wfs st.subst
     ⇒
     t_wfs st'.subst) ∧
  (∀ienv ds st ienv' st'.
     infer_ds ienv ds st = (M_success ienv', st') ∧
     t_wfs st.subst
     ⇒
     t_wfs st'.subst) -/
theorem infer_d_wfs :
    (∀ ienv d st ienv' st', infer.infer_d ienv d st = (ml_monadBase.M_success ienv', st') ∧ unify.t_wfs st.subst
    → unify.t_wfs st'.subst)
    ∧ (∀ ienv ds st ienv' st', infer.infer_ds ienv ds st = (ml_monadBase.M_success ienv', st') ∧ unify.t_wfs st.subst
    → unify.t_wfs st'.subst) := by
  apply infer.infer_d.mutual_induct
    (fun ie d => ∀ st v u, infer_d ie d st = (ml_monadBase.M_success v,u) ∧ unify.t_wfs st.subst → unify.t_wfs u.subst)
    (fun ie ds => ∀ st v u, infer_ds ie ds st = (ml_monadBase.M_success v,u) ∧ unify.t_wfs st.subst → unify.t_wfs u.subst)
  all_goals intros
  all_goals rename_i hh
  all_goals obtain ⟨h,hw⟩ := hh
  all_goals first | rw [infer_d] at h | rw [infer_ds] at h
  all_goals try simp only [infer.instMonadAction, bind, pure, st_ex_bind_success, st_ex_return_success,
    init_state, get_next_uvar_success, check_dups_success, add_constraint_success, add_constraints_success,
    apply_subst_list, guard_success, n_fresh_uvar_success, n_fresh_id, check_type_definition_success,
    type_name_check_subst_success.1, type_name_check_subst_success.2, failwith_success, Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq, true_and] at h
  all_goals have he := infer_e_wfs.1
  all_goals have hf := infer_e_wfs.2.2.2
  all_goals have hp := infer_p_wfs.1
  all_goals grind [Aux.M3PartB.openState, init_infer_state_wfs, pure_add_constraints_wfs, unify.t_unify_wfs]

end inferProps
