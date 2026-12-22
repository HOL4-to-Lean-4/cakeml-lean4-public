import CakeML.Compiler.Inference.InferProps

noncomputable section
open Classical

namespace envRel
open HOL ast infer infer_t inferProps typeSystem typeSoundInvariants unify «namespace»

/- HOL4: convert_t (Infer_Tvar_db n) = Tvar_db n ∧
  convert_t (Infer_Tapp ts tc) = Tapp (MAP convert_t ts) tc -/
opaque convert_t_unspec : Nat → typeSystem.t

/- HOL4: (convert_t (Infer_Tvar_db n) = Tvar_db n) ∧
(convert_t (Infer_Tapp ts tc) = Tapp (MAP convert_t ts) tc) -/
def convert_t : infer_t → typeSystem.t
  | .Infer_Tvar_db n => .Tvar_db n
  | .Infer_Tapp ts tc => .Tapp (ts.map convert_t) tc
  | .Infer_Tuvar n => convert_t_unspec n

/- HOL4: convert_env s env = MAP (\(x,t). (x, convert_t (t_walkstar s t))) env -/
def convert_env (s : fmap Nat infer_t) (env : List (α × infer_t)) : List (α × typeSystem.t) :=
  env.map (fun (x, t) => (x, convert_t (t_walkstar s t)))

/- HOL4: tscheme_approx max_tvs s (tvs,t) (tvs',t') ⇔
    ?subst'.
      LENGTH subst' = tvs' ∧
      EVERY (check_t (max_tvs + tvs) (FDOM s)) subst' ∧
      !subst.
       LENGTH subst = tvs
       ⇒
       t_walkstar s (infer_deBruijn_subst subst t) =
       t_walkstar s (infer_deBruijn_subst (MAP (infer_deBruijn_subst subst) subst') t') -/
def tscheme_approx (max_tvs : Nat) (s : fmap Nat infer_t) (a b : Nat × infer_t) : Prop :=
  ∃ subst' : List infer_t, subst'.length = b.1 ∧ EVERY (check_t (max_tvs + a.1) (FDOM s)) subst' ∧
    ∀ subst : List infer_t, subst.length = a.1 →
      t_walkstar s (infer_deBruijn_subst subst a.2) =
      t_walkstar s (infer_deBruijn_subst (subst'.map (infer_deBruijn_subst subst)) b.2)

/- HOL4: env_rel_mods ienv tenv ⇔
    (∀path. nsLookupMod ienv.inf_v path = NONE ⇔
            nsLookupMod tenv.v path = NONE) ∧
    (∀mn id. nsLookup ienv.inf_v (Long mn id) = NONE ⇔
             nsLookup tenv.v (Long mn id) = NONE) -/
def env_rel_mods (ienv : inf_env) (tenv : type_env) : Prop :=
  (∀ path, nsLookupMod ienv.inf_v path = none ↔ nsLookupMod tenv.v path = none) ∧
  ∀ mn i, nsLookup ienv.inf_v (.Long mn i) = none ↔ nsLookup tenv.v (.Long mn i) = none

/- HOL4: env_rel_sound s ienv tenv tenvE ⇔
    ienv.inf_t = tenv.t ∧
    ienv.inf_c = tenv.c ∧
    env_rel_mods ienv tenv ∧
    !x ts.
      nsLookup ienv.inf_v x = SOME ts
      ⇒
      ?tvs' t'.
        check_freevars (tvs' + num_tvs tenvE) [] t' ∧
        lookup_var x tenvE tenv = SOME (tvs', t') ∧
        tscheme_approx (num_tvs tenvE) s ts (tvs', unconvert_t t') -/
def env_rel_sound (s : fmap Nat infer_t) (ienv : inf_env) (tenv : type_env) (tenvE : tenv_val_exp) : Prop :=
  ienv.inf_t = tenv.t ∧ ienv.inf_c = tenv.c ∧ env_rel_mods ienv tenv ∧
  ∀ x ts, nsLookup ienv.inf_v x = some ts →
    ∃ tvs' t', check_freevars (tvs' + num_tvs tenvE) [] t' ∧ lookup_var x tenvE tenv = some (tvs', t') ∧
      tscheme_approx (num_tvs tenvE) s ts (tvs', unconvert_t t')

/- HOL4: env_rel_complete s ienv tenv tenvE ⇔
    ienv.inf_t = tenv.t ∧
    ienv.inf_c = tenv.c ∧
    env_rel_mods ienv tenv ∧
    !x tvs t.
      lookup_var x tenvE tenv = SOME (tvs, t)
      ⇒
      (∃n. check_freevars n [] t) ∧
      ?tvs' t'.
        nsLookup ienv.inf_v x = SOME (tvs', t') ∧
        tscheme_approx (num_tvs tenvE) s (tvs, unconvert_t t) (tvs', t') -/
def env_rel_complete (s : fmap Nat infer_t) (ienv : inf_env) (tenv : type_env) (tenvE : tenv_val_exp) : Prop :=
  ienv.inf_t = tenv.t ∧ ienv.inf_c = tenv.c ∧ env_rel_mods ienv tenv ∧
  ∀ x tvs t, lookup_var x tenvE tenv = some (tvs, t) →
    (∃ n, check_freevars n [] t) ∧ ∃ tvs' t', nsLookup ienv.inf_v x = some (tvs', t') ∧
      tscheme_approx (num_tvs tenvE) s (tvs, unconvert_t t) (tvs', t')

/- HOL4: env_rel tenv ienv ⇔
  ienv_ok {} ienv ∧
  tenv_ok tenv ∧
  (!x. nsLookupMod ienv.inf_v x = NONE ⇔ nsLookupMod tenv.v x = NONE) ∧
  env_rel_sound FEMPTY ienv tenv Empty ∧
  env_rel_complete FEMPTY ienv tenv Empty -/
def env_rel (tenv : type_env) (ienv : inf_env) : Prop :=
  ienv_ok EMPTY ienv ∧ tenv_ok tenv ∧
  (∀ x, nsLookupMod ienv.inf_v x = none ↔ nsLookupMod tenv.v x = none) ∧
  env_rel_sound FEMPTY ienv tenv .Empty ∧ env_rel_complete FEMPTY ienv tenv .Empty

/- HOL4: ienv_to_tenv ienv =
    <| v := nsMap (\(tvs, t). (tvs, convert_t t)) ienv.inf_v;
       c := ienv.inf_c;
       t := ienv.inf_t |> -/
def ienv_to_tenv (ienv : inf_env) : type_env :=
  ⟨nsMap (fun (tvs, t) => (tvs, convert_t t)) ienv.inf_v, ienv.inf_c, ienv.inf_t⟩

/- HOL4: tenv_to_ienv tenv =
    <| inf_v := nsMap (\(tvs, t). (tvs, unconvert_t t)) tenv.v;
       inf_c := tenv.c;
       inf_t := tenv.t |> -/
def tenv_to_ienv (tenv : type_env) : inf_env :=
  ⟨nsMap (fun (tvs, t) => (tvs, unconvert_t t)) tenv.v, tenv.c, tenv.t⟩

open mlstring

set_option autoImplicit false

/- HOL4: (!tvs uvs t. check_t tvs uvs t ⇒ (uvs = {}) ⇒ check_freevars tvs [] (convert_t t)) -/
theorem check_convert_freevars :
    ∀ tvs uvs t, check_t tvs uvs t → uvs = HOL.EMPTY → check_freevars tvs [] (convert_t t) := by
  rintro n _ t hc rfl
  induction t using convert_t.induct with
  | case1 => simpa [check_freevars, convert_t, check_t] using hc
  | case2 ts tc ih =>
    rw [convert_t, check_freevars, Aux.EVERY_iff]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact ih a ha ((check_t.eq_3 .. ▸ hc) a ha)
  | case3 => simp [check_t, HOL.EMPTY] at hc

/- HOL4: !tvs (n:num set) t. check_t tvs {} t ⇒ check_freevars tvs [] (convert_t t) -/
theorem check_t_to_check_freevars :
    ∀ tvs (n : HOL.set Nat) t, check_t tvs HOL.EMPTY t → check_freevars tvs [] (convert_t t) := by
  intro n _ t h
  exact check_convert_freevars n _ t h rfl

/- HOL4: !t tvs tvs'.
  check_t tvs' {} t
  ⇒
  (convert_t (infer_deBruijn_inc tvs t) = deBruijn_inc 0 tvs (convert_t t)) -/
theorem convert_inc :
    ∀ t tvs tvs', check_t tvs' HOL.EMPTY t → convert_t (infer_deBruijn_inc tvs t) = deBruijn_inc 0 tvs (convert_t
      t) := by
  intro t n k hc
  induction t using convert_t.induct with
  | case1 => simp [infer_deBruijn_inc, convert_t, deBruijn_inc]
  | case2 ts tc ih =>
    rw [check_t] at hc
    simp only [infer_deBruijn_inc, convert_t, deBruijn_inc, MAP, List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => ih x hx (hc x hx)
  | case3 => simp [check_t, HOL.EMPTY] at hc

/- HOL4: (!t s tvs uvar n.
  t_wfs s ∧
  count (uvar + tvs) ⊆ FDOM s ∧
  (!uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  check_t tvs (FDOM s) t
  ⇒
  (convert_t
    (t_walkstar s
       (infer_deBruijn_subst
          (MAP (λn. Infer_Tuvar (uvar + n)) (COUNT_LIST tvs))
          t)) =
   deBruijn_subst 0
    (MAP (convert_t o t_walkstar s)
       (MAP (λn. Infer_Tuvar (uvar + n)) (COUNT_LIST tvs)))
    (convert_t (t_walkstar (infer_deBruijn_inc tvs o_f s) t)))) ∧
 (!ts s tvs uvar n.
  t_wfs s ∧
  count (uvar + tvs) ⊆ FDOM s ∧
  (!uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  EVERY (check_t tvs (FDOM s)) ts ⇒
  (MAP (convert_t o
       t_walkstar s o
       infer_deBruijn_subst (MAP (λn. Infer_Tuvar (uvar + n)) (COUNT_LIST tvs)))
      ts =
   MAP (deBruijn_subst 0 (MAP (convert_t o t_walkstar s) (MAP (λn. Infer_Tuvar (uvar + n)) (COUNT_LIST tvs))) o
       convert_t o
       t_walkstar (infer_deBruijn_inc tvs o_f s))
      ts)) -/
theorem db_subst_infer_subst_swap :
    (∀ t s tvs uvar n, t_wfs s ∧ HOL.SUBSET (count (uvar + tvs)) (FDOM s) ∧ (∀ uv, HOL.IN uv (FDOM s) →
      check_t n HOL.EMPTY (t_walkstar s (Infer_Tuvar uv))) ∧ check_t tvs (FDOM s) t →
      convert_t (t_walkstar s (infer_deBruijn_subst (MAP (fun n => Infer_Tuvar (uvar + n)) (COUNT_LIST tvs))
      t)) = deBruijn_subst 0 (MAP (convert_t ∘ t_walkstar s) (MAP (fun n => Infer_Tuvar (uvar + n)) (COUNT_LIST
      tvs))) (convert_t (t_walkstar (HOL.o_f (infer_deBruijn_inc tvs) s) t))) ∧
      (∀ ts s tvs uvar n, t_wfs s ∧ HOL.SUBSET (count (uvar + tvs)) (FDOM s) ∧
      (∀ uv, HOL.IN uv (FDOM s) → check_t n HOL.EMPTY (t_walkstar s (Infer_Tuvar uv))) ∧
      EVERY (check_t tvs (FDOM s)) ts → MAP (convert_t ∘ t_walkstar s ∘ infer_deBruijn_subst (MAP (fun n =>
      Infer_Tuvar (uvar + n)) (COUNT_LIST tvs))) ts = MAP (deBruijn_subst 0 (MAP (convert_t ∘ t_walkstar s)
      (MAP (fun n => Infer_Tuvar (uvar + n)) (COUNT_LIST tvs))) ∘ convert_t ∘ t_walkstar (HOL.o_f (infer_deBruijn_inc
      tvs) s)) ts) := by
  have one (t : infer_t) (s : fmap Nat infer_t) (k u n : Nat) (hw : t_wfs s)
      (hu : ∀ uv, HOL.IN uv (FDOM s) → check_t n HOL.EMPTY (t_walkstar s (Infer_Tuvar uv)))
      (hc : check_t k (FDOM s) t) :
      let vs := MAP (fun j => Infer_Tuvar (u+j)) (COUNT_LIST k)
      convert_t (t_walkstar s (infer_deBruijn_subst vs t)) =
        deBruijn_subst 0 (MAP (convert_t ∘ t_walkstar s) vs) (convert_t (t_walkstar (HOL.o_f (infer_deBruijn_inc k) s) t)) := by
    intro vs
    have hl : vs.length = k := by simp [vs,MAP,Aux.COUNT_LIST_eq]
    have hw' := inc_wfs k s hw
    induction t using convert_t.induct with
    | case1 d =>
      have hd : d < vs.length := by simpa only [hl,check_t] using hc
      rw [(t_walkstar_eqn1 _ d [] Tint_num hw').1,convert_t]
      simp [infer_deBruijn_subst,deBruijn_subst,MAP,LENGTH,hd,Aux.EL_eq d vs hd,
        Aux.EL_eq d (vs.map (convert_t ∘ t_walkstar s)) (by simpa)]
    | case2 ts tc ih =>
      rw [(infer_deBruijn_subst_alt vs 0 ts tc).2.1,(t_walkstar_eqn1 _ 0 _ _ hw).2,
        (t_walkstar_eqn1 _ 0 _ _ hw').2,convert_t,convert_t,deBruijn_subst]
      simp only [MAP,List.map_map]
      congr 1
      exact List.map_congr_left fun x hx => ih x hx ((check_t.eq_3 .. ▸ hc) x hx)
    | case3 j =>
      rw [(infer_deBruijn_subst_alt vs j [] Tint_num).2.2,walkstar_inc2 _ _ _ hw,
        convert_inc _ _ n (hu j (by simpa only [check_t,HOL.IN] using hc))]
      have cancel := typeSysProps.subst_inc_cancel.1 (convert_t (t_walkstar s (Infer_Tuvar j))) (MAP (convert_t ∘ t_walkstar s) vs) 0
      simpa only [Nat.zero_add,LENGTH,MAP,List.length_map,hl,typeSysProps.deBruijn_inc0.1] using cancel.symm
  constructor
  · rintro t s k u n ⟨hw,_,hu,hc⟩; exact one t s k u n hw hu hc
  · rintro ts s k u n ⟨hw,_,hu,hc⟩
    exact List.map_congr_left fun x hx => one x s k u n hw hu ((Aux.EVERY_iff _ _).1 hc x hx)

/- HOL4: (!t tvs' tvs. check_t tvs' {} t ⇒ (deBruijn_inc tvs' tvs (convert_t t) = convert_t t)) ∧
 (!ts tvs' tvs. EVERY (check_t tvs' {}) ts ⇒ (MAP (deBruijn_inc tvs' tvs o convert_t) ts = MAP convert_t ts)) -/
theorem inc_convert_t :
    (∀ t tvs' tvs, check_t tvs' HOL.EMPTY t → deBruijn_inc tvs' tvs (convert_t t) = convert_t t) ∧
      (∀ ts tvs' tvs, EVERY (check_t tvs' HOL.EMPTY) ts → MAP (deBruijn_inc tvs' tvs ∘ convert_t) ts = MAP
      convert_t ts) := by
  have one (t : infer_t) (k n : Nat) (hc : check_t k HOL.EMPTY t) :
      deBruijn_inc k n (convert_t t) = convert_t t := by
    induction t using convert_t.induct with
    | case1 d => rw [check_t] at hc; simp [convert_t, deBruijn_inc, hc]
    | case2 ts tc ih =>
      rw [check_t] at hc
      simp only [convert_t,deBruijn_inc, MAP, List.map_map]
      congr 1
      exact List.map_congr_left fun x hx => ih x hx (hc x hx)
    | case3 => simp [check_t, HOL.EMPTY] at hc
  refine ⟨one, ?_⟩
  intro ts k n hc
  exact List.map_congr_left fun x hx => one x k n ((Aux.EVERY_iff _ _).1 hc x hx)

/- HOL4: (!t tvs ts'.
    (LENGTH tvs = LENGTH ts') ∧
    check_freevars 0 tvs t ⇒
    convert_t (infer_type_subst (ZIP (tvs,ts')) t) =
    type_subst (alist_to_fmap (ZIP (tvs, MAP convert_t ts'))) t) ∧
 (!ts tvs ts'.
    (LENGTH tvs = LENGTH ts') ∧
    EVERY (check_freevars 0 tvs) ts ⇒
    MAP convert_t (MAP (infer_type_subst (ZIP (tvs,ts'))) ts) =
    MAP (type_subst (alist_to_fmap (ZIP (tvs, MAP convert_t ts')))) ts) -/
theorem convert_t_subst :
    (∀ t tvs ts', LENGTH tvs = LENGTH ts' ∧ check_freevars 0 tvs t → convert_t (infer_type_subst (ZIP (tvs, ts'))
      t) = type_subst (alist_to_fmap (ZIP (tvs, MAP convert_t ts'))) t) ∧ (∀ ts tvs ts', LENGTH tvs = LENGTH
      ts' ∧ EVERY (check_freevars 0 tvs) ts → MAP convert_t (MAP (infer_type_subst (ZIP (tvs, ts'))) ts) =
      MAP (type_subst (alist_to_fmap (ZIP (tvs, MAP convert_t ts')))) ts) := by
  have lookup (x) (ns : List tvarN) (vs : List infer_t) :
      ALOOKUP (ZIP (ns,MAP convert_t vs)) x = (ALOOKUP (ZIP (ns,vs)) x).map convert_t := by
    induction ns generalizing vs with
    | nil => cases vs <;> simp [ZIP,MAP,ALOOKUP]
    | cons a ns ih =>
      cases vs with
      | nil => simp [ZIP,MAP,ALOOKUP]
      | cons b vs => by_cases h : a = x <;> simp [ZIP,MAP,ALOOKUP,h,ih]
  have one (t : typeSystem.t) (names : List tvarN) (vs : List infer_t) (h : LENGTH names = LENGTH vs)
      (hc : check_freevars 0 names t) : convert_t (infer_type_subst (ZIP (names,vs)) t) =
      type_subst (alist_to_fmap (ZIP (names,MAP convert_t vs))) t := by
    induction t using unconvert_t.induct with
    | case1 n => simp [check_freevars] at hc
    | case3 x =>
      rw [check_freevars] at hc
      rw [infer_type_subst,type_subst,FLOOKUP,Aux.look_alist_to_fmap,lookup]
      cases he : ALOOKUP (ZIP (names,vs)) x with
      | none => exact ((misc.ALOOKUP_ZIP_FAIL names vs x h).1 he hc).elim
      | some y => rfl
    | case2 ts tc ih =>
      rw [check_freevars,Aux.EVERY_iff] at hc
      rw [(infer_type_subst_alt _ (mlit "") 0 ts tc).2.2,convert_t,type_subst]
      simp only [MAP,List.map_map]
      congr 1
      exact List.map_congr_left fun x hx => ih x hx (hc x hx)
  refine ⟨fun t ns vs h => one t ns vs h.1 h.2,?_⟩
  rintro ts ns vs ⟨h,hc⟩
  simp only [MAP,List.map_map]
  exact List.map_congr_left fun x hx => one x ns vs h ((Aux.EVERY_iff _ _).1 hc x hx)

/- HOL4: (∀t.
  check_t n {} t ⇒
  deBruijn_subst 0 (MAP convert_t subst) (convert_t t) =
  convert_t (infer_deBruijn_subst subst t) ) ∧
  (∀ts.
  EVERY (check_t n {}) ts ⇒
  MAP ((deBruijn_subst 0 (MAP convert_t subst)) o convert_t) ts
  =
  MAP (convert_t o (infer_deBruijn_subst subst)) ts) -/
theorem deBruijn_subst_convert :
    ∀ n subst, (∀ t, check_t n HOL.EMPTY t → deBruijn_subst 0 (MAP convert_t subst) (convert_t t) = convert_t (infer_deBruijn_subst
      subst t)) ∧ (∀ ts, EVERY (check_t n HOL.EMPTY) ts → MAP (deBruijn_subst 0 (MAP convert_t subst) ∘ convert_t)
      ts = MAP (convert_t ∘ infer_deBruijn_subst subst) ts) := by
  intro n subst
  have one (t : infer_t) (hc : check_t n HOL.EMPTY t) : deBruijn_subst 0 (MAP convert_t subst) (convert_t t) =
      convert_t (infer_deBruijn_subst subst t) := by
    induction t using convert_t.induct with
    | case1 k =>
      by_cases h : k < subst.length
      · simp [deBruijn_subst, convert_t, infer_deBruijn_subst, LENGTH, MAP, h, Aux.EL_eq _ _ h,
          Aux.EL_eq k (subst.map convert_t) (by simpa)]
      · simp [deBruijn_subst, convert_t, infer_deBruijn_subst, LENGTH, MAP, h]
    | case2 ts tc ih =>
      rw [check_t] at hc
      rw [(infer_deBruijn_subst_alt subst 0 ts tc).2.1]
      simp only [convert_t,deBruijn_subst,MAP,List.map_map]
      congr 1
      exact List.map_congr_left fun x hx => ih x hx (hc x hx)
    | case3 => simp [check_t,HOL.EMPTY] at hc
  exact ⟨one, fun ts hc => List.map_congr_left fun x hx => one x ((Aux.EVERY_iff _ _).1 hc x hx)⟩

/- HOL4: !t. check_freevars n [] t ⇒ convert_t (unconvert_t t) = t -/
theorem check_freevars_empty_convert_unconvert_id :
    ∀ n, ∀ t, check_freevars n [] t → convert_t (unconvert_t t) = t := by
  intro n t
  induction t using unconvert_t.induct with
  | case1 => intro; simp [unconvert_t, convert_t]
  | case2 ts tc ih =>
    intro hc
    rw [check_freevars, Aux.EVERY_iff] at hc
    simp only [unconvert_t, convert_t, List.map_map]
    congr 1
    simpa using (List.map_congr_left (l := ts) (g := _root_.id) (fun t ht => ih t ht (hc t ht)))
  | case3 => simp [check_freevars, MEM]

/- HOL4: !t n. check_t n {} t ⇒
  unconvert_t (convert_t t) = t -/
theorem check_t_empty_unconvert_convert_id :
    ∀ t n, check_t n HOL.EMPTY t → unconvert_t (convert_t t) = t := by
  intro t n
  induction t using convert_t.induct with
  | case1 => intro; simp [convert_t, unconvert_t]
  | case2 ts tc ih =>
    intro hc
    rw [check_t] at hc
    simp only [convert_t, unconvert_t, List.map_map]
    congr 1
    simpa using (List.map_congr_left (l := ts) (g := _root_.id) (fun t ht => ih t ht (hc t ht)))
  | case3 => simp [check_t, HOL.EMPTY]

/- HOL4: !t z. check_freevars n [] t ⇒ check_t n {} (unconvert_t t) -/
theorem check_freevars_to_check_t {α : Type} :
    ∀ n, ∀ t (z : α), check_freevars n [] t → check_t n HOL.EMPTY (unconvert_t t) := by
  intro n t z
  induction t using unconvert_t.induct with
  | case1 => simp [check_t, unconvert_t, check_freevars]
  | case2 ts tc ih =>
    simp only [check_freevars, Aux.EVERY_iff, unconvert_t, check_t, List.mem_map]
    grind
  | case3 => simp [check_freevars, MEM]

/- HOL4: (∀t. check_freevars n [] t ⇒ infer_type_subst [] t = unconvert_t t) ∧
    (∀ts. EVERY (check_freevars n []) ts ⇒ MAP (infer_type_subst []) ts = MAP unconvert_t ts) -/
theorem infer_type_subst_nil :
    ∀ n, (∀ t, check_freevars n [] t → infer_type_subst [] t = unconvert_t t) ∧
      (∀ ts, EVERY (check_freevars n []) ts → MAP (infer_type_subst []) ts = MAP unconvert_t ts) := by
  intro n
  have one (t : typeSystem.t) (hc : check_freevars n [] t) : infer_type_subst [] t = unconvert_t t := by
    induction t using unconvert_t.induct with
    | case1 => simp [infer_type_subst,unconvert_t]
    | case2 ts tc ih =>
      rw [check_freevars, Aux.EVERY_iff] at hc
      rw [(infer_type_subst_alt [] (mlit "") 0 ts tc).2.2, unconvert_t]
      congr 1
      exact List.map_congr_left fun x hx => ih x hx (hc x hx)
    | case3 => simp [check_freevars, MEM] at hc
  exact ⟨one, fun ts hc => List.map_congr_left fun x hx => one x ((Aux.EVERY_iff _ _).1 hc x hx)⟩

/- HOL4: ∀t' max_tvs s tvs tvs' t.
    t_wfs s ⇒
    (tscheme_approx max_tvs s (tvs,t) (tvs',t') ⇒
     ∀subst.
      LENGTH subst = tvs ∧
      EVERY (check_t max_tvs ∅) subst
      ⇒
      ∃subst'.
        LENGTH subst' = tvs' ∧
        EVERY (check_t max_tvs (FDOM s)) subst' ∧
        t_walkstar s (infer_deBruijn_subst subst t) = t_walkstar s (infer_deBruijn_subst subst' t')) -/
theorem tscheme_approx_thm :
    ∀ t' max_tvs s tvs tvs' t, t_wfs s → tscheme_approx max_tvs s (tvs, t) (tvs', t') →
      (∀ subst, LENGTH subst = tvs ∧ EVERY (check_t max_tvs HOL.EMPTY) subst →
      (∃ subst', LENGTH subst' = tvs' ∧ EVERY (check_t max_tvs (FDOM s)) subst' ∧
      t_walkstar s (infer_deBruijn_subst subst t) = t_walkstar s (infer_deBruijn_subst subst' t'))) := by
  rintro t' max s m n t _ ⟨ss,hlen,hcheck,he⟩ subst ⟨hl,hc⟩
  refine ⟨ss.map (infer_deBruijn_subst subst), by simpa using hlen, ?_, he subst hl⟩
  rw [Aux.EVERY_iff] at hcheck ⊢
  rintro _ h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact check_t_infer_deBruijn_subst _ _ _ _ ⟨by simpa [hl] using hcheck x hx, check_t_more.2 _ _ hc _⟩

/- HOL4: !max_tvs s tvs t. tscheme_approx max_tvs s (tvs,t) (tvs,t) -/
theorem tscheme_approx_refl :
    ∀ max_tvs s tvs t, tscheme_approx max_tvs s (tvs, t) (tvs, t) := by
  intro k s n t
  refine ⟨(List.range n).map Infer_Tvar_db, by simp, ?_, ?_⟩
  · rw [Aux.EVERY_iff]
    intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hd
    simp [check_t]; omega
  · intro xs hl
    have he : ((List.range n).map Infer_Tvar_db).map (infer_deBruijn_subst xs) = xs := by
      apply List.ext_getElem
      · simpa using hl.symm
      · intro i hi hj
        simp [infer_deBruijn_subst, List.getElem_range, hj, Aux.EL_eq _ _ hj]
    rw [he]

/- HOL4: tscheme_approx max_tvs s (tvs1,t1) (tvs2,t2) ∧
   tscheme_approx 0 s (tvs2,t2) (tvs3,t3)
   ⇒
   tscheme_approx max_tvs s (tvs1,t1) (tvs3,t3) -/
theorem tscheme_approx_trans :
    ∀ max_tvs s tvs1 t1 tvs2 t2 tvs3 t3, tscheme_approx max_tvs s (tvs1, t1) (tvs2, t2) ∧
      tscheme_approx 0 s (tvs2, t2) (tvs3, t3) → tscheme_approx max_tvs s (tvs1, t1) (tvs3, t3) := by
  rintro k s a ta b tb c tc ⟨⟨f,hlen,hf,ef⟩,⟨g,glen,hg,eg⟩⟩
  change f.length = b at hlen
  change EVERY (check_t (0+b) (FDOM s)) g at hg
  simp only [Nat.zero_add] at hg
  refine ⟨g.map (infer_deBruijn_subst f), by simpa using glen, ?_, ?_⟩
  · rw [Aux.EVERY_iff] at hg ⊢
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    apply check_t_infer_deBruijn_subst _ _ _ _ ⟨?_,hf⟩
    simp only [LENGTH,hlen]
    exact check_t_more2.1 _ _ _ (hg x hx) _
  · intro subst hl
    rw [ef subst hl, eg (f.map (infer_deBruijn_subst subst)) (by simpa using hlen)]
    have hm := (infer_deBruijn_subst_twice f (FDOM s) subst).2 g (by simpa [hlen] using hg)
    simp only [List.map_map]
    rw [show g.map (infer_deBruijn_subst (f.map (infer_deBruijn_subst subst))) =
      g.map (infer_deBruijn_subst subst ∘ infer_deBruijn_subst f) from hm.symm]

/- HOL4: !t subst fvs l.
     check_freevars l [] t ⇒
     unconvert_t (deBruijn_subst 0 subst t) =
     infer_deBruijn_subst (MAP unconvert_t subst) (unconvert_t t) -/
theorem unconvert_db_subst {α : Type} :
    ∀ t subst (fvs : α) l, check_freevars l [] t → unconvert_t (deBruijn_subst 0 subst t) = infer_deBruijn_subst
      (MAP unconvert_t subst) (unconvert_t t) := by
  intro t subst _ l hc
  induction t using unconvert_t.induct with
  | case1 k =>
    by_cases h : k < subst.length
    · simp [deBruijn_subst, unconvert_t, infer_deBruijn_subst, LENGTH, MAP, h, Aux.EL_eq _ _ h,
        Aux.EL_eq k (subst.map unconvert_t) (by simpa)]
    · simp [deBruijn_subst, unconvert_t, infer_deBruijn_subst, LENGTH, MAP, h]
  | case2 ts tc ih =>
    rw [check_freevars, Aux.EVERY_iff] at hc
    rw [unconvert_t, (infer_deBruijn_subst_alt _ 0 _ _).2.1, deBruijn_subst, unconvert_t]
    simp only [MAP,List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => ih x hx (hc x hx)
  | case3 => simp [check_freevars,MEM] at hc

/- HOL4: tscheme_inst (tvs,t) (tvs',t') ⇒
   tscheme_approx 0 FEMPTY (tvs,unconvert_t t) (tvs',unconvert_t t') -/
theorem tscheme_inst_to_approx :
    ∀ tvs t tvs' t', tscheme_inst (tvs, t) (tvs', t') → tscheme_approx 0 FEMPTY (tvs, unconvert_t t) (tvs', unconvert_t
      t') := by
  rintro k t m u ⟨ss,hl,hu,hss,rfl⟩
  refine ⟨ss.map unconvert_t,by simpa using hl,?_,?_⟩
  · rw [Aux.EVERY_iff] at hss ⊢
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simpa using check_t_more.1 _ _ (check_freevars_to_check_t _ _ () (hss a ha)) (FDOM FEMPTY)
  · intro subst _
    simp only [t_walkstar_FEMPTY]
    rw [unconvert_db_subst u ss () m hu]
    apply (infer_deBruijn_subst_twice _ HOL.EMPTY subst).1
    simpa [hl] using check_freevars_to_check_t m u () hu

/- HOL4: env_rel_mods (ienv with inf_v := nsBind x scheme ienv.inf_v) tenv ⇔
  env_rel_mods ienv tenv -/
theorem env_rel_mods_bind :
    ∀ ienv x scheme tenv, env_rel_mods { ienv with inf_v := nsBind x scheme ienv.inf_v } tenv ↔
      env_rel_mods ienv tenv := by
  intro ie x sc te
  simp only [env_rel_mods, namespaceProps.Aux.nsLookupMod_nsBind, namespaceProps.Aux.nsLookup_nsBind_eq,
    reduceCtorEq, if_false]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro p
  cases p <;> simp [nsLookupMod]

/- HOL4: env_rel_mods
    (ienv with inf_v := nsAppend (alist_to_ns bindings) ienv.inf_v) tenv ⇔
  env_rel_mods ienv tenv -/
theorem env_rel_mods_bindings :
    ∀ ienv bindings tenv, env_rel_mods { ienv with inf_v := nsAppend (alist_to_ns bindings) ienv.inf_v } tenv ↔
      env_rel_mods ienv tenv := by
  intro ie bs te
  rw [namespaceProps.nsAppend_to_nsBindList]
  induction bs with
  | nil => exact Iff.rfl
  | cons p bs ih =>
    cases p with
    | mk x sc =>
      exact (env_rel_mods_bind { ie with inf_v := nsBindList bs ie.inf_v } x sc te).trans ih

/- HOL4: env_rel_mods ienv <|v := nsMap f ienv.inf_v; c := constructors; t := types|> -/
theorem env_rel_mods_map_right :
    ∀ ienv f constructors types, env_rel_mods ienv { v := nsMap f ienv.inf_v, c := constructors, t := types } := by
  intros
  simp [env_rel_mods, namespaceProps.nsLookupMod_nsMap, namespaceProps.nsLookup_nsMap, OPTION_MAP]
  constructor <;> intros <;> split <;> simp_all

/- HOL4: env_rel_mods
    <|inf_v := nsMap f tenv.v; inf_c := constructors; inf_t := types|> tenv -/
theorem env_rel_mods_map_left :
    ∀ f tenv constructors types, env_rel_mods { inf_v := nsMap f tenv.v, inf_c := constructors, inf_t := types }
      tenv := by
  intros
  simp [env_rel_mods, namespaceProps.nsLookupMod_nsMap, namespaceProps.nsLookup_nsMap, OPTION_MAP]
  constructor <;> intros <;> split <;> simp_all

/- HOL4: !ienv tenv s tenvE id.
    env_rel_sound s ienv tenv tenvE ∧
    lookup_var id tenvE tenv = NONE
    ⇒
    nsLookup ienv.inf_v id = NONE -/
theorem env_rel_sound_lookup_none :
    ∀ ienv tenv s tenvE id, env_rel_sound s ienv tenv tenvE ∧ lookup_var id tenvE tenv = none →
      nsLookup ienv.inf_v id = none := by
  rintro ie te s e id ⟨rel, hn⟩
  cases h : nsLookup ie.inf_v id with
  | none => rfl
  | some a =>
    obtain ⟨_, _, _, hs, _⟩ := rel.2.2.2 id a h
    simp [hn] at hs

/- HOL4: !id ts s ienv tenv tenvE.
    nsLookup ienv.inf_v id = SOME ts ∧ env_rel_sound s ienv tenv tenvE
    ⇒
    ?tvs' t'.
      check_freevars (tvs' + num_tvs tenvE) [] t' ∧
      lookup_var id tenvE tenv = SOME (tvs',t') ∧
      tscheme_approx (num_tvs tenvE) s ts (tvs', unconvert_t t') -/
theorem env_rel_sound_lookup_some :
    ∀ id ts s ienv tenv tenvE, nsLookup ienv.inf_v id = some ts ∧ env_rel_sound s ienv tenv tenvE →
      (∃ tvs' t', check_freevars (tvs' + num_tvs tenvE) [] t' ∧ lookup_var id tenvE tenv = some (tvs', t') ∧
      tscheme_approx (num_tvs tenvE) s ts (tvs', unconvert_t t')) := by
  intro id ts s ie te e h
  exact h.2.2.2.2 id ts h.1

/- HOL4: !t tvs s subst.
    t_wfs s ∧
    check_freevars tvs [] t
    ⇒
    convert_t (t_walkstar s (infer_deBruijn_subst subst (unconvert_t t)))
    =
    deBruijn_subst 0 (MAP (convert_t o t_walkstar s) subst) t -/
theorem db_subst_infer_subst_swap3 :
    ∀ t tvs s subst, t_wfs s ∧ check_freevars tvs [] t → convert_t (t_walkstar s (infer_deBruijn_subst subst (unconvert_t
      t))) = deBruijn_subst 0 (MAP (convert_t ∘ t_walkstar s) subst) t := by
  rintro t k s subst ⟨hw,hc⟩
  induction t using unconvert_t.induct with
  | case1 d =>
    by_cases h : d < subst.length
    · simp [unconvert_t,infer_deBruijn_subst,deBruijn_subst,MAP,LENGTH,h,Aux.EL_eq d subst h,
        Aux.EL_eq d (subst.map (convert_t ∘ t_walkstar s)) (by simpa)]
    · simp [unconvert_t,infer_deBruijn_subst,deBruijn_subst,MAP,LENGTH,h,
        (t_walkstar_eqn1 s (d-subst.length) [] Tint_num hw).1,convert_t]
  | case2 ts tc ih =>
    rw [check_freevars,Aux.EVERY_iff] at hc
    rw [unconvert_t,(infer_deBruijn_subst_alt subst 0 _ _).2.1,(t_walkstar_eqn1 s 0 _ _ hw).2,
      convert_t,deBruijn_subst]
    simp only [MAP,List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => ih x hx (hc x hx)
  | case3 => simp [check_freevars,MEM] at hc

/- HOL4: !tvs tvs' s1 s2 ts1 ts2.
    tscheme_approx tvs s1 ts1 ts2 ∧
    t_wfs s2 ∧
    s1 SUBMAP s2 ∧
    tvs ≤ tvs'
    ⇒
    tscheme_approx tvs' s2 ts1 ts2 -/
theorem tscheme_approx_weakening :
    ∀ tvs tvs' s1 s2 ts1 ts2, tscheme_approx tvs s1 ts1 ts2 ∧ t_wfs s2 ∧ HOL.SUBMAP s1 s2 ∧
      tvs ≤ tvs' → tscheme_approx tvs' s2 ts1 ts2 := by
  rintro tvs tvs' s1 s2 a b ⟨⟨ss,hl,hc,he⟩, hw,sub,le⟩
  refine ⟨ss,hl,?_,?_⟩
  · have more := check_t_more2.2 _ _ _ hc (tvs'-tvs)
    rw [show tvs' - tvs + (tvs + a.1) = tvs' + a.1 by omega] at more
    exact check_t_more5.2 _ _ _ more _ (fun x hx => (sub x hx).1)
  · intro ts ht
    exact (t_walkstar_SUBMAP s1 s2 _ ⟨sub,hw⟩).trans
      ((congrArg (t_walkstar s2) (he ts ht)).trans (t_walkstar_SUBMAP s1 s2 _ ⟨sub,hw⟩).symm)

/- HOL4: !s ienv tenv bindings tvs.
    t_wfs s ∧
    env_rel_sound s ienv tenv Empty
    ⇒
    env_rel_sound s ienv tenv (bind_tvar tvs Empty) -/
theorem env_rel_sound_extend_tvs {α : Type} :
    ∀ s ienv tenv (bindings : α) tvs, t_wfs s ∧ env_rel_sound s ienv tenv Empty →
      env_rel_sound s ienv tenv (bind_tvar tvs Empty) := by
  rintro s ie te _ k ⟨hw,rel⟩
  refine ⟨rel.1,rel.2.1,rel.2.2.1,?_⟩
  intro x ts hx
  obtain ⟨m,t,hc,hl,ha⟩ := rel.2.2.2 x ts hx
  have num : num_tvs (bind_tvar k Empty) = k := by simp [bind_tvar]; split <;> simp_all [num_tvs]
  have same : lookup_varE x (bind_tvar k Empty) = none := by cases x <;> simp [bind_tvar,lookup_varE,tveLookup] <;> split <;> rfl
  simp only [num_tvs,Nat.add_zero] at hc ha
  have hi := check_freevars_to_check_t m t () hc
  have hm := check_t_more2.1 _ _ _ hi k
  rw [Nat.add_comm] at hm
  refine ⟨m,t,?_,?_,?_⟩
  · rw [num, ← check_freevars_empty_convert_unconvert_id m t hc]
    exact check_convert_freevars _ _ _ hm rfl
  · have empty : lookup_varE x Empty = none := by cases x <;> rfl
    simpa [lookup_var,empty,same] using hl
  · rw [num]
    exact tscheme_approx_weakening _ _ _ _ _ _ ⟨ha,hw,fun x hx => ⟨hx,rfl⟩,Nat.zero_le _⟩

/- HOL4: !tvs s t. t_wfs s ⇒ tscheme_approx tvs s (0, t) (0, t_walkstar s t) -/
theorem tscheme_approx0 :
    ∀ tvs s t, t_wfs s → tscheme_approx tvs s (0, t) (0, t_walkstar s t) := by
  intro tvs s t hw
  refine ⟨[],rfl,trivial,?_⟩
  intro xs h
  have he : xs = [] := List.length_eq_zero_iff.mp h
  subst xs
  simp [infer_deBruijn_subst_id.1, t_walkstar_idempotent _ hw]

/- HOL4: !s x t ienv tenv tenvE.
    env_rel_sound s ienv tenv tenvE ∧
    t_wfs s ∧
    check_t (num_tvs tenvE) (FDOM s) t ∧
    (∀uv. uv ∈ FDOM s ⇒ check_t (num_tvs tenvE) ∅ (t_walkstar s (Infer_Tuvar uv)))
    ⇒
    env_rel_sound s (ienv with inf_v := nsBind x (0,t) ienv.inf_v)
      tenv (Bind_name x 0 (convert_t (t_walkstar s t)) tenvE) -/
theorem env_rel_sound_extend0 :
    ∀ s x t ienv tenv tenvE, env_rel_sound s ienv tenv tenvE ∧ t_wfs s ∧ check_t (num_tvs tenvE) (FDOM s) t ∧
      (∀ uv, HOL.IN uv (FDOM s) → check_t (num_tvs tenvE) HOL.EMPTY (t_walkstar s (Infer_Tuvar uv))) →
      env_rel_sound s { ienv with inf_v := nsBind x (0, t) ienv.inf_v } tenv (Bind_name x 0 (convert_t (t_walkstar
      s t)) tenvE) := by
  rintro s x t ie te e ⟨h,hw,ht,hu⟩
  have hc := check_t_walkstar.1 t _ s ⟨hw,ht,hu⟩
  let u := convert_t (t_walkstar s t)
  refine ⟨h.1,h.2.1,(env_rel_mods_bind ..).2 h.2.2.1,?_⟩
  intro i ts hi
  simp only [namespaceProps.Aux.nsLookup_nsBind_eq] at hi
  by_cases he : i = Short x
  · subst i
    simp only [if_true,Option.some.injEq] at hi
    subst ts
    refine ⟨0,u,?_,?_,?_⟩
    · simpa [u,num_tvs] using check_convert_freevars _ _ _ hc rfl
    · simp [u,lookup_var,lookup_varE,tveLookup,typeSysProps.deBruijn_inc0.1]
    · dsimp [u,num_tvs]
      rw [check_t_empty_unconvert_convert_id _ _ hc]
      exact tscheme_approx0 _ _ _ hw
  · rw [if_neg he] at hi
    have eq : lookup_varE i (Bind_name x 0 u e) = lookup_varE i e := by
      cases i <;> simp_all [lookup_varE,tveLookup,eq_comm]
    obtain ⟨m,ty,hc,hl,ha⟩ := h.2.2.2 i ts hi
    exact ⟨m,ty,hc,by change lookup_var i (Bind_name x 0 u e) te = _; simpa only [lookup_var,eq] using hl,ha⟩

/- HOL4: !s ienv bindings tenv tenvE.
    t_wfs s ∧
    (∀uv. uv ∈ FDOM s ⇒ check_t (num_tvs tenvE) ∅ (t_walkstar s (Infer_Tuvar uv))) ∧
    EVERY (λ(x,t). check_t 0 (FDOM s) t) bindings ∧
    env_rel_sound s ienv tenv tenvE
    ⇒
    env_rel_sound s
       (ienv with inf_v := nsAppend (alist_to_ns (MAP (λ(n,t). (n,0,t)) bindings)) ienv.inf_v)
       tenv
       (bind_var_list 0 (convert_env s bindings) tenvE) -/
theorem env_rel_sound_merge0 :
    ∀ s ienv bindings tenv tenvE, t_wfs s ∧ (∀ uv, HOL.IN uv (FDOM s) → check_t (num_tvs tenvE) HOL.EMPTY (t_walkstar
      s (Infer_Tuvar uv))) ∧ EVERY (fun (x, t) => check_t 0 (FDOM s) t) bindings ∧
      env_rel_sound s ienv tenv tenvE → env_rel_sound s { ienv with inf_v := nsAppend (alist_to_ns (MAP (fun (n, t) => (n, 0, t)) bindings)) ienv.inf_v }
      tenv (bind_var_list 0 (convert_env s bindings) tenvE) := by
  rintro s ie bs te e ⟨hw,hu,hc,he⟩
  rw [namespaceProps.nsAppend_to_nsBindList]
  induction bs with
  | nil => exact he
  | cons pair bs ih =>
    rcases pair with ⟨x,t⟩
    have rest := ih hc.2
    apply env_rel_sound_extend0 _ x t _ _ _ ⟨rest,hw,?_,?_⟩
    · simpa only [Nat.add_zero] using check_t_more2.1 t 0 _ hc.1 (num_tvs (bind_var_list 0 (convert_env s bs) e))
    · simpa only [typeSysProps.num_tvs_bind_var_list] using hu

/- HOL4: !funs ienv tenv tenvE s uvs.
  t_wfs s ∧
  (∀uv. uv ∈ FDOM s ⇒ check_t (num_tvs tenvE) ∅ (t_walkstar s (Infer_Tuvar uv))) ∧
  count (uvs + LENGTH funs) ⊆ FDOM s ∧
  env_rel_sound s ienv tenv tenvE
  ⇒
  env_rel_sound s
    (ienv with inf_v :=
      nsAppend
        (alist_to_ns
          (MAP2 (λ(f,x,e) uvar. (f,0,uvar))
            funs
            (MAP (λn. Infer_Tuvar (uvs + n)) (COUNT_LIST (LENGTH funs)))))
        ienv.inf_v)
    tenv
    (bind_var_list 0 (MAP2 (λ(f,x,e) t. (f,t))
                       funs
                       (MAP (λn. convert_t (t_walkstar s (Infer_Tuvar (uvs + n))))
                         (COUNT_LIST (LENGTH funs)))) tenvE) -/
theorem env_rel_e_sound_letrec_merge0 {α β : Type} :
    ∀ (funs : List (ast.varN × α × β)) ienv tenv tenvE s uvs, t_wfs s ∧ (∀ uv, HOL.IN uv (FDOM s) →
      check_t (num_tvs tenvE) HOL.EMPTY (t_walkstar s (Infer_Tuvar uv))) ∧ HOL.SUBSET (count (uvs + LENGTH
      funs)) (FDOM s) ∧ env_rel_sound s ienv tenv tenvE → env_rel_sound s { ienv with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f, x, e) uvar => (f, 0, uvar)) funs (MAP (fun n => Infer_Tuvar (uvs + n)) (COUNT_LIST (LENGTH funs))))) ienv.inf_v }
      tenv (bind_var_list 0 (MAP2 (fun (f, x, e) t => (f, t)) funs (MAP (fun n => convert_t (t_walkstar s (Infer_Tuvar
      (uvs + n)))) (COUNT_LIST (LENGTH funs)))) tenvE) := by
  rintro fs ie te e s u ⟨hw,hu,hd,hr⟩
  have gen (gs : List (ast.varN × α × β)) (ns : List Nat) (hn : ∀ n ∈ ns, HOL.IN (u+n) (FDOM s)) :
      env_rel_sound s {ie with inf_v := nsBindList (MAP2 (fun (f,_,_) v => (f,0,v)) gs (MAP (fun n => Infer_Tuvar (u+n)) ns)) ie.inf_v} te
        (bind_var_list 0 (MAP2 (fun (f,_,_) t => (f,t)) gs (MAP (fun n => convert_t (t_walkstar s (Infer_Tuvar (u+n)))) ns)) e) := by
    induction gs generalizing ns with
    | nil => cases ns <;> exact hr
    | cons triple gs ih =>
      rcases triple with ⟨x,a,b⟩
      cases ns with
      | nil => exact hr
      | cons n ns =>
        have rest := ih ns (fun k hk => hn k (.tail _ hk))
        apply env_rel_sound_extend0 _ x (Infer_Tuvar (u+n)) _ _ _ ⟨rest,hw,?_,?_⟩
        · simpa only [check_t,HOL.IN] using hn n (.head _)
        · simpa only [typeSysProps.num_tvs_bind_var_list] using hu
  rw [namespaceProps.nsAppend_to_nsBindList]
  apply gen
  intro n hn
  rw [Aux.COUNT_LIST_eq,List.mem_range] at hn
  apply hd
  exact Nat.add_lt_add_left hn u

/- HOL4: !ienv tenv s tenvE x.
    env_rel_complete s ienv tenv tenvE ∧
    nsLookup ienv.inf_v x = NONE
    ⇒
    nsLookup tenv.v x = NONE -/
theorem env_rel_complete_lookup_none :
    ∀ ienv tenv s tenvE x, env_rel_complete s ienv tenv tenvE ∧ nsLookup ienv.inf_v x = none →
      nsLookup tenv.v x = none := by
  rintro ie te s e x ⟨rel, hn⟩
  cases h : nsLookup te.v x with
  | none => rfl
  | some sc =>
    have bad (a : Nat × typeSystem.t) (ha : lookup_var x e te = some a) : False := by
      obtain ⟨_, _, _, hs, _⟩ := rel.2.2.2 x a.1 a.2 ha
      simp [hn] at hs
    cases he : lookup_varE x e with
    | none => exact (bad sc (by simp [lookup_var, he, h])).elim
    | some b => exact (bad b (by simp [lookup_var, he])).elim

/- HOL4: !s ienv tenv tenvE.
  t_wfs s ∧ ienv_ok {} ienv ∧ env_rel_sound FEMPTY ienv tenv tenvE
  ⇒
  env_rel_sound s ienv tenv tenvE -/
theorem env_rel_e_sound_empty_to :
    ∀ s ienv tenv tenvE, t_wfs s ∧ ienv_ok HOL.EMPTY ienv ∧ env_rel_sound FEMPTY ienv tenv tenvE →
      env_rel_sound s ienv tenv tenvE := by
  rintro s ie te e ⟨hw,_,h⟩
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro x ts hx
  obtain ⟨k,t,hc,hl,ha⟩ := h.2.2.2 x ts hx
  exact ⟨k,t,hc,hl,tscheme_approx_weakening _ _ _ _ _ _ ⟨ha,hw,fun _ hh => False.elim (by cases hh), Nat.le_refl _⟩⟩

/- HOL4: !x. lookup_varE x Empty = NONE -/
theorem lookup_varE_empty :
    ∀ x, lookup_varE x Empty = none := by
  intro x; cases x <;> rfl

/- HOL4: env_rel tenv ienv ⇒
  (nsLookup ienv.inf_v id = NONE ⇔ nsLookup tenv.v id = NONE) -/
theorem env_rel_lookup_none :
    ∀ tenv ienv id, env_rel tenv ienv → (nsLookup ienv.inf_v id = none ↔ nsLookup tenv.v id = none) := by
  intro te ie id h
  constructor
  · intro hn; exact env_rel_complete_lookup_none ie te FEMPTY Empty id ⟨h.2.2.2.2, hn⟩
  · intro hn
    apply env_rel_sound_lookup_none ie te FEMPTY Empty id
    exact ⟨h.2.2.2.1, by simpa [lookup_var, lookup_varE_empty] using hn⟩

/- HOL4: env_rel_mods ienv1 tenv1 ∧ env_rel_mods ienv2 tenv2 ⇒
  env_rel_mods (extend_dec_ienv ienv1 ienv2)
               (extend_dec_tenv tenv1 tenv2) -/
theorem env_rel_mods_extend :
    ∀ ienv1 tenv1 ienv2 tenv2, env_rel_mods ienv1 tenv1 ∧ env_rel_mods ienv2 tenv2 →
      env_rel_mods (extend_dec_ienv ienv1 ienv2) (extend_dec_tenv tenv1 tenv2) := by
  rintro i1 t1 i2 t2 ⟨h1,h2⟩
  have some_iff {α β : Type} (a : Option α) (b : Option β) (h : a = none ↔ b = none) :
      (∃ x, a = some x) ↔ ∃ y, b = some y := by cases a <;> cases b <;> simp_all
  have prefixes (p : List modN) :
      (∃ u v e, u ≠ [] ∧ p = u ++ v ∧ nsLookupMod i1.inf_v u = some e) ↔
      (∃ u v e, u ≠ [] ∧ p = u ++ v ∧ nsLookupMod t1.v u = some e) := by
    simp only [exists_and_left]
    exact exists_congr fun u => and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => some_iff _ _ (h1.1 u)
  constructor
  · intro p
    simp only [extend_dec_ienv,extend_dec_tenv,namespaceProps.nsLookupMod_nsAppend_none,h1.1,h2.1,prefixes]
  · intro m i
    simp only [extend_dec_ienv,extend_dec_tenv,namespaceProps.nsLookup_nsAppend_none,h1.2,h2.2,prefixes]

/- HOL4: !tenv1 ienv1 tenv2 ienv2.
    env_rel tenv1 ienv1 ∧
    env_rel tenv2 ienv2
    ⇒
    env_rel (extend_dec_tenv tenv1 tenv2) (extend_dec_ienv ienv1 ienv2) -/
theorem env_rel_extend :
    ∀ tenv1 ienv1 tenv2 ienv2, env_rel tenv1 ienv1 ∧ env_rel tenv2 ienv2 → env_rel (extend_dec_tenv tenv1 tenv2)
      (extend_dec_ienv ienv1 ienv2) := by
  rintro t1 i1 t2 i2 ⟨r1,r2⟩
  obtain ⟨s1,c1⟩ := r1.2.2.2
  obtain ⟨s2,c2⟩ := r2.2.2.2
  have hm := env_rel_mods_extend _ _ _ _ ⟨s1.2.2.1,s2.2.2.1⟩
  have ht : nsAppend i1.inf_t i2.inf_t = nsAppend t1.t t2.t := by rw [s1.1,s2.1]
  have hc : nsAppend i1.inf_c i2.inf_c = nsAppend t1.c t2.c := by rw [s1.2.1,s2.2.1]
  have hn := env_rel_lookup_none t1 i1
  refine ⟨ienv_ok_extend_dec_ienv _ _ _ ⟨r1.1,r2.1⟩,typeSysProps.extend_dec_tenv_ok _ _ ⟨r1.2.1,r2.2.1⟩,
    hm.1,⟨ht,hc,hm,?_⟩,⟨ht,hc,hm,?_⟩⟩
  · intro i ts hx
    simp only [extend_dec_ienv,namespaceProps.nsLookup_nsAppend_some] at hx
    simp only [lookup_var,lookup_varE_empty,extend_dec_tenv,namespaceProps.nsLookup_nsAppend_some]
    rcases hx with left | ⟨h0,right,pre⟩
    · obtain ⟨n,t,ok,hl,ha⟩ := s1.2.2.2 _ _ left
      exact ⟨n,t,ok,.inl (by simpa only [lookup_var,lookup_varE_empty] using hl),ha⟩
    · obtain ⟨n,t,ok,hl,ha⟩ := s2.2.2.2 _ _ right
      exact ⟨n,t,ok,.inr ⟨(hn i r1).1 h0,by simpa only [lookup_var,lookup_varE_empty] using hl,
        fun p q hp => (r1.2.2.1 p).1 (pre p q hp)⟩,ha⟩
  · intro i n t hx
    simp only [lookup_var,lookup_varE_empty,extend_dec_tenv,namespaceProps.nsLookup_nsAppend_some] at hx
    simp only [extend_dec_ienv,namespaceProps.nsLookup_nsAppend_some]
    rcases hx with left | ⟨h0,right,pre⟩
    · obtain ⟨ok,k,u,hl,ha⟩ := c1.2.2.2 i n t (by simpa only [lookup_var,lookup_varE_empty] using left)
      exact ⟨ok,k,u,.inl hl,ha⟩
    · obtain ⟨ok,k,u,hl,ha⟩ := c2.2.2.2 i n t (by simpa only [lookup_var,lookup_varE_empty] using right)
      exact ⟨ok,k,u,.inr ⟨(hn i r1).2 h0,hl,fun p q hp => (r1.2.2.1 p).2 (pre p q hp)⟩,ha⟩

/- HOL4: env_rel <| v := nsEmpty; c := nsEmpty; t := nsEmpty |>
           <| inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsEmpty |> -/
theorem env_rel_empty :
    env_rel { v := nsEmpty, c := nsEmpty, t := nsEmpty } { inf_v := nsEmpty, inf_c := nsEmpty, inf_t := nsEmpty } := by
  have ha {α β γ : Type} (P : «namespace».id α β → γ → Prop) : nsAll P nsEmpty := by
    intro x v h
    cases x <;> simp [nsLookup, nsEmpty, ALOOKUP] at h
  have hn {α β γ : Type} (i : «namespace».id α β) : nsLookup (nsEmpty : «namespace» α β γ) i = none := by
    cases i <;> rfl
  have hm {α β γ : Type} (p : List α) : nsLookupMod (nsEmpty : «namespace» α β γ) p = none ↔ p ≠ [] := by
    cases p <;> simp [nsLookupMod, nsEmpty, ALOOKUP]
  simp [env_rel, ienv_ok, tenv_ok, tenv_ctor_ok, tenv_val_ok, tenv_abbrev_ok, ienv_val_ok, env_rel_sound,
    env_rel_complete, env_rel_mods, lookup_var, lookup_varE_empty, ha, hn, hm]

/- HOL4: env_rel tenv ienv ⇒
  env_rel_mods (lift_ienv mn ienv) (tenvLift mn tenv) -/
theorem env_rel_mods_lift :
    ∀ tenv ienv mn, env_rel tenv ienv → env_rel_mods (lift_ienv mn ienv) (tenvLift mn tenv) := by
  intro te ie mn rel
  constructor
  · intro path
    cases path with
    | nil => simp [lift_ienv, tenvLift, namespaceProps.nsLookupMod_nsLift]
    | cons m path =>
      by_cases h : mn = m <;> simp [lift_ienv,tenvLift, namespaceProps.nsLookupMod_nsLift,h,rel.2.2.1]
  · intro m i
    by_cases h : mn = m <;> simp [lift_ienv,tenvLift, namespaceProps.nsLookup_nsLift,h, env_rel_lookup_none _ _ i rel]

/- HOL4: !tenv ienv mn. env_rel tenv ienv ⇒ env_rel (tenvLift mn tenv) (lift_ienv mn ienv) -/
theorem env_rel_lift :
    ∀ tenv ienv mn, env_rel tenv ienv → env_rel (tenvLift mn tenv) (lift_ienv mn ienv) := by
  intro te ie mn h
  obtain ⟨hs,hc⟩ := h.2.2.2
  have hm := env_rel_mods_lift te ie mn h
  have ht : tenv_ok (tenvLift mn te) := by
    simpa only [tenv_ok,tenvLift,tenv_val_ok,tenv_ctor_ok,tenv_abbrev_ok,namespaceProps.nsAll_nsLift] using h.2.1
  refine ⟨ienv_ok_lift mn ie _ h.1,ht,hm.1,?_,?_⟩
  · refine ⟨congrArg (nsLift mn) hs.1,congrArg (nsLift mn) hs.2.1,hm,?_⟩
    intro i ts hi
    cases i with
    | Short => simp [lift_ienv,namespaceProps.nsLookup_nsLift] at hi
    | Long m i =>
      by_cases eq : mn = m <;> simp [lift_ienv,namespaceProps.nsLookup_nsLift,eq] at hi
      simpa [lookup_var,lookup_varE_empty,tenvLift,namespaceProps.nsLookup_nsLift,eq] using hs.2.2.2 i ts hi
  · refine ⟨congrArg (nsLift mn) hs.1,congrArg (nsLift mn) hs.2.1,hm,?_⟩
    intro i n t hi
    cases i with
    | Short => simp [lookup_var,lookup_varE_empty,tenvLift,namespaceProps.nsLookup_nsLift] at hi
    | Long m i =>
      by_cases eq : mn = m <;> simp [lookup_var,lookup_varE_empty,tenvLift,namespaceProps.nsLookup_nsLift,eq] at hi
      simpa [lift_ienv,namespaceProps.nsLookup_nsLift,eq] using hc.2.2.2 i n t (by simpa [lookup_var,lookup_varE_empty] using hi)

/- HOL4: env_rel tenv ienv ∧
   open_ienv path ienv = SOME inferred_open ⇒
   ∃typed_open. open_tenv path tenv = SOME typed_open -/
theorem env_rel_open_tenv_exists :
    ∀ tenv ienv path inferred_open, env_rel tenv ienv ∧ open_ienv path ienv = some inferred_open →
      (∃ typed_open, open_tenv path tenv = some typed_open) := by
  rintro te ie path opened ⟨rel, ho⟩
  obtain ⟨hv,hc,ht⟩ := open_ienv_success_components _ _ _ ho
  obtain ⟨v,hv'⟩ := namespaceProps.nsOpen_some_from_same_mod_domain path _ _ te.v ⟨hv,rel.2.2.1⟩
  rw [rel.2.2.2.1.1] at ht
  rw [rel.2.2.2.1.2.1] at hc
  simp [open_tenv, hv', ht, hc]

/- HOL4: env_rel tenv ienv ∧
   open_tenv path tenv = SOME typed_open ⇒
   ∃inferred_open. open_ienv path ienv = SOME inferred_open -/
theorem env_rel_open_ienv_exists :
    ∀ tenv ienv path typed_open, env_rel tenv ienv ∧ open_tenv path tenv = some typed_open →
      (∃ inferred_open, open_ienv path ienv = some inferred_open) := by
  rintro te ie path opened ⟨rel, ho⟩
  obtain ⟨hv,hc,ht⟩ := open_tenv_success_components _ _ _ ho
  obtain ⟨v,hv'⟩ := namespaceProps.nsOpen_some_from_same_mod_domain path _ _ ie.inf_v ⟨hv,fun p => (rel.2.2.1 p).symm⟩
  simp [open_ienv, hv', rel.2.2.2.1.1, rel.2.2.2.1.2.1, ht, hc]

/- HOL4: env_rel tenv ienv ∧
   open_tenv path tenv = SOME typed_open ∧
   open_ienv path ienv = SOME inferred_open ⇒
   env_rel typed_open inferred_open -/
theorem env_rel_open :
    ∀ tenv ienv path typed_open inferred_open, env_rel tenv ienv ∧ open_tenv path tenv = some typed_open ∧
      open_ienv path ienv = some inferred_open → env_rel typed_open inferred_open := by
  rintro te ie path ot oi ⟨h,ht,hi⟩
  obtain ⟨vi,ci,ti⟩ := open_ienv_success_components _ _ _ hi
  obtain ⟨vt,ct,tt⟩ := open_tenv_success_components _ _ _ ht
  obtain ⟨hs,hc⟩ := h.2.2.2
  have et := Option.some.inj ((hs.1 ▸ ti).symm.trans tt)
  have ec := Option.some.inj ((hs.2.1 ▸ ci).symm.trans ct)
  have hm : env_rel_mods oi ot := by
    constructor
    · intro p
      rw [namespaceProps.nsLookupMod_after_nsOpen _ _ _ _ vi,namespaceProps.nsLookupMod_after_nsOpen _ _ _ _ vt]
      exact h.2.2.1 _
    · intro m i
      rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ vi,namespaceProps.nsLookup_after_nsOpen _ _ _ _ vt]
      exact env_rel_lookup_none _ _ _ h
  refine ⟨ienv_ok_open_ienv _ _ _ _ ⟨h.1,hi⟩,typeSysProps.tenv_ok_open_tenv _ _ _ ⟨h.2.1,ht⟩,hm.1,
    ⟨et,ec,hm,?_⟩,⟨et,ec,hm,?_⟩⟩
  · intro i ts hx
    rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ vi] at hx
    simpa only [lookup_var,lookup_varE_empty,namespaceProps.nsLookup_after_nsOpen _ _ _ i vt] using hs.2.2.2 _ _ hx
  · intro i n t hx
    simp only [lookup_var,lookup_varE_empty,namespaceProps.nsLookup_after_nsOpen _ _ _ i vt] at hx
    simpa only [namespaceProps.nsLookup_after_nsOpen _ _ _ i vi] using hc.2.2.2 _ n t (by simpa only [lookup_var,lookup_varE_empty] using hx)

/- HOL4: !ienv1 ienv2.
    ienv_to_tenv (extend_dec_ienv ienv2 ienv1) =
    extend_dec_tenv (ienv_to_tenv ienv2) (ienv_to_tenv ienv1) -/
theorem ienv_to_tenv_extend :
    ∀ ienv1 ienv2, ienv_to_tenv (extend_dec_ienv ienv2 ienv1) = extend_dec_tenv (ienv_to_tenv ienv2) (ienv_to_tenv
      ienv1) := by
  intros
  simp [ienv_to_tenv, extend_dec_tenv, extend_dec_ienv, namespaceProps.nsMap_nsAppend]

/- HOL4: !mn ienv. ienv_to_tenv (lift_ienv mn ienv) = tenvLift mn (ienv_to_tenv ienv) -/
theorem ienv_to_tenv_lift :
    ∀ mn ienv, ienv_to_tenv (lift_ienv mn ienv) = tenvLift mn (ienv_to_tenv ienv) := by
  intros
  simp [ienv_to_tenv, lift_ienv, tenvLift, namespaceProps.nsLift_nsMap]

/- HOL4: open_ienv path ienv = SOME opened ⇒
   open_tenv path (ienv_to_tenv ienv) = SOME (ienv_to_tenv opened) -/
theorem ienv_to_tenv_open :
    ∀ path ienv opened, open_ienv path ienv = some opened → open_tenv path (ienv_to_tenv ienv) = some (ienv_to_tenv
      opened) := by
  intro path ie opened ho
  obtain ⟨hv,hc,ht⟩ := open_ienv_success_components _ _ _ ho
  simp [open_tenv, ienv_to_tenv, namespaceProps.nsOpen_nsMap, OPTION_MAP, hv, hc, ht]

/- HOL4: !ienv. ienv_ok {} ienv ⇒ env_rel (ienv_to_tenv ienv) ienv -/
theorem env_rel_ienv_to_tenv :
    ∀ ienv, ienv_ok HOL.EMPTY ienv → env_rel (ienv_to_tenv ienv) ienv := by
  intro ie hi
  have mods := env_rel_mods_map_right ie (fun (p : Nat × infer_t) => (p.1,convert_t p.2)) ie.inf_c ie.inf_t
  have look (x) : nsLookup (ienv_to_tenv ie).v x = (nsLookup ie.inf_v x).map (fun p => (p.1, convert_t p.2)) := by
    rw [ienv_to_tenv, namespaceProps.nsLookup_nsMap]
    cases nsLookup ie.inf_v x <;> rfl
  have ok (x) (k : Nat) (t : infer_t) (h : nsLookup ie.inf_v x = some (k,t)) := hi.1 x (k,t) h
  have typed : tenv_val_ok (ienv_to_tenv ie).v := by
    rintro x ⟨k,t⟩ h
    rw [look] at h
    cases hx : nsLookup ie.inf_v x with
    | none => simp [hx] at h
    | some a =>
      rcases a with ⟨m,u⟩
      simp [hx] at h
      rcases h with ⟨rfl,rfl⟩
      exact check_convert_freevars _ _ _ (ok _ _ _ hx) rfl
  refine ⟨hi,⟨typed,hi.2⟩,mods.1,⟨rfl,rfl,mods,?_⟩,⟨rfl,rfl,mods,?_⟩⟩
  · rintro x ⟨k,t⟩ hx
    have hc := ok _ _ _ hx
    refine ⟨k,convert_t t,check_convert_freevars _ _ _ hc rfl,?_,?_⟩
    · simp [lookup_var,lookup_varE_empty,look,hx]
    · rw [check_t_empty_unconvert_convert_id _ k hc]
      exact tscheme_approx_refl .. 
  · intro x k t hx
    simp only [lookup_var,lookup_varE_empty,look] at hx
    cases he : nsLookup ie.inf_v x with
    | none => simp [he] at hx
    | some a =>
      rcases a with ⟨m,u⟩
      simp [he] at hx
      rcases hx with ⟨rfl,rfl⟩
      have hc := ok _ _ _ he
      refine ⟨⟨m,check_convert_freevars _ _ _ hc rfl⟩,m,u,rfl,?_⟩
      rw [check_t_empty_unconvert_convert_id _ m hc]
      exact tscheme_approx_refl ..

/- HOL4: !tenv1 tenv2.
    tenv_to_ienv (extend_dec_tenv tenv2 tenv1) =
    extend_dec_ienv (tenv_to_ienv tenv2) (tenv_to_ienv tenv1) -/
theorem tenv_to_ienv_extend :
    ∀ tenv1 tenv2, tenv_to_ienv (extend_dec_tenv tenv2 tenv1) = extend_dec_ienv (tenv_to_ienv tenv2) (tenv_to_ienv
      tenv1) := by
  intros
  simp [tenv_to_ienv, extend_dec_tenv, extend_dec_ienv, namespaceProps.nsMap_nsAppend]

/- HOL4: !tenv. tenv_ok tenv ⇒ env_rel tenv (tenv_to_ienv tenv) -/
theorem env_rel_tenv_to_ienv :
    ∀ tenv, tenv_ok tenv → env_rel tenv (tenv_to_ienv tenv) := by
  intro te ht
  have mods := env_rel_mods_map_left (fun (p : Nat × typeSystem.t) => (p.1,unconvert_t p.2)) te te.c te.t
  have look (x) : nsLookup (tenv_to_ienv te).inf_v x = (nsLookup te.v x).map (fun p => (p.1, unconvert_t p.2)) := by
    rw [tenv_to_ienv, namespaceProps.nsLookup_nsMap]
    cases nsLookup te.v x <;> rfl
  have ok (x) (k : Nat) (t : typeSystem.t) (h : nsLookup te.v x = some (k,t)) := ht.1 x (k,t) h
  have inferred : ienv_val_ok HOL.EMPTY (tenv_to_ienv te).inf_v := by
    rintro x ⟨k,t⟩ h
    rw [look] at h
    cases hx : nsLookup te.v x with
    | none => simp [hx] at h
    | some a =>
      rcases a with ⟨m,u⟩
      simp [hx] at h
      rcases h with ⟨rfl,rfl⟩
      exact check_freevars_to_check_t _ _ () (ok _ _ _ hx)
  refine ⟨⟨inferred,ht.2⟩,ht,mods.1,⟨rfl,rfl,mods,?_⟩,⟨rfl,rfl,mods,?_⟩⟩
  · rintro x ⟨k,t⟩ hx
    rw [look] at hx
    cases he : nsLookup te.v x with
    | none => simp [he] at hx
    | some a =>
      rcases a with ⟨m,u⟩
      simp [he] at hx
      rcases hx with ⟨rfl,rfl⟩
      exact ⟨m,u,ok _ _ _ he,by simpa [lookup_var,lookup_varE_empty] using he,tscheme_approx_refl ..⟩
  · intro x k t hx
    simp only [lookup_var,lookup_varE_empty] at hx
    exact ⟨⟨k,ok _ _ _ hx⟩,k,unconvert_t t,by simp [look,hx],tscheme_approx_refl ..⟩

/- HOL4: !mn tenv. tenv_to_ienv (tenvLift mn tenv) = lift_ienv mn (tenv_to_ienv tenv) -/
theorem tenv_to_ienv_lift :
    ∀ mn tenv, tenv_to_ienv (tenvLift mn tenv) = lift_ienv mn (tenv_to_ienv tenv) := by
  intros
  simp [tenv_to_ienv, lift_ienv, tenvLift, namespaceProps.nsLift_nsMap]

/- HOL4: lookup_var id
    (tveMask (λn. IS_SOME (nsLookup added.v (Short n))) tenvE)
    (extend_dec_tenv added tenv) = SOME scheme ⇔
  nsLookup added.v id = SOME scheme ∨
  (nsLookup added.v id = NONE ∧
   lookup_var id tenvE tenv = SOME scheme ∧
   ∀prefix suffix. prefix ≠ [] ∧ id_to_mods id = prefix ++ suffix ⇒
                   nsLookupMod added.v prefix = NONE) -/
theorem lookup_var_tveMask_extend_some :
    ∀ id added tenvE tenv scheme, lookup_var id (tveMask (fun n => IS_SOME (nsLookup added.v (Short n))) tenvE)
      (extend_dec_tenv added tenv) = some scheme ↔ nsLookup added.v id = some scheme ∨
      nsLookup added.v id = none ∧ lookup_var id tenvE tenv = some scheme ∧
      (∀ «prefix» suffix, «prefix» ≠ [] ∧ id_to_mods id = «prefix» ++ suffix →
      nsLookupMod added.v «prefix» = none) := by
  intro id a e t v
  cases id with
  | Long m i =>
    simpa only [lookup_var,lookup_varE,extend_dec_tenv] using namespaceProps.nsLookup_nsAppend_some a.v (Long m i) t.v v
  | Short n =>
    have hpre : ∀ p q : List modN, p ≠ [] ∧ id_to_mods (Short n : «namespace».id modN varN) = p ++ q →
        nsLookupMod a.v p = none := by
      intro p q h
      cases p <;> simp_all [id_to_mods]
    simp only [lookup_var,lookup_varE,tveLookup_tveMask,extend_dec_tenv,hpre,and_true]
    cases ha : nsLookup a.v (Short n) with
    | some u => simp [ha,IS_SOME,namespaceProps.nsLookup_nsAppend_some]
    | none =>
      cases he : tveLookup n 0 e <;> simp [ha,IS_SOME,he,namespaceProps.nsLookup_nsAppend_some,hpre]
      exact fun _ p q hp heq => hpre p q ⟨hp,heq⟩

/- HOL4: open_tenv path tenv = SOME opened ⇒
  lookup_var (mk_id (path ++ id_to_mods id) (id_to_n id)) tenvE tenv =
  nsLookup opened.v id -/
theorem lookup_var_after_open_tenv :
    ∀ path tenv opened id tenvE, open_tenv path tenv = some opened → lookup_var (mk_id (path ++ id_to_mods id)
      (id_to_n id)) tenvE tenv = nsLookup opened.v id := by
  rintro path te opened id e h
  have hv := (open_tenv_success_components _ _ _ h).1
  rw [namespaceProps.nsLookup_after_nsOpen _ _ _ id hv]
  cases path with
  | nil => simp [namespaceProps.nsOpen_nil] at hv
  | cons x xs => rfl

/- HOL4: env_rel_mods ienv tenv ∧
  open_ienv path ienv = SOME inferred_open ∧
  open_tenv path tenv = SOME typed_open ⇒
  env_rel_mods inferred_open typed_open ∧
  (∀id. nsLookup inferred_open.inf_v id = NONE ⇔
        nsLookup typed_open.v id = NONE) -/
theorem env_rel_mods_open :
    ∀ ienv tenv path inferred_open typed_open, env_rel_mods ienv tenv ∧ open_ienv path ienv = some inferred_open ∧
      open_tenv path tenv = some typed_open → env_rel_mods inferred_open typed_open ∧
      (∀ id, nsLookup inferred_open.inf_v id = none ↔ nsLookup typed_open.v id = none) := by
  rintro ie te path io to_ ⟨rel,hi,ht⟩
  have vi := (open_ienv_success_components _ _ _ hi).1
  have vt := (open_tenv_success_components _ _ _ ht).1
  have allIds (id) : nsLookup io.inf_v id = none ↔ nsLookup to_.v id = none := by
    rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ vi, namespaceProps.nsLookup_after_nsOpen _ _ _ _ vt]
    cases path with
    | nil => simp [namespaceProps.nsOpen_nil] at vi
    | cons x xs => exact rel.2 _ _
  refine ⟨⟨?_, fun _ _ => allIds _⟩, allIds⟩
  intro p
  rw [namespaceProps.nsLookupMod_after_nsOpen _ _ _ _ vi, namespaceProps.nsLookupMod_after_nsOpen _ _ _ _ vt]
  exact rel.1 _

/- HOL4: env_rel_mods ienv tenv ∧ ienv.inf_c = tenv.c ∧ ienv.inf_t = tenv.t ⇒
  (open_ienv path ienv = NONE ⇔ open_tenv path tenv = NONE) -/
theorem open_envs_none :
    ∀ ienv tenv path, env_rel_mods ienv tenv ∧ ienv.inf_c = tenv.c ∧ ienv.inf_t = tenv.t →
      (open_ienv path ienv = none ↔ open_tenv path tenv = none) := by
  rintro ie te path ⟨rel,hc,ht⟩
  have hv : nsOpen path ie.inf_v = none ↔ nsOpen path te.v = none := by
    cases path with
    | nil => simp [namespaceProps.nsOpen_nil]
    | cons x xs => simpa [namespaceProps.nsOpen_cons] using rel.1 (x::xs)
  cases ha : nsOpen path ie.inf_v <;> cases hb : nsOpen path te.v <;>
    cases hd : nsOpen path te.c <;> cases he : nsOpen path te.t <;> simp_all [open_ienv, open_tenv]

/- HOL4: env_rel_sound s ienv tenv tenvE ∧
  open_ienv path ienv = SOME inferred_open ∧
  open_tenv path tenv = SOME typed_open ⇒
  env_rel_sound s (extend_dec_ienv inferred_open ienv)
    [HOL4 proof text removed]
    (tveMask (λn. IS_SOME (nsLookup typed_open.v (Short n))) tenvE) -/
theorem env_rel_sound_open :
    ∀ s ienv tenv tenvE path inferred_open typed_open, env_rel_sound s ienv tenv tenvE ∧
      open_ienv path ienv = some inferred_open ∧ open_tenv path tenv = some typed_open →
      env_rel_sound s (extend_dec_ienv inferred_open ienv) (extend_dec_tenv typed_open tenv) (tveMask (fun
      n => IS_SOME (nsLookup typed_open.v (Short n))) tenvE) := by
  rintro s ie te e path oi ot ⟨h,hi,ht⟩
  obtain ⟨vi,ci,ti⟩ := open_ienv_success_components _ _ _ hi
  obtain ⟨vt,ct,tt⟩ := open_tenv_success_components _ _ _ ht
  have et := Option.some.inj ((h.1 ▸ ti).symm.trans tt)
  have ec := Option.some.inj ((h.2.1 ▸ ci).symm.trans ct)
  obtain ⟨hm,hn⟩ := env_rel_mods_open _ _ _ _ _ ⟨h.2.2.1,hi,ht⟩
  refine ⟨by simp only [extend_dec_ienv,extend_dec_tenv,et,h.1],by simp only [extend_dec_ienv,extend_dec_tenv,ec,h.2.1],env_rel_mods_extend _ _ _ _ ⟨hm,h.2.2.1⟩,?_⟩
  intro i ts hx
  simp only [extend_dec_ienv,namespaceProps.nsLookup_nsAppend_some] at hx
  simp only [num_tvs_tveMask,lookup_var_tveMask_extend_some]
  rcases hx with left | ⟨hnone,right,pre⟩
  · rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ vi] at left
    obtain ⟨n,t,hc,hl,ha⟩ := h.2.2.2 _ _ left
    rw [lookup_var_after_open_tenv _ _ _ _ _ ht] at hl
    exact ⟨n,t,hc,.inl hl,ha⟩
  · obtain ⟨n,t,hc,hl,ha⟩ := h.2.2.2 _ _ right
    exact ⟨n,t,hc,.inr ⟨(hn i).1 hnone,hl,fun p q hp => (hm.1 p).1 (pre p q hp)⟩,ha⟩

/- HOL4: env_rel_complete s ienv tenv tenvE ∧
  open_ienv path ienv = SOME inferred_open ∧
  open_tenv path tenv = SOME typed_open ⇒
  env_rel_complete s (extend_dec_ienv inferred_open ienv)
    [HOL4 proof text removed]
    (tveMask (λn. IS_SOME (nsLookup typed_open.v (Short n))) tenvE) -/
theorem env_rel_complete_open :
    ∀ s ienv tenv tenvE path inferred_open typed_open, env_rel_complete s ienv tenv tenvE ∧
      open_ienv path ienv = some inferred_open ∧ open_tenv path tenv = some typed_open →
      env_rel_complete s (extend_dec_ienv inferred_open ienv) (extend_dec_tenv typed_open tenv) (tveMask (fun
      n => IS_SOME (nsLookup typed_open.v (Short n))) tenvE) := by
  rintro s ie te e path oi ot ⟨h,hi,ht⟩
  obtain ⟨vi,ci,ti⟩ := open_ienv_success_components _ _ _ hi
  obtain ⟨vt,ct,tt⟩ := open_tenv_success_components _ _ _ ht
  have et := Option.some.inj ((h.1 ▸ ti).symm.trans tt)
  have ec := Option.some.inj ((h.2.1 ▸ ci).symm.trans ct)
  obtain ⟨hm,hn⟩ := env_rel_mods_open _ _ _ _ _ ⟨h.2.2.1,hi,ht⟩
  refine ⟨by simp only [extend_dec_ienv,extend_dec_tenv,et,h.1],by simp only [extend_dec_ienv,extend_dec_tenv,ec,h.2.1],env_rel_mods_extend _ _ _ _ ⟨hm,h.2.2.1⟩,?_⟩
  intro i n t hx
  rw [lookup_var_tveMask_extend_some] at hx
  simp only [num_tvs_tveMask,extend_dec_ienv,namespaceProps.nsLookup_nsAppend_some]
  rcases hx with left | ⟨hnone,right,pre⟩
  · rw [← lookup_var_after_open_tenv _ _ _ i e ht] at left
    obtain ⟨hc,k,u,hl,ha⟩ := h.2.2.2 _ _ _ left
    rw [← namespaceProps.nsLookup_after_nsOpen _ _ _ i vi] at hl
    exact ⟨hc,k,u,.inl hl,ha⟩
  · obtain ⟨hc,k,u,hl,ha⟩ := h.2.2.2 _ _ _ right
    exact ⟨hc,k,u,.inr ⟨(hn i).2 hnone,hl,fun p q hp => (hm.1 p).2 (pre p q hp)⟩,ha⟩

end envRel
