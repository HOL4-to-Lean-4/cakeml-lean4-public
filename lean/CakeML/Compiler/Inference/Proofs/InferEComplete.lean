import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Aux.M3PartD.SimpleOp


noncomputable section
open Classical

namespace infer_eComplete
open HOL infer_t typeSystem inferProps unify

/- HOL4: simp_tenv_invC s tvs tenv tenvE ⇔
  (!n t. ALOOKUP tenvE n = SOME t ⇒ check_freevars tvs [] t ∧
    ?t'. ALOOKUP tenv n = SOME t' ∧ unconvert_t t = t_walkstar s t') ∧
  !n t'. ALOOKUP tenv n = SOME t' ⇒ ?t. ALOOKUP tenvE n = SOME t -/
def simp_tenv_invC (s : fmap Nat infer_t) (tvs : Nat)
    (tenv : List (α × infer_t)) (tenvE : List (α × typeSystem.t)) : Prop :=
  (∀ n t, ALOOKUP tenvE n = some t → check_freevars tvs [] t ∧
    ∃ t', ALOOKUP tenv n = some t' ∧ unconvert_t t = t_walkstar s t') ∧
  ∀ n t', ALOOKUP tenv n = some t' → ∃ t, ALOOKUP tenvE n = some t

open HOL ast infer_t infer inferProps envRel typeSystem typeSysProps typeSoundInvariants unify ml_monadBase «namespace»

/- HOL4: !s constraints s'.
t_wfs s ∧
pure_add_constraints s constraints s'
⇒
s SUBMAP s' ∧
FDOM s ⊆ FDOM s' ∧
t_compat s s' ∧
t_wfs s' -/
theorem pure_add_constraints_success :
    ∀ s constraints s',
    t_wfs s ∧
    pure_add_constraints s constraints s' →
    SUBMAP s s' ∧
    SUBSET (FDOM s) (FDOM s') ∧
    t_compat s s' ∧
    t_wfs s' := by 
  intro s cs
  induction cs generalizing s with
  | nil =>
    rintro _ ⟨hw, rfl⟩
    exact ⟨fun _ h => ⟨h,rfl⟩, fun _ h => h, t_compat_refl _ hw, hw⟩
  | cons hd tl ih =>
    rcases hd with ⟨x,y⟩
    rintro s' ⟨hw, m, hu, ht⟩
    obtain ⟨hm, hs, _⟩ := t_unify_unifier _ _ _ _ ⟨hw,hu⟩
    obtain ⟨hs', _, _, hw'⟩ := ih m s' ⟨hm,ht⟩
    have sub : SUBMAP s s' := by
      intro k hk
      obtain ⟨hk', e⟩ := hs k hk
      obtain ⟨hk'', e'⟩ := hs' k hk'
      exact ⟨hk'', e.trans e'⟩
    exact ⟨sub, fun k hk => (sub k hk).1, SUBMAP_t_compat _ _ ⟨hw',sub⟩, hw'⟩

/- HOL4: !ls s sx.
  t_compat s sx ∧ EVERY (\x,y. t_walkstar sx x = t_walkstar sx y) ls
  ⇒
  ?si. pure_add_constraints s ls si ∧ t_compat si sx -/
theorem t_compat_pure_add_constraints_1 :
    ∀ ls s sx,
    t_compat s sx ∧ EVERY (fun (x,y) => t_walkstar sx x = t_walkstar sx y) ls →
    ∃ si, pure_add_constraints s ls si ∧ t_compat si sx := by 
  intro ls
  induction ls with
  | nil => rintro s sx ⟨hc,_⟩; exact ⟨s,rfl,hc⟩
  | cons hd tl ih =>
    rcases hd with ⟨x,y⟩
    rintro s sx ⟨hc,he,ht⟩
    obtain ⟨m,hu,hm⟩ := t_compat_eqs_t_unify s x y sx ⟨hc,he⟩
    obtain ⟨si,hi,hs⟩ := ih m sx ⟨hm,ht⟩
    exact ⟨si,⟨m,hu,hi⟩,hs⟩

/- HOL4: !ls s sx.
  t_wfs s ∧
  pure_add_constraints s ls sx
  ⇒
  EVERY (\x,y. t_walkstar sx x = t_walkstar sx y) ls -/
theorem t_compat_pure_add_constraints_2 :
    ∀ ls s sx,
    t_wfs s ∧
    pure_add_constraints s ls sx →
    EVERY (fun (x,y) => t_walkstar sx x = t_walkstar sx y) ls := by 
  intro ls s sx h
  have he := pure_add_constraints_apply _ _ _ h
  clear h
  induction ls with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨x,y⟩
    simp only [MAP, List.map_cons, List.cons.injEq, Function.comp_apply] at he
    exact ⟨he.1, ih he.2⟩

/- HOL4: !constraints s s' s''.
   t_wfs s ∧
   pure_add_constraints s constraints s' ∧
   pure_add_constraints s constraints s'' ⇒ s' = s'' -/
theorem pure_add_constraints_functional :
    ∀ constraints s s' s'',
    t_wfs s ∧
    pure_add_constraints s constraints s' ∧
    pure_add_constraints s constraints s'' → s' = s'' := by 
  intro cs
  suffices ∀ s a b, pure_add_constraints s cs a → pure_add_constraints s cs b → a = b from
    fun s a b ⟨_,h,k⟩ => this s a b h k
  induction cs with
  | nil => exact fun _ _ _ h k => h.symm.trans k
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    rintro s a b ⟨m,hm,h⟩ ⟨n,hn,k⟩
    cases Option.some.inj (hm.symm.trans hn)
    exact ih m a b h k

/- HOL4: t_wfs s ∧
  pure_add_constraints s (a++b) sx
  ⇒
  ?si. pure_add_constraints s (b++a) si ∧
       t_compat si sx -/
theorem pure_add_constraints_swap_lemma :
    t_wfs s ∧
    pure_add_constraints s (a ++ b) sx →
    ∃ si, pure_add_constraints s (b ++ a) si ∧
    t_compat si sx := by 
  intro h
  have he := t_compat_pure_add_constraints_2 _ _ _ h
  have hc := (pure_add_constraints_success _ _ _ h).2.2.1
  apply t_compat_pure_add_constraints_1 _ _ _ ⟨hc, ?_⟩
  have app {α : Type} (p : α → Prop) (xs ys : List α) :
      EVERY p (xs ++ ys) ↔ EVERY p xs ∧ EVERY p ys := by
    induction xs with
    | nil => simp [EVERY]
    | cons x xs ih => simp [EVERY, ih, and_assoc]
  exact app _ _ _ |>.2 (app _ _ _ |>.1 he).symm

/- HOL4: t_wfs s ∧
  pure_add_constraints s (a++b) sx
  ⇒
  ?si. pure_add_constraints s (b++a) si ∧
       t_compat si sx ∧
       t_compat sx si -/
theorem pure_add_constraints_swap :
    t_wfs s ∧
    pure_add_constraints s (a ++ b) sx →
    ∃ si, pure_add_constraints s (b ++ a) si ∧
    t_compat si sx ∧
    t_compat sx si := by 
  rintro ⟨hw, h⟩
  obtain ⟨m,hm,hmx⟩ := pure_add_constraints_swap_lemma ⟨hw,h⟩
  obtain ⟨r,hr,hrm⟩ := pure_add_constraints_swap_lemma ⟨hw,hm⟩
  cases pure_add_constraints_functional _ _ _ _ ⟨hw,h,hr⟩
  exact ⟨m,hm,hmx,hrm⟩

/- HOL4: (check_t lim {} (n) ∧
   WF (t_vR s) )⇒
   WF (t_vR (s |+ (uvar,n))) -/
theorem extend_t_vR_WF :
    (check_t lim EMPTY (n) ∧
    WF (t_vR s)) →
    WF (t_vR (FUPDATE s (uvar,n))) := by 
  rintro ⟨hc,hw⟩ B hb
  obtain ⟨x,hx,hmin⟩ := hw B hb
  refine ⟨x,hx,?_⟩
  intro y hy
  rw [t_vR_eqn] at hy
  by_cases he : x = uvar
  · simp [FLOOKUP,FUPDATE,he] at hy
    exact False.elim ((check_t_t_vars _ _ _ hc) y hy)
  · apply hmin y
    rw [t_vR_eqn]
    simpa [FLOOKUP,FUPDATE,he] using hy

/- HOL4: (!t s v lim. t_wfs s ∧ check_t lim {} t ⇒ ¬ t_oc s t v) ∧
  (!ts s t v lim. t_wfs s ∧ EVERY (check_t lim {}) ts ⇒ ~ EXISTS (\t. t_oc s t v) ts) -/
theorem not_t_oc {α : Type} :
    (∀ t s v lim, t_wfs s ∧ check_t lim EMPTY t → ¬ t_oc s t v) ∧
    (∀ ts s (t : α) v lim, t_wfs s ∧ EVERY (check_t lim EMPTY) ts → ¬ EXISTS (fun t => t_oc s t v) ts) := by 
  have h (ty : infer_t) (s : fmap Nat infer_t) (v lim : Nat) (hw : t_wfs s) :
      check_t lim EMPTY ty → ¬ t_oc s ty v := by
    induction ty using infer_t.rec (motive_2 := fun ts => EVERY (check_t lim EMPTY) ts →
        ¬ EXISTS (fun t => t_oc s t v) ts) with
    | Infer_Tuvar k => simp [check_t,EMPTY]
    | Infer_Tvar_db k => simp [t_oc_eqn s hw, t_walk_eqn.2.2]
    | Infer_Tapp ts c ih =>
      rw [t_oc_eqn s hw, t_walk_eqn.2.1, check_t]
      exact fun h => ih ((Aux.EVERY_iff _ _).2 h)
    | nil => simp [EXISTS]
    | cons t ts ih it =>
      rename_i hc
      intro ho
      exact ho.elim (ih hc.1) (it hc.2)
  refine ⟨fun t s v n ⟨hw,hc⟩ => h t s v n hw hc, ?_⟩
  rintro ts s _ v n ⟨hw,hc⟩ ho
  obtain ⟨t,ht,hot⟩ := (Aux.EXISTS_iff _ _).1 ho
  exact h t s v n hw ((Aux.EVERY_iff _ _).1 hc _ ht) hot

/- HOL4: FDOM s = count next_uvar ⇒
   FDOM (s |+ (next_uvar, n)) = count (SUC next_uvar) -/
theorem FDOM_extend {α : Type} (s : fmap Nat α) (n : α) :
    FDOM s = count next_uvar →
    FDOM (FUPDATE s (next_uvar, n)) = count (Nat.succ next_uvar) := by 
  intro h
  funext k
  have hk := congrFun h k
  change ((s.look k).isSome = true) = (k < next_uvar) at hk
  by_cases he : k = next_uvar
  · subst k; simp [FDOM, FUPDATE, count]
  · simp [FDOM, FUPDATE, count, he, hk]
    omega

/- HOL4: !s ts next_uvar lim.
  t_wfs s ∧
  FDOM s = count next_uvar ∧
  EVERY (check_freevars lim []) ts
  ⇒
  let tys = MAP ( λn. (next_uvar+n)) (COUNT_LIST (LENGTH ts)) in
  let targs = MAP unconvert_t ts in
  let constraints = ZIP ((MAP Infer_Tuvar tys),targs) in
  let extension = ZIP (tys,targs) in
  pure_add_constraints s constraints (s|++extension) -/
theorem pure_add_constraints_exists :
    ∀ s ts next_uvar lim,
    t_wfs s ∧
    FDOM s = count next_uvar ∧
    EVERY (check_freevars lim []) ts →
    let tys := MAP ( fun n => (next_uvar + n)) (COUNT_LIST (LENGTH ts))
    let targs := MAP unconvert_t ts
    let constraints := ZIP ((MAP Infer_Tuvar tys),targs)
    let extension := ZIP (tys,targs)
    pure_add_constraints s constraints (FUPDATE_LIST s extension) := by 
  intro s ts
  induction ts generalizing s with
  | nil => intro k n _; simp [COUNT_LIST,LENGTH,MAP,ZIP,FUPDATE_LIST,pure_add_constraints]
  | cons t ts ih =>
    rintro k n ⟨hw,hd,ht,hts⟩
    have hc := check_freevars_to_check_t n t () ht
    have hnot : ¬ FDOM s k := by rw [hd]; exact Nat.lt_irrefl _
    have hlook : FLOOKUP s k = none := by
      cases he : s.look k <;> simp_all [FLOOKUP,FDOM]
    have hwalk : t_walk s (Infer_Tuvar k) = Infer_Tuvar k := by
      rw [t_walk_eqn.1,t_vwalk_eqn s hw,hlook]
    have hu : t_unify s (Infer_Tuvar k) (unconvert_t t) = some (FUPDATE s (k,unconvert_t t)) := by
      have hno := (not_t_oc (α := Unit)).1 _ s k n ⟨hw,hc⟩
      generalize he : unconvert_t t = u at hc hno ⊢
      rw [t_unify_eqn _ _ _ hw,hwalk]
      cases u with
      | Infer_Tuvar => simp [check_t,EMPTY] at hc
      | Infer_Tapp => simp [t_walk_eqn.2.1,t_ext_s_check_eqn,hno]
      | Infer_Tvar_db => simp [t_walk_eqn.2.2,t_ext_s_check_eqn,hno]
    have hs := (t_unify_unifier _ _ _ _ ⟨hw,hu⟩).1
    have tail := ih (FUPDATE s (k,unconvert_t t)) (k+1) n ⟨hs,FDOM_extend _ _ hd,hts⟩
    have shift : (fun x => k + (x + 1)) = (fun x => k + 1 + x) := by funext x; omega
    simp only [LENGTH,List.length_cons,COUNT_LIST,MAP,List.map_cons,List.map_map,Function.comp_def,
      Nat.add_zero,Nat.succ_eq_add_one,shift,ZIP,FUPDATE_LIST,List.foldl_cons] at tail ⊢
    exact ⟨_,hu,tail⟩

/- HOL4: t_wfs s ⇒
  !tvs (uvars:num ->bool) t. check_t tvs {} (t_walkstar s t) ⇒ check_t tvs (FDOM s) t -/
theorem check_t_t_walkstar :
    t_wfs s →
    ∀ tvs (uvars : Nat → Prop) t, check_t tvs EMPTY (t_walkstar s t) → check_t tvs (FDOM s) t := by 
  intro hw tvs _ t h
  have hu : UNION EMPTY (FDOM s) = FDOM s := by funext k; simp [UNION, EMPTY]
  simpa only [hu] using t_walkstar_uncheck s t tvs EMPTY ⟨h,hw⟩

/- HOL4: t_wfs s ⇒
(!t.(!uv. uv ∈ FDOM s ⇒ check_t 0 {} (t_walkstar s (Infer_Tuvar uv)))
⇒
t_walkstar (infer_deBruijn_inc tvs o_f s) t = t_walkstar s t) ∧
(!ts. (!t.(!uv. uv ∈ FDOM s ⇒ check_t 0 {} (t_walkstar s (Infer_Tuvar uv)))
⇒
EVERY (\t. t_walkstar (infer_deBruijn_inc tvs o_f s) t = t_walkstar s t) ts)) -/
theorem t_walkstar_ignore_inc {α : Type} :
    t_wfs s →
    (∀ t,(∀ uv, uv ∈ FDOM s → check_t 0 EMPTY (t_walkstar s (Infer_Tuvar uv))) →
    t_walkstar (o_f (infer_deBruijn_inc tvs) s) t = t_walkstar s t) ∧
    (∀ ts, (∀ (t : α),(∀ uv, uv ∈ FDOM s → check_t 0 EMPTY (t_walkstar s (Infer_Tuvar uv))) →
    EVERY (fun t => t_walkstar (o_f (infer_deBruijn_inc tvs) s) t = t_walkstar s t) ts)) := by 
  intro hw
  let s' := o_f (infer_deBruijn_inc tvs) s
  have hw' := inc_wfs tvs s hw
  have allEq (ty : infer_t) (hg : ∀ uv, uv ∈ FDOM s → check_t 0 EMPTY (t_walkstar s (Infer_Tuvar uv))) :
      t_walkstar s' ty = t_walkstar s ty := by
    induction ty using infer_t.rec (motive_2 := fun ts => MAP (t_walkstar s') ts = MAP (t_walkstar s) ts) with
    | Infer_Tuvar k =>
      rw [show t_walkstar s' (Infer_Tuvar k) = _ from walkstar_inc2 tvs s k hw]
      by_cases hk : k ∈ FDOM s
      · exact check_t_deBruijn_inc _ _ (check_t_more5.1 _ _ _ (hg k hk) _ (fun _ _ => True.intro))
      · rw [(t_walkstar_tuvar_props s k hw).1 hk]
        simp [infer_deBruijn_inc]
    | Infer_Tvar_db k => rw [(t_walkstar_eqn1 s' k [] 0 hw').1,(t_walkstar_eqn1 s k [] 0 hw).1]
    | Infer_Tapp ts c ih => rw [(t_walkstar_eqn1 s' 0 ts c hw').2,(t_walkstar_eqn1 s 0 ts c hw).2,ih]
    | nil => rfl
    | cons t ts ih it => simp [MAP,ih,it]
  exact ⟨allEq,fun ts _ hg => (Aux.EVERY_iff _ ts).2 (fun t _ => allEq t hg)⟩

/- HOL4: set (MAP FST ls) ∩ (FDOM s) = {}
  ⇒
  s SUBMAP (s|++ls) -/
theorem SUBMAP_FUPDATE_LIST_NON_EXIST {α β : Type} (s : fmap α β) [Nonempty β] (ls : List (α × β)) :
    INTER (LIST_TO_SET (MAP Prod.fst ls)) (FDOM s) = EMPTY →
    SUBMAP s (FUPDATE_LIST s ls) := by 
  intro he x hx
  have hnot : x ∉ ls.map Prod.fst := by
    intro hm
    have hf : INTER (LIST_TO_SET (MAP Prod.fst ls)) (FDOM s) x := ⟨hm,hx⟩
    rw [he] at hf
    exact hf
  have look (l : List (α × β)) (m : fmap α β) (h : x ∉ l.map Prod.fst) :
      (FUPDATE_LIST m l).look x = m.look x := by
    induction l generalizing m with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at h
      change (FUPDATE_LIST (FUPDATE m p) l).look x = m.look x
      rw [ih _ h.2]
      simp [FUPDATE,h.1]
  simpa only [FDOM,FAPPLY,look _ _ hnot] using And.intro hx (Eq.refl (FAPPLY s x))

/- HOL4: t_wfs s ⇒
  !t. t_vwalk (infer_deBruijn_inc 0 o_f s) t = t_vwalk s t -/
theorem t_vwalk_o_f_id :
    t_wfs s →
    ∀ t, t_vwalk (o_f (infer_deBruijn_inc 0) s) t = t_vwalk s t := by 
  intro _ t
  have he : o_f (infer_deBruijn_inc 0) s = s := by
    cases s
    simp [o_f, infer_deBruijn_inc0_id, id_def]
  rw [he]

/- HOL4: t_wfs s ⇒
  !t. t_walkstar ((infer_deBruijn_inc 0) o_f s) t  = t_walkstar s t -/
theorem t_walkstar_o_f_id :
    t_wfs s →
    ∀ t, t_walkstar (o_f (infer_deBruijn_inc 0) s) t  = t_walkstar s t := by 
  intro _ t
  have he : o_f (infer_deBruijn_inc 0) s = s := by
    cases s
    simp [o_f, infer_deBruijn_inc0_id, id_def]
  rw [he]

/- HOL4: (!t. deBruijn_subst 0 [] t = t) ∧
  (!ts. MAP (deBruijn_subst 0 []) ts = ts) -/
theorem deBruijn_subst_id :
    (∀ t, deBruijn_subst 0 [] t = t) ∧
    (∀ ts, MAP (deBruijn_subst 0 []) ts = ts) := by 
  have h (ty : typeSystem.t) : deBruijn_subst 0 [] ty = ty := by
    induction ty using typeSystem.t.rec (motive_2 := fun ts => MAP (deBruijn_subst 0 []) ts = ts) <;>
      simp_all [deBruijn_subst,MAP,LENGTH]
  exact ⟨h,fun ts => by simp [MAP, List.map_congr_left (f := deBruijn_subst 0 []) (g := id) (fun x _ => h x)]⟩

/- HOL4: tscheme_approx tvs s t1 t2 ∧ t_compat s s' ∧ FDOM s ⊆ FDOM s' ⇒
  tscheme_approx tvs s' t1 t2 -/
theorem tscheme_approx_weakening2 :
    tscheme_approx tvs s t1 t2 ∧ t_compat s s' ∧ SUBSET (FDOM s) (FDOM s') →
    tscheme_approx tvs s' t1 t2 := by 
  rintro ⟨⟨xs, hl, hcheck, h⟩, hc, hsub⟩
  refine ⟨xs,hl,check_t_more5.2 _ _ _ hcheck _ hsub, ?_⟩
  intro ys hy
  rw [← hc.2.2 _, ← hc.2.2 (infer_deBruijn_subst _ t2.2), h ys hy]

/- HOL4: t_compat s s' ∧
  FDOM s ⊆ FDOM s' ∧
  t_wfs s' ∧
  env_rel_complete s ienv tenv tenvE ⇒
  env_rel_complete s' ienv tenv tenvE -/
theorem env_rel_complete_t_compat :
    t_compat s s' ∧
    SUBSET (FDOM s) (FDOM s') ∧
    t_wfs s' ∧
    env_rel_complete s ienv tenv tenvE →
    env_rel_complete s' ienv tenv tenvE := by 
  rintro ⟨hc, hs, _, h1, h2, h3, h⟩
  refine ⟨h1,h2,h3,?_⟩
  intro x n t hx
  obtain ⟨hf, m, t', hl, ha⟩ := h x n t hx
  exact ⟨hf,m,t',hl,tscheme_approx_weakening2 ⟨ha,hc,hs⟩⟩

/- HOL4: (!x. A ≠ SOME x) ⇒ A = NONE -/
theorem NOT_SOME_NONE {α : Type} (A : Option α) :
    (∀ x, A ≠ some x) → A = none := by cases A <;> simp

/- HOL4: !s s'. s SUBMAP s' ∧ t_wfs s ∧ t_wfs s'
⇒
(!h. t_walk s (t_walkstar s' h) = t_walkstar s' h) ∧
(!hs. MAP ((t_walk s) o t_walkstar s') hs = MAP (t_walkstar s') hs) -/
theorem t_walk_submap_walkstar :
    ∀ s s', SUBMAP s s' ∧ t_wfs s ∧ t_wfs s' →
    (∀ h, t_walk s (t_walkstar s' h) = t_walkstar s' h) ∧
    (∀ hs, MAP ((t_walk s) ∘ t_walkstar s') hs = MAP (t_walkstar s') hs) := by 
  rintro a b ⟨hs,ha,hb⟩
  have hh (t : infer_t) : t_walk a (t_walkstar b t) = t_walkstar b t := by
    generalize he : t_walkstar b t = z
    cases z with
    | Infer_Tapp ts c => exact t_walk_eqn.2.1 _ _ _
    | Infer_Tvar_db k => exact t_walk_eqn.2.2 _ _
    | Infer_Tuvar k =>
      have hn : k ∉ FDOM b := (t_walkstar_vars_notin b hb t k) (by
        rw [he, t_vars_eqn.2.2]; exact List.Mem.head _)
      have hl : a.look k = none := by
        cases h : a.look k with
        | none => rfl
        | some v => exact False.elim (hn ((hs k (by simp [FDOM,h])).1))
      rw [t_walk_eqn.1, t_vwalk_eqn a ha]
      simp [FLOOKUP,hl]
  exact ⟨hh, fun ts => List.map_congr_left (fun t _ => hh t)⟩

/- HOL4: !s s' h t constraints s''.
pure_add_constraints s (constraints ++ [h,t]) s'' ⇒
(?s'. pure_add_constraints s constraints s' ∧
t_unify s' h t = SOME s'') -/
theorem t_unify_to_pure_add_constraints {α : Type} :
    ∀ s (s' : α) h t constraints s'',
    pure_add_constraints s (constraints ++ [(h,t)]) s'' →
    (∃ s', pure_add_constraints s constraints s' ∧
    t_unify s' h t = some s'') := by 
  intro s _ h t cs s'' hx
  obtain ⟨m,hm,hu⟩ := (pure_add_constraints_append _ _ _ _).1 hx
  obtain ⟨r,hr,rfl⟩ := hu
  exact ⟨m,hm,hr⟩

/- HOL4: !l t1 t2 st st' x.
  add_constraint l t1 t2 st = (M_success x, st') ⇔
  x = () ∧
  pure_add_constraints st.subst [t1,t2] st'.subst ∧
  st'.next_uvar = st.next_uvar ∧
  st'.next_id = st.next_id -/
theorem add_constraint_success2 :
    ∀ l t1 t2 (st : infer_st) (st' : infer_st) x,
    add_constraint l t1 t2 st = (M_success x, st') ↔
    x = () ∧
    pure_add_constraints st.subst [(t1,t2)] st'.subst ∧
    st'.next_uvar = st.next_uvar ∧
    st'.next_id = st.next_id := by 
  intro l a b st st' x
  rw [add_constraint_success]
  cases st; cases st'
  simp [pure_add_constraints, infer_st.mk.injEq, and_comm, and_left_comm, and_assoc, eq_comm]

/- HOL4: (?st'. (pure_add_constraints st.subst ls st'.subst ∧ st'.next_uvar = x1 ∧ st'.next_id = x2) ∧
(pure_add_constraints st'.subst ls' st''.subst ∧ y1 = st'.next_uvar ∧ y2 = st'.next_id))
⇔
pure_add_constraints st.subst (ls++ls') st''.subst ∧ y1 = x1 ∧ y2 = x2 -/
theorem pure_add_constraints_combine (st st'' : infer_st) :
    (∃ (st' : infer_st), (pure_add_constraints st.subst ls st'.subst ∧ st'.next_uvar = x1 ∧ st'.next_id = x2) ∧
    (pure_add_constraints st'.subst ls' st''.subst ∧ y1 = st'.next_uvar ∧ y2 = st'.next_id))
    ↔
    pure_add_constraints st.subst (ls ++ ls') st''.subst ∧ y1 = x1 ∧ y2 = x2 := by 
  rw [pure_add_constraints_append]
  constructor
  · rintro ⟨m, ⟨h1,h2,h3⟩, h4,h5,h6⟩
    exact ⟨⟨_,h1,h4⟩, h5.trans h2, h6.trans h3⟩
  · rintro ⟨⟨m,h1,h2⟩,rfl,rfl⟩
    exact ⟨⟨_,m,_⟩, ⟨h1,rfl,rfl⟩,h2,rfl,rfl⟩

/- HOL4: (!s t t'.
  t_wfs s ⇒
  t_walkstar s t = t_walkstar s t' ⇒
  t_unify s t t' = SOME s) ∧
  (!s ts ts'.
  t_wfs s ⇒
  MAP (t_walkstar s) ts = MAP (t_walkstar s) ts' ⇒
  ts_unify s ts ts' = SOME s) -/
theorem t_unify_ignore :
    (∀ s t t',
    t_wfs s →
    t_walkstar s t = t_walkstar s t' →
    t_unify s t t' = some s) ∧
    (∀ s ts ts',
    t_wfs s →
    MAP (t_walkstar s) ts = MAP (t_walkstar s) ts' →
    ts_unify s ts ts' = some s) := by 
  apply t_unify_strongind (fun s x y => t_walkstar s x = t_walkstar s y → t_unify s x y = some s)
    (fun s xs ys => MAP (t_walkstar s) xs = MAP (t_walkstar s) ys → ts_unify s xs ys = some s)
  constructor
  · rintro s x y ⟨hw,ih⟩ he
    rw [t_walkstar_eqn s hw x,t_walkstar_eqn s hw y] at he
    rw [t_unify_eqn x y s hw]
    cases hx : t_walk s x <;> cases hy : t_walk s y <;> simp [hx,hy] at he ⊢ <;> try subst_vars <;> try simp_all
  · rintro s xs ys ⟨hw,it,ih⟩ he
    cases xs <;> cases ys <;> simp only [MAP,List.map_nil,List.map_cons,List.cons.injEq,reduceCtorEq] at he
    · rfl
    · have hu := ih _ _ _ _ ⟨rfl,rfl⟩ he.1
      simpa [ts_unify,hu] using it _ _ _ _ _ ⟨⟨rfl,rfl⟩,hu⟩ he.2

/- HOL4: !s ls. t_wfs s ∧ EVERY (λx,y. t_walkstar s x = t_walkstar s y) ls
  ⇒ pure_add_constraints s ls s -/
theorem pure_add_constraints_ignore :
    ∀ s ls, t_wfs s ∧ EVERY (fun (x,y) => t_walkstar s x = t_walkstar s y) ls
    → pure_add_constraints s ls s := by 
  intro s ls
  induction ls with
  | nil => intro _; rfl
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    rintro ⟨hw,he,ht⟩
    exact ⟨s,t_unify_ignore.1 s x y hw he, ih ⟨hw,ht⟩⟩

/- HOL4: t_compat a b
  ⇒
  ∀uv. uv ∈ FDOM a ∧
       check_t tvs {} (t_walkstar a (Infer_Tuvar uv))
       ⇒ uv ∈ FDOM b ∧
         check_t tvs {} (t_walkstar b (Infer_Tuvar uv)) -/
theorem t_compat_ground :
    t_compat a b →
    ∀ uv, uv ∈ FDOM a ∧
    check_t tvs EMPTY (t_walkstar a (Infer_Tuvar uv))
    → uv ∈ FDOM b ∧
    check_t tvs EMPTY (t_walkstar b (Infer_Tuvar uv)) := by 
  rintro hc uv ⟨hd, hg⟩
  have he := (hc.2.2 (Infer_Tuvar uv)).symm.trans (t_walkstar_no_vars _ _ _ ⟨hc.2.1,hg⟩)
  refine ⟨?_,he ▸ hg⟩
  apply Classical.byContradiction
  intro hn
  have hx := (t_walkstar_tuvar_props b uv hc.2.1).1 hn
  rw [← he, hx] at hg
  simpa [check_t, EMPTY] using hg

/- HOL4: t_wfs s ∧ t_walkstar s x = Infer_Tuvar uv
  ⇒
  ?k. x = Infer_Tuvar k ∧
      (k = uv ⇒ k ∉ FDOM s) ∧
      (k ≠ uv ⇒ k ∈ FDOM s) -/
theorem t_walkstar_tuvar_props2 :
    t_wfs s ∧ t_walkstar s x = Infer_Tuvar uv →
    ∃ k, x = Infer_Tuvar k ∧
    (k = uv → k ∉ FDOM s) ∧
    (k ≠ uv → k ∈ FDOM s) := by 
  rintro ⟨hw,he⟩
  cases x with
  | Infer_Tvar_db i =>
    rw [(t_walkstar_eqn1 s i [] 0 hw).1] at he
    contradiction
  | Infer_Tapp ts c =>
    rw [(t_walkstar_eqn1 s 0 ts c hw).2] at he
    contradiction
  | Infer_Tuvar k =>
    refine ⟨k,rfl,?_,?_⟩
    · rintro rfl; exact (t_walkstar_tuvar_props _ _ hw).2 he
    · intro hn; apply Classical.byContradiction; intro hd
      exact hn (infer_t.Infer_Tuvar.inj (((t_walkstar_tuvar_props _ _ hw).1 hd).symm.trans he))

/- HOL4: (!t.
  t_wfs s ∧
  (!uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  check_t 0 uvars t
  ⇒
  check_t n (uvars ∩ (COMPL (FDOM s))) (t_walkstar s t)) ∧
  (!ts.
  t_wfs s ∧
  (!uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  EVERY (check_t 0 uvars) ts
  ⇒
  EVERY (check_t n (uvars ∩ (COMPL (FDOM s)))) (MAP (t_walkstar s) ts)) -/
theorem check_t_less :
    (∀ t,
    t_wfs s ∧
    (∀ uv, uv ∈ FDOM s → check_t n EMPTY (t_walkstar s (Infer_Tuvar uv))) ∧
    check_t 0 uvars t →
    check_t n (INTER uvars (COMPL (FDOM s))) (t_walkstar s t)) ∧
    (∀ ts,
    t_wfs s ∧
    (∀ uv, uv ∈ FDOM s → check_t n EMPTY (t_walkstar s (Infer_Tuvar uv))) ∧
    EVERY (check_t 0 uvars) ts →
    EVERY (check_t n (INTER uvars (COMPL (FDOM s)))) (MAP (t_walkstar s) ts)) := by 
  have h (ty : infer_t) (hw : t_wfs s) (hg : ∀ uv, uv ∈ FDOM s → check_t n EMPTY (t_walkstar s (Infer_Tuvar uv))) :
      check_t 0 uvars ty → check_t n (INTER uvars (COMPL (FDOM s))) (t_walkstar s ty) := by
    induction ty using infer_t.rec (motive_2 := fun ts => EVERY (check_t 0 uvars) ts →
      EVERY (check_t n (INTER uvars (COMPL (FDOM s)))) (MAP (t_walkstar s) ts)) with
    | Infer_Tuvar k =>
      intro hc
      by_cases hk : k ∈ FDOM s
      · exact check_t_more5.1 _ _ _ (hg k hk) _ (fun _ h => False.elim h)
      · rw [(t_walkstar_tuvar_props s k hw).1 hk]
        simp only [check_t] at hc ⊢
        exact ⟨hc,hk⟩
    | Infer_Tvar_db k => simp [check_t]
    | Infer_Tapp ts c ih =>
      rw [(t_walkstar_eqn1 s 0 ts c hw).2,check_t,check_t]
      exact fun hc => (Aux.EVERY_iff _ _).1 (ih ((Aux.EVERY_iff _ _).2 hc))
    | nil => simp [MAP,EVERY]
    | cons t ts ih it => rename_i hc; exact ⟨ih hc.1,it hc.2⟩
  refine ⟨fun t ⟨hw,hg,hc⟩ => h t hw hg hc,?_⟩
  rintro ts ⟨hw,hg,hc⟩
  apply (Aux.EVERY_iff _ _).2
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact h t hw hg ((Aux.EVERY_iff _ _).1 hc t ht)

/- HOL4: (!uv. uv ∈ FDOM a ⇒ check_t n {} (t_walkstar a (Infer_Tuvar uv))) ∧
  t_compat a b ∧
  t_compat b a
  ⇒
  (!uv. uv ∈ FDOM b ⇒ check_t n {} (t_walkstar b (Infer_Tuvar uv))) ∧
  FDOM a = FDOM b ∧
  ((!t. t_walkstar a t= t_walkstar b t) ∧
  (!ts. MAP (t_walkstar a) ts = MAP (t_walkstar b) ts)) -/
theorem t_compat_bi_ground :
    (∀ uv, uv ∈ FDOM a → check_t n EMPTY (t_walkstar a (Infer_Tuvar uv))) ∧
    t_compat a b ∧
    t_compat b a →
    (∀ uv, uv ∈ FDOM b → check_t n EMPTY (t_walkstar b (Infer_Tuvar uv))) ∧
    FDOM a = FDOM b ∧
    ((∀ t, t_walkstar a t= t_walkstar b t) ∧
    (∀ ts, MAP (t_walkstar a) ts = MAP (t_walkstar b) ts)) := by 
  rintro ⟨hg,hab,hba⟩
  have varEq (v : Nat) : t_walkstar a (Infer_Tuvar v) = t_walkstar b (Infer_Tuvar v) := by
    by_cases hv : v ∈ FDOM a
    · exact ((hab.2.2 _).symm.trans (t_walkstar_no_vars _ _ _ ⟨hab.2.1,hg _ hv⟩)).symm
    · have he := (t_walkstar_tuvar_props _ _ hab.1).1 hv
      have hx := (hba.2.2 (Infer_Tuvar v)).trans he
      obtain ⟨k,hk,_,hne⟩ := t_walkstar_tuvar_props2 ⟨hab.1,hx⟩
      by_cases eq : k = v
      · simpa [he,hk,eq]
      · have hc := hg k (hne eq)
        rw [hk] at hx
        rw [hx] at hc
        simp [check_t,EMPTY] at hc
  have hd : FDOM a = FDOM b := by
    funext v
    apply propext
    have h1 := t_walkstar_tuvar_props a v hab.1
    have h2 := t_walkstar_tuvar_props b v hab.2.1
    rw [varEq] at h1
    change v ∈ FDOM a ↔ v ∈ FDOM b
    have hn := h1.trans h2.symm
    grind only
  have allEq (ty : infer_t) : t_walkstar a ty = t_walkstar b ty := by
    induction ty using infer_t.rec (motive_2 := fun ts => MAP (t_walkstar a) ts = MAP (t_walkstar b) ts) with
    | Infer_Tuvar k => exact varEq k
    | Infer_Tvar_db k => rw [(t_walkstar_eqn1 a k [] 0 hab.1).1,(t_walkstar_eqn1 b k [] 0 hab.2.1).1]
    | Infer_Tapp ts c ih => rw [(t_walkstar_eqn1 a 0 ts c hab.1).2,(t_walkstar_eqn1 b 0 ts c hab.2.1).2,ih]
    | nil => rfl
    | cons x xs ih it => simp [MAP,ih,it]
  exact ⟨fun v hv => varEq v ▸ hg v (hd ▸ hv), hd, allEq, fun ts => List.map_congr_left (fun t _ => allEq t)⟩

/- HOL4: t_wfs st.subst ∧
  t_wfs s ∧
  pure_add_constraints st.subst constraints s ∧
  (∀uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  check_freevars n [] t ∧
  FDOM s = count st.next_uvar ⇒
  let s' = s|++[(st.next_uvar,unconvert_t t)] in
  t_wfs s' ∧
  pure_add_constraints s [Infer_Tuvar st.next_uvar,unconvert_t t] s' ∧
  s SUBMAP s' ∧
  st.subst SUBMAP s' ∧
  pure_add_constraints st.subst
    (constraints ++ [(Infer_Tuvar st.next_uvar,unconvert_t t)]) s' ∧
  FDOM s' = count (st.next_uvar +1) ∧
  t_walkstar s' (Infer_Tuvar st.next_uvar) = unconvert_t t ∧
  ∀uv. uv ∈ FDOM s' ⇒ check_t n {} (t_walkstar s' (Infer_Tuvar uv)) -/
theorem extend_one_props (st : infer_st) (t : typeSystem.t) :
    t_wfs st.subst ∧
    t_wfs s ∧
    pure_add_constraints st.subst constraints s ∧
    (∀ uv, uv ∈ FDOM s → check_t n EMPTY (t_walkstar s (Infer_Tuvar uv))) ∧
    check_freevars n [] t ∧
    FDOM s = count st.next_uvar →
    let s' := FUPDATE_LIST s [(st.next_uvar,unconvert_t t)]
    t_wfs s' ∧
    pure_add_constraints s [(Infer_Tuvar st.next_uvar,unconvert_t t)] s' ∧
    SUBMAP s s' ∧
    SUBMAP st.subst s' ∧
    pure_add_constraints st.subst
    (constraints ++ [(Infer_Tuvar st.next_uvar,unconvert_t t)]) s' ∧
    FDOM s' = count (st.next_uvar +1) ∧
    t_walkstar s' (Infer_Tuvar st.next_uvar) = unconvert_t t ∧
    ∀ uv, uv ∈ FDOM s' → check_t n EMPTY (t_walkstar s' (Infer_Tuvar uv)) := by 
  rintro ⟨hw,hs,hcs,hg,hc,hd⟩
  let k := st.next_uvar
  let u := unconvert_t t
  let s' := FUPDATE s (k,u)
  have hu : pure_add_constraints s [(Infer_Tuvar k,u)] s' := by
    simpa [k,u,s',MAP,LENGTH,COUNT_LIST,ZIP,FUPDATE_LIST] using
      pure_add_constraints_exists s [t] st.next_uvar n ⟨hs,hd,hc,True.intro⟩
  have hb := (pure_add_constraints_append _ _ _ _).2 ⟨s,hcs,hu⟩
  have hsub := pure_add_constraints_success _ _ _ ⟨hs,hu⟩
  have h' : t_wfs s' := hsub.2.2.2
  have hsub' := (pure_add_constraints_success _ _ _ ⟨hw,hb⟩).1
  obtain ⟨ss,he,rfl'⟩ := hu
  have eqs : ss = s' := rfl'
  subst ss
  have checked : check_t n EMPTY u := check_freevars_to_check_t n t () hc
  have hwalk := (t_unify_unifier _ _ _ _ ⟨hs,he⟩).2.2.trans (t_walkstar_no_vars _ _ _ ⟨h',checked⟩)
  refine ⟨h',⟨_,he,rfl⟩,hsub.1,hsub',hb,FDOM_extend _ _ hd,hwalk,?_⟩
  intro v hv
  change FDOM s' v at hv
  change check_t n EMPTY (t_walkstar s' (Infer_Tuvar v))
  by_cases e : v = k
  · simpa [e,hwalk] using checked
  · have ho : FDOM s v := by simpa [s',FUPDATE,FDOM,e] using hv
    rw [t_walkstar_SUBMAP _ _ _ ⟨hsub.1,h'⟩,t_walkstar_no_vars _ _ _ ⟨h',hg v ho⟩]
    exact hg v ho

/- HOL4: t_wfs s' ∧
  s SUBMAP s' ∧
  check_t n {} (t_walkstar s h)
  ⇒
  t_walkstar s h = t_walkstar s' h -/
theorem submap_t_walkstar_replace :
    t_wfs s' ∧
    SUBMAP s s' ∧
    check_t n EMPTY (t_walkstar s h) →
    t_walkstar s h = t_walkstar s' h := by 
  rintro ⟨hw,hs,h⟩
  rw [t_walkstar_SUBMAP s s' _ ⟨hs,hw⟩, t_walkstar_no_vars n _ _ ⟨hw,h⟩]

/- HOL4: !st constraints s ts n.
  t_wfs st.subst ∧
  t_wfs s ∧
  pure_add_constraints st.subst constraints s ∧
  (∀uv. uv ∈ FDOM s ⇒ check_t n {} (t_walkstar s (Infer_Tuvar uv))) ∧
  EVERY (check_freevars n []) ts ∧
  FDOM s = count st.next_uvar ⇒
  let tys = MAP ( λn. (st.next_uvar+n)) (COUNT_LIST (LENGTH ts)) in
  let targs = MAP unconvert_t ts in
  let new_constraints = ZIP ((MAP Infer_Tuvar tys),targs) in
  let extension = ZIP (tys,targs) in
  let s' = s|++extension in
  pure_add_constraints s new_constraints s' ∧
  pure_add_constraints st.subst (constraints++new_constraints) s' ∧
  t_wfs s' ∧
  s SUBMAP s' ∧
  st.subst SUBMAP s' ∧
  FDOM s' = count (st.next_uvar +LENGTH ts) ∧
  (∀n. n<LENGTH ts ⇒
  t_walkstar s' (Infer_Tuvar (st.next_uvar+n)) = EL n targs) ∧
  ∀uv. uv ∈ FDOM s' ⇒ check_t n {} (t_walkstar s' (Infer_Tuvar uv)) -/
theorem extend_multi_props :
    ∀ (st : infer_st) constraints s ts n,
    t_wfs st.subst ∧
    t_wfs s ∧
    pure_add_constraints st.subst constraints s ∧
    (∀ uv, uv ∈ FDOM s → check_t n EMPTY (t_walkstar s (Infer_Tuvar uv))) ∧
    EVERY (check_freevars n []) ts ∧
    FDOM s = count st.next_uvar →
    let tys := MAP ( fun n => (st.next_uvar + n)) (COUNT_LIST (LENGTH ts))
    let targs := MAP unconvert_t ts
    let new_constraints := ZIP ((MAP Infer_Tuvar tys),targs)
    let extension := ZIP (tys,targs)
    let s' := FUPDATE_LIST s extension
    pure_add_constraints s new_constraints s' ∧
    pure_add_constraints st.subst (constraints ++ new_constraints) s' ∧
    t_wfs s' ∧
    SUBMAP s s' ∧
    SUBMAP st.subst s' ∧
    FDOM s' = count (st.next_uvar +LENGTH ts) ∧
    (∀ n, n < LENGTH ts →
    t_walkstar s' (Infer_Tuvar (st.next_uvar + n)) = EL n targs) ∧
    ∀ uv, uv ∈ FDOM s' → check_t n EMPTY (t_walkstar s' (Infer_Tuvar uv)) := by 
  intro st cs s ts n
  induction ts generalizing st cs s with
  | nil =>
    rintro ⟨hw,hs,hc,hg,_,hd⟩
    simp [MAP,COUNT_LIST,LENGTH,ZIP,FUPDATE_LIST,pure_add_constraints]
    exact ⟨hc,hs,fun _ h => ⟨h,rfl⟩,(pure_add_constraints_success _ _ _ ⟨hw,hc⟩).1,hd,hg⟩
  | cons t ts ih =>
    rintro ⟨hw,hs,hc,hg,⟨hf,hfs⟩,hd⟩
    let k := st.next_uvar
    let u := unconvert_t t
    let pre := FUPDATE s (k,u)
    let st1 := {st with next_uvar := k+1}
    obtain ⟨hp,_,_,_,hpre,hdpre,he,hgpre⟩ := extend_one_props st t ⟨hw,hs,hc,hg,hf,hd⟩
    obtain ⟨_,_,hl,hh,_,hdom,helt,hgl⟩ := ih st1 (cs ++ [(Infer_Tuvar k,u)]) pre
      ⟨hw,hp,hpre,hgpre,hfs,hdpre⟩
    have all := pure_add_constraints_exists s (t::ts) k n ⟨hs,hd,hf,hfs⟩
    have both := (pure_add_constraints_append _ _ _ _).2 ⟨s,hc,all⟩
    have shift : (fun x => k + (x + 1)) = (fun x => k + 1 + x) := by funext x; omega
    dsimp only at all both ⊢
    refine ⟨all,both,(pure_add_constraints_success _ _ _ ⟨hs,all⟩).2.2.2,
      (pure_add_constraints_success _ _ _ ⟨hs,all⟩).1,(pure_add_constraints_success _ _ _ ⟨hw,both⟩).1,?_⟩
    change _ ∧ _ ∧ _
    simp only [st1, ← show k = st.next_uvar from rfl, LENGTH,List.length_cons,COUNT_LIST,MAP,
      List.map_cons,List.map_map,Function.comp_def,Nat.add_zero,Nat.succ_eq_add_one,shift,ZIP,FUPDATE_LIST,List.foldl_cons] at hl hh hdom helt hgl ⊢
    refine ⟨?_,?_,hgl⟩
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hdom
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero,EL,HD]
        exact (submap_t_walkstar_replace ⟨hl,hh,hgpre k (by rw [hdpre]; exact Nat.lt_succ_self _)⟩).symm.trans he
      | succ j => simpa [EL,TL,shift,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using helt j (by omega)

/- HOL4: !n.
    sub_completion n st.next_uvar st.subst constraints s ∧
    type_op op ts t ∧
    MAP (convert_t o (t_walkstar s)) ts' = ts ∧
    FST (op_simple_constraints op) ∧
    FDOM st.subst ⊆ count st.next_uvar ∧
    FDOM s = count st.next_uvar ∧
    t_wfs st.subst ∧
    EVERY (check_t n {}) (MAP (t_walkstar s) ts') ∧
    check_freevars n [] t
    ⇒
    ?st' xs t'.
    t = convert_t (t_walkstar s t') ∧
    pure_add_constraints s xs s ∧
    (!l st'.
      st'.next_uvar = st.next_uvar ∧
      st'.next_id = st.next_id ∧
      pure_add_constraints st.subst xs st'.subst ==>
      constrain_op l op ts' st = (M_success t',st')) -/
theorem constrain_op_complete_simple_helper {α : Type} [Nonempty α] (st : infer_st) (op : ast.op) (t : typeSystem.t) :
    ∀ n,
    sub_completion n st.next_uvar st.subst constraints s ∧
    type_op op ts t ∧
    MAP (convert_t ∘ (t_walkstar s)) ts' = ts ∧
    Prod.fst (op_simple_constraints op) ∧
    SUBSET (FDOM st.subst) (count st.next_uvar) ∧
    FDOM s = count st.next_uvar ∧
    t_wfs st.subst ∧
    EVERY (check_t n EMPTY) (MAP (t_walkstar s) ts') ∧
    check_freevars n [] t →
    ∃ (st' : α), ∃ xs, ∃ t',
    t = convert_t (t_walkstar s t') ∧
    pure_add_constraints s xs s ∧
    (∀ l (st' : infer_st),
    st'.next_uvar = st.next_uvar ∧
    st'.next_id = st.next_id ∧
    pure_add_constraints st.subst xs st'.subst →
    constrain_op l op ts' st = (M_success t',st')) := by 
  rintro n ⟨hsub,ht,hm,hs,_,_,hw,hchecked,_⟩
  have spec := Aux.M3PartD.simple_types op ts t hs ht
  generalize he : op_simple_constraints op = desc at hs spec
  obtain ⟨flag,args,ret⟩ := desc
  obtain ⟨hargs,hret,hc,hr⟩ := spec
  have ws := (pure_add_constraints_success _ _ _ ⟨hw,hsub.1⟩).2.2.2
  have eqs : MAP (t_walkstar s) ts' = args := by
    have heq : MAP convert_t (MAP (t_walkstar s) ts') = MAP convert_t args := by
      simpa [MAP,List.map_map] using hm.trans hargs.symm
    have inj (xs ys : List infer_t) (hx : EVERY (check_t n EMPTY) xs) (hy : EVERY (check_t 0 EMPTY) ys)
        (eq : MAP convert_t xs = MAP convert_t ys) : xs = ys := by
      induction xs generalizing ys with
      | nil => cases ys <;> simp_all [MAP]
      | cons x xs ih =>
        cases ys with
        | nil => simp [MAP] at eq
        | cons y ys =>
          obtain ⟨hxy,htl⟩ := List.cons.inj eq
          exact (List.cons.injEq _ _ _ _).mpr ⟨(check_t_empty_unconvert_convert_id _ _ hx.1).symm.trans ((congrArg unconvert_t hxy).trans (check_t_empty_unconvert_convert_id _ _ hy.1)),ih ys hx.2 hy.2 htl⟩
    exact inj _ _ hchecked hc heq
  have noc : EVERY (fun (x,y) => t_walkstar s x = t_walkstar s y) (ZIP (ts',args)) := by
    rw [← eqs]
    have hz (xs : List infer_t) : EVERY (fun (x,y) => t_walkstar s x = t_walkstar s y) (ZIP (xs,MAP (t_walkstar s) xs)) := by
      induction xs with
      | nil => simp [ZIP,MAP,EVERY]
      | cons x xs ih => simpa only [MAP,List.map_cons,ZIP,EVERY] using And.intro (t_walkstar_idempotent s ws x).symm ih
    exact hz _
  refine ⟨Classical.ofNonempty,ZIP (ts',args),ret,?_,pure_add_constraints_ignore s _ ⟨ws,noc⟩,?_⟩
  · simpa [t_walkstar_no_vars _ _ _ ⟨ws,hr⟩] using hret.symm
  · rintro l st' ⟨hu,hi,hcs⟩
    have hl : ts'.length = args.length := by simpa [MAP] using congrArg List.length eqs
    have ha : add_constraints l ts' args st = (M_success (),st') :=
      Eq.mpr (add_constraints_success _ _ _ _ _ _) ⟨hl,rfl,hu.symm,hi.symm,hcs⟩
    simp [constrain_op,he,hs,hl,st_ex_ignore_bind,st_ex_bind,ha,st_ex_return]

end infer_eComplete

namespace Aux.M3PartD
open HOL ast infer_t infer inferProps envRel typeSystem typeSysProps typeSoundInvariants unify ml_monadBase «namespace» infer_eComplete

structure Completion (n : Nat) (st : infer_st) (cs : List (infer_t × infer_t)) (s : fmap Nat infer_t) : Prop where
  wf : t_wfs st.subst
  sub : sub_completion n st.next_uvar st.subst cs s
  bounded : SUBSET (FDOM st.subst) (count st.next_uvar)
  dom : FDOM s = count st.next_uvar

theorem completion_wf (h : Completion n st cs s) : t_wfs s :=
  pure_add_constraints_wfs _ _ _ ⟨h.sub.1,h.wf⟩

theorem completion_walk (h : Completion n st cs s) (hu : check_t 0 (count st.next_uvar) u) :
    check_t n EMPTY (t_walkstar s u) := by
  apply check_t_walkstar.1 _ _ _ ⟨completion_wf h,?_,h.sub.2.2⟩
  rw [h.dom]
  simpa using check_t_more2.1 _ _ _ hu n

theorem completion_constraints (h : Completion n st cs s) (trivialCs : pure_add_constraints s xs s) :
    ∃ m last, pure_add_constraints st.subst xs m ∧ Completion n {st with subst := m} cs last ∧
      t_compat s last ∧ ∀ t, t_walkstar last t = t_walkstar s t := by
  have both := (pure_add_constraints_append _ _ _ _).2 ⟨s,h.sub.1,trivialCs⟩
  obtain ⟨last,swapped,back,fwd⟩ := pure_add_constraints_swap ⟨h.wf,both⟩
  obtain ⟨m,hm,hrest⟩ := (pure_add_constraints_append _ _ _ _).1 swapped
  obtain ⟨ground,dom,walk,_⟩ := t_compat_bi_ground ⟨h.sub.2.2,fwd,back⟩
  have wm := pure_add_constraints_wfs _ _ _ ⟨hm,h.wf⟩
  have hd := dom.symm.trans h.dom
  exact ⟨m,last,hm,⟨wm,⟨hrest,hd ▸ (fun _ h => h),ground⟩,
    hd ▸ (pure_add_constraints_success _ _ _ ⟨wm,hrest⟩).2.1,hd⟩,fwd,fun t => (walk t).symm⟩

theorem fresh_completion (h : Completion n st cs s) (ts : List typeSystem.t) (ok : EVERY (check_freevars n []) ts) :
    let vars := MAP (fun k => Infer_Tuvar (st.next_uvar + k)) (COUNT_LIST ts.length)
    ∃ cs' s', Completion n {st with next_uvar := st.next_uvar + ts.length} cs' s' ∧
      t_compat s s' ∧ MAP (t_walkstar s') vars = MAP unconvert_t ts := by
  obtain ⟨_,adds,ws,submap,_,dom,elts,ground⟩ := extend_multi_props st cs s ts n
    ⟨h.wf,completion_wf h,h.sub.1,h.sub.2.2,ok,h.dom⟩
  refine ⟨_,_,⟨h.wf,⟨adds,fun k hk => dom ▸ hk,ground⟩,fun k hk =>
    Nat.lt_of_lt_of_le (h.bounded k hk) (Nat.le_add_right _ _),dom⟩,SUBMAP_t_compat _ _ ⟨ws,submap⟩,?_⟩
  apply List.ext_getElem
  · simp [MAP,Aux.COUNT_LIST_eq]
  · intro k hk hk'
    have ek := elts k (by simpa [MAP,LENGTH] using hk')
    rw [Aux.EL_eq _ _ hk'] at ek
    simpa [MAP,Aux.COUNT_LIST_eq] using ek

theorem convert_ground_list (h : EVERY (check_t n EMPTY) xs) :
    MAP unconvert_t (MAP convert_t xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (List.cons.injEq _ _ _ _).mpr ⟨check_t_empty_unconvert_convert_id _ _ h.1,ih h.2⟩

theorem unconvert_ground_list (h : EVERY (check_freevars n []) xs) :
    MAP convert_t (MAP unconvert_t xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (List.cons.injEq _ _ _ _).mpr ⟨check_freevars_empty_convert_unconvert_id _ _ h.1,ih h.2⟩

theorem zip_walk_constraints {s : fmap Nat infer_t} (ws : t_wfs s)
    (eq : MAP (t_walkstar s) xs = MAP (t_walkstar s) ys) :
    pure_add_constraints s (ZIP (xs,ys)) s := by
  apply pure_add_constraints_ignore _ _ ⟨ws,?_⟩
  induction xs generalizing ys with
  | nil => cases ys <;> simp [EVERY,ZIP]
  | cons x xs ih =>
    cases ys with
    | nil => simp [MAP] at eq
    | cons y ys => simpa only [ZIP,EVERY] using And.intro (List.cons.inj eq).1 (ih (List.cons.inj eq).2)
def constraintSequence (l : loc_err_info) (ret : infer_t) :
    List (infer_t × infer_t) → M infer_st infer_t (Option ast.locs × mlstring.mlstring)
  | [] => st_ex_return ret
  | (x,y)::xs => st_ex_bind (add_constraint l x y) (fun _ => constraintSequence l ret xs)

theorem sequence_success (l : loc_err_info) (ret : infer_t) (st : infer_st)
    (h : pure_add_constraints st.subst xs m) :
    constraintSequence l ret xs st = (M_success ret,{st with subst := m}) := by
  induction xs generalizing st with
  | nil => cases h; rfl
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    obtain ⟨z,hu,rest⟩ := h
    have ha := (add_constraint_success l x y st {st with subst := z} ()).2 ⟨rfl,z,hu,rfl⟩
    simpa only [constraintSequence,st_ex_bind,ha] using ih {st with subst := z} rest

theorem map_cons_inv {f : α → β} {xs : List α} {y ys} (h : MAP f xs = y::ys) :
    ∃ u us, xs = u::us ∧ f u = y ∧ MAP f us = ys := by
  cases xs with
  | nil => contradiction
  | cons u us => exact ⟨u,us,rfl,List.cons.inj h⟩

end Aux.M3PartD

namespace infer_eComplete
open HOL ast infer_t infer inferProps envRel typeSystem typeSysProps typeSoundInvariants unify ml_monadBase «namespace»

/- HOL4: !n.
type_op op ts t ∧
sub_completion n st.next_uvar st.subst constraints s ∧
FDOM st.subst ⊆ count st.next_uvar ∧
FDOM s = count st.next_uvar ∧
t_wfs st.subst ∧
MAP (convert_t o (t_walkstar s)) ts' = ts ∧
EVERY (check_t n {}) (MAP (t_walkstar s) ts') ∧
check_freevars n [] t
⇒
?t' st' s' constraints'.
constrain_op l op ts' st = (M_success t',st') ∧
sub_completion n st'.next_uvar st'.subst constraints' s' ∧
t_compat s s' ∧
FDOM st'.subst ⊆ count st'.next_uvar ∧
FDOM s' = count st'.next_uvar ∧
t = convert_t (t_walkstar s' t') -/
theorem constrain_op_complete (st : infer_st) (op : ast.op) (t : typeSystem.t) :
    ∀ n,
    type_op op ts t ∧
    sub_completion n st.next_uvar st.subst constraints s ∧
    SUBSET (FDOM st.subst) (count st.next_uvar) ∧
    FDOM s = count st.next_uvar ∧
    t_wfs st.subst ∧
    MAP (convert_t ∘ (t_walkstar s)) ts' = ts ∧
    EVERY (check_t n EMPTY) (MAP (t_walkstar s) ts') ∧
    check_freevars n [] t →
    ∃ t', ∃ (st' : infer_st), ∃ s', ∃ constraints',
    constrain_op l op ts' st = (M_success t',st') ∧
    sub_completion n st'.next_uvar st'.subst constraints' s' ∧
    t_compat s s' ∧
    SUBSET (FDOM st'.subst) (count st'.next_uvar) ∧
    FDOM s' = count st'.next_uvar ∧
    t = convert_t (t_walkstar s' t') := by
  rintro n ⟨typed,sub,bounded,dom,wf,hm,checked,fv⟩
  have h : Aux.M3PartD.Completion n st constraints s := ⟨wf,sub,bounded,dom⟩
  by_cases simple : (op_simple_constraints op).1
  · obtain ⟨_,xs,u,ret,ok,run⟩ := constrain_op_complete_simple_helper (α := Unit) st op t n
      ⟨sub,typed,hm,simple,bounded,dom,wf,checked,fv⟩
    obtain ⟨m,last,adds,hl,compat,agree⟩ := Aux.M3PartD.completion_constraints h ok
    exact ⟨u,{st with subst := m},last,constraints,run l _ ⟨rfl,rfl,adds⟩,hl.sub,compat,hl.bounded,hl.dom,by rw [agree]; exact ret⟩
  have finish {start cx sx} (hx : Aux.M3PartD.Completion n start cx sx) (comp : t_compat s sx)
      (xs : List (infer_t × infer_t)) (ret : infer_t)
      (ok : EVERY (fun (x,y) => t_walkstar sx x = t_walkstar sx y) xs)
      (rt : t = convert_t (t_walkstar sx ret))
      (run : constrain_op l op ts' st = Aux.M3PartD.constraintSequence l ret xs start) :
      ∃ u, ∃ (last : infer_st), ∃ sl cl, constrain_op l op ts' st = (M_success u,last) ∧
        sub_completion n last.next_uvar last.subst cl sl ∧ t_compat s sl ∧
        SUBSET (FDOM last.subst) (count last.next_uvar) ∧ FDOM sl = count last.next_uvar ∧
        t = convert_t (t_walkstar sl u) := by
    obtain ⟨m,last,adds,hl,hlc,agree⟩ := Aux.M3PartD.completion_constraints hx
      (pure_add_constraints_ignore _ _ ⟨Aux.M3PartD.completion_wf hx,ok⟩)
    exact ⟨ret,{start with subst := m},last,cx,run.trans (Aux.M3PartD.sequence_success _ _ _ adds),hl.sub,
      t_compat_trans _ _ _ ⟨comp,hlc⟩,hl.bounded,hl.dom,by rw [agree]; exact rt⟩
  have prepare (ty : typeSystem.t) (ok : check_freevars n [] ty) :
      ∃ cx sx, Aux.M3PartD.Completion n {st with next_uvar := st.next_uvar+1} cx sx ∧
        t_compat s sx ∧ t_walkstar sx (Infer_Tuvar st.next_uvar) = unconvert_t ty := by
    obtain ⟨cx,sx,hx,hc,walk⟩ := Aux.M3PartD.fresh_completion h [ty] ⟨ok,True.intro⟩
    exact ⟨cx,sx,hx,hc,by simpa [MAP,COUNT_LIST] using (List.cons.inj walk).1⟩
  have ws := Aux.M3PartD.completion_wf h
  let U := Infer_Tuvar st.next_uvar
  let int := Infer_Tapp [] Tint_num
  let unitTy := Infer_Tapp [] Ttup_num
  have plainFinish := finish h (t_compat_refl _ ws)
  have freshFinish (ty : typeSystem.t) (hf : check_freevars n [] ty) (xs : List (infer_t × infer_t)) (ret : infer_t)
      (ok : ∀ sx, t_wfs sx → t_walkstar sx U = unconvert_t ty →
        (∀ u, MEM u ts' → t_walkstar sx u = t_walkstar s u) → convert_t (unconvert_t ty) = ty →
        EVERY (fun (x,y) => t_walkstar sx x = t_walkstar sx y) xs ∧ t = convert_t (t_walkstar sx ret))
      (run : constrain_op l op ts' st = Aux.M3PartD.constraintSequence l ret xs {st with next_uvar := st.next_uvar+1}) :
      ∃ u, ∃ (last : infer_st), ∃ sl cl, constrain_op l op ts' st = (M_success u,last) ∧
        sub_completion n last.next_uvar last.subst cl sl ∧ t_compat s sl ∧
        SUBSET (FDOM last.subst) (count last.next_uvar) ∧ FDOM sl = count last.next_uvar ∧
        t = convert_t (t_walkstar sl u) := by
    obtain ⟨cx,sx,hx,comp,vu⟩ := prepare ty hf
    have args (u) (mem : MEM u ts') : t_walkstar sx u = t_walkstar s u :=
      (comp.2.2 u).symm.trans (t_walkstar_no_vars n _ _ ⟨comp.2.1,
        (Aux.EVERY_iff _ _).1 checked _ (List.mem_map.mpr ⟨u,mem,rfl⟩)⟩)
    exact finish hx comp xs ret (ok sx (Aux.M3PartD.completion_wf hx) vu args (check_freevars_empty_convert_unconvert_id _ _ hf)).1
      (ok sx (Aux.M3PartD.completion_wf hx) vu args (check_freevars_empty_convert_unconvert_id _ _ hf)).2 run
  have norm := congrArg (MAP unconvert_t) hm
  rw [show MAP (convert_t ∘ t_walkstar s) ts' = MAP convert_t (MAP (t_walkstar s) ts') by simp [MAP,List.map_map],
    Aux.M3PartD.convert_ground_list checked] at norm
  have inputsOk : EVERY (check_freevars n []) ts := by
    rw [← hm,Aux.EVERY_iff]
    intro ty mem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    exact check_t_to_check_freevars _ EMPTY _ ((Aux.EVERY_iff _ _).1 checked _ (List.mem_map.mpr ⟨u,hu,rfl⟩))
  clear finish prepare
  unfold type_op at typed
  split at typed <;> try contradiction
  all_goals try (exact False.elim (simple True.intro))
  case' h_5 => exact simple (by simp [op_simple_constraints,typed.2.2]) |>.elim
  case' h_6 => exact (simple typed.2.2).elim
  case' h_7 => exact (simple typed.2.2.2).elim
  case' h_34 ty tc => skip
  case' h_36 ty tc => skip
  case' h_40 ty tc => skip
  case' h_44 ty tc t2 => skip
  all_goals clear hm sub bounded dom wf simple
  all_goals simp only [MAP,List.map_cons,List.map_nil] at norm
  all_goals obtain ⟨a,tail,rfl,wa,norm⟩ := Aux.M3PartD.map_cons_inv norm
  all_goals try (obtain ⟨b,tail,rfl,wb,norm⟩ := Aux.M3PartD.map_cons_inv norm)
  all_goals try (obtain ⟨c,tail,rfl,wc,norm⟩ := Aux.M3PartD.map_cons_inv norm)
  all_goals try (obtain ⟨d,tail,rfl,wd,norm⟩ := Aux.M3PartD.map_cons_inv norm)
  all_goals try (obtain ⟨e,tail,rfl,we,norm⟩ := Aux.M3PartD.map_cons_inv norm)
  all_goals have empty : tail = [] := List.map_eq_nil_iff.mp norm
  all_goals subst tail
  all_goals simp only [MAP,List.map_cons,List.map_nil,EVERY] at checked inputsOk
  case' h_1 => rename_i ta tb; rw [typed] at wa; apply freshFinish t fv [(a,Infer_Tapp [b,U] Tfn_num)] U
  case' h_2 => obtain ⟨rfl,rfl⟩ := typed; apply plainFinish [(a,b)] (Infer_Tapp [] Tbool_num)
  case' h_3 => obtain ⟨rfl,rfl⟩ := typed; apply plainFinish [(a,b)] (Infer_Tapp [] Tint_num)
  case' h_4 => obtain ⟨rfl,rfl⟩ := typed; apply plainFinish [(a,b)] (Infer_Tapp [] Tbool_num)
  case' h_8 => obtain ⟨rfl,rfl⟩ := typed; apply plainFinish [(a,Infer_Tapp [b] Tref_num)] (Infer_Tapp [] Ttup_num)
  case' h_9 => subst t; apply plainFinish [] (Infer_Tapp [a] Tref_num)
  case' h_10 => rw [typed] at wa; apply freshFinish t fv [(a,Infer_Tapp [U] Tref_num)] U
  case' h_23 => obtain ⟨⟨ty,rfl,rfl⟩,rfl,rfl⟩ := typed; apply freshFinish ty (by simpa [Tvector,check_freevars,EVERY] using fv) [(a,Infer_Tapp [U] Tvector_num),(b,int),(c,int)] (Infer_Tapp [U] Tvector_num)
  case' h_24 => obtain ⟨⟨ty,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := typed; apply freshFinish ty (by simpa [Tvector,check_freevars,EVERY] using inputsOk.1) [(a,Infer_Tapp [U] Tvector_num),(b,int),(c,int),(d,Infer_Tapp [U] Tarray_num),(e,int)] unitTy
  case' h_25 => obtain ⟨⟨ty,rfl,rfl⟩,rfl,rfl⟩ := typed; apply freshFinish ty (by simpa [Tvector,check_freevars,EVERY] using fv) [(a,Infer_Tapp [U] Tarray_num),(b,int),(c,int)] (Infer_Tapp [U] Tvector_num)
  case' h_26 => obtain ⟨⟨ty,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := typed; apply freshFinish ty (by simpa [Tarray,check_freevars,EVERY] using inputsOk.1) [(a,Infer_Tapp [U] Tarray_num),(b,int),(c,int),(d,Infer_Tapp [U] Tarray_num),(e,int)] unitTy
  case' h_34 => obtain ⟨rfl,rfl⟩ := typed; apply freshFinish ty (by simpa [Tvector,check_freevars,EVERY] using fv) [(a,Infer_Tapp [U] Tlist_num)] (Infer_Tapp [U] Tvector_num)
  case' h_35 => obtain ⟨rfl,ht⟩ := typed; rw [← ht] at wa; apply freshFinish t fv [(a,Infer_Tapp [U] Tvector_num),(b,int)] U
  case' h_36 => obtain ⟨rfl,rfl⟩ := typed; apply freshFinish ty (by simpa [check_freevars,EVERY] using inputsOk.1) [(a,Infer_Tapp [U] Tvector_num)] int
  case' h_37 => obtain ⟨rfl,rfl⟩ := typed; apply plainFinish [(a,int)] (Infer_Tapp [b] Tarray_num)
  case' h_38 => obtain ⟨rfl,ty,rfl⟩ := typed; apply freshFinish ty (by simpa [Tarray,check_freevars,EVERY] using fv) [(a,unitTy)] (Infer_Tapp [U] Tarray_num)
  case' h_39 => obtain ⟨rfl,ht⟩ := typed; rw [← ht] at wa; apply freshFinish t fv [(a,Infer_Tapp [U] Tarray_num),(b,int)] U
  case' h_40 => obtain ⟨rfl,rfl⟩ := typed; apply freshFinish ty (by simpa [check_freevars,EVERY] using inputsOk.1) [(a,Infer_Tapp [U] Tarray_num)] int
  case' h_41 => obtain ⟨rfl,rfl,rfl⟩ := typed; apply plainFinish [(a,Infer_Tapp [c] Tarray_num),(b,int)] unitTy
  case' h_44 => obtain ⟨rfl,rfl,rfl⟩ := typed; apply freshFinish ty (by simpa [check_freevars,EVERY] using inputsOk.1) [(a,Infer_Tapp [U] Tlist_num),(b,Infer_Tapp [U] Tlist_num)] (Infer_Tapp [U] Tlist_num)
  all_goals try (solve | simp only [constrain_op,op_simple_constraints,if_false]; rfl)
  all_goals try clear freshFinish plainFinish
  all_goals try (intro sx well fresh keep roundtrip; have app (ts : List infer_t) (tc : Nat) := (t_walkstar_eqn1 sx 0 ts tc well).2)
  all_goals try (have ka := keep a (by simp [MEM]); try have kb := keep b (by simp [MEM]); try have kc := keep c (by simp [MEM]); try have kd := keep d (by simp [MEM]); try have ke := keep e (by simp [MEM]); clear keep)
  all_goals simp only [unitTy,int,U,EVERY,Tfn,Tref,Ttup,Tbool,Tint,Tvector,Tarray,Tlist,
    (t_walkstar_eqn1 s 0 _ _ ws).2,MAP,List.map_cons,List.map_nil, *,unconvert_t,convert_t] at *
  all_goals try (solve | grind only [check_freevars_empty_convert_unconvert_id,check_freevars,EVERY])

/- HOL4: simp_tenv_invC s n [] [] -/
theorem simp_tenv_invC_empty {α : Type} :
    @simp_tenv_invC α s n [] [] := by simp [simp_tenv_invC, ALOOKUP]

/- HOL4: simp_tenv_invC s tvs tenv tenvE ∧
  t_compat s s' ⇒
  simp_tenv_invC s' tvs tenv tenvE -/
theorem simp_tenv_invC_more {α : Type} (tenv : List (α × infer_t)) (tenvE : List (α × typeSystem.t)) :
    @simp_tenv_invC α s tvs tenv tenvE ∧
    t_compat s s' →
    @simp_tenv_invC α s' tvs tenv tenvE := by 
  rintro ⟨⟨ha,hb⟩, hc⟩
  refine ⟨?_, hb⟩
  intro k t hk
  obtain ⟨hf, t', hl, he⟩ := ha k t hk
  refine ⟨hf, t', hl, ?_⟩
  rw [← hc.2.2 t', ← he, t_walkstar_no_vars _ _ _ ⟨hc.2.1,check_freevars_to_check_t _ _ () hf⟩]

/- HOL4: simp_tenv_invC s'' tvs tenv tenvE ∧
  simp_tenv_invC s'' tvs tenv' tenvE'
  ⇒
  simp_tenv_invC s'' tvs (tenv'++tenv) (tenvE' ++ tenvE) -/
theorem simp_tenv_invC_append {α : Type} (tenv tenv' : List (α × infer_t)) (tenvE tenvE' : List (α × typeSystem.t)) :
    @simp_tenv_invC α s'' tvs tenv tenvE ∧
    @simp_tenv_invC α s'' tvs tenv' tenvE' →
    @simp_tenv_invC α s'' tvs (tenv' ++ tenv) (tenvE' ++ tenvE) := by 
  rintro ⟨⟨ha,hb⟩,⟨ha',hb'⟩⟩
  constructor
  · intro k t hk
    rw [Aux.ALOOKUP_append] at hk
    cases hl : ALOOKUP tenvE' k with
    | some v =>
      simp [hl] at hk
      obtain ⟨hf,i,hi,he⟩ := ha' k t (hk ▸ hl)
      exact ⟨hf,i,by simp [Aux.ALOOKUP_append,hi],he⟩
    | none =>
      have hn : ALOOKUP tenv' k = none := NOT_SOME_NONE _ (fun i hi => by
        obtain ⟨_,h⟩ := hb' k i hi
        simp [hl] at h)
      obtain ⟨hf,i,hi,he⟩ := ha k t (by simpa [hl] using hk)
      exact ⟨hf,i,by simp [Aux.ALOOKUP_append,hn,hi],he⟩
  · intro k i hi
    rw [Aux.ALOOKUP_append] at hi
    cases hl : ALOOKUP tenvE' k with
    | some v => exact ⟨v,by simp [Aux.ALOOKUP_append,hl]⟩
    | none =>
      have hn : ALOOKUP tenv' k = none := NOT_SOME_NONE _ (fun j hj => by
        obtain ⟨_,h⟩ := hb' k j hj
        simp [hl] at h)
      obtain ⟨v,hv⟩ := hb k i (by simpa [hn] using hi)
      exact ⟨v,by simp [Aux.ALOOKUP_append,hl,hv]⟩

/- HOL4: convert_t A = convert_t B ∧
  check_t n {} A ∧
  check_t m {} B
  ⇒
  A = B -/
theorem convert_bi_remove :
    convert_t A = convert_t B ∧
    check_t n EMPTY A ∧
    check_t m EMPTY B →
    A = B := by 
  rintro ⟨he,ha,hb⟩
  exact (check_t_empty_unconvert_convert_id _ _ ha).symm.trans
    ((congrArg unconvert_t he).trans (check_t_empty_unconvert_convert_id _ _ hb))

/- HOL4: LENGTH ls = LENGTH tvs ∧
  EVERY (check_t n {}) ls ⇒
  (!t.
  check_freevars n tvs t
  ⇒
  check_t n {} (infer_type_subst (ZIP (tvs,ls)) t)) ∧
  (!ts.
  EVERY (check_freevars n tvs) ts
  ⇒
  EVERY (check_t n {}) (MAP (infer_type_subst (ZIP(tvs,ls))) ts)) -/
theorem infer_type_subst_check_t_less :
    LENGTH ls = LENGTH tvs ∧
    EVERY (check_t n EMPTY) ls →
    (∀ t,
    check_freevars n tvs t →
    check_t n EMPTY (infer_type_subst (ZIP (tvs,ls)) t)) ∧
    (∀ ts,
    EVERY (check_freevars n tvs) ts →
    EVERY (check_t n EMPTY) (MAP (infer_type_subst (ZIP (tvs,ls))) ts)) := by 
  rintro ⟨hl,hls⟩
  let σ := ZIP (tvs,ls)
  have lookup (x : mlstring.mlstring) (hx : MEM x tvs) :
      check_t n EMPTY ((ALOOKUP σ x).getD (Infer_Tvar_db 0)) := by
    cases he : ALOOKUP σ x with
    | none => exact False.elim (((misc.ALOOKUP_ZIP_FAIL tvs ls x hl.symm).1 he) hx)
    | some y =>
      have hm := Aux.PD_ALOOKUP_mem_pair _ _ _ he
      have hmem : y ∈ (tvs.zip ls).map Prod.snd := List.mem_map.mpr ⟨(x,y),by simpa [σ,Aux.ZIP_eq] using hm,rfl⟩
      rw [List.map_snd_zip (by simp only [LENGTH] at hl; omega)] at hmem
      exact (Aux.EVERY_iff _ _).1 hls y hmem
  have listEq (ts : List typeSystem.t) : infer_type_subst_list σ ts = MAP (infer_type_subst σ) ts := by
    induction ts <;> simp_all [infer_type_subst_list,MAP]
  have h (ty : typeSystem.t) : check_freevars n tvs ty → check_t n EMPTY (infer_type_subst σ ty) := by
    induction ty using typeSystem.t.rec (motive_2 := fun ts => EVERY (check_freevars n tvs) ts →
      EVERY (check_t n EMPTY) (MAP (infer_type_subst σ) ts)) with
    | Tvar x => simp only [check_freevars,infer_type_subst]; exact lookup x
    | Tvar_db k => simp [infer_type_subst,check_freevars,check_t]
    | Tapp ts c ih =>
      simp only [check_freevars,infer_type_subst,check_t,listEq]
      exact fun hc => (Aux.EVERY_iff _ _).1 (ih hc)
    | nil => simp [EVERY,MAP]
    | cons t ts ih it => rename_i hc; exact ⟨ih hc.1,it hc.2⟩
  refine ⟨h,?_⟩
  intro ts hc
  apply (Aux.EVERY_iff _ _).2
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h x ((Aux.EVERY_iff _ _).1 hc x hx)

/- HOL4: t_wfs st.subst ∧
  sub_completion n st.next_uvar st.subst constraints s ∧
  FDOM s = count st.next_uvar ∧
  t_walkstar s t1 = t_walkstar s t2
  ⇒
  ∃s2 s' constraints'.
    add_constraint l t1 t2 st = (M_success (), st with subst := s2) ∧
    sub_completion n st.next_uvar s2 constraints' s' ∧
    FDOM s2 ⊆ count st.next_uvar ∧
    FDOM s' = count st.next_uvar ∧
    t_compat s s' ∧
    (∀t. t_walkstar s' t = t_walkstar s t) -/
theorem add_constraint_complete (st : infer_st) :
    t_wfs st.subst ∧
    sub_completion n st.next_uvar st.subst constraints s ∧
    FDOM s = count st.next_uvar ∧
    t_walkstar s t1 = t_walkstar s t2 →
    ∃ s2 s' constraints',
    add_constraint l t1 t2 st = (M_success (), { st with subst := s2 }) ∧
    sub_completion n st.next_uvar s2 constraints' s' ∧
    SUBSET (FDOM s2) (count st.next_uvar) ∧
    FDOM s' = count st.next_uvar ∧
    t_compat s s' ∧
    (∀ t, t_walkstar s' t = t_walkstar s t) := by 
  rintro ⟨hw,⟨hc,_,hg⟩,hd,he⟩
  have hs := (pure_add_constraints_success _ _ _ ⟨hw,hc⟩).2.2.2
  have hu := pure_add_constraints_ignore s [(t1,t2)] ⟨hs,he,True.intro⟩
  have ha := (pure_add_constraints_append _ _ _ _).2 ⟨s,hc,hu⟩
  obtain ⟨last,hb,hback,hforward⟩ := pure_add_constraints_swap ⟨hw,ha⟩
  obtain ⟨mid,hm,ht⟩ := (pure_add_constraints_append _ _ _ _).1 hb
  obtain ⟨hg',hdom,hty,_⟩ := t_compat_bi_ground ⟨hg,hforward,hback⟩
  have hmid := (pure_add_constraints_success _ _ _ ⟨hw,hm⟩).2.2.2
  have hsub := (pure_add_constraints_success _ _ _ ⟨hmid,ht⟩).2.1
  have hl := hdom.symm.trans hd
  exact ⟨mid,last,constraints,(add_constraint_success2 _ _ _ _ _ _).2 ⟨rfl,hm,rfl,rfl⟩,
    ⟨ht,hl ▸ (fun _ h => h),hg'⟩,hl ▸ hsub,hl,hforward,fun t => (hty t).symm⟩

/- HOL4: t_compat s s' ∧ check_t n {} (t_walkstar s h) ⇒
  t_walkstar s' h = t_walkstar s h -/
theorem t_compat_ground_walkstar :
    t_compat s s' ∧ check_t n EMPTY (t_walkstar s h) →
    t_walkstar s' h = t_walkstar s h := by 
  rintro ⟨hc,hg⟩
  exact (hc.2.2 _).symm.trans (t_walkstar_no_vars _ _ _ ⟨hc.2.1,hg⟩)

/- HOL4: (!tvs tenv p t tenvE.
  type_p tvs tenv p t tenvE
  ⇒
  !l s ienv st constraints.
  tenv_ctor_ok tenv.c ∧
  ienv.inf_c = tenv.c ∧
  ienv.inf_t = tenv.t ∧
  tenv_abbrev_ok tenv.t ∧
  t_wfs st.subst ∧
  sub_completion tvs st.next_uvar st.subst constraints s ∧
  FDOM st.subst ⊆ count st.next_uvar ∧
  FDOM s = count st.next_uvar
  ⇒
  ?t' new_bindings st' s' constraints'.
    infer_p l ienv p st  = (M_success (t',new_bindings),st') ∧
    sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
    FDOM st'.subst ⊆ count st'.next_uvar ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s' ∧
    simp_tenv_invC s' tvs new_bindings tenvE ∧
    t = convert_t (t_walkstar s' t')) ∧
  (!tvs tenv ps ts tenvE.
  type_ps tvs tenv ps ts tenvE
  ⇒
  !l s ienv st constraints.
  tenv_ctor_ok tenv.c ∧
  ienv.inf_c = tenv.c ∧
  ienv.inf_t = tenv.t ∧
  tenv_abbrev_ok tenv.t ∧
  t_wfs st.subst ∧
  sub_completion tvs st.next_uvar st.subst constraints s ∧
  FDOM st.subst ⊆ count st.next_uvar ∧
  FDOM s = count st.next_uvar
  ⇒
  ?ts' new_bindings st' s' constraints'.
    infer_ps l ienv ps st = (M_success (ts',new_bindings),st') ∧
    sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
    FDOM st'.subst ⊆ count st'.next_uvar ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s' ∧
    simp_tenv_invC s' tvs new_bindings tenvE ∧
    ts = MAP (convert_t o t_walkstar s') ts') -/
theorem infer_p_complete :
    (∀ tvs (tenv : type_env) p t tenvE,
    type_p tvs tenv p t tenvE →
    ∀ l s (ienv : inf_env) (st : infer_st) constraints,
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    t_wfs st.subst ∧
    sub_completion tvs st.next_uvar st.subst constraints s ∧
    SUBSET (FDOM st.subst) (count st.next_uvar) ∧
    FDOM s = count st.next_uvar →
    ∃ t', ∃ new_bindings, ∃ (st' : infer_st), ∃ s', ∃ constraints',
    infer_p l ienv p st  = (M_success (t',new_bindings),st') ∧
    sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
    SUBSET (FDOM st'.subst) (count st'.next_uvar) ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s' ∧
    simp_tenv_invC s' tvs new_bindings tenvE ∧
    t = convert_t (t_walkstar s' t')) ∧
    (∀ tvs (tenv : type_env) ps ts tenvE,
    type_ps tvs tenv ps ts tenvE →
    ∀ l s (ienv : inf_env) (st : infer_st) constraints,
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    t_wfs st.subst ∧
    sub_completion tvs st.next_uvar st.subst constraints s ∧
    SUBSET (FDOM st.subst) (count st.next_uvar) ∧
    FDOM s = count st.next_uvar →
    ∃ ts', ∃ new_bindings, ∃ (st' : infer_st), ∃ s', ∃ constraints',
    infer_ps l ienv ps st = (M_success (ts',new_bindings),st') ∧
    sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
    SUBSET (FDOM st'.subst) (count st'.next_uvar) ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s' ∧
    simp_tenv_invC s' tvs new_bindings tenvE ∧
    ts = MAP (convert_t ∘ t_walkstar s') ts') := by
  have both (n : Nat) (tenv : type_env) (l : loc_err_info) (env : inf_env)
      (ctor : tenv_ctor_ok tenv.c) (hc : env.inf_c = tenv.c) (ht : env.inf_t = tenv.t)
      (ab : tenv_abbrev_ok tenv.t) := by
    let P (p : pat) (ty : typeSystem.t) (bs : List (varN × typeSystem.t)) := ∀ st cs s, Aux.M3PartD.Completion n st cs s →
      ∃ u b m sm cm, infer_p l env p st = (M_success (u,b),m) ∧ Aux.M3PartD.Completion n m cm sm ∧
      t_compat s sm ∧ simp_tenv_invC sm n b bs ∧ ty = convert_t (t_walkstar sm u)
    let Q (ps : List pat) (tys : List typeSystem.t) (bs : List (varN × typeSystem.t)) := ∀ st cs s, Aux.M3PartD.Completion n st cs s →
      ∃ us b m sm cm, infer_ps l env ps st = (M_success (us,b),m) ∧ Aux.M3PartD.Completion n m cm sm ∧
      t_compat s sm ∧ simp_tenv_invC sm n b bs ∧ tys = MAP (convert_t ∘ t_walkstar sm) us
    have single {sm x ty u} (fv : check_freevars n [] ty) (eq : unconvert_t ty = t_walkstar sm u) :
        simp_tenv_invC sm n [(x,u)] ([(x,ty)] : List (varN × typeSystem.t)) := by
      constructor
      · intro k v hv
        by_cases hk : x = k <;> simp_all [ALOOKUP]
      · intro k v hv
        by_cases hk : x = k <;> simp_all [ALOOKUP]
    have nilQ : Q [] [] [] := by
      intro st cs s h
      exact ⟨[],[],st,s,cs,infer_p_expand.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _,h,
        t_compat_refl _ (Aux.M3PartD.completion_wf h),simp_tenv_invC_empty,rfl⟩
    have consQ {p ps ty tys bs ds} (ip : P p ty bs) (iq : Q ps tys ds) : Q (p::ps) (ty::tys) (ds++bs) := by
      intro st cs s h
      obtain ⟨u,b,m,sm,cm,r,hm,compat,benv,he⟩ := ip _ _ _ h
      obtain ⟨us,d,last,sl,cl,rs,hl,compat',denv,hes⟩ := iq _ _ _ hm
      have eq := t_compat_ground_walkstar ⟨compat',Aux.M3PartD.completion_walk hm (infer_p_check_t.1 _ _ _ _ _ _ _ r).2⟩
      exact ⟨u::us,d++b,last,sl,cl,by simp only [infer_p_expand.2.2.2.2.2.2.2.2.2.2.2.2.2,r,rs],hl,
        t_compat_trans _ _ _ ⟨compat,compat'⟩,simp_tenv_invC_append _ _ _ _ ⟨simp_tenv_invC_more _ _ ⟨benv,compat'⟩,denv⟩,
        (List.cons.injEq _ _ _ _).mpr ⟨by simpa [eq] using he,hes⟩⟩
    have allP {p ty bs} (typed : type_p n tenv p ty bs) : P p ty bs := by
      induction typed using type_p.rec (motive_2 := fun ps ts bs _ => Q ps ts bs) with
      | nil => exact nilQ
      | cons _ _ ip iq => exact consQ ip iq
      | pany fv | pvar fv =>
        rename_i ty
        intro st cs s h
        obtain ⟨cm,sm,hm,compat,walk⟩ := Aux.M3PartD.fresh_completion h [ty] ⟨fv,True.intro⟩
        have he := (List.cons.inj walk).1
        change t_walkstar sm (Infer_Tuvar (st.next_uvar+0)) = unconvert_t ty at he
        rw [Nat.add_zero] at he
        have et := ((congrArg convert_t he).trans (check_freevars_empty_convert_unconvert_id _ _ fv)).symm
        first
        | exact ⟨Infer_Tuvar st.next_uvar,[],_,sm,cm,by simp [infer_p_expand.2.1,fresh_uvar],hm,compat,simp_tenv_invC_empty,et⟩
        | rename_i x
          exact ⟨Infer_Tuvar st.next_uvar,[(x,Infer_Tuvar st.next_uvar)],_,sm,cm,by simp [infer_p_expand.1,fresh_uvar],hm,compat,single fv he.symm,et⟩
      | plit_int | plit_char | plit_str | plit_word8 | plit_word64 =>
        intro st cs s h
        refine ⟨_,[],st,s,cs,rfl,h,t_compat_refl _ (Aux.M3PartD.completion_wf h),simp_tenv_invC_empty,?_⟩
        rw [(t_walkstar_eqn1 s 0 [] _ (Aux.M3PartD.completion_wf h)).2]
        simp [convert_t,MAP,Tint,Tword8,Tword64,Tchar,Tstring]
      | pref _ ih =>
        intro st cs s h
        obtain ⟨u,b,m,sm,cm,r,hm,compat,benv,he⟩ := ih _ _ _ h
        refine ⟨Infer_Tapp [u] Tref_num,b,m,sm,cm,by rw [infer_p_expand.2.2.2.2.2.2.2.2.2.1,r],hm,compat,benv,?_⟩
        rw [(t_walkstar_eqn1 sm 0 _ _ (Aux.M3PartD.completion_wf hm)).2]
        simp [Tref,convert_t,MAP,he]
      | pas typed ih =>
        intro st cs s h
        obtain ⟨u,b,m,sm,cm,r,hm,compat,benv,he⟩ := ih _ _ _ h
        have eq := congrArg unconvert_t he
        rw [check_t_empty_unconvert_convert_id _ _ (Aux.M3PartD.completion_walk hm (infer_p_check_t.1 _ _ _ _ _ _ _ r).2)] at eq
        refine ⟨_,_,m,sm,cm,by rw [infer_p_expand.2.2.2.2.2.2.2.2.2.2.1,r],hm,compat,?_,he⟩
        exact simp_tenv_invC_append _ _ _ _ ⟨single (type_p_freevars.1 _ _ _ _ _ typed).1 eq,benv⟩
      | pcon_none _ ih =>
        intro st cs s h
        obtain ⟨us,b,m,sm,cm,r,hm,compat,benv,he⟩ := ih _ _ _ h
        refine ⟨Infer_Tapp us Ttup_num,b,m,sm,cm,by rw [infer_p_expand.2.2.2.2.2.2.2.2.1]; simp [r],hm,compat,benv,?_⟩
        rw [(t_walkstar_eqn1 sm 0 _ _ (Aux.M3PartD.completion_wf hm)).2]
        simp [Ttup,convert_t,MAP,List.map_map,he]
      | ptannot fv names typed ih =>
        rename_i p ty bs
        intro st cs s h
        obtain ⟨u,b,m,sm,cm,r,hm,compat,benv,he⟩ := ih _ _ _ h
        have valid := (type_p_freevars.1 _ _ _ _ _ typed).1
        have norm := infer_type_subst_nil n |>.1 _ valid
        have eq : t_walkstar sm u = t_walkstar sm (infer_type_subst [] (type_name_subst tenv.t ty)) := by
          rw [norm,t_walkstar_no_vars _ _ _ ⟨Aux.M3PartD.completion_wf hm,check_freevars_to_check_t _ _ () valid⟩,he]
          exact (check_t_empty_unconvert_convert_id _ _ (Aux.M3PartD.completion_walk hm (infer_p_check_t.1 _ _ _ _ _ _ _ r).2)).symm
        obtain ⟨z,sl,cl,add,hs,hd,hf,hcomp,agree⟩ := add_constraint_complete (l := l) m ⟨hm.wf,hm.sub,hm.dom,eq⟩
        have wz : t_wfs z := by
          obtain ⟨_,k,hu,eq'⟩ := (add_constraint_success _ _ _ _ _ _).1 add
          cases congrArg infer_st.subst eq'
          exact t_unify_wfs _ _ _ _ ⟨hm.wf,hu⟩
        refine ⟨u,b,{m with subst := z},sl,cl,?_,⟨wz,hs,hd,hf⟩,t_compat_trans _ _ _ ⟨compat,hcomp⟩,
          simp_tenv_invC_more _ _ ⟨benv,hcomp⟩,by simpa [agree] using he⟩
        rw [infer_p]
        change st_ex_bind _ _ st = _
        rw [ml_monadBase.st_ex_bind_success]
        refine ⟨_,_,r,?_⟩
        change st_ex_bind (type_name_check_subst _ _ _ _ _) _ m = _
        rw [ml_monadBase.st_ex_bind_success]
        refine ⟨_,m,(type_name_check_subst_success.1 _ _ _ _ _ _ _ _).2 ⟨rfl,rfl,fv,ht ▸ names⟩,?_⟩
        change st_ex_bind (add_constraint _ _ _) _ m = _
        rw [ml_monadBase.st_ex_bind_success,ht]
        exact ⟨(),_,add,rfl⟩
      | @pcon_some cn ps tys names tc inst bs fv len typed lookup ih =>
        intro st cs s h
        obtain ⟨us,b,m,sm,cm,r,hm,compat,benv,he⟩ := ih _ _ _ h
        obtain ⟨cx,sx,hx,hcomp,walk⟩ := Aux.M3PartD.fresh_completion hm inst fv
        let vars := MAP (fun k => Infer_Tuvar (m.next_uvar+k)) (COUNT_LIST (LENGTH names))
        let start := {m with next_uvar := m.next_uvar + names.length}
        rw [show inst.length = names.length from len] at hx walk
        have wv : MAP (t_walkstar sx) vars = MAP unconvert_t inst := walk
        have cv : MAP convert_t (MAP (t_walkstar sx) vars) = inst := wv.trans (rfl) ▸ Aux.M3PartD.unconvert_ground_list fv
        have checks := (infer_p_check_t.2 _ _ _ _ _ _ _ r).2
        have eqOld : MAP (convert_t ∘ t_walkstar sx) us = MAP (convert_t ∘ t_walkstar sm) us :=
          List.map_congr_left (fun t ht => congrArg convert_t (t_compat_ground_walkstar
            ⟨hcomp,Aux.M3PartD.completion_walk hm ((Aux.EVERY_iff _ _).1 checks t ht)⟩))
        have sigOK := ctor cn _ lookup
        let target := MAP (infer_type_subst (ZIP (names,vars))) tys
        have walkTarget : MAP (t_walkstar sx) target =
            MAP (infer_type_subst (ZIP (names,MAP (t_walkstar sx) vars))) tys := by
          simpa [target,vars,MAP,List.map_map,Function.comp_def] using
            subst_infer_subst_swap.2 tys names sx m.next_uvar (Aux.M3PartD.completion_wf hx)
        have rightOK : EVERY (check_t n EMPTY) (MAP (t_walkstar sx) vars) := by
          rw [wv,Aux.EVERY_iff]
          rintro _ hmem
          obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hmem
          exact check_freevars_to_check_t _ _ () ((Aux.EVERY_iff _ _).1 fv x hx')
        have vlen : LENGTH (MAP (t_walkstar sx) vars) = LENGTH names := by simp [vars,LENGTH,MAP,Aux.COUNT_LIST_eq]
        have rv := convert_t_subst.2 tys names (MAP (t_walkstar sx) vars) ⟨vlen.symm,sigOK⟩
        rw [cv] at rv
        have convEq : MAP convert_t (MAP (t_walkstar sx) us) = MAP convert_t (MAP (t_walkstar sx) target) := by
          rw [walkTarget,rv,he,← eqOld]
          simp [MAP,List.map_map]
        have leftOK : EVERY (check_t n EMPTY) (MAP (t_walkstar sx) us) := by
          rw [Aux.EVERY_iff]
          intro u mem
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
          have g := Aux.M3PartD.completion_walk hm ((Aux.EVERY_iff _ _).1 checks t ht)
          rwa [t_compat_ground_walkstar ⟨hcomp,g⟩]
        have checkedSig : EVERY (check_freevars n names) tys := (Aux.EVERY_iff _ _).2 (fun t ht =>
          check_freevars_add 0 names t ((Aux.EVERY_iff _ _).1 sigOK t ht) n (Nat.zero_le _))
        have eq := congrArg (MAP unconvert_t) convEq
        rw [Aux.M3PartD.convert_ground_list leftOK,walkTarget,Aux.M3PartD.convert_ground_list
          ((infer_type_subst_check_t_less ⟨vlen,rightOK⟩).2 _ checkedSig),← walkTarget] at eq
        obtain ⟨z,sl,adds,hl,hlcomp,agree⟩ := Aux.M3PartD.completion_constraints hx (Aux.M3PartD.zip_walk_constraints (Aux.M3PartD.completion_wf hx) eq)
        have arity : LENGTH us = LENGTH tys := by simpa [MAP,LENGTH] using (congrArg List.length he).symm
        have add : add_constraints l us target start = (M_success (),{start with subst := z}) :=
          Eq.mpr (add_constraints_success _ _ _ _ _ _) ⟨by simpa [target,MAP,LENGTH] using arity,rfl,rfl,rfl,adds⟩
        refine ⟨Infer_Tapp vars tc,b,_,sl,cx,?_,hl,t_compat_trans _ _ _ ⟨compat,t_compat_trans _ _ _ ⟨hcomp,hlcomp⟩⟩,
          simp_tenv_invC_more _ _ ⟨benv,t_compat_trans _ _ _ ⟨hcomp,hlcomp⟩⟩,?_⟩
        · rw [infer_p_expand.2.2.2.2.2.2.2.2.1]
          have look := Eq.mpr (lookup_st_ex_success l cn (mlstring.mlit "constructor") env.inf_c st _ st)
            ⟨hc ▸ lookup,rfl⟩
          have alloc := (n_fresh_uvar_success (ε := Option ast.locs × mlstring.mlstring) (LENGTH names) m vars start).2 ⟨rfl,rfl⟩
          dsimp only [target] at add
          simp only [look,r,alloc,if_pos arity,add,start]
        · rw [agree,(t_walkstar_eqn1 sx 0 _ _ (Aux.M3PartD.completion_wf hx)).2]
          simp only [convert_t]
          exact congrArg (fun xs => Tapp xs tc) cv.symm
    have allQ {ps tys bs} (typed : type_ps n tenv ps tys bs) : Q ps tys bs := by
      induction ps generalizing tys bs with
      | nil => cases typed; exact nilQ
      | cons p ps ih => cases typed with | cons hp hps => exact consQ (allP hp) (ih hps)
    exact And.intro (@allP) (@allQ)
  constructor <;> rintro n tenv p ty bs typed l s env st cs ⟨ctor,hc,ht,ab,w,sub,hd,hf⟩
  · obtain ⟨u,b,m,sm,cm,r,hm,compat,benv,eq⟩ := (both n tenv l env ctor hc ht ab).1 typed st cs s ⟨w,sub,hd,hf⟩
    exact ⟨u,b,m,sm,cm,r,hm.sub,hm.bounded,hm.dom,compat,benv,eq⟩
  · obtain ⟨u,b,m,sm,cm,r,hm,compat,benv,eq⟩ := (both n tenv l env ctor hc ht ab).2 typed st cs s ⟨w,sub,hd,hf⟩
    exact ⟨u,b,m,sm,cm,r,hm.sub,hm.bounded,hm.dom,compat,benv,eq⟩

/- HOL4: t_wfs s ∧
  check_t 0 (count n) t ∧
  FDOM s = count n ∧
  (!uv. uv < n ⇒
    check_t tvs {} (t_walkstar s (Infer_Tuvar uv)))
  ⇒
  check_t tvs {} (t_walkstar s t) -/
theorem sub_completion_completes  (t : infer_t) :
    t_wfs s ∧
    check_t 0 (count n) t ∧
    FDOM s = count n ∧
    (∀ uv, uv < n →
    check_t tvs EMPTY (t_walkstar s (Infer_Tuvar uv))) →
    check_t tvs EMPTY (t_walkstar s t) := by 
  rintro ⟨hw,ht,hd,hg⟩
  apply check_t_walkstar.1 _ _ _ ⟨hw,?_,?_⟩
  · rw [hd]
    simpa using check_t_more2.1 _ _ _ ht tvs
  · intro uv hu
    rw [hd] at hu
    exact hg uv hu

/- HOL4: n_fresh_uvar n st =
    (M_success (MAP (λk. Infer_Tuvar (st.next_uvar + k)) (COUNT_LIST n)),
     st with next_uvar := st.next_uvar + n) -/
theorem n_fresh_uvar_eq {ε : Type} (st : infer_st) :
    @n_fresh_uvar ε n st =
    (M_success (MAP (fun k => Infer_Tuvar (st.next_uvar + k)) (COUNT_LIST n)),
    { st with next_uvar := st.next_uvar + n }) := by exact (n_fresh_uvar_success _ _ _ _).2 ⟨rfl,rfl⟩

/- HOL4: ∀sas ts. type_shapes tvs tenv sas ts ⇒ LENGTH ts = LENGTH sas -/
theorem type_shapes_length :
    ∀ sas ts, type_shapes tvs tenv sas ts → LENGTH ts = LENGTH sas := by 
  intro sas
  induction sas with
  | nil => intro ts; cases ts <;> simp [type_shapes, LENGTH]
  | cons sa sas ih =>
    intro ts
    cases ts with
    | nil => simp [type_shapes]
    | cons t ts => intro h; exact congrArg Nat.succ (ih ts h.2)

/- HOL4: (!tvs tenv sa t.
    type_shape tvs tenv sa t
    ⇒
    !l ienv st constraints s t'.
      tenv_ctor_ok tenv.c ∧
      ienv.inf_c = tenv.c ∧
      ienv.inf_t = tenv.t ∧
      tenv_abbrev_ok tenv.t ∧
      t_wfs st.subst ∧
      sub_completion tvs st.next_uvar st.subst constraints s ∧
      FDOM st.subst ⊆ count st.next_uvar ∧
      FDOM s = count st.next_uvar ∧
      check_t 0 (count st.next_uvar) t' ∧
      t = convert_t (t_walkstar s t')
      ⇒
      ?st' s' constraints'.
        infer_shape l ienv sa t' st = (M_success (), st') ∧
        sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
        FDOM st'.subst ⊆ count st'.next_uvar ∧
        FDOM s' = count st'.next_uvar ∧
        t_compat s s') ∧
  (!tvs tenv sas ts.
    type_shapes tvs tenv sas ts
    ⇒
    !l ienv st constraints s ts'.
      tenv_ctor_ok tenv.c ∧
      ienv.inf_c = tenv.c ∧
      ienv.inf_t = tenv.t ∧
      tenv_abbrev_ok tenv.t ∧
      t_wfs st.subst ∧
      sub_completion tvs st.next_uvar st.subst constraints s ∧
      FDOM st.subst ⊆ count st.next_uvar ∧
      FDOM s = count st.next_uvar ∧
      EVERY (check_t 0 (count st.next_uvar)) ts' ∧
      ts = MAP (convert_t o t_walkstar s) ts'
      ⇒
      ?st' s' constraints'.
        infer_shapes l ienv sas ts' st = (M_success (), st') ∧
        sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
        FDOM st'.subst ⊆ count st'.next_uvar ∧
        FDOM s' = count st'.next_uvar ∧
        t_compat s s') -/
theorem infer_shape_complete :
    (∀ tvs (tenv : type_env) sa t,
    type_shape tvs tenv sa t →
    ∀ l (ienv : inf_env) (st : infer_st) constraints s t',
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    t_wfs st.subst ∧
    sub_completion tvs st.next_uvar st.subst constraints s ∧
    SUBSET (FDOM st.subst) (count st.next_uvar) ∧
    FDOM s = count st.next_uvar ∧
    check_t 0 (count st.next_uvar) t' ∧
    t = convert_t (t_walkstar s t') →
    ∃ (st' : infer_st), ∃ s', ∃ constraints',
    infer_shape l ienv sa t' st = (M_success (), st') ∧
    sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
    SUBSET (FDOM st'.subst) (count st'.next_uvar) ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s') ∧
    (∀ tvs (tenv : type_env) sas ts,
    type_shapes tvs tenv sas ts →
    ∀ l (ienv : inf_env) (st : infer_st) constraints s ts',
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    t_wfs st.subst ∧
    sub_completion tvs st.next_uvar st.subst constraints s ∧
    SUBSET (FDOM st.subst) (count st.next_uvar) ∧
    FDOM s = count st.next_uvar ∧
    EVERY (check_t 0 (count st.next_uvar)) ts' ∧
    ts = MAP (convert_t ∘ t_walkstar s) ts' →
    ∃ (st' : infer_st), ∃ s', ∃ constraints',
    infer_shapes l ienv sas ts' st = (M_success (), st') ∧
    sub_completion tvs st'.next_uvar st'.subst constraints' s' ∧
    SUBSET (FDOM st'.subst) (count st'.next_uvar) ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s') := by
  have both (n : Nat) (tenv : type_env) (l : loc_err_info) (env : inf_env)
      (ctor : tenv_ctor_ok tenv.c) (hc : env.inf_c = tenv.c) (ht : env.inf_t = tenv.t)
      (ab : tenv_abbrev_ok tenv.t) := by
    let Ready (st : infer_st) cs s := t_wfs st.subst ∧ sub_completion n st.next_uvar st.subst cs s ∧
      SUBSET (FDOM st.subst) (count st.next_uvar) ∧ FDOM s = count st.next_uvar
    let Done (m : M infer_st Unit (Option ast.locs × mlstring.mlstring)) (st : infer_st) s := ∃ last s' cs', m st = (M_success (),last) ∧
      sub_completion n last.next_uvar last.subst cs' s' ∧ SUBSET (FDOM last.subst) (count last.next_uvar) ∧
      FDOM s' = count last.next_uvar ∧ t_compat s s'
    let P (sa : shape_assert) := ∀ st cs s u, Ready st cs s → check_t 0 (count st.next_uvar) u →
      type_shape n tenv sa (convert_t (t_walkstar s u)) → Done (infer_shape l env sa u) st s
    let Q (sas : List shape_assert) := ∀ st cs s us, Ready st cs s → EVERY (check_t 0 (count st.next_uvar)) us →
      type_shapes n tenv sas (MAP (convert_t ∘ t_walkstar s) us) → Done (infer_shapes l env sas us) st s
    have ws {st cs s} (h : Ready st cs s) := pure_add_constraints_wfs _ _ _ ⟨h.2.1.1,h.1⟩
    have ground {st cs s u} (h : Ready st cs s) (hu : check_t 0 (count st.next_uvar) u) :=
      sub_completion_completes u ⟨ws h,hu,h.2.2.2,fun k hk => h.2.1.2.2 k (h.2.1.2.1 k hk)⟩
    have stay {m st cs s} (h : Ready st cs s) (run : m st = (M_success (),st)) : Done m st s :=
      ⟨st,s,cs,run,h.2.1,h.2.2.1,h.2.2.2,t_compat_refl _ (ws h)⟩
    have freshApp {st cs s u ts tc} (h : Ready st cs s) (hu : check_t 0 (count st.next_uvar) u)
        (he : convert_t (t_walkstar s u) = Tapp ts tc) :
        let vars := MAP (fun k => Infer_Tuvar (st.next_uvar+k)) (COUNT_LIST ts.length)
        let start := {st with next_uvar := st.next_uvar + ts.length}
        ∃ last cs' s', add_constraint l u (Infer_Tapp vars tc) start = (M_success (),last) ∧
          Ready last cs' s' ∧ t_compat s s' ∧ EVERY (check_t 0 (count last.next_uvar)) vars ∧
          MAP (convert_t ∘ t_walkstar s') vars = ts := by
      let vars := MAP (fun k => Infer_Tuvar (st.next_uvar+k)) (COUNT_LIST ts.length)
      let start := {st with next_uvar := st.next_uvar + ts.length}
      have fv := check_t_to_check_freevars n EMPTY _ (ground h hu)
      rw [he,check_freevars] at fv
      obtain ⟨_,allcs,wsx,submap,_,dom,elts,checks⟩ := extend_multi_props st cs s ts n
        ⟨h.1,ws h,h.2.1.1,h.2.1.2.2,fv,h.2.2.2⟩
      let sx := FUPDATE_LIST s (ZIP (MAP (fun k => st.next_uvar+k) (COUNT_LIST ts.length),MAP unconvert_t ts))
      have compat : t_compat s sx := SUBMAP_t_compat _ _ ⟨wsx,submap⟩
      have walk : MAP (t_walkstar sx) vars = MAP unconvert_t ts := by
        apply List.ext_getElem
        · simp [vars,MAP,Aux.COUNT_LIST_eq]
        · intro k hk hk'
          have bound : k < ts.length := by simpa [MAP] using hk'
          have ek := elts k bound
          change t_walkstar sx _ = _ at ek
          rw [Aux.EL_eq _ _ hk'] at ek
          simpa [vars,MAP,Aux.COUNT_LIST_eq] using ek
      have eq : t_walkstar sx u = t_walkstar sx (Infer_Tapp vars tc) := by
        rw [t_compat_ground_walkstar ⟨compat,ground h hu⟩,(t_walkstar_eqn1 sx 0 _ _ wsx).2,walk]
        have e := congrArg unconvert_t he
        rw [check_t_empty_unconvert_convert_id _ _ (ground h hu)] at e
        simpa [unconvert_t,MAP] using e
      have sub : sub_completion n start.next_uvar start.subst _ sx :=
        ⟨allcs,fun k hk => dom ▸ hk,checks⟩
      obtain ⟨m,s',cs',run,hsub,hdom,hd,hcomp,agree⟩ := add_constraint_complete (l := l) start
        ⟨h.1,sub,dom,eq⟩
      have wm' : t_wfs m := by
        obtain ⟨_,z,hz,eq⟩ := (add_constraint_success _ _ _ _ _ _).1 run
        cases congrArg infer_st.subst eq
        exact t_unify_wfs _ _ _ _ ⟨h.1,hz⟩
      refine ⟨_,cs',s',run,⟨wm',hsub,hdom,hd⟩,t_compat_trans _ _ _ ⟨compat,hcomp⟩,?_,?_⟩
      · simp only [vars,MAP,Aux.COUNT_LIST_eq,Aux.EVERY_iff,List.mem_map,List.mem_range]
        rintro _ ⟨k,hk,rfl⟩
        simpa [check_t,count,start] using Nat.add_lt_add_left hk st.next_uvar
      · have lifted := congrArg (List.map convert_t) walk
        have iden : (ts.map unconvert_t).map convert_t = ts := by
          rw [List.map_map]
          conv => rhs; rw [← List.map_id (l := ts)]
          apply List.map_congr_left
          intro t hm
          exact check_freevars_empty_convert_unconvert_id _ _ ((Aux.EVERY_iff _ _).1 fv _ hm)
        simpa only [vars,MAP,List.map_map,Function.comp_def,agree] using (show (vars.map (t_walkstar sx)).map convert_t = ts from lifted.trans iden)
    have nilQ : Q [] := by
      intro st cs s us h hu typed
      cases us with
      | nil => exact stay h (infer_shape_expand.2.2.2.2.2.1 _ _ _)
      | cons => contradiction
    have consQ {a as} (ip : P a) (iq : Q as) : Q (a::as) := by
      intro st cs s us h hu typed
      cases us with
      | nil => contradiction
      | cons u us =>
        obtain ⟨m,s1,cs1,run,hsub,hdom,hd,compat⟩ := ip _ _ _ _ h hu.1 typed.1
        have hm : Ready m cs1 s1 := ⟨infer_shape_wfs.1 _ _ _ _ _ _ ⟨run,h.1⟩,hsub,hdom,hd⟩
        have mono := infer_shape_next_uvar_mono.1 _ _ _ _ _ _ run
        have eq : MAP (convert_t ∘ t_walkstar s1) us = MAP (convert_t ∘ t_walkstar s) us :=
          List.map_congr_left (fun t ht => congrArg convert_t (t_compat_ground_walkstar
            ⟨compat,ground h ((Aux.EVERY_iff _ _).1 hu.2 t ht)⟩))
        obtain ⟨last,s2,cs2,tail,h2,h3,h4,h5⟩ := iq _ _ _ _ hm (check_t_more4.2 _ _ _ hu.2 _ mono) (eq ▸ typed.2)
        exact ⟨_,_,_,by rw [infer_shape_expand.2.2.2.2.2.2.1,run]; exact tail,
          h2,h3,h4,t_compat_trans _ _ _ ⟨compat,h5⟩⟩
    have allP (sa : shape_assert) : P sa := by
      induction sa using shape_assert.rec (motive_2 := Q) with
      | nil => exact nilQ
      | cons _ _ ih it => exact consQ ih it
      | AnyA => intro st cs s u h _ _; exact stay h (infer_shape_expand.1 _ _ _ _)
      | PrimA ty =>
        intro st cs s u h hu typed
        have he : convert_t (t_walkstar s u) = t_of ty := typed
        rw [t_of_t_num_of] at he
        have e := congrArg unconvert_t he
        rw [check_t_empty_unconvert_convert_id _ _ (ground h hu)] at e
        have eq : t_walkstar s u = t_walkstar s (Infer_Tapp [] (t_num_of ty)) := by
          rw [(t_walkstar_eqn1 s 0 [] _ (ws h)).2]; simpa [unconvert_t,MAP] using e
        obtain ⟨_,_,_,r,hs,hd,hf,hw,_⟩ := add_constraint_complete (l := l) st ⟨h.1,h.2.1,h.2.2.2,eq⟩
        exact ⟨_,_,_,(infer_shape_expand.2.1 _ _ _ _ _).trans r,hs,hd,hf,hw⟩
      | ConsA cn =>
        intro st cs s u h hu typed
        obtain ⟨k,bs,hp⟩ := typed
        have arity : ienv_con_arity env cn = k := by
          generalize convert_t (t_walkstar s u) = ty at hp
          cases hp with
          | pcon_some _ _ hps hl =>
            have len := type_ps_length _ _ _ _ _ hps
            simpa [ienv_con_arity,hc,hl,LENGTH,Aux.REPLICATE_eq,MAP] using len.symm
        obtain ⟨v,b,m,s1,cs1,r,hs,hd,hf,compat,_,same⟩ := infer_p_complete.1 _ _ _ _ _ hp l s env st cs
          ⟨ctor,hc,ht,ab,h⟩
        have hm : Ready m cs1 s1 := ⟨infer_p_wfs.1 _ _ _ _ _ _ _ ⟨h.1,r⟩,hs,hd,hf⟩
        have eq : t_walkstar s1 u = t_walkstar s1 v := by
          rw [t_compat_ground_walkstar ⟨compat,ground h hu⟩]
          exact convert_bi_remove ⟨same,ground h hu,ground hm (infer_p_check_t.1 _ _ _ _ _ _ _ r).2⟩
        obtain ⟨z,s2,cs2,ra,h2,h3,h4,h5,_⟩ := add_constraint_complete (l := l) m ⟨hm.1,hs,hf,eq⟩
        exact ⟨{m with subst := z},_,_,by rw [infer_shape_expand.2.2.1,arity,r]; exact ra,h2,h3,h4,t_compat_trans _ _ _ ⟨compat,h5⟩⟩
      | TupleA sas ih =>
        intro st cs s u h hu typed
        obtain ⟨ts,he,hsh⟩ := typed
        have len := type_shapes_length _ _ hsh
        obtain ⟨m,cm,sm,add,hm,compat,checked,eq⟩ := freshApp h hu he
        obtain ⟨last,s2,cs2,r,h2,h3,h4,h5⟩ := ih _ _ _ _ hm checked (by rw [eq]; exact hsh)
        refine ⟨_,_,_,?_,h2,h3,h4,t_compat_trans _ _ _ ⟨compat,h5⟩⟩
        rw [infer_shape_expand.2.2.2.1,← len,n_fresh_uvar_eq]
        simp only [add]
        exact r
      | ListA sa ih =>
        intro st cs s u h hu typed
        obtain ⟨ty,he,hsh⟩ := typed
        obtain ⟨m,cm,sm,add,hm,compat,checked,eq⟩ := freshApp (ts := [ty]) h hu he
        simp only [List.length_cons,List.length_nil,COUNT_LIST,MAP,List.map_nil,List.map_cons,Nat.add_zero] at add checked eq
        have et := (List.cons.inj eq).1
        obtain ⟨last,s2,cs2,r,h2,h3,h4,h5⟩ := ih _ _ _ _ hm checked.1 (by simpa only [← et] using hsh)
        exact ⟨_,_,_,by rw [infer_shape_expand.2.2.2.2.1]; simp only [fresh_uvar,add]; exact r,
          h2,h3,h4,t_compat_trans _ _ _ ⟨compat,h5⟩⟩
    have allQ (sas : List shape_assert) : Q sas := by
      induction sas with
      | nil => exact nilQ
      | cons a as ih => exact consQ (allP a) ih
    exact And.intro allP allQ
  constructor <;> rintro n tenv sa _ typed l env st cs s u ⟨ctor,hc,ht,ab,w,sub,hd,hf,hu,rfl⟩
  · exact (both n tenv l env ctor hc ht ab).1 sa st cs s u ⟨w,sub,hd,hf⟩ hu typed
  · exact (both n tenv l env ctor hc ht ab).2 sa st cs s u ⟨w,sub,hd,hf⟩ hu typed

/- HOL4: !bindings.
  lookup_var x (bind_var_list 0 bindings tenvE) tenv =
  case x of
  Short id =>
    (case ALOOKUP bindings id of
      SOME t => SOME (0,t)
    | NONE => lookup_var x tenvE tenv)
  | _ => lookup_var x tenvE tenv -/
theorem lookup_var_bind_var_list :
    ∀ bindings,
    lookup_var x (bind_var_list 0 bindings tenvE) tenv =
    match x with
    | .Short key =>
    (match ALOOKUP bindings key with
    | some t => some (0,t)
    | none => lookup_var x tenvE tenv)
    | _ => lookup_var x tenvE tenv := by 
  intro bs
  cases x with
  | Long m id => rfl
  | Short k =>
    induction bs with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨n,t⟩
      by_cases hn : n = k <;>
        simp_all [lookup_var,lookup_varE,tveLookup,bind_var_list,ALOOKUP,deBruijn_inc0.1]

/- HOL4: ∀pes st' constraints' s'.
  pes ≠ [] ∧
  ienv_ok (count uvar) ienv ∧
  uvar ≤ st'.next_uvar ∧
  t_wfs st'.subst ∧
  env_rel_complete s' ienv tenv tenvE ∧
  (∀x::set pes.
    ∃bindings.
      ALL_DISTINCT (pat_bindings (FST x)) ∧
      type_p (num_tvs tenvE) tenv (FST x) t1 bindings ∧
      type_e tenv (bind_var_list 0 bindings tenvE) (SND x) t2 ∧
      ∀l s'' ienv' st'' constraints''.
        ienv_ok (count st''.next_uvar) ienv' ∧ t_wfs st''.subst ∧
        FDOM st''.subst ⊆ count st''.next_uvar ∧
        sub_completion (num_tvs (bind_var_list 0 bindings tenvE)) st''.next_uvar st''.subst constraints'' s'' ∧
        FDOM s'' = count st''.next_uvar ∧
        env_rel_complete s'' ienv' tenv (bind_var_list 0 bindings tenvE) ⇒
        ∃t'' st''' s''' constraints'''.
          infer_e l ienv' (SND x) st'' = (M_success t'',st''') ∧
          sub_completion (num_tvs tenvE) st'''.next_uvar st'''.subst constraints''' s''' ∧
          FDOM st'''.subst ⊆ count st'''.next_uvar ∧
          FDOM s''' = count st'''.next_uvar ∧ t_compat s'' s''' ∧
          t2 = convert_t (t_walkstar s''' t'')) ∧
  sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
  FDOM st'.subst ⊆ count st'.next_uvar ∧
  FDOM s' = count st'.next_uvar ∧
  unconvert_t t1 = t_walkstar s' t1' ∧
  unconvert_t t2 = t_walkstar s' t2'
  ⇒
  ?st'' s'' constraints''.
  infer_pes l ienv pes t1' t2' st' = (M_success (), st'') ∧
  sub_completion (num_tvs tenvE) st''.next_uvar st''.subst constraints'' s'' ∧
  FDOM st''.subst ⊆ count st''.next_uvar ∧
  FDOM s'' = count st''.next_uvar ∧
  t_compat s' s'' -/
theorem infer_pes_complete :
    ∀ pes (st' : infer_st) constraints' s',
    pes ≠ [] ∧
    ienv_ok (count uvar) ienv ∧
    uvar ≤ st'.next_uvar ∧
    t_wfs st'.subst ∧
    env_rel_complete s' ienv tenv tenvE ∧
    (∀ x ∈ LIST_TO_SET pes,
    ∃ bindings,
    ALL_DISTINCT (pat_bindings (Prod.fst x)) ∧
    type_p (num_tvs tenvE) tenv (Prod.fst x) t1 bindings ∧
    type_e tenv (bind_var_list 0 bindings tenvE) (Prod.snd x) t2 ∧
    ∀ l s'' (ienv' : inf_env) (st'' : infer_st) constraints'',
    ienv_ok (count st''.next_uvar) ienv' ∧ t_wfs st''.subst ∧
    SUBSET (FDOM st''.subst) (count st''.next_uvar) ∧
    sub_completion (num_tvs (bind_var_list 0 bindings tenvE)) st''.next_uvar st''.subst constraints'' s'' ∧
    FDOM s'' = count st''.next_uvar ∧
    env_rel_complete s'' ienv' tenv (bind_var_list 0 bindings tenvE) →
    ∃ t'', ∃ (st''' : infer_st), ∃ s''', ∃ constraints''',
    infer_e l ienv' (Prod.snd x) st'' = (M_success t'',st''') ∧
    sub_completion (num_tvs tenvE) st'''.next_uvar st'''.subst constraints''' s''' ∧
    SUBSET (FDOM st'''.subst) (count st'''.next_uvar) ∧
    FDOM s''' = count st'''.next_uvar ∧ t_compat s'' s''' ∧
    t2 = convert_t (t_walkstar s''' t'')) ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
    SUBSET (FDOM st'.subst) (count st'.next_uvar) ∧
    FDOM s' = count st'.next_uvar ∧
    unconvert_t t1 = t_walkstar s' t1' ∧
    unconvert_t t2 = t_walkstar s' t2' →
    ∃ (st'' : infer_st), ∃ s'', ∃ constraints'',
    infer_pes l ienv pes t1' t2' st' = (M_success (), st'') ∧
    sub_completion (num_tvs tenvE) st''.next_uvar st''.subst constraints'' s'' ∧
    SUBSET (FDOM st''.subst) (count st''.next_uvar) ∧
    FDOM s'' = count st''.next_uvar ∧
    t_compat s' s'' := by
  let n := num_tvs tenvE
  have step {st cs s} (h : Aux.M3PartD.Completion n st cs s) {u v} (eq : t_walkstar s u = t_walkstar s v) :
      ∃ z sl, add_constraint l u v st = (M_success (),{st with subst := z}) ∧
      Aux.M3PartD.Completion n {st with subst := z} cs sl ∧ t_compat s sl ∧
      ∀ x, t_walkstar sl x = t_walkstar s x := by
    have ok := pure_add_constraints_ignore s [(u,v)] ⟨Aux.M3PartD.completion_wf h,eq,True.intro⟩
    obtain ⟨z,sl,adds,last,compat,agree⟩ := Aux.M3PartD.completion_constraints h ok
    obtain ⟨mid,hu,he⟩ := adds
    change mid = z at he
    subst mid
    exact ⟨z,sl,(add_constraint_success _ _ _ _ _ _).2 ⟨rfl,z,hu,rfl⟩,last,compat,agree⟩
  have liftRel {a b sa sb ca cb} (ha : Aux.M3PartD.Completion n a ca sa)
      (hb : Aux.M3PartD.Completion n b cb sb) (mono : a.next_uvar ≤ b.next_uvar)
      (comp : t_compat sa sb) (rel : env_rel_complete sa ienv tenv tenvE) :
      env_rel_complete sb ienv tenv tenvE :=
    env_rel_complete_t_compat ⟨comp,by rw [ha.dom,hb.dom]; exact fun k hk => Nat.lt_of_lt_of_le hk mono,comp.2.1,rel⟩
  intro pes
  induction pes with
  | nil => rintro _ _ _ ⟨ne,_⟩; exact (ne rfl).elim
  | cons pe pes ih =>
    obtain ⟨p,e⟩ := pe
    rintro st cs s ⟨_,envok,ule,w,rel,branches,sub,bd,dom,e1,e2⟩
    have init : Aux.M3PartD.Completion n st cs s := ⟨w,sub,bd,dom⟩
    obtain ⟨bs,distinct,typed,_,expr⟩ := branches (p,e) (List.Mem.head _)
    obtain ⟨u,b,m,sm,cm,r,hs,hd,hf,compat,inv,eq⟩ := infer_p_complete.1 _ _ _ _ _ typed l s ienv st cs
      ⟨rel.2.1 ▸ envok.2.1,rel.2.1,rel.1,rel.1 ▸ envok.2.2,w,sub,bd,dom⟩
    have hm : Aux.M3PartD.Completion n m cm sm := ⟨infer_p_wfs.1 _ _ _ _ _ _ _ ⟨w,r⟩,hs,hd,hf⟩
    have pm := infer_p_next_uvar_mono.1 _ _ _ _ _ _ _ r
    have checks := infer_p_check_t.1 _ _ _ _ _ _ _ r
    have gu := Aux.M3PartD.completion_walk hm checks.2
    have eu := (congrArg unconvert_t eq).trans (check_t_empty_unconvert_convert_id _ _ gu)
    have g1 : check_t n EMPTY (t_walkstar s t1') := e1 ▸ eu ▸ gu
    have same1 := (t_compat_ground_walkstar ⟨compat,g1⟩).trans (e1.symm.trans eu)
    obtain ⟨z,sz,add,hz,cz,agree⟩ := step hm same1
    let entry := {m with subst := z}
    let bindings := b.map (fun (x,t) => (x,(0,t)))
    let extended := {ienv with inf_v := nsAppend (alist_to_ns bindings) ienv.inf_v}
    have relz := liftRel init hz pm (t_compat_trans _ _ _ ⟨compat,cz⟩) rel
    have invz := simp_tenv_invC_more _ _ ⟨inv,cz⟩
    have tags (xs : List (varN × infer_t)) (k : varN) : ALOOKUP (xs.map (fun p => (p.1,(0,p.2)))) k =
        (ALOOKUP xs k).map (fun v => (0,v)) := by
      induction xs with
      | nil => rfl
      | cons p xs it => by_cases hp : p.1 = k <;> simp [ALOOKUP,hp,it]
    have lookup (x : «namespace».id modN varN) : nsLookup extended.inf_v x =
        match x with
        | .Long _ _ => nsLookup ienv.inf_v x
        | .Short k => ((ALOOKUP b k).map (fun v => (0,v))).or (nsLookup ienv.inf_v x) := by
      cases envEq : ienv.inf_v with
      | Bind vs ms =>
        cases x <;> simp [extended,envEq,nsAppend,alist_to_ns,nsLookup,bindings,Aux.ALOOKUP_append,tags]
    have okm := ienv_ok_more _ _ _ ⟨envok,Nat.le_trans ule pm⟩
    have ok : ienv_ok (count entry.next_uvar) extended := by
      refine ⟨?_,okm.2⟩
      intro id v found
      rw [lookup] at found
      cases id with
      | Long mn i => exact okm.1 _ _ found
      | Short k =>
        cases bh : ALOOKUP b k with
        | none => exact okm.1 _ _ (by simpa [bh] using found)
        | some u =>
          have vh : (0,u) = v := by simpa [bh] using found
          subst v
          exact (Aux.EVERY_iff _ _).1 checks.1 _ (Aux.PD_ALOOKUP_mem_pair _ _ _ bh)
    have erel : env_rel_complete sz extended tenv (bind_var_list 0 bs tenvE) := by
      refine ⟨relz.1,relz.2.1,(env_rel_mods_bindings _ _ _).2 relz.2.2.1,?_⟩
      intro x tvs ty found
      rw [lookup_var_bind_var_list] at found
      rw [lookup,num_tvs_bind_var_list]
      cases x with
      | Long mn i => exact relz.2.2.2 _ _ _ found
      | Short k =>
        cases bh : ALOOKUP bs k with
        | none =>
          have empty : ALOOKUP b k = none := NOT_SOME_NONE _ (fun v hv => by
            obtain ⟨_,bad⟩ := invz.2 k v hv
            simp [bh] at bad)
          simpa [empty] using relz.2.2.2 _ _ _ (by simpa [bh] using found)
        | some tt =>
          have v := Option.some.inj (by simpa [bh] using found : some (0,tt) = some (tvs,ty))
          cases v
          obtain ⟨fv,u,bh',eu⟩ := invz.1 k _ bh
          refine ⟨⟨_,fv⟩,0,u,by simp [bh'],[],rfl,True.intro,?_⟩
          intro args len
          have emp : args = [] := List.length_eq_zero_iff.mp len
          subst args
          simp [infer_deBruijn_subst_id.1,eu,t_walkstar_idempotent sz cz.2.1]
    obtain ⟨v,last,sl,cl,re,hsl,hbd,hfl,clp,et⟩ := expr l sz extended entry cm
      ⟨ok,hz.wf,hz.bounded,by simpa [num_tvs_bind_var_list,n] using hz.sub,hz.dom,erel⟩
    have hl : Aux.M3PartD.Completion n last cl sl := ⟨infer_e_wfs.1 _ _ _ _ _ _ ⟨re,hz.wf⟩,hsl,hbd,hfl⟩
    have allc := t_compat_trans _ _ _ ⟨t_compat_trans _ _ _ ⟨compat,cz⟩,clp⟩
    have gv := Aux.M3PartD.completion_walk hl (infer_e_check_t.1 _ _ _ _ _ _ ⟨re,ok.1⟩)
    have ev := (congrArg unconvert_t et).trans (check_t_empty_unconvert_convert_id _ _ gv)
    have g2 : check_t n EMPTY (t_walkstar s t2') := e2 ▸ ev ▸ gv
    obtain ⟨z2,s2,add2,h2,c2,agree2⟩ := step hl ((t_compat_ground_walkstar ⟨allc,g2⟩).trans (e2.symm.trans ev))
    let next := {last with subst := z2}
    have total := t_compat_trans _ _ _ ⟨allc,c2⟩
    have le : st.next_uvar ≤ next.next_uvar := Nat.le_trans pm (infer_e_next_uvar_mono.1 l extended e entry last v re)
    obtain ⟨out,so,co,tail,sco,dout,dfin,cofin⟩ : ∃ out so co,
        infer_pes l ienv pes t1' t2' next = (M_success (),out) ∧ sub_completion n out.next_uvar out.subst co so ∧
        SUBSET (FDOM out.subst) (count out.next_uvar) ∧ FDOM so = count out.next_uvar ∧ t_compat s2 so := by
      by_cases empty : pes = []
      · subst pes; exact ⟨next,s2,cl,by rw [infer_pes]; rfl,h2.sub,h2.bounded,h2.dom,t_compat_refl _ (Aux.M3PartD.completion_wf h2)⟩
      · exact ih next cl s2 ⟨empty,envok,Nat.le_trans ule le,h2.wf,liftRel init h2 le total rel,
          fun x hx => branches x (List.mem_cons_of_mem _ hx),h2.sub,h2.bounded,h2.dom,
          e1.trans (t_compat_ground_walkstar ⟨total,g1⟩).symm,e2.trans (t_compat_ground_walkstar ⟨total,g2⟩).symm⟩
    refine ⟨out,so,co,?_,sco,dout,dfin,t_compat_trans _ _ _ ⟨total,cofin⟩⟩
    rw [infer_pes]
    change st_ex_bind _ _ st = _
    rw [ml_monadBase.st_ex_bind_success]
    refine ⟨_,_,r,?_⟩
    change st_ex_bind (check_dups _ _ _) _ m = _
    rw [ml_monadBase.st_ex_bind_success]
    refine ⟨(),m,(check_dups_success _ _ _ _ _ _).2 ⟨rfl,by change ALL_DISTINCT (MAP Prod.fst b); rw [← infer_p_bindings.1 _ _ _ _ _ _ _ r]; exact distinct⟩,?_⟩
    change st_ex_bind (add_constraint _ _ _) _ m = _
    rw [ml_monadBase.st_ex_bind_success]
    refine ⟨(),entry,add,?_⟩
    change st_ex_bind (infer_e l extended e) _ entry = _
    rw [ml_monadBase.st_ex_bind_success]
    refine ⟨v,last,re,?_⟩
    change st_ex_bind (add_constraint _ _ _) _ last = _
    rw [ml_monadBase.st_ex_bind_success]
    exact ⟨(),next,add2,tail⟩

/- HOL4: (∀n targs t t'.
  check_freevars (LENGTH targs) [] t ∧
  deBruijn_subst n targs t = t'
  ⇒
  ∀ls.
  deBruijn_subst n (targs++ls) t = t') -/
theorem deBrujin_subst_excess :
    (∀ n targs t t',
    check_freevars (LENGTH targs) [] t ∧
    deBruijn_subst n targs t = t' →
    ∀ ls,
    deBruijn_subst n (targs ++ ls) t = t') := by 
  rintro n args ty _ ⟨hc,rfl⟩ ls
  have el (i : Nat) (xs : List typeSystem.t) : i < xs.length → EL i (xs ++ ls) = EL i xs := by
    induction i generalizing xs with
    | zero => cases xs <;> simp [EL,HD]
    | succ i ih => cases xs with
      | nil => simp
      | cons x xs => exact fun h => ih xs (by simpa using h)
  induction ty using typeSystem.t.rec (motive_2 := fun ts => EVERY (check_freevars (LENGTH args) []) ts →
      MAP (deBruijn_subst n (args ++ ls)) ts = MAP (deBruijn_subst n args) ts) with
  | Tvar => simp [deBruijn_subst]
  | Tvar_db k =>
    simp only [check_freevars,LENGTH] at hc
    by_cases hk : k < n
    · simp [deBruijn_subst,hk]
    · have h₁ : k < args.length + n := by omega
      have h₂ : k < args.length + ls.length + n := by omega
      simp [deBruijn_subst,LENGTH,hk,h₁,h₂,List.length_append] at *
      exact el (k - n) args (by omega)
  | Tapp ts c ih => rw [check_freevars] at hc; simp only [deBruijn_subst,ih hc]
  | nil => rfl
  | cons t ts ih it => rename_i hc; exact (List.cons.injEq _ _ _ _).mpr ⟨ih hc.1,it hc.2⟩

/- HOL4: ∀subst t.
  check_t (LENGTH subst) {} t ⇒
  convert_t (infer_deBruijn_subst subst t) =
  deBruijn_subst 0 (MAP convert_t subst) (convert_t t) -/
theorem convert_infer_deBruijn_subst :
    ∀ subst t,
    check_t (LENGTH subst) EMPTY t →
    convert_t (infer_deBruijn_subst subst t) =
    deBruijn_subst 0 (MAP convert_t subst) (convert_t t) := by intro sub t h; exact ((deBruijn_subst_convert _ _).1 t h).symm

/- HOL4: ∀s s' uvars subst tvs.
  s SUBMAP s' ∧ t_wfs s' ∧
  FDOM s = count uvars ∧
  (∀n. n < uvars ⇒ check_t tvs {} (t_walkstar s (Infer_Tuvar n))) ∧
  (∀n. n < LENGTH subst ⇒ t_walkstar s' (Infer_Tuvar (n + uvars)) = t_walkstar s (EL n subst))
  ⇒
  (∀t.
  check_t (LENGTH subst) (count uvars) t ⇒
  t_walkstar s (infer_deBruijn_subst subst t) =
  t_walkstar s' (infer_deBruijn_subst (MAP (λn. Infer_Tuvar (n + uvars)) (COUNT_LIST (LENGTH subst))) t)) ∧
  ∀ts.
  EVERY (check_t (LENGTH subst) (count uvars)) ts ⇒
  MAP (t_walkstar s o infer_deBruijn_subst subst) ts =
  MAP (t_walkstar s' o infer_deBruijn_subst (MAP (λn. Infer_Tuvar (n + uvars)) (COUNT_LIST (LENGTH subst)))) ts -/
theorem t_walkstar_infer_db_subst :
    ∀ s s' uvars subst tvs,
    SUBMAP s s' ∧ t_wfs s' ∧
    FDOM s = count uvars ∧
    (∀ n, n < uvars → check_t tvs EMPTY (t_walkstar s (Infer_Tuvar n))) ∧
    (∀ n, n < LENGTH subst → t_walkstar s' (Infer_Tuvar (n + uvars)) = t_walkstar s (EL n subst)) →
    (∀ t,
    check_t (LENGTH subst) (count uvars) t →
    t_walkstar s (infer_deBruijn_subst subst t) =
    t_walkstar s' (infer_deBruijn_subst (MAP (fun n => Infer_Tuvar (n + uvars)) (COUNT_LIST (LENGTH subst))) t)) ∧
    ∀ ts,
    EVERY (check_t (LENGTH subst) (count uvars)) ts →
    MAP (t_walkstar s ∘ infer_deBruijn_subst subst) ts =
    MAP (t_walkstar s' ∘ infer_deBruijn_subst (MAP (fun n => Infer_Tuvar (n + uvars)) (COUNT_LIST (LENGTH subst)))) ts := by 
  rintro s s' uvs σ tvs ⟨hsub,hw,_,hg,hi⟩
  let args := MAP (fun n => Infer_Tuvar (n + uvs)) (COUNT_LIST (LENGTH σ))
  have hl : args.length = σ.length := by simp [args,MAP,Aux.COUNT_LIST_eq,LENGTH]
  have hs := t_wfs_SUBMAP _ _ ⟨hw,hsub⟩
  let L := t_walkstar s ∘ infer_deBruijn_subst σ
  let R := t_walkstar s' ∘ infer_deBruijn_subst args
  have h (ty : infer_t) : check_t σ.length (count uvs) ty → L ty = R ty := by
    induction ty using infer_t.rec (motive_2 := fun ts => EVERY (check_t σ.length (count uvs)) ts → MAP L ts = MAP R ts) with
    | Infer_Tuvar k =>
      simp only [check_t,count,L,R,Function.comp_apply,infer_deBruijn_subst]
      exact fun hk => submap_t_walkstar_replace ⟨hw,hsub,hg k hk⟩
    | Infer_Tvar_db k =>
      intro hc
      simp only [check_t] at hc
      have hk : k < args.length := hl.symm ▸ hc
      have he : EL k args = Infer_Tuvar (k+uvs) := by
        rw [Aux.EL_eq k args hk]
        simp [args,MAP,Aux.COUNT_LIST_eq]
      simp [L,R,infer_deBruijn_subst,hl,hc,he,(hi k hc).symm]
    | Infer_Tapp ts c ih =>
      simp only [L,R,Function.comp_apply,(infer_deBruijn_subst_alt _ 0 ts c).2.1,
        (t_walkstar_eqn1 s 0 _ c hs).2,(t_walkstar_eqn1 s' 0 _ c hw).2,check_t]
      intro hc
      congr 1
      simpa only [L,R,MAP,List.map_map] using ih ((Aux.EVERY_iff _ _).2 hc)
    | nil => rfl
    | cons t ts ih it => rename_i hc; exact (List.cons.injEq _ _ _ _).mpr ⟨ih hc.1,it hc.2⟩
  refine ⟨h,?_⟩
  intro ts hc
  exact List.map_congr_left (fun t ht => h t ((Aux.EVERY_iff _ _).1 hc t ht))

/- HOL4: (ienv_val_ok cuvs env ∧ cuvs ⊆ cuvs' ⇒
  ienv_val_ok cuvs' env) ∧
  (ienv_val_ok (count uvs) env ∧ uvs ≤ uvs' ⇒
  ienv_val_ok (count uvs') env) -/
theorem ienv_val_ok_more {α β : Type} (env : «namespace».«namespace» α β (Nat × infer_t)) :
    (ienv_val_ok cuvs env ∧ SUBSET cuvs cuvs' →
    ienv_val_ok cuvs' env) ∧
    (ienv_val_ok (count uvs) env ∧ uvs ≤ uvs' →
    ienv_val_ok (count uvs') env) := by 
  constructor
  · rintro ⟨h,hs⟩ i ⟨n,t⟩ hi
    exact check_t_more5.1 _ _ _ (h i _ hi) _ hs
  · rintro ⟨h,hle⟩ i ⟨n,t⟩ hi
    exact check_t_more4.1 _ _ _ (h i _ hi) _ hle

end infer_eComplete

namespace Aux.M3PartD
open HOL ast infer_t infer inferProps envRel typeSystem typeSysProps typeSoundInvariants unify ml_monadBase «namespace» infer_eComplete

structure Ext (n : Nat) (a : infer_st) (s : fmap Nat infer_t)
    (b : infer_st) (cs : List (infer_t × infer_t)) (r : fmap Nat infer_t) : Prop where
  complete : Completion n b cs r
  compat : t_compat s r
  mono : a.next_uvar ≤ b.next_uvar

theorem ext_self (h : Completion n a cs s) : Ext n a s a cs s :=
  ⟨h,t_compat_refl _ (completion_wf h),Nat.le_refl _⟩

theorem ext_trans (h : Ext n a s b bs z) (k : Ext n b z c cs r) : Ext n a s c cs r :=
  ⟨k.complete,t_compat_trans _ _ _ ⟨h.compat,k.compat⟩,Nat.le_trans h.mono k.mono⟩

theorem ext_env (h : Ext n a s b cs r) (ok : ienv_ok (count a.next_uvar) env) :
    ienv_ok (count b.next_uvar) env := ienv_ok_more _ _ _ ⟨ok,h.mono⟩

theorem ext_rel (init : Completion (num_tvs ev) a ca s) (h : Ext (num_tvs ev) a s b cb r)
    (rel : env_rel_complete s env tenv ev) : env_rel_complete r env tenv ev :=
  env_rel_complete_t_compat ⟨h.compat,by rw [init.dom,h.complete.dom]; exact fun k hk => Nat.lt_of_lt_of_le hk h.mono,h.compat.2.1,rel⟩

structure Represents (n : Nat) (s : fmap Nat infer_t) (u : infer_t) (ty : typeSystem.t) : Prop where
  ground : check_t n EMPTY (t_walkstar s u)
  conv : ty = convert_t (t_walkstar s u)

theorem rep_lift (r : Represents n s u ty) (h : t_compat s z) : Represents n z u ty := by
  have same := t_compat_ground_walkstar ⟨h,r.ground⟩
  exact ⟨same ▸ r.ground,same ▸ r.conv⟩

theorem rep_unconvert (r : Represents n s u ty) : unconvert_t ty = t_walkstar s u :=
  (congrArg unconvert_t r.conv).trans (check_t_empty_unconvert_convert_id _ _ r.ground)

theorem rep_fv (r : Represents n s u ty) : check_freevars n [] ty :=
  r.conv ▸ check_t_to_check_freevars _ EMPTY _ r.ground

theorem rep_app (w : t_wfs s) (h : List.Forall₂ (Represents n s) xs ts) (tc : type_ident) :
    Represents n s (Infer_Tapp xs tc) (Tapp ts tc) := by
  constructor <;> rw [(t_walkstar_eqn1 s 0 _ tc w).2]
  · simp only [check_t,← Aux.EVERY_iff]
    induction h with
    | nil => trivial
    | cons hr _ ih => exact ⟨hr.ground,ih⟩
  · simp only [convert_t,typeSystem.t.Tapp.injEq,and_true]
    induction h with
    | nil => rfl
    | cons hr _ ih => exact (List.cons.injEq ..).mpr ⟨hr.conv,ih⟩

theorem rep_const (w : t_wfs s) (tc : type_ident) : Represents n s (Tem tc) (Tapp [] tc) :=
  rep_app w .nil tc

theorem reps_eq (h : List.Forall₂ (Represents n s) xs ts) : ts = MAP (convert_t ∘ t_walkstar s) xs := by
  induction h with
  | nil => rfl
  | cons hr _ ih => exact (List.cons.injEq ..).mpr ⟨hr.conv,ih⟩

theorem reps_checked (h : List.Forall₂ (Represents n s) xs ts) : EVERY (check_t n EMPTY) (MAP (t_walkstar s) xs) := by
  induction h with
  | nil => trivial
  | cons hr _ ih => exact ⟨hr.ground,ih⟩

theorem reps_lift (h : List.Forall₂ (Represents n s) xs ts) (c : t_compat s z) :
    List.Forall₂ (Represents n z) xs ts := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (rep_lift hr c) ih

theorem complete_unify (init : Completion n a cs s) (r1 : Represents n s u ty) (r2 : Represents n s v ty) :
    ∃ z last, add_constraint l u v a = (M_success (),{a with subst := z}) ∧ Ext n a s {a with subst := z} cs last := by
  have eq := (rep_unconvert r1).symm.trans (rep_unconvert r2)
  obtain ⟨z,last,adds,h,c,_⟩ := completion_constraints init (xs := [(u,v)])
    (pure_add_constraints_ignore _ _ ⟨completion_wf init,eq,True.intro⟩)
  obtain ⟨m,hu,he⟩ := adds
  change m = z at he
  subst m
  exact ⟨z,last,(add_constraint_success _ _ _ _ _ _).mpr ⟨rfl,z,hu,rfl⟩,h,c,Nat.le_refl _⟩

abbrev NewVars (a : infer_st) (k : Nat) := MAP (fun j => Infer_Tuvar (a.next_uvar+j)) (COUNT_LIST k)
theorem complete_fresh_list (init : Completion n a cs s) (ok : EVERY (check_freevars n []) ts) :
    ∃ c z, Ext n a s {a with next_uvar := a.next_uvar+ts.length} c z ∧
    List.Forall₂ (Represents n z) (NewVars a ts.length) ts := by
  obtain ⟨c,z,h,compat,eq⟩ := fresh_completion init ts ok
  refine ⟨c,z,⟨h,compat,Nat.le_add_right _ _⟩,?_⟩
  generalize he : NewVars a ts.length = xs at *
  change MAP (t_walkstar z) (NewVars a ts.length) = MAP unconvert_t ts at eq
  rw [he] at eq
  clear he h compat init
  induction ts generalizing xs with
  | nil => cases xs <;> simp_all [MAP]
  | cons t ts ih =>
    cases xs with
    | nil => cases eq
    | cons x xs =>
      obtain ⟨hh,ht⟩ := List.cons.inj eq
      exact .cons ⟨hh ▸ check_freevars_to_check_t _ _ () ok.1,hh ▸ (check_freevars_empty_convert_unconvert_id _ _ ok.1).symm⟩ (ih ok.2 _ ht)

theorem complete_fresh (init : Completion n a cs s) (fv : check_freevars n [] ty) :
    ∃ c z, Ext n a s {a with next_uvar := a.next_uvar+1} c z ∧ Represents n z (Infer_Tuvar a.next_uvar) ty := by
  obtain ⟨c,z,h,reps⟩ := complete_fresh_list init (ts := [ty]) ⟨fv,True.intro⟩
  have : List.Forall₂ (Represents n z) [Infer_Tuvar a.next_uvar] [ty] := by
    simpa [NewVars,Aux.COUNT_LIST_eq,MAP] using reps
  cases this with | cons r _ => exact ⟨_,_,h,r⟩

abbrev CExpr (tenv : type_env) (ev : tenv_val_exp) (e : exp) (ty : typeSystem.t) := ∀ l env a cs s,
  Completion (num_tvs ev) a cs s → ienv_ok (count a.next_uvar) env → env_rel_complete s env tenv ev →
  ∃ u b cb z, infer_e l env e a = (M_success u,b) ∧ Ext (num_tvs ev) a s b cb z ∧ Represents (num_tvs ev) z u ty
abbrev CExprs (tenv : type_env) (ev : tenv_val_exp) (es : List exp) (ts : List typeSystem.t) := ∀ l env a cs s,
  Completion (num_tvs ev) a cs s → ienv_ok (count a.next_uvar) env → env_rel_complete s env tenv ev →
  ∃ us b cb z, infer_es l env es a = (M_success us,b) ∧ Ext (num_tvs ev) a s b cb z ∧ List.Forall₂ (Represents (num_tvs ev) z) us ts
abbrev CFuns (tenv : type_env) (ev : tenv_val_exp) (fs : List (varN × varN × exp)) (bs : List (varN × typeSystem.t)) := ∀ l env a cs s,
  Completion (num_tvs ev) a cs s → ienv_ok (count a.next_uvar) env → env_rel_complete s env tenv ev →
  ∃ us b cb z, infer_funs l env fs a = (M_success us,b) ∧ Ext (num_tvs ev) a s b cb z ∧ List.Forall₂ (Represents (num_tvs ev) z) us (MAP Prod.snd bs)

def extendedBindings (env : inf_env) (names : List varN) (us : List infer_t) : inf_env :=
  {env with inf_v := nsAppend (alist_to_ns (MAP2 (fun k u => (k,0,u)) names us)) env.inf_v}

theorem cbind_one {ty : typeSystem.t} (h : Completion (num_tvs ev) a cs s) (ok : ienv_ok (count a.next_uvar) env)
    (rel : env_rel_complete s env tenv ev) (x : varN) (r : Represents (num_tvs ev) s u ty)
    (ht : check_t 0 (count a.next_uvar) u) :
    ienv_ok (count a.next_uvar) {env with inf_v := nsBind x (0,u) env.inf_v} ∧
    env_rel_complete s {env with inf_v := nsBind x (0,u) env.inf_v} tenv (.Bind_name x 0 ty ev) := by
  refine ⟨⟨namespaceProps.nsAll_nsBind _ _ _ _ ⟨ht,ok.1⟩,ok.2⟩,
    rel.1,rel.2.1,(env_rel_mods_bind ..).mpr rel.2.2.1,?_⟩
  intro id tv tt found
  change lookup_var id (bind_var_list 0 [(x,ty)] ev) tenv = _ at found
  rw [lookup_var_bind_var_list] at found
  change _ ∧ ∃ a b, nsLookup (nsBind x (0,u) env.inf_v) id = some (a,b) ∧ _
  rw [namespaceProps.Aux.nsLookup_nsBind_eq]
  cases id with
  | Long => simpa [num_tvs] using rel.2.2.2 _ _ _ found
  | Short key =>
    by_cases same : x = key
    · subst key
      simp [ALOOKUP] at found
      obtain ⟨rfl,rfl⟩ := found
      refine ⟨⟨_,rep_fv r⟩,0,u,by simp,[],rfl,True.intro,?_⟩
      intro args len
      cases List.length_eq_zero_iff.mp len
      simp [infer_deBruijn_subst_id.1,rep_unconvert r,t_walkstar_idempotent s (completion_wf h)]
    · simpa [same,Ne.symm same] using rel.2.2.2 _ _ _ (by simpa [ALOOKUP,same] using found : lookup_var (.Short key) ev tenv = some (tv,tt))

theorem cbind_many (h : Completion (num_tvs ev) a cs s) (ok : ienv_ok (count a.next_uvar) env)
    (rel : env_rel_complete s env tenv ev) (rs : List.Forall₂ (Represents (num_tvs ev) s) us (MAP Prod.snd bs))
    (checks : EVERY (check_t 0 (count a.next_uvar)) us) :
    ienv_ok (count a.next_uvar) (extendedBindings env (MAP Prod.fst bs) us) ∧
    env_rel_complete s (extendedBindings env (MAP Prod.fst bs) us) tenv (bind_var_list 0 bs ev) := by
  induction bs generalizing us with
  | nil =>
    cases rs
    have eq : extendedBindings env [] [] = env := by cases env with | mk v c t => cases v; rfl
    simpa only [MAP,List.map_nil,eq,bind_var_list] using And.intro ok rel
  | cons p bs ih =>
    obtain ⟨x,t⟩ := p
    cases rs with
    | cons r rs =>
      obtain ⟨o,e⟩ := ih rs checks.2
      have pair := cbind_one (ev := bind_var_list 0 bs ev) (by simpa only [num_tvs_bind_var_list] using h)
        o e x (by simpa only [num_tvs_bind_var_list] using r) checks.1
      cases hh : env.inf_v with | Bind vs ms =>
        simpa [extendedBindings,MAP,MAP2,nsAppend,alist_to_ns,hh,nsBind,bind_var_list] using pair

theorem vars_check (a : infer_st) (k : Nat) :
    EVERY (check_t 0 (count (a.next_uvar+k))) (NewVars a k) := by
  rw [Aux.EVERY_iff]
  intro u hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
  simpa [check_t,count] using Nat.add_lt_add_left (List.mem_range.mp (by simpa [Aux.COUNT_LIST_eq] using hj)) a.next_uvar

theorem cexprs_cons (he : CExpr tenv ev e ty) (hes : CExprs tenv ev es ts) : CExprs tenv ev (e::es) (ty::ts) := by
  intro l env a cs s h ok rel
  obtain ⟨u,b,cb,z,re,ex,r⟩ := he l env a cs s h ok rel
  obtain ⟨us,c,cc,w,rs,ey,rr⟩ := hes l env b cb z ex.complete (ext_env ex ok) (ext_rel h ex rel)
  exact ⟨u::us,c,cc,w,by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,re,rs],ext_trans ex ey,.cons (rep_lift r ey.compat) rr⟩

theorem cexpr_fun {ty : typeSystem.t} (fv : check_freevars (num_tvs ev) [] ty)
    (ih : CExpr tenv (.Bind_name x 0 ty ev) e t2) : CExpr tenv ev (.Fun x e) (Tfn ty t2) := by
  intro l env a cs s h ok rel
  obtain ⟨cb,z,ex,r⟩ := complete_fresh h fv
  obtain ⟨o,er⟩ := cbind_one ex.complete (ext_env ex ok) (ext_rel h ex rel) x r (by simp [check_t,count])
  obtain ⟨v,c,cc,w,body,ey,rr⟩ := ih l _ _ _ _ ex.complete o er
  have hx : Ext (num_tvs ev) _ _ _ _ _ := ey
  exact ⟨_,c,cc,w,by rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.1]; simpa only [fresh_uvar,body],ext_trans ex hx,
    rep_app (completion_wf hx.complete) (.cons (rep_lift r ey.compat) (.cons rr .nil)) _⟩

theorem cexpr_let (ie : CExpr tenv ev e1 t1) (ib : CExpr tenv (opt_bind_name opt 0 t1 ev) e2 t2) :
    CExpr tenv ev (.Let opt e1 e2) t2 := by
  intro l env a cs s h ok rel
  obtain ⟨u,b,cb,z,first,ex,r⟩ := ie l env a cs s h ok rel
  have o := ext_env ex ok
  have er := ext_rel h ex rel
  cases opt with
  | none =>
    obtain ⟨v,c,cc,w,body,ey,rr⟩ := ib l env b cb z ex.complete o er
    exact ⟨v,c,cc,w,by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,first,nsOptBind,body],ext_trans ex ey,rr⟩
  | some x =>
    obtain ⟨ob,eb⟩ := cbind_one ex.complete o er x r (infer_e_check_t.1 _ _ _ _ _ _ ⟨first,ok.1⟩)
    obtain ⟨v,c,cc,w,body,ey,rr⟩ := ib l _ b cb z ex.complete ob eb
    exact ⟨v,c,cc,w,by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,first,nsOptBind,body],ext_trans ex ey,rr⟩

theorem cexpr_raise (ih : CExpr tenv ev e Texn) (fv : check_freevars (num_tvs ev) [] ty) :
    CExpr tenv ev (.Raise e) ty := by
  intro l env a cs s h ok rel
  obtain ⟨u,b,cb,z,re,ex,r⟩ := ih l env a cs s h ok rel
  obtain ⟨m,w,add,ey⟩ := complete_unify (l := l) ex.complete r (rep_const (completion_wf ex.complete) Texn_num)
  obtain ⟨cc,z',ez,r'⟩ := complete_fresh ey.complete fv
  exact ⟨_,_,_,_,by simp only [infer_e_expand.1,re,add,fresh_uvar],ext_trans (ext_trans ex ey) ez,r'⟩

theorem cexpr_app {op : ast.op} (ih : CExprs tenv ev es ts) (prim : type_op op ts ty)
    (fv : check_freevars (num_tvs ev) [] ty) : CExpr tenv ev (.App op es) ty := by
  intro l env a cs s h ok rel
  obtain ⟨us,b,cb,z,re,ex,rs⟩ := ih l env a cs s h ok rel
  obtain ⟨u,c,w,cc,opRun,sub,compat,bound,dom,eq⟩ := constrain_op_complete (l := l) b op ty _
    ⟨prim,ex.complete.sub,ex.complete.bounded,ex.complete.dom,ex.complete.wf,(reps_eq rs).symm,reps_checked rs,fv⟩
  have run : infer_e l env (.App op es) a = (M_success u,c) := by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.1,re,opRun]
  have hc : Completion (num_tvs ev) c cc w := ⟨infer_e_wfs.1 _ _ _ _ _ _ ⟨run,h.wf⟩,sub,bound,dom⟩
  exact ⟨_,_,_,_,run,⟨hc,t_compat_trans _ _ _ ⟨ex.compat,compat⟩,infer_e_next_uvar_mono.1 _ _ _ _ _ _ run⟩,
    completion_walk hc (infer_e_check_t.1 _ _ _ _ _ _ ⟨run,ok.1⟩),eq⟩

theorem cexpr_log {op : lop} (i1 : CExpr tenv ev e1 Tbool) (i2 : CExpr tenv ev e2 Tbool) :
    CExpr tenv ev (.Log op e1 e2) Tbool := by
  intro l env a cs s h ok rel
  obtain ⟨u,b,cb,z,r1,ex,h1⟩ := i1 l env a cs s h ok rel
  obtain ⟨v,c,cc,w,r2,ey,h2⟩ := i2 l env _ _ _ ex.complete (ext_env ex ok) (ext_rel h ex rel)
  obtain ⟨m,z',ra,ea⟩ := complete_unify (l := l) ey.complete (rep_lift h1 ey.compat) (rep_const (completion_wf ey.complete) Tbool_num)
  obtain ⟨m',w',rb,eb⟩ := complete_unify (l := l) ea.complete (rep_lift h2 ea.compat) (rep_const (completion_wf ea.complete) Tbool_num)
  exact ⟨_,_,_,_,by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.1,r1,r2,ra,rb],ext_trans (ext_trans ex ey) (ext_trans ea eb),rep_const (completion_wf eb.complete) _⟩

theorem cexpr_if (i1 : CExpr tenv ev e1 Tbool) (i2 : CExpr tenv ev e2 ty) (i3 : CExpr tenv ev e3 ty) :
    CExpr tenv ev (.If e1 e2 e3) ty := by
  intro l env a cs s h ok rel
  obtain ⟨u,b,cb,z,r1,ex,h1⟩ := i1 l env a cs s h ok rel
  obtain ⟨m,z',add,ea⟩ := complete_unify (l := l) ex.complete h1 (rep_const (completion_wf ex.complete) Tbool_num)
  have ax := ext_trans ex ea
  obtain ⟨v,c,cc,w,r2,ey,h2⟩ := i2 l env _ _ _ ea.complete (ext_env ax ok) (ext_rel h ax rel)
  have ay := ext_trans ax ey
  obtain ⟨q,d,cd,p,r3,ez,h3⟩ := i3 l env _ _ _ ey.complete (ext_env ay ok) (ext_rel h ay rel)
  obtain ⟨m',sl,add',eb⟩ := complete_unify (l := l) ez.complete (rep_lift h2 ez.compat) h3
  exact ⟨_,_,_,_,by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.1,r1,add,r2,r3,add'],ext_trans ay (ext_trans ez eb),rep_lift h2 (ext_trans ez eb).compat⟩

theorem cexpr_assert (ih : CExpr tenv ev e ty) (shape : type_shape (num_tvs ev) tenv sa ty) :
    CExpr tenv ev (.Assert e sa) ty := by
  intro l env a cs s h ok rel
  obtain ⟨u,b,cb,z,re,ex,r⟩ := ih l env a cs s h ok rel
  obtain ⟨c,w,cc,sh,sub,bd,dom,compat⟩ := infer_shape_complete.1 _ _ _ _ shape l env b cb z u
    ⟨rel.2.1 ▸ ok.2.1,rel.2.1,rel.1,rel.1 ▸ ok.2.2,ex.complete.wf,ex.complete.sub,ex.complete.bounded,ex.complete.dom,
     infer_e_check_t.1 _ _ _ _ _ _ ⟨re,ok.1⟩,r.conv⟩
  have run : infer_e l env (.Assert e sa) a = (M_success u,c) := by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,re,sh]
  exact ⟨_,_,_,_,run,⟨⟨infer_e_wfs.1 _ _ _ _ _ _ ⟨run,h.wf⟩,sub,bd,dom⟩,
    t_compat_trans _ _ _ ⟨ex.compat,compat⟩,infer_e_next_uvar_mono.1 _ _ _ _ _ _ run⟩,rep_lift r compat⟩

theorem cexpr_annot (ih : CExpr tenv ev e (type_name_subst tenv.t ty)) (fv : check_freevars_ast [] ty)
    (hn : check_type_names tenv.t ty) : CExpr tenv ev (.Tannot e ty) (type_name_subst tenv.t ty) := by
  intro l env a cs s h ok rel
  obtain ⟨u,b,cb,z,re,ex,r⟩ := ih l env a cs s h ok rel
  have fv' := rep_fv r
  have same : Represents (num_tvs ev) z (infer_type_subst [] (type_name_subst env.inf_t ty)) (type_name_subst tenv.t ty) := by
    rw [rel.1,(infer_type_subst_nil _).1 _ fv']
    have g := check_freevars_to_check_t _ _ () fv'
    have eq := t_walkstar_no_vars _ _ z ⟨completion_wf ex.complete,g⟩
    exact ⟨by rwa [eq],by rw [eq,check_freevars_empty_convert_unconvert_id _ _ fv']⟩
  obtain ⟨m,w,add,ey⟩ := complete_unify (l := l) ex.complete r same
  refine ⟨_,_,_,_,?_,ext_trans ex ey,rep_lift r ey.compat⟩
  rw [infer_e]
  change st_ex_bind _ _ a = _
  apply (ml_monadBase.st_ex_bind_success ..).mpr
  refine ⟨_,_,re,?_⟩
  change st_ex_bind (type_name_check_subst _ _ _ _ _) _ b = _
  apply (ml_monadBase.st_ex_bind_success ..).mpr
  refine ⟨_,b,(type_name_check_subst_success.1 ..).mpr ⟨rfl,rfl,fv,rel.1 ▸ hn⟩,?_⟩
  exact (ml_monadBase.st_ex_bind_success ..).mpr ⟨(),_,add,rfl⟩

theorem cfuns_cons {t1 t2 : typeSystem.t} (ie : CExpr tenv (.Bind_name x 0 t1 ev) e t2)
    (ifs : CFuns tenv ev fs bs) (fv : check_freevars (num_tvs ev) [] (Tfn t1 t2)) (f : varN) :
    CFuns tenv ev ((f,x,e)::fs) ((f,Tfn t1 t2)::bs) := by
  intro l env a cs s h ok rel
  obtain ⟨cb,z,ex,r⟩ := complete_fresh h (by
    have argTypes : EVERY (check_freevars (num_tvs ev) []) [t1,t2] := by simpa [Tfn,check_freevars,Aux.EVERY_iff] using fv
    exact argTypes.1)
  obtain ⟨o,er⟩ := cbind_one ex.complete (ext_env ex ok) (ext_rel h ex rel) x r (by simp [check_t,count])
  obtain ⟨v,c,cc,w,re,ey,rr⟩ := ie l _ _ _ _ ex.complete o er
  have ac := ext_trans ex ey
  obtain ⟨vs,d,cd,q,rf,ez,rs⟩ := ifs l env c cc w ey.complete (ext_env ac ok) (ext_rel h ac rel)
  exact ⟨_,_,_,_,by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,fresh_uvar,re,rf],ext_trans ac ez,
    .cons (rep_app (completion_wf ez.complete) (.cons (rep_lift r (ext_trans ey ez).compat) (.cons (rep_lift rr ez.compat) .nil)) _) rs⟩

theorem cexpr_var {ty : typeSystem.t} (id : «namespace».id modN varN) (fv : EVERY (check_freevars (num_tvs ev) []) args)
    (look : lookup_var id ev tenv = some (LENGTH args,ty)) : CExpr tenv ev (.Ident id) (deBruijn_subst 0 args ty) := by
  intro l env a cs s h ok rel
  obtain ⟨⟨k,valid⟩,tv,u,lu,approx⟩ := rel.2.2.2 _ _ _ look
  have ws := completion_wf h
  have ga : EVERY (check_t (num_tvs ev) EMPTY) (MAP unconvert_t args) := by
    rw [Aux.EVERY_iff] at fv ⊢
    intro _ hx
    obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
    exact check_freevars_to_check_t _ _ () (fv _ hmem)
  obtain ⟨inst,len,checked,eq⟩ := tscheme_approx_thm _ _ _ _ _ _ ws approx (MAP unconvert_t args)
    ⟨by simp [MAP,LENGTH],ga⟩
  let targets := MAP (convert_t ∘ t_walkstar s) inst
  have gi := check_t_walkstar.2 _ _ _ ⟨ws,checked,h.sub.2.2⟩
  have targetFV : EVERY (check_freevars (num_tvs ev) []) targets := by
    rw [Aux.EVERY_iff] at gi ⊢
    intro _ hx
    obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
    exact check_t_to_check_freevars _ EMPTY _ (gi _ hmem)
  obtain ⟨_,adds,wz,submap,_,dom,elts,gz⟩ := extend_multi_props a cs s targets _ ⟨h.wf,ws,h.sub.1,h.sub.2.2,targetFV,h.dom⟩
  let z := FUPDATE_LIST s (ZIP (MAP (fun j => a.next_uvar+j) (COUNT_LIST (LENGTH targets)), MAP unconvert_t targets))
  have size : LENGTH targets = tv := by simpa [targets,MAP,LENGTH] using len
  have instMap : MAP unconvert_t targets = MAP (t_walkstar s) inst := by
    have gt : EVERY (check_t (num_tvs ev) EMPTY) (MAP (t_walkstar s) inst) := by simpa [Aux.EVERY_iff,MAP] using gi
    simpa [targets,MAP,List.map_map,Function.comp_def] using convert_ground_list gt
  have walk := (t_walkstar_infer_db_subst s z a.next_uvar inst (num_tvs ev) ⟨submap,wz,h.dom,
    fun j hj => h.sub.2.2 _ (h.sub.2.1 _ hj),by
      intro j hj
      have hi : j < LENGTH targets := by simpa [targets,LENGTH,MAP] using hj
      have eq : t_walkstar z (Infer_Tuvar (a.next_uvar+j)) = EL j (MAP unconvert_t targets) := elts j hi
      rw [instMap,Aux.EL_eq _ _ (by simpa [MAP,LENGTH] using hj)] at eq
      simpa [Nat.add_comm,MAP,Aux.EL_eq _ _ hj] using eq⟩).1 u (by rw [len]; exact ok.1 _ _ lu)
  let b := {a with next_uvar := a.next_uvar+tv}
  let v := infer_deBruijn_subst (NewVars a tv) u
  have run : infer_e l env (.Ident id) a = (M_success v,b) := by
    have found := Eq.mpr (lookup_st_ex_success l id (mlstring.mlit "variable") env.inf_v a _ a) ⟨lu,rfl⟩
    simp only [infer_e_expand.2.2.2.2.2.2.2.2.1,found,n_fresh_uvar_eq,v,b,NewVars]
  have finish : Completion (num_tvs ev) b _ z := ⟨h.wf,⟨adds,fun j hj => dom ▸ (by simpa [b,size] using hj : j < a.next_uvar + LENGTH targets),gz⟩,
    fun j hj => Nat.lt_of_lt_of_le (h.bounded _ hj) (Nat.le_add_right _ _),by change FDOM z = count (a.next_uvar+tv); rw [← size]; exact dom⟩
  refine ⟨v,b,_,z,run,⟨finish,SUBMAP_t_compat _ _ ⟨wz,submap⟩,Nat.le_add_right _ _⟩,
    completion_walk finish (infer_e_check_t.1 _ _ _ _ _ _ ⟨run,ok.1⟩),?_⟩
  have wa : MAP (t_walkstar s) (MAP unconvert_t args) = MAP unconvert_t args :=
    by simpa [MAP] using (List.map_congr_left (fun x hx => t_walkstar_no_vars _ _ _ ⟨ws,(Aux.EVERY_iff _ _).mp ga x hx⟩))
  have ca : MAP (convert_t ∘ t_walkstar s) (MAP unconvert_t args) = args := by
    rw [MAP,← List.map_map]
    change MAP convert_t (MAP (t_walkstar s) (MAP unconvert_t args)) = args
    rw [wa,unconvert_ground_list fv]
  have result := congrArg convert_t (eq.trans walk)
  rw [db_subst_infer_subst_swap3 _ _ _ _ ⟨ws,valid⟩,ca] at result
  simpa [v,NewVars,len,Nat.add_comm] using result

theorem reps_walk_eq (h : List.Forall₂ (Represents n s) us ts) : MAP (t_walkstar s) us = MAP unconvert_t ts := by
  induction h with
  | nil => rfl
  | cons hr _ ih => exact (List.cons.injEq ..).mpr ⟨(rep_unconvert hr).symm,ih⟩

theorem complete_unify_list (h : Completion n a cs s) (eq : MAP (t_walkstar s) us = MAP (t_walkstar s) vs) :
    ∃ z r, add_constraints l us vs a = (M_success (),{a with subst := z}) ∧ Ext n a s {a with subst := z} cs r := by
  obtain ⟨z,r,adds,hl,c,_⟩ := completion_constraints h (zip_walk_constraints (completion_wf h) eq)
  exact ⟨z,r,Eq.mpr (add_constraints_success ..) ⟨by simpa [MAP,LENGTH] using congrArg List.length eq,rfl,rfl,rfl,adds⟩,hl,c,Nat.le_refl _⟩

theorem cexpr_con {cn : «namespace».id modN conN} (fv : EVERY (check_freevars (num_tvs ev) []) inst)
    (len : LENGTH names = LENGTH inst) (lookup : nsLookup tenv.c cn = some (names,tys,tc))
    (ih : CExprs tenv ev es (MAP (type_subst (alist_to_fmap (ZIP (names,inst)))) tys)) :
    CExpr tenv ev (.Con (some cn) es) (Tapp inst tc) := by
  intro l env a cs s h ok rel
  obtain ⟨us,b,cb,z,re,ex,rs⟩ := ih l env a cs s h ok rel
  obtain ⟨cc,w,ey,vs⟩ := complete_fresh_list ex.complete fv
  rw [show inst.length = names.length from len.symm] at vs ey
  let vars := NewVars b names.length
  let target := MAP (infer_type_subst (ZIP (names,vars))) tys
  have old := reps_lift rs ey.compat
  have ctor := rel.2.1 ▸ ok.2.1
  have sigOK := ctor cn _ lookup
  have ws := completion_wf ey.complete
  have walkTarget : MAP (t_walkstar w) target = MAP (infer_type_subst (ZIP (names,MAP (t_walkstar w) vars))) tys := by
    simpa [target,vars,NewVars,MAP,List.map_map,Function.comp_def] using subst_infer_subst_swap.2 tys names w b.next_uvar ws
  have vlen : LENGTH (MAP (t_walkstar w) vars) = LENGTH names := by simp [vars,NewVars,LENGTH,MAP,Aux.COUNT_LIST_eq]
  have cv : MAP convert_t (MAP (t_walkstar w) vars) = inst := by simpa [vars,MAP,List.map_map] using (reps_eq vs).symm
  have rv := convert_t_subst.2 tys names _ ⟨vlen.symm,sigOK⟩
  rw [cv] at rv
  have ce : MAP convert_t (MAP (t_walkstar w) us) = MAP convert_t (MAP (t_walkstar w) target) := by
    rw [walkTarget,rv]
    simpa only [MAP,List.map_map] using (reps_eq old).symm
  have checkedSig : EVERY (check_freevars (num_tvs ev) names) tys := (Aux.EVERY_iff _ _).2 (fun t ht =>
    check_freevars_add 0 names t ((Aux.EVERY_iff _ _).1 sigOK t ht) _ (Nat.zero_le _))
  have eq := congrArg (MAP unconvert_t) ce
  rw [convert_ground_list (reps_checked old),walkTarget,convert_ground_list
    ((infer_type_subst_check_t_less ⟨vlen,reps_checked vs⟩).2 _ checkedSig),← walkTarget] at eq
  obtain ⟨m,sl,add,ez⟩ := complete_unify_list (l := l) ey.complete eq
  have found := Eq.mpr (lookup_st_ex_success l cn (mlstring.mlit "constructor") env.inf_c a _ a) ⟨rel.2.1 ▸ lookup,rfl⟩
  have arity : LENGTH us = LENGTH tys := by simpa [LENGTH,MAP] using congrArg List.length (reps_eq rs).symm
  refine ⟨Infer_Tapp vars tc,_,_,_,?_,ext_trans (ext_trans ex ey) ez,rep_app (completion_wf ez.complete) (reps_lift vs ez.compat) _⟩
  dsimp only [target,vars,NewVars] at add ⊢
  simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.1,found,re,n_fresh_uvar_eq,if_pos arity,add]

theorem complete_branches {l : loc_err_info} (ne : ps ≠ [])
    (branches : ∀ pe ∈ ps, ∃ bs, ALL_DISTINCT (pat_bindings pe.1) ∧ type_p (num_tvs ev) tenv pe.1 t1 bs ∧
      type_e tenv (bind_var_list 0 bs ev) pe.2 t2 ∧ CExpr tenv (bind_var_list 0 bs ev) pe.2 t2)
    (h : Completion (num_tvs ev) a cs s) (ok : ienv_ok (count a.next_uvar) env) (rel : env_rel_complete s env tenv ev)
    (r1 : Represents (num_tvs ev) s u t1) (r2 : Represents (num_tvs ev) s v t2) :
    ∃ b cb z, infer_pes l env ps u v a = (M_success (),b) ∧ Ext (num_tvs ev) a s b cb z := by
  obtain ⟨b,z,cb,r,sub,bd,dom,c⟩ := infer_pes_complete (l := l) ps a cs s
    ⟨ne,ok,Nat.le_refl _,h.wf,rel,by
      intro pe hp
      obtain ⟨bs,da,tp,te,ih⟩ := branches pe hp
      refine ⟨bs,da,tp,te,?_⟩
      rintro l z' env' a' cs' ⟨o,w,bd,sub,df,er⟩
      obtain ⟨u,b,c,w,run,ex,rp⟩ := ih l env' a' cs' z' ⟨w,sub,bd,df⟩ o er
      exact ⟨u,b,w,c,run,by simpa only [num_tvs_bind_var_list] using ex.complete.sub,ex.complete.bounded,
        ex.complete.dom,ex.compat,rp.conv⟩,h.sub,h.bounded,h.dom,rep_unconvert r1,rep_unconvert r2⟩
  exact ⟨_,_,_,r,⟨infer_e_wfs.2.2.1 _ _ _ _ _ _ _ ⟨r,h.wf⟩,sub,bd,dom⟩,c,infer_e_next_uvar_mono.2.2.1 _ _ _ _ _ _ _ r⟩

theorem cexpr_handle (ie : CExpr tenv ev e ty) (ne : ps ≠ [])
    (branches : ∀ pe ∈ ps, ∃ bs, ALL_DISTINCT (pat_bindings pe.1) ∧ type_p (num_tvs ev) tenv pe.1 Texn bs ∧
      type_e tenv (bind_var_list 0 bs ev) pe.2 ty ∧ CExpr tenv (bind_var_list 0 bs ev) pe.2 ty) :
    CExpr tenv ev (.Handle e ps) ty := by
  intro l env a cs s h ok rel
  obtain ⟨u,b,cb,z,re,ex,r⟩ := ie l env a cs s h ok rel
  obtain ⟨c,cc,w,br,ey⟩ := complete_branches (l := l) ne branches ex.complete (ext_env ex ok) (ext_rel h ex rel)
    (rep_const (completion_wf ex.complete) Texn_num) r
  exact ⟨u,c,cc,w,by simp only [infer_e_expand.2.1,if_neg ne,re,br,Tem] at *,ext_trans ex ey,rep_lift r ey.compat⟩

theorem cexpr_mat (ie : CExpr tenv ev e t1) (ne : ps ≠ [])
    (branches : ∀ pe ∈ ps, ∃ bs, ALL_DISTINCT (pat_bindings pe.1) ∧ type_p (num_tvs ev) tenv pe.1 t1 bs ∧
      type_e tenv (bind_var_list 0 bs ev) pe.2 t2 ∧ CExpr tenv (bind_var_list 0 bs ev) pe.2 t2) :
    CExpr tenv ev (.Mat e ps) t2 := by
  intro l env a cs s h ok rel
  obtain ⟨u,b,cb,z,re,ex,r⟩ := ie l env a cs s h ok rel
  have fv : check_freevars (num_tvs ev) [] t2 := by
    obtain ⟨pe,hp⟩ := List.exists_mem_of_ne_nil ps ne
    obtain ⟨bs,_,tp,_,ih⟩ := branches pe hp
    have checks := (Aux.PD_tp_fv tp).2
    obtain ⟨cc,w,ey,vs⟩ := complete_fresh_list h (ts := MAP Prod.snd bs) checks
    obtain ⟨o,er⟩ := cbind_many ey.complete (ext_env ey ok) (ext_rel h ey rel) vs (vars_check ..)
    obtain ⟨_,_,_,_,_,_,rep⟩ := ih l _ _ _ _ (by simpa only [num_tvs_bind_var_list] using ey.complete) o er
    simpa only [num_tvs_bind_var_list] using rep_fv rep
  obtain ⟨cc,w,ey,rv⟩ := complete_fresh ex.complete fv
  have ax := ext_trans ex ey
  obtain ⟨d,cd,q,br,ez⟩ := complete_branches (l := l) ne branches ey.complete (ext_env ax ok) (ext_rel h ax rel)
    (rep_lift r ey.compat) rv
  exact ⟨_,_,_,_,by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,if_neg ne,re,fresh_uvar,br],ext_trans ax ez,rep_lift rv ez.compat⟩

theorem no_dup_find {xs : List α} (h : ALL_DISTINCT xs) : find_dup xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [find_dup,h.1,ih h.2]

theorem cexpr_letrec (typed : type_funs tenv (bind_var_list 0 bs ev) fs bs)
    (ifs : CFuns tenv (bind_var_list 0 bs ev) fs bs) (ie : CExpr tenv (bind_var_list 0 bs ev) e ty) :
    CExpr tenv ev (.Letrec fs e) ty := by
  intro l env a cs s h ok rel
  have fv : EVERY (check_freevars (num_tvs ev) []) (MAP Prod.snd bs) := by
    simpa only [num_tvs_bind_var_list] using Aux.PD_type_funs_fv fs bs typed
  obtain ⟨cb,z,ex,rv⟩ := complete_fresh_list h fv
  have ns := type_funs_MAP_FST _ _ _ _ typed
  have sz : (MAP Prod.snd bs).length = fs.length := by simpa [MAP] using (congrArg List.length ns).symm
  rw [sz] at ex rv
  let vs := NewVars a fs.length
  let initial := {a with next_uvar := a.next_uvar+fs.length}
  let env' := extendedBindings env (MAP Prod.fst bs) vs
  obtain ⟨oe,er⟩ := cbind_many ex.complete (ext_env ex ok) (ext_rel h ex rel) rv (vars_check ..)
  obtain ⟨us,c,cc,w,rf,ey',rs⟩ := ifs l env' initial cb z
    (by simpa only [num_tvs_bind_var_list] using ex.complete) oe er
  have ey : Ext (num_tvs ev) initial z c cc w := by simpa only [num_tvs_bind_var_list] using ey'
  have eq := (reps_walk_eq (reps_lift rv ey.compat)).trans (reps_walk_eq rs).symm
  obtain ⟨m,p,add,ez⟩ := complete_unify_list (l := l) ey.complete eq
  have az := ext_trans ey ez
  obtain ⟨u,d,cd,q,re,ew,r⟩ := ie l env' _ _ _
    (by simpa only [num_tvs_bind_var_list] using ez.complete) (ext_env az oe) (ext_rel
      (by simpa only [num_tvs_bind_var_list] using ex.complete) (by simpa only [num_tvs_bind_var_list] using az) er)
  have distinct : ALL_DISTINCT (MAP Prod.fst fs) := type_funs_distinct _ _ _ _ typed
  have mapeq : ∀ xs : List (varN × varN × exp), ∀ ys : List infer_t,
      MAP2 (fun k u => (k,0,u)) (MAP Prod.fst xs) ys =
      MAP2 (fun (q : varN × varN × exp) (u : infer_t) => (q.1,0,u)) xs ys := by
    intro xs; induction xs with
    | nil => intro ys; cases ys <;> rfl
    | cons x xs ih => intro ys; cases ys <;> simp [MAP,MAP2,ih]
  have eqEnv : env' = {env with inf_v := nsAppend (alist_to_ns
      (MAP2 (fun (q : varN × varN × exp) (u : infer_t) => (q.1,0,u)) fs vs)) env.inf_v} := by
    simp only [env',extendedBindings,← ns,mapeq]
  refine ⟨_,_,_,_,?_,ext_trans (ext_trans ex az) (by simpa only [num_tvs_bind_var_list] using ew),by simpa only [num_tvs_bind_var_list] using r⟩
  rw [eqEnv] at rf re
  simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,no_dup_find distinct,n_fresh_uvar_eq]
  change (match infer_funs _ _ _ initial with | (M_success ts,c) => _ | (M_failure x,c) => _) = _
  simp only [rf,add,re,vs,NewVars,initial,LENGTH] at *

theorem cexpr_open (opened : open_tenv path tenv = some ot)
    (ih : CExpr (extend_dec_tenv ot tenv) (tveMask (fun k => IS_SOME (nsLookup ot.v (.Short k))) ev) e ty) :
    CExpr tenv ev (.Open path e) ty := by
  intro l env a cs s h ok rel
  cases hi : open_ienv path env with
  | none =>
    rw [(open_envs_none _ _ _ ⟨rel.2.2.1,rel.2.1,rel.1⟩).mp hi] at opened
    contradiction
  | some oi =>
    have o := ienv_ok_extend_dec_ienv _ _ _ ⟨ienv_ok_open_ienv _ _ _ _ ⟨ok,hi⟩,ok⟩
    have er := env_rel_complete_open _ _ _ _ _ _ _ ⟨rel,hi,opened⟩
    obtain ⟨u,b,cb,z,body,ex,r⟩ := ih l _ a cs s (by simpa only [num_tvs_tveMask] using h) o er
    have found := (infer_open_success l path env a oi a).mpr ⟨hi,rfl⟩
    exact ⟨u,b,cb,z,by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,found,body],
      by simpa only [num_tvs_tveMask] using ex,by simpa only [num_tvs_tveMask] using r⟩

theorem expr_typing_complete {tenv ev e ty} (deriv : type_e tenv ev e ty) : CExpr tenv ev e ty := by
  induction deriv using type_e.rec (motive_2 := fun a b es ts _ => CExprs a b es ts)
      (motive_3 := fun a b fs bs _ => CFuns a b fs bs)
  case lit_int | lit_char | lit_str | lit_word8 | lit_word64 | lit_float64 =>
    intro l env a cs s h _ _
    exact ⟨_,a,cs,s,rfl,ext_self h,rep_const (completion_wf h) _⟩
  case raise fv _ ih => exact cexpr_raise ih fv
  case handle bs _ ne hp he ih branches =>
    exact cexpr_handle ih ne (fun p h => ⟨bs p,(hp p h).1,(hp p h).2,he p h,branches p h⟩)
  case con_some fv len _ lookup ih => exact cexpr_con fv len lookup ih
  case con_none _ ih =>
    intro l env a cs s h ok rel
    obtain ⟨us,b,cb,z,run,ex,r⟩ := ih l env a cs s h ok rel
    exact ⟨_,b,cb,z,by simp only [infer_e_expand.2.2.2.2.2.2.2.2.2.1,run],ex,rep_app (completion_wf ex.complete) r _⟩
  case var len fv look => exact cexpr_var _ fv (len ▸ look)
  case fn fv _ ih => exact cexpr_fun fv ih
  case app _ prim fv ih => exact cexpr_app ih prim fv
  case log _ _ i1 i2 => exact cexpr_log i1 i2
  case «if» _ _ _ i1 i2 i3 => exact cexpr_if i1 i2 i3
  case mat bs _ ne hp he ih branches =>
    exact cexpr_mat ih ne (fun p h => ⟨bs p,(hp p h).1,(hp p h).2,he p h,branches p h⟩)
  case «let» _ _ i1 i2 => exact cexpr_let i1 i2
  case letrec fs _ i1 i2 => exact cexpr_letrec fs i1 i2
  case tannot fv names _ ih => exact cexpr_annot ih fv names
  case lannot _ ih =>
    intro l env a cs s h ok rel
    obtain ⟨u,b,cb,z,run,ex,r⟩ := ih {l with loc := some _} env a cs s h ok rel
    exact ⟨u,b,cb,z,by rwa [infer_e],ex,r⟩
  case «open» opened _ ih => exact cexpr_open opened ih
  case assert _ shape ih => exact cexpr_assert ih shape
  next => intro l env a cs s h _ _; exact ⟨[],a,cs,s,rfl,ext_self h,.nil⟩
  next _ _ _ _ _ _ _ _ ie ies => exact cexprs_cons ie ies
  next => intro l env a cs s h _ _; exact ⟨[],a,cs,s,rfl,ext_self h,.nil⟩
  next => intro _ _ _ ie it; exact cfuns_cons ie it (by assumption) _

end Aux.M3PartD

namespace infer_eComplete
open HOL ast infer_t infer inferProps envRel typeSystem typeSysProps typeSoundInvariants unify ml_monadBase «namespace»

/- HOL4: (!tenv tenvE e t.
   type_e tenv tenvE e t
   ⇒
   !loc s ienv st constraints.
     ienv_ok (count st.next_uvar) ienv ∧
     t_wfs st.subst ∧
     FDOM st.subst ⊆ count st.next_uvar ∧
     sub_completion (num_tvs tenvE) st.next_uvar st.subst constraints s ∧
     FDOM s = count st.next_uvar ∧
     env_rel_complete s ienv tenv tenvE
     ⇒
     ?t' st' s' constraints'.
       infer_e loc ienv e st = (M_success t', st') ∧
       sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
       FDOM st'.subst ⊆  count st'.next_uvar ∧
       FDOM s' = count st'.next_uvar ∧
       t_compat s s' ∧
       t = convert_t (t_walkstar s' t')) ∧
 (!tenv tenvE es ts.
   type_es tenv tenvE es ts
   ⇒
   !loc s ienv st constraints.
     ienv_ok (count st.next_uvar) ienv ∧
     t_wfs st.subst ∧
     FDOM st.subst ⊆ count st.next_uvar ∧
     sub_completion (num_tvs tenvE) st.next_uvar st.subst constraints s ∧
     FDOM s = count st.next_uvar ∧
     env_rel_complete s ienv tenv tenvE
     ⇒
     ?ts' st' s' constraints'.
       infer_es loc ienv es st = (M_success ts', st') ∧
       sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
       FDOM st'.subst ⊆ count st'.next_uvar ∧
       FDOM s' = count st'.next_uvar ∧
       t_compat s s' ∧
       ts = MAP (convert_t o t_walkstar s') ts') ∧
 (!tenv tenvE funs env.
   type_funs tenv tenvE funs env
   ⇒
   !loc s ienv st constraints.
     ienv_ok (count st.next_uvar) ienv ∧
     t_wfs st.subst ∧
     FDOM st.subst ⊆ count st.next_uvar ∧
     sub_completion (num_tvs tenvE) st.next_uvar st.subst constraints s ∧
     FDOM s = count st.next_uvar ∧
     env_rel_complete s ienv tenv tenvE
     ⇒
     ?env' st' s' constraints'.
       infer_funs loc ienv funs st = (M_success env', st') ∧
       sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
       FDOM st'.subst ⊆ count st'.next_uvar ∧
       FDOM s' = count st'.next_uvar ∧
       t_compat s s' ∧
       MAP SND env = MAP (convert_t o t_walkstar s') env') -/
theorem infer_e_complete :
    (∀ (tenv : type_env) tenvE e t,
    type_e tenv tenvE e t →
    ∀ loc s (ienv : inf_env) (st : infer_st) constraints,
    ienv_ok (count st.next_uvar) ienv ∧
    t_wfs st.subst ∧
    SUBSET (FDOM st.subst) (count st.next_uvar) ∧
    sub_completion (num_tvs tenvE) st.next_uvar st.subst constraints s ∧
    FDOM s = count st.next_uvar ∧
    env_rel_complete s ienv tenv tenvE →
    ∃ t', ∃ (st' : infer_st), ∃ s', ∃ constraints',
    infer_e loc ienv e st = (M_success t', st') ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
    SUBSET (FDOM st'.subst) (count st'.next_uvar) ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s' ∧
    t = convert_t (t_walkstar s' t')) ∧
    (∀ (tenv : type_env) tenvE es ts,
    type_es tenv tenvE es ts →
    ∀ loc s (ienv : inf_env) (st : infer_st) constraints,
    ienv_ok (count st.next_uvar) ienv ∧
    t_wfs st.subst ∧
    SUBSET (FDOM st.subst) (count st.next_uvar) ∧
    sub_completion (num_tvs tenvE) st.next_uvar st.subst constraints s ∧
    FDOM s = count st.next_uvar ∧
    env_rel_complete s ienv tenv tenvE →
    ∃ ts', ∃ (st' : infer_st), ∃ s', ∃ constraints',
    infer_es loc ienv es st = (M_success ts', st') ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
    SUBSET (FDOM st'.subst) (count st'.next_uvar) ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s' ∧
    ts = MAP (convert_t ∘ t_walkstar s') ts') ∧
    (∀ (tenv : type_env) tenvE funs env,
    type_funs tenv tenvE funs env →
    ∀ loc s (ienv : inf_env) (st : infer_st) constraints,
    ienv_ok (count st.next_uvar) ienv ∧
    t_wfs st.subst ∧
    SUBSET (FDOM st.subst) (count st.next_uvar) ∧
    sub_completion (num_tvs tenvE) st.next_uvar st.subst constraints s ∧
    FDOM s = count st.next_uvar ∧
    env_rel_complete s ienv tenv tenvE →
    ∃ env', ∃ (st' : infer_st), ∃ s', ∃ constraints',
    infer_funs loc ienv funs st = (M_success env', st') ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst constraints' s' ∧
    SUBSET (FDOM st'.subst) (count st'.next_uvar) ∧
    FDOM s' = count st'.next_uvar ∧
    t_compat s s' ∧
    MAP Prod.snd env = MAP (convert_t ∘ t_walkstar s') env') := by
  constructor
  · rintro tenv ev e t der l s env a cs ⟨ok,w,bd,sub,dom,rel⟩
    obtain ⟨u,b,cb,z,run,ex,r⟩ := Aux.M3PartD.expr_typing_complete der l env a cs s ⟨w,sub,bd,dom⟩ ok rel
    exact ⟨u,b,z,cb,run,ex.complete.sub,ex.complete.bounded,ex.complete.dom,ex.compat,r.conv⟩
  constructor
  · intro tenv ev es ts der
    have go {xs ys} (d : type_es tenv ev xs ys) : Aux.M3PartD.CExprs tenv ev xs ys := by
      induction xs generalizing ys with
      | nil => cases d; intro l env a cs s h _ _; exact ⟨[],a,cs,s,rfl,Aux.M3PartD.ext_self h,.nil⟩
      | cons _ _ ih => cases d with | cons e es => exact Aux.M3PartD.cexprs_cons (Aux.M3PartD.expr_typing_complete e) (ih es)
    rintro l s env a cs ⟨ok,w,bd,sub,dom,rel⟩
    obtain ⟨us,b,cb,z,run,ex,r⟩ := go der l env a cs s ⟨w,sub,bd,dom⟩ ok rel
    exact ⟨us,b,z,cb,run,ex.complete.sub,ex.complete.bounded,ex.complete.dom,ex.compat,Aux.M3PartD.reps_eq r⟩
  · intro tenv ev fs bs der
    have go {xs ys} (d : type_funs tenv ev xs ys) : Aux.M3PartD.CFuns tenv ev xs ys := by
      induction xs generalizing ys with
      | nil => cases d; intro l env a cs s h _ _; exact ⟨[],a,cs,s,rfl,Aux.M3PartD.ext_self h,.nil⟩
      | cons _ _ ih => cases d with | cons fv e fs _ => exact Aux.M3PartD.cfuns_cons (Aux.M3PartD.expr_typing_complete e) (ih fs) fv _
    rintro l s env a cs ⟨ok,w,bd,sub,dom,rel⟩
    obtain ⟨us,b,cb,z,run,ex,r⟩ := go der l env a cs s ⟨w,sub,bd,dom⟩ ok rel
    exact ⟨us,b,z,cb,run,ex.complete.sub,ex.complete.bounded,ex.complete.dom,ex.compat,Aux.M3PartD.reps_eq r⟩

end infer_eComplete
