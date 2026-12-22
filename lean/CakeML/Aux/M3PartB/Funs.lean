import CakeML.Compiler.Inference.Proofs.InferEComplete
noncomputable section
namespace Aux.M3PartB
open Classical HOL infer infer_t inferProps typeSoundInvariants typeSystem unify «namespace» envRel infer_eComplete

theorem completeConstraints (loc : loc_err_info) (ls : List (infer_t × infer_t)) (st : infer_st) (n cs s)
    (hw : t_wfs st.subst) (hc : sub_completion n st.next_uvar st.subst cs s)
    (hd : FDOM s = count st.next_uvar)
    (he : EVERY (fun (a,b) => t_walkstar s a = t_walkstar s b) ls) :
    ∃ b cs' z, pure_add_constraints st.subst ls b ∧ sub_completion n st.next_uvar b cs' z ∧
      FDOM z = count st.next_uvar ∧ ∀ t, t_walkstar z t = t_walkstar s t := by
  induction ls generalizing st cs s with
  | nil => exact ⟨_,_,_,rfl,hc,hd,fun _ => rfl⟩
  | cons p ls ih =>
    rcases p with ⟨a,b⟩
    obtain ⟨m,z,qs,hu,hc',_,hd',_,eq⟩ := add_constraint_complete (l := loc) st ⟨hw,hc,hd,he.1⟩
    obtain ⟨_,sm,hs,heq⟩ := (add_constraint_success ..).mp hu
    have hsm : m = sm := congrArg infer_st.subst heq
    subst sm
    have hl : EVERY (fun (a,b) => t_walkstar z a = t_walkstar z b) ls := by simpa only [eq] using he.2
    obtain ⟨v,qs',z',hv,hq,hz,ht⟩ := ih {st with subst := m} qs z (t_unify_wfs _ _ _ _ ⟨hw,hs⟩) hc' hd' hl
    exact ⟨v,qs',z',⟨m,hs,hv⟩,hq,hz,fun t => (ht t).trans (eq t)⟩

theorem completeBindings (ie : inf_env) (te : type_env) (tvs : Nat) (s : fmap Nat infer_t)
    (xs : List (ast.varN × (Nat × infer_t))) (bs : List (ast.varN × typeSystem.t))
    (hw : t_wfs s) (base : env_rel_complete FEMPTY ie te Empty)
    (hr : LIST_REL (fun (x,w) (y,t) => x = y ∧ (w.1 = 0 ∧ check_freevars tvs [] t ∧
      t_walkstar s w.2 = unconvert_t t)) xs bs) :
    env_rel_complete s {ie with inf_v := nsAppend (alist_to_ns xs) ie.inf_v} te
      (bind_var_list 0 bs (bind_tvar tvs Empty)) := by
  have hn : num_tvs (bind_var_list 0 bs (bind_tvar tvs Empty)) = tvs := by
    rw [typeSysProps.num_tvs_bind_var_list]
    cases tvs <;> simp [bind_tvar,num_tvs]
  refine ⟨base.1,base.2.1,(env_rel_mods_bindings ..).mpr base.2.2.1,?_⟩
  intro id k t hl
  rw [hn]
  have external (hb : lookup_var id Empty te = some (k,t)) (miss : nsLookup (alist_to_ns xs) id = none) :
      (∃ n, check_freevars n [] t) ∧ ∃ k' v, nsLookup (nsAppend (alist_to_ns xs) ie.inf_v) id = some (k',v) ∧
        tscheme_approx tvs s (k,unconvert_t t) (k',v) := by
    obtain ⟨closed,k',v,hv,approx⟩ := base.2.2.2 id k t hb
    refine ⟨closed,k',v,(namespaceProps.nsLookup_nsAppend_some ..).mpr (Or.inr ⟨miss,hv,?_⟩),?_⟩
    · intro p q h
      cases p <;> simp_all [namespaceProps.nsLookupMod_alist_to_ns]
    · exact tscheme_approx_weakening _ _ _ _ _ _ ⟨approx,hw,by simp [SUBMAP,FDOM,FEMPTY],Nat.zero_le _⟩
  rw [lookup_var_bind_var_list] at hl
  cases id with
  | Long m id => exact external hl ((namespaceProps.nsLookup_alist_to_ns_none ..).mpr (by simp))
  | Short x =>
    have rel := namespaceProps.ALOOKUP_LIST_REL_OPTREL (fun w t => w.1 = 0 ∧ check_freevars tvs [] t ∧ t_walkstar s w.2 = unconvert_t t) xs bs x hr
    cases hb : ALOOKUP bs x with
    | none =>
      simp only [hb] at hl
      have miss : ALOOKUP xs x = none := by cases hv : ALOOKUP xs x <;> simp_all [OPTREL]
      apply external _ ((namespaceProps.nsLookup_alist_to_ns_none ..).mpr (by simpa using miss))
      cases tvs <;> simpa [lookup_var,lookup_varE,bind_tvar,tveLookup] using hl
    | some v =>
      simp only [hb,Option.some.injEq,Prod.mk.injEq] at hl
      obtain ⟨rfl,rfl⟩ := hl
      cases hx : ALOOKUP xs x with
      | none => simp [hx,hb,OPTREL] at rel
      | some w =>
        rcases w with ⟨k,v'⟩
        obtain ⟨rfl,cf,eq⟩ := show k = 0 ∧ check_freevars tvs [] _ ∧ t_walkstar s v' = _ from by simpa [hx,hb,OPTREL] using rel
        refine ⟨⟨tvs,cf⟩,0,v',(namespaceProps.nsLookup_nsAppend_some ..).mpr (Or.inl ((namespaceProps.nsLookup_alist_to_ns_some ..).mpr ⟨_,rfl,hx⟩)),[],rfl,trivial,?_⟩
        intro ls hlen
        have hnil : ls = [] := List.length_eq_zero_iff.mp hlen
        subst ls
        simp only [List.map_nil,infer_deBruijn_subst_id.1,eq]
        exact t_walkstar_no_vars_local _ _ _ _ ⟨hw,rfl,check_freevars_to_check_t _ _ () cf⟩
end Aux.M3PartB
