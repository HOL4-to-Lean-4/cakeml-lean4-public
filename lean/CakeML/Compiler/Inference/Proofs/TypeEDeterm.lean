import CakeML.Compiler.Inference.Proofs.InferEComplete
import CakeML.Compiler.Inference.Proofs.InferESound
import CakeML.Semantics.Evaluate
import CakeML.Aux.M3PartB.Funs

noncomputable section
open Classical

namespace type_eDeterm


/- HOL4: !m n s s'. sub_completion m n s [] s' ⇔ count n ⊆ FDOM s' ∧ (∀uv. uv ∈ FDOM s' ⇒ check_t m ∅ (t_walkstar s' (Infer_Tuvar uv))) ∧ s = s' -/
theorem sub_completion_empty :
    ∀ m n s s', infer.sub_completion m n s [] s' ↔ HOL.SUBSET (HOL.count n) (HOL.FDOM s') ∧ (∀ uv, HOL.FDOM s' uv
    → infer.check_t m HOL.EMPTY (unify.t_walkstar s' (infer_t.Infer_Tuvar uv))) ∧ s = s' := by
  intros
  simp [infer.sub_completion, infer.pure_add_constraints, and_assoc, and_left_comm, and_comm]

/- HOL4: (∀tvs tenv p t new_bindings.
  type_p tvs tenv p t new_bindings ⇒ MAP FST new_bindings = pat_bindings p) ∧
 (∀tvs tenv ps ts new_bindings.
  type_ps tvs tenv ps ts new_bindings ⇒ MAP FST new_bindings = pats_bindings ps) -/
theorem type_p_pat_bindings :
    (∀ tvs tenv p t new_bindings, typeSystem.type_p tvs tenv p t new_bindings
    → HOL.MAP Prod.fst new_bindings = ast.pat_bindings p)
    ∧ (∀ tvs tenv ps ts new_bindings, typeSystem.type_ps tvs tenv ps ts new_bindings
    → HOL.MAP Prod.fst new_bindings = ast.pats_bindings ps) := by
  constructor
  · intro tvs env p t b h
    apply typeSystem.type_p.rec
      (motive_1 := fun p _ b _ => HOL.MAP Prod.fst b = ast.pat_bindings p)
      (motive_2 := fun ps _ b _ => HOL.MAP Prod.fst b = ast.pats_bindings ps) (t := h) <;>
      intros <;> simp_all [ast.pat_bindings, ast.pats_bindings, HOL.MAP]
  · intro tvs env p t b h
    apply typeSystem.type_ps.rec
      (motive_1 := fun p _ b _ => HOL.MAP Prod.fst b = ast.pat_bindings p)
      (motive_2 := fun ps _ b _ => HOL.MAP Prod.fst b = ast.pats_bindings ps) (t := h) <;>
      intros <;> simp_all [ast.pat_bindings, ast.pats_bindings, HOL.MAP]

/- HOL4: ienv_ok {} ienv ∧
    env_rel_complete FEMPTY ienv tenv (bind_tvar tvs Empty) ∧
    ALL_DISTINCT (pat_bindings p) ∧
    type_p tvs tenv p t1 tenv1 ∧
    type_e tenv (bind_tvar tvs Empty) e t1
    ⇒
    ?t t' new_bindings st st' s constrs s'.
      infer_e loc ienv e (init_infer_state ss) = (M_success t, st) ∧
      infer_p loc ienv p st = (M_success (t', new_bindings), st') ∧
      t_unify st'.subst t t' = SOME s ∧
      sub_completion tvs st'.next_uvar s constrs s' ∧
      FDOM s' = count st'.next_uvar ∧
      t1 = convert_t (t_walkstar s' t') ∧
      t1 = convert_t (t_walkstar s' t) ∧
      t_wfs s ∧
      
      EVERY (λ(n,t). check_t tvs {} (t_walkstar s' t)) new_bindings ∧
      convert_env s' new_bindings = tenv1 -/
open infer inferProps infer_eComplete envRel typeSystem typeSoundInvariants HOL unify in
theorem infer_pe_complete :
    ∀ ienv tenv tvs p t1 tenv1 e loc ss, inferProps.ienv_ok HOL.EMPTY ienv
    ∧ envRel.env_rel_complete HOL.FEMPTY ienv tenv (typeSystem.bind_tvar tvs typeSystem.Empty)
    ∧ HOL.ALL_DISTINCT (ast.pat_bindings p) ∧ typeSystem.type_p tvs tenv p t1 tenv1
    ∧ typeSystem.type_e tenv (typeSystem.bind_tvar tvs typeSystem.Empty) e t1
    → (∃ t t' new_bindings st st' s constrs s', infer.infer_e loc ienv e (infer.init_infer_state ss) = (ml_monadBase.M_success t, st)
    ∧ infer.infer_p loc ienv p st = (ml_monadBase.M_success (t', new_bindings), st')
    ∧ unify.t_unify st'.subst t t' = Option.some s ∧ infer.sub_completion tvs st'.next_uvar s constrs s'
    ∧ HOL.FDOM s' = HOL.count st'.next_uvar ∧ t1 = envRel.convert_t (unify.t_walkstar s' t')
    ∧ t1 = envRel.convert_t (unify.t_walkstar s' t) ∧ unify.t_wfs s
    ∧ HOL.EVERY (fun (n, t) => infer.check_t tvs HOL.EMPTY (unify.t_walkstar s' t)) new_bindings
    ∧ envRel.convert_env s' new_bindings = tenv1) := by
  rintro ie tenv n p ty env e loc ss ⟨hok,hr,hd,hp,he⟩
  have hn : num_tvs (bind_tvar n Empty) = n := by cases n <;> simp [bind_tvar,num_tvs]
  have hz : count (init_infer_state ss).next_uvar = EMPTY := by funext x; simp [init_infer_state,count,EMPTY]
  have hf : FDOM (FEMPTY : fmap Nat infer_t.infer_t) = count (init_infer_state ss).next_uvar := by
    rw [hz]; funext x; simp [FDOM,FEMPTY,EMPTY]
  have hi : ienv_ok (count (init_infer_state ss).next_uvar) ie := hz ▸ hok
  have hw := (init_infer_state_wfs ss).1
  obtain ⟨a,st,sa,cs,ea,ca,da,fa,_,eta⟩ := infer_e_complete.1 _ _ _ _ he loc FEMPTY ie (init_infer_state ss) []
    ⟨hi,hw,fun x hx => False.elim (by simpa [init_infer_state,FDOM,FEMPTY] using hx),
     ⟨rfl,by rw [hf]; exact fun _ h => h,by simp [FDOM,FEMPTY]⟩,hf,hr⟩
  rw [hn] at ca
  have wa := infer_e_wfs.1 _ _ _ _ _ _ ⟨ea,hw⟩
  have wsa := sub_completion_wfs _ _ _ _ _ ⟨wa,ca⟩
  obtain ⟨b,u,st',sb,ds,ep,cb,_,fb,compat,hinv,etb⟩ := infer_p_complete.1 _ _ _ _ _ hp loc sa ie st cs
    ⟨hr.2.1 ▸ hok.2.1,hr.2.1,hr.1,hr.1 ▸ hok.2.2,wa,ca,da,fa⟩
  have wb := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨wa,ep⟩
  have wsb := sub_completion_wfs _ _ _ _ _ ⟨wb,cb⟩
  have closedA := sub_completion_completes a ⟨wsa,infer_e_check_t.1 _ _ _ _ _ _ ⟨ea,hi.1⟩,fa,
    fun x hx => ca.2.2 x (fa ▸ hx)⟩
  have closedB (v) (hc : check_t 0 (count st'.next_uvar) v) : check_t n EMPTY (t_walkstar sb v) :=
    sub_completion_completes v ⟨wsb,hc,fb,fun x hx => cb.2.2 x (fb ▸ hx)⟩
  obtain ⟨hbind,hb⟩ := infer_p_check_t.1 _ _ _ _ _ _ _ ep
  have swap : t_walkstar sb a = t_walkstar sa a := t_compat_ground_walkstar ⟨compat,closedA⟩
  have eqv : t_walkstar sb a = t_walkstar sb b := by
    rw [swap]
    exact convert_bi_remove ⟨eta.symm.trans etb,closedA,closedB _ hb⟩
  obtain ⟨s,z,cs',add,cc,_,fz,_,hzv⟩ := add_constraint_complete (l := loc) st' ⟨wb,cb,fb,eqv⟩
  obtain ⟨_,m,hm,eqm⟩ := (add_constraint_success ..).mp add
  have em : m = s := congrArg infer_st.subst eqm.symm
  subst m
  refine ⟨a,b,u,st,st',s,cs',z,ea,ep,hm,cc,fz,by rw [hzv]; exact etb,
    by rw [hzv,swap]; exact eta,t_unify_wfs _ _ _ _ ⟨wb,hm⟩,?_,?_⟩
  · apply (Aux.EVERY_iff ..).mpr
    rintro ⟨x,v⟩ hv
    change check_t n EMPTY (t_walkstar z v)
    rw [hzv]
    exact closedB _ ((Aux.EVERY_iff ..).mp hbind (x,v) hv)
  · have k₁ := infer_p_bindings.1 _ _ _ _ _ _ _ ep
    have k₂ := type_p_pat_bindings.1 _ _ _ _ _ hp
    have keys : u.map Prod.fst = env.map Prod.fst := k₁.symm.trans k₂.symm
    have len : u.length = env.length := by simpa using congrArg List.length keys
    unfold convert_env
    apply List.ext_getElem (by simpa using len)
    intro i ha hb
    have hu : i < u.length := by simpa using ha
    have key : u[i].1 = env[i].1 := by
      exact (List.getElem_map ..).symm.trans ((List.getElem_of_eq keys (i := i) (by simpa using hu)).trans (List.getElem_map ..))
    have lu := (misc.MEM_ALOOKUP u _ _ (k₁ ▸ hd)).mp (show MEM (u[i].1,u[i].2) u from List.getElem_mem hu)
    have le := (misc.MEM_ALOOKUP env _ _ (k₂.symm ▸ hd)).mp (show MEM (env[i].1,env[i].2) env from List.getElem_mem hb)
    obtain ⟨free,v,lv,eqv'⟩ := hinv.1 _ _ le
    rw [← key,lu] at lv
    cases lv
    simp only [List.getElem_map]
    apply Prod.ext key
    change convert_t (t_walkstar z u[i].2) = env[i].2
    rw [hzv,← eqv',check_freevars_empty_convert_unconvert_id _ _ free]

/- HOL4: !t1 t2. check_freevars 0 [] t1 ∧ check_freevars 0 [] t2 ⇒
  (unconvert_t t1 = unconvert_t t2 ⇔ t1 = t2) -/
theorem unconvert_11 :
    ∀ t1 t2, typeSystem.check_freevars 0 [] t1 ∧ typeSystem.check_freevars 0 [] t2
    → (inferProps.unconvert_t t1 = inferProps.unconvert_t t2 ↔ t1 = t2) := by
  rintro t u ⟨ht, hu⟩
  constructor
  · intro h
    simpa [envRel.check_freevars_empty_convert_unconvert_id 0 t ht, envRel.check_freevars_empty_convert_unconvert_id 0 u hu] using congrArg envRel.convert_t h
  · rintro rfl
    rfl

/- HOL4: !loc ienv p e st st' t t' tenv' s.
  ALL_DISTINCT (MAP FST tenv') ∧
  ienv_ok {} ienv ∧
  env_rel_complete FEMPTY ienv tenv Empty ∧
  infer_e loc ienv e (init_infer_state ss) = (M_success t, st) ∧
  infer_p loc ienv p st = (M_success (t', tenv'), st') ∧
  t_unify st'.subst t t' = SOME s ∧
  EVERY (\(n, t). check_t 0 {} (t_walkstar s t)) tenv'
  ⇒
  type_pe_determ tenv Empty p e -/
theorem infer_e_type_pe_determ :
    ∀ tenv ss, ∀ loc ienv p e st st' t t' tenv' s, HOL.ALL_DISTINCT (HOL.MAP Prod.fst tenv')
    ∧ inferProps.ienv_ok HOL.EMPTY ienv ∧ envRel.env_rel_complete HOL.FEMPTY ienv tenv typeSystem.Empty
    ∧ infer.infer_e loc ienv e (infer.init_infer_state ss) = (ml_monadBase.M_success t, st)
    ∧ infer.infer_p loc ienv p st = (ml_monadBase.M_success (t', tenv'), st')
    ∧ unify.t_unify st'.subst t t' = Option.some s
    ∧ HOL.EVERY (fun (n, t) => infer.check_t 0 HOL.EMPTY (unify.t_walkstar s t)) tenv'
    → typeSystem.type_pe_determ tenv typeSystem.Empty p e := by
  rintro tenv ss loc ie p e st u ty ty' bs s ⟨hd,hok,hr,he,hp,hu,hclosed⟩
  have hpat : HOL.ALL_DISTINCT (ast.pat_bindings p) := by
    rwa [inferProps.infer_p_bindings.1 _ _ _ _ _ _ _ hp]
  have uniq (t env) (pt : typeSystem.type_p 0 tenv p t env)
      (et : typeSystem.type_e tenv typeSystem.Empty e t) : envRel.convert_env s bs = env := by
    obtain ⟨a,b,bs',st₁,st₂,s₁,cs,z,he',hp',hu',hc,_,_,_,hw,_,henv⟩ :=
      infer_pe_complete ie tenv 0 p t env e loc ss
        ⟨hok,by simpa [typeSystem.bind_tvar] using hr,hpat,pt,by simpa [typeSystem.bind_tvar] using et⟩
    rw [he] at he'
    cases he'
    rw [hp] at hp'
    cases hp'
    rw [hu] at hu'
    cases hu'
    rw [← henv]
    apply List.map_congr_left
    rintro ⟨x,v⟩ hv
    have hcheck := (Aux.EVERY_iff ..).mp hclosed (x,v) hv
    have hw' := inferProps.sub_completion_wfs _ _ _ _ _ ⟨hw,hc⟩
    have eqv := inferProps.pure_add_constraints_append2 s cs z v (unify.t_walkstar s v)
      ⟨hw,hc.1,(unify.t_walkstar_idempotent s hw v).symm⟩
    rw [inferProps.t_walkstar_no_vars _ _ _ ⟨hw',hcheck⟩] at eqv
    simp [eqv]
  rintro t env t' env' ⟨hp₁,he₁,hp₂,he₂⟩
  exact (uniq t env hp₁ he₁).symm.trans (uniq t' env' hp₂ he₂)

/- HOL4: (∀t.
  ¬check_t 0 {} t ∧
  check_t 0 s t ⇒
  ∃n'. n' ∈ s ∧ n' ∈ t_vars t) ∧
  (∀ts.
  ∀x.MEM x ts ⇒
    ¬check_t 0 {} x ∧
    check_t 0 s x ⇒
    ∃n'. n' ∈ s ∧ n' ∈ t_vars x) -/
theorem t_vars_check_t :
    ∀ s, (∀ t, ¬ infer.check_t 0 HOL.EMPTY t ∧ infer.check_t 0 s t → (∃ n', s n' ∧ unify.t_vars t n'))
    ∧ (∀ ts x, HOL.MEM x ts → ¬ infer.check_t 0 HOL.EMPTY x ∧ infer.check_t 0 s x → (∃ n', s n' ∧ unify.t_vars x n')) := by
  intro s
  have aux (t) : ¬ infer.check_t 0 HOL.EMPTY t ∧ infer.check_t 0 s t → ∃ n, s n ∧ unify.t_vars t n := by
    induction t using Aux.M3PartB.inferTypeInd with
    | db n => simp [infer.check_t]
    | uv n => simpa [infer.check_t, HOL.EMPTY, unify.t_vars_eqn.2.2, HOL.LIST_TO_SET]
    | app ts tc ih =>
      simp only [infer.check_t, unify.t_vars_eqn.2.1, HOL.BIGUNION, HOL.LIST_TO_SET, HOL.MAP, List.mem_map]
      rintro ⟨hn,hs⟩
      obtain ⟨t,hh⟩ := Classical.not_forall.mp hn
      obtain ⟨ht,hbad⟩ := Classical.not_imp.mp hh
      obtain ⟨n,hsn,htn⟩ := ih t ht ⟨hbad,hs t ht⟩
      exact ⟨n,hsn,_,⟨t,ht,rfl⟩,htn⟩
  exact ⟨aux,fun _ x _ => aux x⟩

/- HOL4: t_wfs s1 ∧ t_wfs s2 ∧
  (t_walkstar s1 (Infer_Tuvar n) ≠ t_walkstar s2 (Infer_Tuvar n))
  ⇒
  (∀t.(n ∈ t_vars t) ⇒ t_walkstar s1 t ≠ t_walkstar s2 t) ∧
  (∀ts.
  ∀x. MEM x ts ⇒
    n ∈ t_vars x ⇒ t_walkstar s1 x ≠ t_walkstar s2 x) -/
theorem t_walkstar_diff :
    ∀ s1 s2 n, unify.t_wfs s1 ∧ unify.t_wfs s2
    ∧ unify.t_walkstar s1 (infer_t.Infer_Tuvar n) ≠ unify.t_walkstar s2 (infer_t.Infer_Tuvar n)
    → (∀ t, unify.t_vars t n → unify.t_walkstar s1 t ≠ unify.t_walkstar s2 t) ∧ (∀ ts x, HOL.MEM x ts
    → unify.t_vars x n → unify.t_walkstar s1 x ≠ unify.t_walkstar s2 x) := by
  rintro s u n ⟨hs,hu,hn⟩
  have aux (t) : unify.t_vars t n → unify.t_walkstar s t ≠ unify.t_walkstar u t := by
    induction t using Aux.M3PartB.inferTypeInd with
    | db k => simp [unify.t_vars_eqn.1,HOL.EMPTY]
    | uv k => simp [unify.t_vars_eqn.2.2,HOL.LIST_TO_SET]; rintro rfl; exact hn
    | app ts tc ih =>
      simp only [unify.t_vars_eqn.2.1,HOL.BIGUNION,HOL.LIST_TO_SET,HOL.MAP,List.mem_map]
      rintro ⟨_,⟨x,hx,rfl⟩,hv⟩ he
      rw [(unify.t_walkstar_eqn1 s 0 ts tc hs).2,(unify.t_walkstar_eqn1 u 0 ts tc hu).2] at he
      injection he with eqm
      exact ih x hx hv (List.map_inj_left.mp eqm x hx)
  exact ⟨aux,fun _ x _ => aux x⟩

/- HOL4: env_rel_sound FEMPTY ienv tenv tenvE ∧ t_wfs s ⇒
   env_rel_sound s ienv tenv tenvE -/
theorem env_rel_sound_weaken :
    ∀ tenvE tenv s ienv, envRel.env_rel_sound HOL.FEMPTY ienv tenv tenvE ∧ unify.t_wfs s
    → envRel.env_rel_sound s ienv tenv tenvE := by
  rintro e env s ie ⟨⟨ht, hc, hm, hv⟩, hw⟩
  refine ⟨ht, hc, hm, ?_⟩
  intro x ts hx
  obtain ⟨k, t, hk, hl, ha⟩ := hv x ts hx
  exact ⟨k, t, hk, hl, envRel.tscheme_approx_weakening _ _ _ _ _ _ ⟨ha, hw, by simp [HOL.SUBMAP, HOL.FEMPTY, HOL.FDOM], Nat.le_refl _⟩⟩

/- HOL4: !loc ienv p e st st' t t' new_bindings s.
  ALL_DISTINCT (MAP FST new_bindings) ∧
  
  env_rel_sound FEMPTY ienv tenv Empty ∧
  ienv_ok {} ienv ∧
  infer_e loc ienv e (init_infer_state ss) = (M_success t, st) ∧
  infer_p loc ienv p st = (M_success (t', new_bindings), st') ∧
  t_unify st'.subst t t' = SOME s ∧
  type_pe_determ tenv Empty p e
  ⇒
  EVERY (\(n, t). check_t 0 {} (t_walkstar s t)) new_bindings -/
open infer infer_t inferProps envRel typeSystem HOL unify in
theorem type_pe_determ_infer_e :
    ∀ tenv ss, ∀ loc ienv p e st st' t t' new_bindings s, HOL.ALL_DISTINCT (HOL.MAP Prod.fst new_bindings)
    ∧ envRel.env_rel_sound HOL.FEMPTY ienv tenv typeSystem.Empty ∧ inferProps.ienv_ok HOL.EMPTY ienv
    ∧ infer.infer_e loc ienv e (infer.init_infer_state ss) = (ml_monadBase.M_success t, st)
    ∧ infer.infer_p loc ienv p st = (ml_monadBase.M_success (t', new_bindings), st')
    ∧ unify.t_unify st'.subst t t' = Option.some s ∧ typeSystem.type_pe_determ tenv typeSystem.Empty p e
    → HOL.EVERY (fun (n, t) => infer.check_t 0 HOL.EMPTY (unify.t_walkstar s t)) new_bindings := by
  rintro tenv ss loc ie p e st u a b bs s ⟨_,rel,ok,he,hp,hu,det⟩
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
  have fill (tc : type_ident) : ∃ z, t_wfs z ∧
      (∀ x, x < u.next_uvar → ¬ FDOM s x → t_walkstar z (Infer_Tuvar x) = Infer_Tapp [] tc) ∧
      (∀ t, t_walkstar z t = t_walkstar z (t_walkstar s t)) ∧
      type_p 0 tenv p (convert_t (t_walkstar z b)) (convert_env z bs) ∧
      type_e tenv Empty e (convert_t (t_walkstar z b)) ∧
      ∀ v, check_t 0 (count u.next_uvar) v → check_t 0 EMPTY (t_walkstar z v) := by
    obtain ⟨xs,z,hx,wz,hlook⟩ := Aux.M3PartB.fillFree s ws tc (fun _ => Infer_Tapp [] tc) (fun _ => Or.inl rfl) u.next_uvar
    have comp := Aux.M3PartB.fillCompletion hx wz hlook cs (by simp [check_t])
    have pc : sub_completion 0 u.next_uvar u.subst ((a,b)::xs) z := ⟨⟨s,hu,hx⟩,comp.2⟩
    have ec : sub_completion 0 st.next_uvar st.subst (pcs ++ (a,b)::xs) z :=
      ⟨Aux.M3PartB.appendConstraints _ _ hpcs pc.1,fun n hn => pc.2.1 n (Nat.lt_of_lt_of_le hn mono),pc.2.2⟩
    refine ⟨z,wz,?_,?_,infer_eSound.infer_p_sound.1 _ _ _ _ _ _ _ _ _ _ _
      ⟨hp,we,rel.2.1 ▸ ok.2.1,rel.2.1,rel.1,rel.1 ▸ ok.2.2,pc⟩,?_,?_⟩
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
    · intro v hv
      exact check_t_walkstar.1 v 0 z ⟨wz,Aux.M3PartB.checkMono (Nat.le_refl _) comp.2.1 _ hv,comp.2.2⟩
  obtain ⟨z,wz,ground,absorb,pt,et,closed⟩ := fill 0
  obtain ⟨z',wz',ground',absorb',pt',et',closed'⟩ := fill 1
  have henv := det _ _ _ _ ⟨pt,et,pt',et'⟩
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

/- HOL4: ienv_ok {} ienv ∧
  tenv_ok tenv ∧
  env_rel_complete FEMPTY ienv tenv Empty ∧
  type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs Empty)) funs bindings
  ⇒
  ∃funs_ts st st' constr s.
  infer_funs loc
    (ienv with inf_v:= nsAppend (alist_to_ns (MAP2 (λ(f,x,e) uvar. (f,0,uvar)) funs (MAP (λn. Infer_Tuvar n)
       (COUNT_LIST (LENGTH funs))))) ienv.inf_v) funs ((init_infer_state ss) with next_uvar:= (init_infer_state ss).next_uvar + LENGTH funs) =
    (M_success funs_ts,st) ∧
  st.next_uvar = st'.next_uvar ∧
  st.next_id = st'.next_id ∧
  pure_add_constraints st.subst
    (ZIP (MAP (λn. Infer_Tuvar ((init_infer_state ss).next_uvar + n))
              (COUNT_LIST (LENGTH funs)),funs_ts)) st'.subst ∧
  check_s 0 (count st'.next_uvar) st'.subst ∧
  sub_completion tvs st'.next_uvar st'.subst constr s ∧
  FDOM s = count st'.next_uvar ∧
  MAP SND bindings = MAP (convert_t o t_walkstar s) funs_ts -/
open HOL infer infer_t inferProps typeSoundInvariants typeSystem unify «namespace» envRel infer_eComplete in
set_option maxHeartbeats 1800000 in
theorem infer_funs_complete :
    ∀ ienv tenv bindings tvs funs loc ss, inferProps.ienv_ok HOL.EMPTY ienv ∧ typeSoundInvariants.tenv_ok tenv
    ∧ envRel.env_rel_complete HOL.FEMPTY ienv tenv typeSystem.Empty
    ∧ typeSystem.type_funs tenv (typeSystem.bind_var_list 0 bindings (typeSystem.bind_tvar tvs typeSystem.Empty)) funs bindings
    → (∃ funs_ts, ∃ st, ∃ (st' : infer.infer_st), ∃ constr, ∃ s, infer.infer_funs loc { ienv with inf_v := «namespace».nsAppend («namespace».alist_to_ns (HOL.MAP2 (fun (f, x, e) uvar => (f, 0, uvar)) funs (HOL.MAP (fun n => infer_t.Infer_Tuvar n) (HOL.COUNT_LIST (HOL.LENGTH funs))))) ienv.inf_v } funs { infer.init_infer_state ss with next_uvar := (infer.init_infer_state ss).next_uvar + HOL.LENGTH funs } = (ml_monadBase.M_success funs_ts, st)
    ∧ st.next_uvar = st'.next_uvar ∧ st.next_id = st'.next_id
    ∧ infer.pure_add_constraints st.subst (HOL.ZIP (HOL.MAP (fun n => infer_t.Infer_Tuvar ((infer.init_infer_state ss).next_uvar + n)) (HOL.COUNT_LIST (HOL.LENGTH funs)), funs_ts)) st'.subst
    ∧ infer.check_s 0 (HOL.count st'.next_uvar) st'.subst ∧ infer.sub_completion tvs st'.next_uvar st'.subst constr s
    ∧ HOL.FDOM s = HOL.count st'.next_uvar
    ∧ HOL.MAP Prod.snd bindings = HOL.MAP (envRel.convert_t ∘ unify.t_walkstar s) funs_ts) := by
  rintro ie te bs n fs loc ss ⟨ok,_,base,hf⟩
  let st := {init_infer_state ss with next_uvar := fs.length}
  let us := MAP Infer_Tuvar (COUNT_LIST fs.length)
  let xs := MAP2 (fun (f,x,e) u => (f,0,u)) fs us
  let ie' := {ie with inf_v := nsAppend (alist_to_ns xs) ie.inf_v}
  have hn : num_tvs (bind_var_list 0 bs (bind_tvar n Empty)) = n := by
    rw [typeSysProps.num_tvs_bind_var_list]; cases n <;> simp [bind_tvar,num_tvs]
  have keys := typeSysProps.type_funs_MAP_FST _ _ _ _ hf
  have hl : fs.length = bs.length := by simpa [MAP] using congrArg List.length keys
  have free := Aux.PD_type_funs_fv _ _ hf
  rw [hn] at free
  have zdom : FDOM (FEMPTY : fmap Nat infer_t) = count 0 := by funext x; simp [FDOM,FEMPTY,count]
  have ext := extend_multi_props (init_infer_state ss) [] FEMPTY (bs.map Prod.snd) n
    ⟨Aux.M3PartB.emptyWfs,Aux.M3PartB.emptyWfs,rfl,fun x hx => False.elim (by change (FDOM (FEMPTY : fmap Nat infer_t)) x at hx; simpa [FDOM,FEMPTY] using hx),free,zdom⟩
  let cs := ZIP (us,(bs.map Prod.snd).map unconvert_t)
  let s := FUPDATE_LIST FEMPTY (ZIP (COUNT_LIST fs.length,(bs.map Prod.snd).map unconvert_t))
  simp only [init_infer_state,Nat.zero_add,LENGTH,MAP,List.length_map,← hl,List.nil_append] at ext
  obtain ⟨_,hc,ws,_,_,hd,walk,closed⟩ := ext
  have idsEq : List.map (fun x : Nat => x) (COUNT_LIST fs.length) = COUNT_LIST fs.length := by simp
  simp only [idsEq] at hc ws hd walk closed
  change t_wfs s at ws
  change FDOM s = count fs.length at hd
  change pure_add_constraints FEMPTY cs s at hc
  have val (i : Nat) (hi : i < fs.length) : t_walkstar s (Infer_Tuvar i) = unconvert_t bs[i].2 := by
    rw [walk _ hi,Aux.EL_eq _ _ (by simpa [hl] using hi)]
    simp
  have lus : us.length = fs.length := by simp [us,MAP,Aux.COUNT_LIST_eq]
  have elus (i : Nat) (hi : i < us.length) : us[i] = Infer_Tuvar i := by simp [us,MAP,Aux.COUNT_LIST_eq]
  have zipWith {α β γ : Type} (f : α → β → γ) (as : List α) (bs : List β) : MAP2 f as bs = List.zipWith f as bs := by
    induction as generalizing bs with
    | nil => cases bs <;> rfl
    | cons a as ih => cases bs <;> simp [MAP2,List.zipWith,ih]
  have lxs : xs.length = fs.length := by simp [xs,zipWith,lus]
  have related : LIST_REL (fun (x,w) (y,t) => x = y ∧ (w.1 = 0 ∧ check_freevars n [] t ∧
      t_walkstar s w.2 = unconvert_t t)) xs bs := by
    apply (Aux.LIST_REL_iff ..).mpr
    refine ⟨lxs.trans hl,?_⟩
    intro i hi
    have hif : i < fs.length := lxs ▸ hi
    have hib : i < bs.length := hl ▸ hif
    have key := List.getElem_of_eq keys (i := i) (by simpa [MAP] using hif)
    have fvi := (Aux.EVERY_iff ..).mp free bs[i].2 (List.mem_map.mpr ⟨bs[i],List.getElem_mem hib,rfl⟩)
    change xs[i].1 = bs[i].1 ∧ xs[i].2.1 = 0 ∧ check_freevars n [] bs[i].2 ∧ t_walkstar s xs[i].2.2 = unconvert_t bs[i].2
    have ix : xs[i] = (fs[i].1,0,Infer_Tuvar i) := by
      simp only [xs,zipWith,List.getElem_zipWith,elus]
    rw [ix]
    exact
      (show fs[i].1 = bs[i].1 ∧ (0 = 0 ∧ check_freevars n [] bs[i].2 ∧ t_walkstar s (Infer_Tuvar i) = unconvert_t bs[i].2) from
        ⟨by simpa [MAP] using key,rfl,fvi,val i hif⟩)
  have env := Aux.M3PartB.completeBindings ie te n s xs bs ws base related
  have zero : count 0 = EMPTY := by funext x; simp [count,EMPTY]
  have grow := ienv_ok_more 0 fs.length ie ⟨zero ▸ ok,Nat.zero_le _⟩
  have ok' : ienv_ok (count st.next_uvar) ie' :=
    ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨check_env_letrec_lem2 _ ,grow.1⟩,ok.2⟩
  have comp : sub_completion n st.next_uvar st.subst cs s := ⟨hc,hd ▸ fun _ h => h,closed⟩
  obtain ⟨ts,u,z,cs',hi,hc',_,hd',compat,eqts⟩ := infer_e_complete.2.2 _ _ _ _ hf loc s ie' st cs
    ⟨ok',Aux.M3PartB.emptyWfs,by simp [st,init_infer_state,FDOM,FEMPTY,SUBSET],by simpa only [hn] using comp,hd,env⟩
  rw [hn] at hc'
  have wu := infer_e_wfs.2.2.2 _ _ _ _ _ _ ⟨hi,Aux.M3PartB.emptyWfs⟩
  have wz := sub_completion_wfs _ _ _ _ _ ⟨wu,hc'⟩
  have cts := infer_e_check_t.2.2.2 _ _ _ _ _ _ ⟨hi,ok'.1⟩
  have su := infer_e_check_s.2.2.2 _ _ _ _ _ _ 0 ⟨hi,Aux.M3PartB.emptyWfs,ok',by simp [st,init_infer_state,check_s,FDOM,FEMPTY]⟩
  have lts : bs.length = ts.length := by simpa [MAP] using congrArg List.length eqts
  have walked (i) (hi : i < ts.length) : t_walkstar z ts[i] = unconvert_t bs[i].2 := by
    have hab := List.getElem_of_eq eqts (i := i) (by simpa [MAP,lts] using hi)
    have c : check_t n EMPTY (t_walkstar z ts[i]) := sub_completion_completes _ ⟨wz,(Aux.EVERY_iff ..).mp cts _ (List.getElem_mem hi),hd',fun _ hx => hc'.2.2 _ (hd' ▸ hx)⟩
    rw [← check_t_empty_unconvert_convert_id _ _ c]
    exact congrArg unconvert_t (by simpa [MAP] using hab.symm)
  have eqs : EVERY (fun (a,b) => t_walkstar z a = t_walkstar z b) (ZIP (us,ts)) := by
    apply (Aux.EVERY_iff ..).mpr
    rintro ⟨a,b⟩ hab
    rw [Aux.ZIP_eq] at hab
    obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hab
    have hu : i < us.length := Nat.lt_of_lt_of_le hi (by simp [Nat.min_le_left])
    have ht : i < ts.length := Nat.lt_of_lt_of_le hi (by simp [Nat.min_le_right])
    have hif := lus ▸ hu
    have grounded := closed i (hd ▸ hif)
    have eq := t_compat_ground_walkstar ⟨compat,grounded⟩
    simp only [List.getElem_zip,Prod.mk.injEq] at hi'
    obtain ⟨rfl,rfl⟩ := hi'
    change t_walkstar z us[i] = t_walkstar z ts[i]
    rw [elus,eq,val i hif,walked i ht]
  obtain ⟨v,cs'',z',hc'',cc,fd,eq⟩ := Aux.M3PartB.completeConstraints loc _ u n cs' z wu hc' hd' eqs
  have mono : fs.length ≤ u.next_uvar := infer_e_next_uvar_mono.2.2.2 _ _ _ _ _ _ hi
  have cvs : EVERY (check_t 0 (count u.next_uvar)) us := by
    apply (Aux.EVERY_iff ..).mpr
    simp only [us,MAP,Aux.COUNT_LIST_eq,List.forall_mem_map,List.mem_range,check_t,count]
    omega
  refine ⟨ts,u,{u with subst := v},cs'',z',?_,rfl,rfl,?_,?_,cc,fd,?_⟩
  · simpa [st,ie',xs,us,init_infer_state] using hi
  · simpa [us,init_infer_state] using hc''
  · apply pure_add_constraints_check_s _ _ _ _ _ ⟨hc'',wu,?_,su⟩
    apply (Aux.EVERY_iff ..).mpr
    rintro ⟨a,b⟩ hab
    rw [Aux.ZIP_eq] at hab
    exact ⟨(Aux.EVERY_iff ..).mp cvs _ (List.of_mem_zip hab).1,(Aux.EVERY_iff ..).mp cts _ (List.of_mem_zip hab).2⟩
  · simpa only [MAP,List.map_congr_left,Function.comp_def,eq] using eqts

end type_eDeterm
