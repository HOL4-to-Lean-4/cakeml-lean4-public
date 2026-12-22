import CakeML.Compiler.Inference.Proofs.TypeEDeterm
import CakeML.Aux.M3PartB.Schemes

noncomputable section
open Classical

namespace inferSound
/- HOL4: set_ids n1 (n2:num) = {m | n1 ≤ m ∧ m < n2} -/
def set_ids (n1 n2 : Nat) : HOL.set Nat := fun m => n1 ≤ m ∧ m < n2

/- HOL4: !funs_ts l l' s s'.
 (!t1 t2. t_walkstar s t1 = t_walkstar s t2 ⇒  t_walkstar s' t1 = t_walkstar s' t2) ∧
 (LENGTH funs_ts = LENGTH l) ∧
 (LENGTH funs_ts = LENGTH l') ∧
 MAP (λn. t_walkstar s (Infer_Tuvar n)) l' = MAP (t_walkstar s) funs_ts
 ⇒
 (MAP2 (λ(f,x,e) t. (f,t)) l (MAP (λn. convert_t (t_walkstar s' (Infer_Tuvar n))) l')
  =
  MAP2 (λ(x,y,z) t. (x,convert_t (t_walkstar s' t))) l funs_ts) -/
theorem letrec_lemma2 {α β γ : Type} :
    ∀ funs_ts (l : List (α × β × γ)) l' s s', (∀ t1 t2, unify.t_walkstar s t1 = unify.t_walkstar s t2
    → unify.t_walkstar s' t1 = unify.t_walkstar s' t2) ∧ HOL.LENGTH funs_ts = HOL.LENGTH l
    ∧ HOL.LENGTH funs_ts = HOL.LENGTH l'
    ∧ HOL.MAP (fun n => unify.t_walkstar s (infer_t.Infer_Tuvar n)) l' = HOL.MAP (unify.t_walkstar s) funs_ts
    → HOL.MAP2 (fun (f, x, e) t => (f, t)) l (HOL.MAP (fun n => envRel.convert_t (unify.t_walkstar s' (infer_t.Infer_Tuvar n))) l') = HOL.MAP2 (fun (x, y, z) t => (x, envRel.convert_t (unify.t_walkstar s' t))) l funs_ts := by
  intro ts
  induction ts with
  | nil => rintro l ns s s' ⟨_, hl, _, _⟩; cases l with
    | nil => cases ns <;> rfl
    | cons => simp [HOL.LENGTH] at hl
  | cons t ts ih =>
    intro l ns s s' h
    rcases h with ⟨hw, hl, hn, hm⟩
    cases l with
    | nil => simp [HOL.LENGTH] at hl
    | cons a l =>
      cases ns with
      | nil => simp [HOL.LENGTH] at hn
      | cons n ns =>
        rcases a with ⟨f,x,e⟩
        simp [HOL.MAP] at hm
        simp only [HOL.LENGTH, List.length_cons, Nat.add_right_cancel_iff] at hl hn
        simp [HOL.MAP2, HOL.MAP, hw _ _ hm.1, ih l ns s s' ⟨hw,hl,hn,hm.2⟩]

/- HOL4: !m n s s'. sub_completion m n s [] s' ⇔ count n ⊆ FDOM s' ∧ (∀uv. uv ∈ FDOM s' ⇒ check_t m ∅ (t_walkstar s' (Infer_Tuvar uv))) ∧ s = s' -/
theorem sub_completion_empty :
    ∀ m n s s', infer.sub_completion m n s [] s' ↔ HOL.SUBSET (HOL.count n) (HOL.FDOM s') ∧ (∀ uv, HOL.FDOM s' uv
    → infer.check_t m HOL.EMPTY (unify.t_walkstar s' (infer_t.Infer_Tuvar uv))) ∧ s = s' := by
  exact type_eDeterm.sub_completion_empty

/- HOL4: (!t s' t' x.
   check_t 0 x t ∧
   generalise 0 0 FEMPTY t = (0, s', t')
   ⇒
   s' = FEMPTY ∧
   check_t 0 {} t) ∧
 (!ts s' ts' x.
   EVERY (check_t 0 x) ts ∧
   generalise_list 0 0 FEMPTY ts = (0, s', ts')
   ⇒
   s' = FEMPTY ∧
   EVERY (check_t 0 {}) ts) -/
theorem generalise_none :
    (∀ t s' t' x, infer.check_t 0 x t ∧ infer.generalise 0 0 HOL.FEMPTY t = (0, s', t') → s' = HOL.FEMPTY
    ∧ infer.check_t 0 HOL.EMPTY t) ∧ (∀ ts s' ts' x, HOL.EVERY (infer.check_t 0 x) ts
    ∧ infer.generalise_list 0 0 HOL.FEMPTY ts = (0, s', ts') → s' = HOL.FEMPTY
    ∧ HOL.EVERY (infer.check_t 0 HOL.EMPTY) ts) := by
  have H :
      (∀ k s t u v x, s = HOL.FEMPTY → infer.check_t 0 x t → infer.generalise 0 k s t = (0,u,v) →
        u = HOL.FEMPTY ∧ infer.check_t 0 HOL.EMPTY t) ∧
      (∀ k s ts u vs x, s = HOL.FEMPTY → HOL.EVERY (infer.check_t 0 x) ts → infer.generalise_list 0 k s ts = (0,u,vs) →
        u = HOL.FEMPTY ∧ HOL.EVERY (infer.check_t 0 HOL.EMPTY) ts) := by
    apply infer.generalise.mutual_induct 0
      (fun k s t => ∀ u v x, s = HOL.FEMPTY → infer.check_t 0 x t → infer.generalise 0 k s t = (0,u,v) →
        u = HOL.FEMPTY ∧ infer.check_t 0 HOL.EMPTY t)
      (fun k s ts => ∀ u vs x, s = HOL.FEMPTY → HOL.EVERY (infer.check_t 0 x) ts → infer.generalise_list 0 k s ts = (0,u,vs) →
        u = HOL.FEMPTY ∧ HOL.EVERY (infer.check_t 0 HOL.EMPTY) ts)
    case case1 =>
      rintro k s ts tc b m vs he ih u v x hs ht h
      rw [infer.generalise,he] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      simpa [infer.check_t,Aux.EVERY_iff] using ih _ _ x hs ((Aux.EVERY_iff ..).mpr (by simpa [infer.check_t] using ht)) he
    case case7 =>
      intro k s t ts b m v he c u vs hl ih il fin out x hs ht h
      rw [infer.generalise_list] at h
      simp only [he,hl] at h
      simp only [Prod.mk.injEq,Nat.add_eq_zero] at h
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h
      obtain ⟨h1,h2⟩ := ht
      obtain ⟨hm,ht'⟩ := ih _ _ x hs h1 he
      obtain ⟨hu,hts⟩ := il _ _ x hm h2 hl
      exact ⟨hu,ht',hts⟩
    all_goals intros
    all_goals rename_i h
    all_goals first | rw [infer.generalise] at h | rw [infer.generalise_list] at h
    all_goals simp_all [infer.check_t,Aux.EVERY_iff,HOL.FLOOKUP,HOL.FEMPTY] <;> grind
  constructor <;> rintro t u v x ⟨ht,h⟩
  · exact H.1 0 _ t u v x rfl ht h
  · exact H.2 0 _ t u v x rfl ht h

/- HOL4: lookup_var x (bind_tvar tvs Empty) tenv =
  lookup_var x Empty tenv -/
theorem lookup_var_empty :
    ∀ x tvs tenv, typeSystem.lookup_var x (typeSystem.bind_tvar tvs typeSystem.Empty) tenv = typeSystem.lookup_var x typeSystem.Empty tenv := by
  intro x tvs tenv
  cases x <;> by_cases h : tvs = 0 <;> simp [typeSystem.lookup_var, typeSystem.lookup_varE, typeSystem.bind_tvar, typeSystem.tveLookup, h]

/- HOL4: env_rel_complete FEMPTY ienv tenv Empty ⇒
  env_rel_complete FEMPTY ienv tenv (bind_tvar tvs Empty) -/
theorem env_rel_complete_bind :
    ∀ ienv tenv tvs, envRel.env_rel_complete HOL.FEMPTY ienv tenv typeSystem.Empty
    → envRel.env_rel_complete HOL.FEMPTY ienv tenv (typeSystem.bind_tvar tvs typeSystem.Empty) := by
  rintro ie env k ⟨ht,hc,hm,hv⟩
  refine ⟨ht,hc,hm,?_⟩
  intro x tvs t hx
  rw [lookup_var_empty] at hx
  obtain ⟨hf,k',t',hl,ha⟩ := hv x tvs t hx
  exact ⟨hf,k',t',hl,envRel.tscheme_approx_weakening _ _ _ _ _ _ ⟨ha, inferProps.t_wfs_FEMPTY, fun _ h => ⟨h,rfl⟩, Nat.zero_le _⟩⟩

/- HOL4: set_ids n1 n2 =
  set (GENLIST (λx. x + n1) (n2-n1)) -/
theorem set_ids_eq :
    ∀ n1 n2, inferSound.set_ids n1 n2 = HOL.LIST_TO_SET (HOL.GENLIST (fun x => x + n1) (n2 - n1)) := by
  intro a b
  funext n
  apply propext
  simp only [set_ids, HOL.LIST_TO_SET, HOL.MEM, Aux.GENLIST_eq, List.mem_map, List.mem_range]
  constructor
  · intro h
    exact ⟨n - a, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

/- HOL4: set_ids x x = {} -/
theorem set_ids_same :
    ∀ x, inferSound.set_ids x x = HOL.EMPTY := by
  intro x
  funext n
  apply propext
  change (x ≤ n ∧ n < x) ↔ False
  exact ⟨fun h => (Nat.not_lt_of_ge h.1) h.2,False.elim⟩

/- HOL4: x <= y /\ y <= z ==> set_ids x z = set_ids x y UNION set_ids y z -/
theorem set_ids_eq_union :
    ∀ x y z, x ≤ y ∧ y ≤ z → inferSound.set_ids x z = HOL.UNION (inferSound.set_ids x y) (inferSound.set_ids y z) := by
  rintro a b c ⟨hab, hbc⟩
  funext n
  apply propext
  simp only [set_ids, HOL.UNION]
  omega

/- HOL4: x <= y /\ y <= z /\ s = set_ids y z
    ==> set_ids x z = set_ids x y UNION s -/
theorem set_ids_eq_union_eq :
    ∀ x y z s, x ≤ y ∧ y ≤ z ∧ s = inferSound.set_ids y z
    → inferSound.set_ids x z = HOL.UNION (inferSound.set_ids x y) s := by
  rintro x y z _ ⟨h1,h2,rfl⟩
  exact set_ids_eq_union _ _ _ ⟨h1,h2⟩

/- HOL4: infer_d ienv (Dopen locs path) st1 = (M_success inferred_open,st2) ∧
   env_rel tenv ienv ⇒
   ∃typed_open.
     st2 = st1 ∧
     type_d T tenv (Dopen locs path) {} typed_open ∧
     env_rel typed_open inferred_open -/
theorem infer_d_open_sound_rel :
    ∀ ienv locs path st1 inferred_open st2 tenv, infer.infer_d ienv (ast.Dopen locs path) st1 = (ml_monadBase.M_success inferred_open, st2)
    ∧ envRel.env_rel tenv ienv → (∃ typed_open, st2 = st1
    ∧ typeSystem.type_d True tenv (ast.Dopen locs path) HOL.EMPTY typed_open
    ∧ envRel.env_rel typed_open inferred_open) := by
  rintro i loc path st op st' env ⟨h,hr⟩
  rw [infer.infer_d] at h
  cases ho : infer.open_ienv path i <;> simp [infer.infer_open, ho, infer.failwith, ml_monadBase.st_ex_return] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨t,ht⟩ := envRel.env_rel_open_tenv_exists _ _ _ _ ⟨hr,ho⟩
  exact ⟨t,rfl,.dopen ht,envRel.env_rel_open _ _ _ _ _ ⟨hr,ht,ho⟩⟩

/- HOL4: (!ienv d tenv st1 st2 ienv'.
    infer_d ienv d st1 = (M_success ienv', st2) ∧
    env_rel tenv ienv ∧
    start_type_id ≤ st1.next_id ∧
    dopen_free_dec d
    ⇒
    type_d T tenv d (set_ids st1.next_id st2.next_id) (ienv_to_tenv ienv')) ∧
  (!ienv ds tenv st1 st2 ienv'.
    infer_ds ienv ds st1 = (M_success ienv', st2) ∧
    env_rel tenv ienv ∧
    start_type_id ≤ st1.next_id ∧
    EVERY dopen_free_dec ds
    ⇒
    type_ds T tenv ds (set_ids st1.next_id st2.next_id) (ienv_to_tenv ienv')) -/
open HOL infer infer_t inferProps typeSoundInvariants typeSystem unify «namespace» envRel infer_eComplete infer_eSound in
set_option maxHeartbeats 2000000 in
theorem infer_d_sound_no_open :
    (∀ ienv d tenv st1 st2 ienv', infer.infer_d ienv d st1 = (ml_monadBase.M_success ienv', st2)
    ∧ envRel.env_rel tenv ienv ∧ infer.start_type_id ≤ st1.next_id ∧ ast.dopen_free_dec d
    → typeSystem.type_d True tenv d (inferSound.set_ids st1.next_id st2.next_id) (envRel.ienv_to_tenv ienv'))
    ∧ (∀ ienv ds tenv st1 st2 ienv', infer.infer_ds ienv ds st1 = (ml_monadBase.M_success ienv', st2)
    ∧ envRel.env_rel tenv ienv ∧ infer.start_type_id ≤ st1.next_id ∧ HOL.EVERY ast.dopen_free_dec ds
    → typeSystem.type_ds True tenv ds (inferSound.set_ids st1.next_id st2.next_id) (envRel.ienv_to_tenv ienv')) := by
  have zero : count 0 = EMPTY := by funext x; simp [count,EMPTY]
  have clean (n) : check_s 0 (count n) (FEMPTY : fmap Nat infer_t) := by simp [check_s,FDOM,FEMPTY]
  have dis (a b c) : DISJOINT (set_ids a b) (set_ids b c) :=
    (Aux.DISJOINT_iff ..).mpr (fun x h => (Nat.not_lt_of_ge h.2.1) h.1.2)
  have mapValues {α β γ : Type} (f : α → β → γ) {δ : Type} (g : δ → β) (as : List α) (ds : List δ) :
      MAP2 (fun a d => f a (g d)) as ds = MAP2 f as (MAP g ds) := by
    induction as generalizing ds with
    | nil => cases ds <;> rfl
    | cons a as ih => cases ds <;> simp [MAP2,MAP,ih]
  apply infer_d.mutual_induct
  all_goals intros
  all_goals rename_i te st u out hh
  all_goals obtain ⟨h,rel,hl,hopen⟩ := hh
  all_goals have ok := rel.1
  all_goals have sound := rel.2.2.2.1
  all_goals have complete := rel.2.2.2.2
  all_goals first | rw [infer_d] at h | rw [infer_ds] at h
  all_goals try simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success,
    init_state,get_next_uvar_success,check_dups_success,add_constraint_success,add_constraints_success,
    apply_subst_list,guard_success,n_fresh_uvar_success,n_fresh_id,check_type_definition_success,
    type_name_check_subst_success.1,type_name_check_subst_success.2,failwith_success,Prod.exists,
    Prod.mk.injEq,ml_monadBase.exc.M_success.injEq,true_and] at h
  case case1 =>
    rename_i ie loc p e
    obtain ⟨_,_,rfl,_,_,⟨rfl,rfl⟩,a,m,he,b,bs,_,hp,_,n,⟨rfl,hd⟩,_,_,⟨s,hu,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨guard,rfl⟩,rfl,rfl⟩ := h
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
    let g := generalise_list 0 0 FEMPTY (ts.map (t_walkstar s))
    have hg : generalise_list 0 0 FEMPTY (MAP (t_walkstar s) ts) = (g.1,g.2.1,g.2.2) := rfl
    have cts : EVERY (check_t 0 (count n.next_uvar)) ts := by
      apply (Aux.EVERY_iff ..).mpr
      rintro t ht
      obtain ⟨⟨x,t⟩,hm,rfl⟩ := List.mem_map.mp ht
      exact (Aux.EVERY_iff ..).mp cbs (x,t) hm
    have ws := t_unify_wfs _ _ _ _ ⟨wn,hu⟩
    obtain ⟨ec,z,hout,wz,comp,cg⟩ := Aux.M3PartB.principalCompletion hg ws cs cts
    have ic := sub_completion_unify2 _ _ _ _ _ _ _ _ ⟨hu,comp⟩
    obtain ⟨pec,ce⟩ := sub_completion_infer_p.1 _ _ _ _ _ _ _ _ _ _ ⟨hp,ic⟩
    have rs := env_rel_e_sound_empty_to _ _ _ _ ⟨wz,ok,sound⟩
    have rs' := env_rel_sound_extend_tvs _ _ _ () g.1 ⟨wz,rs⟩
    have nz : num_tvs (bind_tvar g.1 Empty) = g.1 := by cases g.1 <;> simp [bind_tvar,num_tvs]
    have et := infer_e_sound.1 _ _ _ _ _ _ _ _ _ _ ⟨he,oi,rs',wi,by simpa only [nz] using ce⟩
    have pt := infer_p_sound.1 _ _ _ _ _ _ _ _ _ _ _ ⟨hp,wm,rel.2.1.2.1,sound.2.1,sound.1,rel.2.1.2.2,ic⟩
    have eqv : t_walkstar z a = t_walkstar z b :=
      (t_compat_pure_add_constraints_2 _ _ _ ⟨wn,ic.1⟩).1
    rw [eqv] at et
    have hd' : ALL_DISTINCT (ast.pat_bindings p) := infer_p_bindings.1 _ _ _ _ _ _ _ hp ▸ hd
    have ei := infer_e_next_id_const.1 _ _ _ _ _ _ he
    have pi := infer_p_next_id_const.1 _ _ _ _ _ _ _ hp
    change st.next_id = m.next_id at ei
    change type_d True te _ (set_ids st.next_id n.next_id) (ienv_to_tenv ⟨alist_to_ns (ZIP (bs.map Prod.fst,g.2.2.map (fun t => (g.1,t)))),nsEmpty,nsEmpty⟩)
    rw [← pi,← ei,set_ids_same,hout,Aux.M3PartB.mappedSchemes]
    by_cases hv : is_value e
    · refine .dlet_poly hv hd' pt et ?_
      rintro _ k' bs' t' ⟨hp',he'⟩
      obtain ⟨a',b',ps',m',n',s',ec',z',ei',pi',ui',cc,fd,_,_,_,_,henv⟩ :=
        type_eDeterm.infer_pe_complete _ _ _ _ _ _ _ _ _ ⟨ok,env_rel_complete_bind _ _ _ complete,hd',hp',he'⟩
      rw [he] at ei'; cases ei'
      rw [hp] at pi'; cases pi'
      rw [hu] at ui'; cases ui'
      rw [← henv]
      have princ := Aux.M3PartB.generalisedSchemes hg ws cs cts cc fd cg
      rw [hout] at princ
      simpa [ts,convert_env,tenv_add_tvs,MAP,List.map_map,Function.comp_def] using princ
    · have gzero : g.1 = 0 := guard.resolve_right hv
      rw [gzero] at et pt ⊢
      simp only [typeSysProps.bind_tvar0] at et
      refine .dlet_mono (fun _ => ⟨hv,?_⟩) hd' pt et
      apply type_eDeterm.infer_e_type_pe_determ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hd,ok,complete,he,hp,hu,?_⟩
      have gr := hg
      rw [gzero] at gr
      have cv : EVERY (check_t 0 (count n.next_uvar)) (MAP (t_walkstar s) ts) := by
        apply (Aux.EVERY_iff ..).mpr
        rintro v hm
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
        apply t_walkstar_check _ _ _ _ ⟨ws,check_s_more5 _ _ _ _ ⟨cs,fun _ h => Or.inl h⟩,?_⟩
        exact Aux.M3PartB.checkMono (Nat.le_refl _) (fun _ h => Or.inl h) _ ((Aux.EVERY_iff ..).mp cts t ht)
      have closed := (generalise_none.2 _ _ _ _ ⟨cv,gr⟩).2
      apply (Aux.EVERY_iff ..).mpr
      rintro ⟨x,t⟩ hx
      exact (Aux.EVERY_iff ..).mp closed _ (List.mem_map.mpr ⟨t,List.mem_map.mpr ⟨(x,t),hx,rfl⟩,rfl⟩)
  case case2 =>
    rename_i ie loc fs
    obtain ⟨_,st,⟨rfl,hd⟩,_,_,rfl,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ts,m,hf,_,z,⟨hlen,hn,hid,hc⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := h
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
    let g := generalise_list 0 0 FEMPTY (MAP (t_walkstar z.subst) xs)
    have hg : generalise_list 0 0 FEMPTY (MAP (t_walkstar z.subst) xs) = (g.1,g.2.1,g.2.2) := rfl
    have wz := pure_add_constraints_wfs _ _ _ ⟨hc,wm⟩
    obtain ⟨ec,s,hout,ws,comp,cg⟩ := Aux.M3PartB.principalCompletion hg wz sz cvs
    have cf := sub_completion_add_constraints _ _ _ _ _ _ _ ⟨hc,comp⟩
    have lxs : xs.length = fs.length := by simp [xs,MAP,Aux.COUNT_LIST_eq]
    have lt : fs.length = ts.length := infer_funs_length _ _ _ _ _ _ hf
    have wl : xs.map (t_walkstar z.subst) = ts.map (t_walkstar z.subst) := by
      have relw := t_compat_pure_add_constraints_2 _ _ _ ⟨wm,hc⟩
      have aux (vs us : List infer_t) (h : vs.length = us.length)
          (hr : EVERY (fun (a,b) => t_walkstar z.subst a = t_walkstar z.subst b) (ZIP (vs,us))) :
          vs.map (t_walkstar z.subst) = us.map (t_walkstar z.subst) := by
        induction vs generalizing us with
        | nil =>
          cases us with
          | nil => rfl
          | cons a as => cases h
        | cons v vs ih =>
          cases us with
          | nil => simp at h
          | cons u us =>
            rw [Aux.ZIP_eq,List.zip_cons_cons] at hr
            simp [hr.1,ih _ (by simpa using h) (Aux.ZIP_eq .. ▸ hr.2)]
      exact aux _ _ (lxs.trans lt) relw
    have wl' := sub_completion_apply_list _ _ _ _ _ _ _ ⟨wz,wl,comp⟩
    let binds := MAP2 (fun (f,x,e) t => (f,convert_t t)) fs g.2.2
    have eqbind : binds = MAP2 (fun (f,x,e) t => (f,convert_t (t_walkstar s t))) fs ts := by
      change MAP2 _ _ g.2.2 = _
      rw [hout]
      change MAP2 _ _ (MAP (t_walkstar s) xs) = _
      rw [wl']
      exact (mapValues (fun f t => (f.1,convert_t t)) (t_walkstar s) fs ts).symm
    have rs := env_rel_e_sound_empty_to _ _ _ _ ⟨ws,ok,sound⟩
    have rs' := env_rel_sound_extend_tvs _ _ _ () g.1 ⟨ws,rs⟩
    have nz : num_tvs (bind_tvar g.1 Empty) = g.1 := by cases g.1 <;> simp [bind_tvar,num_tvs]
    have rsf := env_rel_e_sound_letrec_merge0 fs ie te (bind_tvar g.1 Empty) s 0 ⟨ws,by rw [nz]; exact comp.2.2,by
      simp only [Nat.zero_add,LENGTH]
      intro i hi
      apply comp.2.1
      exact Nat.lt_of_lt_of_le hi le,rs'⟩
    have bindmap (vs : List infer_t) : MAP2 (fun (f,x,e) t => (f,convert_t t)) fs vs =
        MAP2 (fun (f,x,e) t => (f,t)) fs (MAP convert_t vs) := by
      exact mapValues (fun f t => (f.1,t)) convert_t fs vs
    have eb : MAP2 (fun (f,x,e) t => (f,t)) fs (MAP (fun i => convert_t (t_walkstar s (Infer_Tuvar (0+i)))) (COUNT_LIST (LENGTH fs))) = binds := by
      change _ = MAP2 _ _ g.2.2
      rw [hout,bindmap]; simp [xs,MAP,List.map_map,Function.comp_def]
    rw [eb] at rsf
    simp only [Nat.zero_add] at rsf
    have typed := infer_e_sound.2.2.2 _ _ _ _ _ _ _ _ _ _ ⟨hf,okf,rsf,Aux.M3PartB.emptyWfs,by simpa only [typeSysProps.num_tvs_bind_var_list,nz] using cf,hd⟩
    change type_funs te _ fs (MAP2 (fun (f,x,e) t => (f,convert_t (t_walkstar s t))) fs ts) at typed
    rw [← eqbind] at typed
    have id₁ := infer_e_next_id_const.2.2.2 _ _ _ _ _ _ hf
    change st.next_id = m.next_id at id₁
    rw [← hid,← id₁,set_ids_same]
    change type_d True te _ EMPTY (ienv_to_tenv ⟨alist_to_ns (MAP2 (fun (f,x,e) t => (f,g.1,t)) fs g.2.2),nsEmpty,nsEmpty⟩)
    rw [Aux.M3PartB.funSchemes]
    apply type_d.dletrec (bindings := binds) (tvs := g.1) typed
    rintro _ k' bs' ht'
    obtain ⟨ts',m',z',cs',s',hf',hn',hid',hc',_,cc,fd,eqbs⟩ := type_eDeterm.infer_funs_complete _ _ _ _ _ ⟨some loc,ie.inf_t⟩ st ⟨ok,rel.2.1,complete,ht'⟩
    simp only [init_infer_state,Nat.zero_add] at hf' hc'
    have hrEq := hf.symm.trans hf'
    cases hrEq
    have heq := pure_add_constraints_functional _ _ _ _ ⟨wm,hc',hc⟩
    rw [heq,← hn'] at cc
    rw [← hn'] at fd
    have princ := Aux.M3PartB.generalisedSchemes hg wz sz cvs cc fd cg
    have wl'' := sub_completion_apply_list _ _ _ _ _ _ _ ⟨wz,wl,cc⟩
    have fstmap : MAP Prod.snd binds = g.2.2.map convert_t := by
      rw [show binds = _ from bindmap g.2.2]
      apply Aux.M3PartB.fstMap2
      rw [hout]; simp [MAP,lxs]
    have bsmap (k0 : Nat) (ls : List (ast.varN × typeSystem.t)) :
        MAP Prod.snd (tenv_add_tvs k0 ls) = (ls.map Prod.snd).map (fun t => (k0,t)) := by simp [MAP,tenv_add_tvs,List.map_map,Function.comp_def]
    rw [bsmap,bsmap]
    change EVERY2 _ ((MAP Prod.snd bs').map _) ((MAP Prod.snd binds).map _)
    rw [eqbs,fstmap]
    have mapped : MAP (convert_t ∘ t_walkstar s') ts = (MAP (t_walkstar s') ts).map convert_t := by
      simp [MAP,List.map_map]
    rw [mapped,← wl'']
    simpa only [MAP,List.map_map,Function.comp_def] using princ
  case case3 =>
    rename_i ie loc ds
    obtain ⟨ids,_,⟨rfl,rfl⟩,_,_,⟨rfl,hc⟩,rfl,rfl⟩ := h
    let ids := GENLIST (fun x => st.next_id + x) ds.length
    have idsEq : set_ids st.next_id (st.next_id + ds.length) = LIST_TO_SET ids := by
      rw [set_ids_eq]; simp [ids,Nat.add_comm]
    have hd : ALL_DISTINCT ids := by
      rw [Aux.ALL_DISTINCT_iff]
      simp only [ids,Aux.GENLIST_eq]
      exact Aux.nodup_map_inj _ (fun _ _ h => Nat.add_left_cancel h) List.nodup_range
    have hi : DISJOINT (LIST_TO_SET ids) (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)) := by
      apply (Aux.DISJOINT_iff ..).mpr
      rintro x ⟨hx,hp⟩
      have h₁ : st.next_id ≤ x := ((congrFun idsEq x).mpr hx).1
      have h₂ := ((Aux.EVERY_iff ..).mp (start_type_id_prim_tids_count _ hl) x hp).mpr trivial
      exact Nat.not_lt_of_ge h₁ h₂
    simp only [ienv_to_tenv,namespaceProps.nsMap_nsEmpty]
    change type_d True te _ (set_ids st.next_id (st.next_id + ds.length)) _
    rw [idsEq]
    rw [sound.1] at hc ⊢
    exact .dtype hd hi hc (by simp [ids,LENGTH,Aux.GENLIST_eq]) rfl
  case case4 =>
    obtain ⟨_,_,⟨rfl,hd⟩,_,_,⟨rfl,rfl,hfv,hn⟩,rfl,rfl⟩ := h
    simp only [ienv_to_tenv,namespaceProps.nsMap_nsEmpty,set_ids_same,sound.1] at *
    exact .dtabbrev hfv hn hd
  case case5 =>
    obtain ⟨_,_,⟨rfl,rfl,hfv,hn⟩,rfl,rfl⟩ := h
    simp only [ienv_to_tenv,namespaceProps.nsMap_nsEmpty,set_ids_same,sound.1] at *
    exact .dexn hfv hn
  case case6 => simp [ast.dopen_free_dec] at hopen
  case case8 =>
    rename_i ih
    obtain ⟨v,m,hr,rfl,rfl⟩ := h
    rw [ienv_to_tenv_lift]
    exact .dmod (ih _ _ _ _ ⟨hr,rel,hl,by simpa [ast.dopen_free_dec] using hopen⟩)
  case case9 =>
    rename_i i1 i2
    obtain ⟨v,m,hv,hw⟩ := h
    simp only [ast.dopen_free_dec] at hopen
    have ht := i1 _ _ _ _ ⟨hv,rel,hl,hopen.1⟩
    have rt := env_rel_ienv_to_tenv _ (infer_d_check.2 _ _ _ _ _ ⟨hv,ok⟩)
    have hm := infer_d_next_id_mono.2 _ _ _ _ _ hv
    have hu := infer_d_next_id_mono.2 _ _ _ _ _ hw
    have hz := i2 v _ _ _ _ ⟨hw,env_rel_extend _ _ _ _ ⟨rt,rel⟩,Nat.le_trans hl hm,hopen.2⟩
    rw [set_ids_eq_union _ _ _ ⟨hm,hu⟩]
    exact .dlocal ht hz (dis ..)
  case case10 =>
    obtain ⟨rfl,rfl⟩ := h
    simp only [ienv_to_tenv,namespaceProps.nsMap_nsEmpty,set_ids_same]
    exact .nil
  case case11 =>
    rename_i i1 i2
    obtain ⟨v,m,hv,w,_,hw,rfl,rfl⟩ := h
    have ht := i1 _ _ _ _ ⟨hv,rel,hl,hopen.1⟩
    have rt := env_rel_ienv_to_tenv _ (infer_d_check.1 _ _ _ _ _ ⟨hv,ok⟩)
    have hm := infer_d_next_id_mono.1 _ _ _ _ _ hv
    have hu := infer_d_next_id_mono.2 _ _ _ _ _ hw
    have hz := i2 v _ _ _ _ ⟨hw,env_rel_extend _ _ _ _ ⟨rt,rel⟩,Nat.le_trans hl hm,hopen.2⟩
    rw [set_ids_eq_union _ _ _ ⟨hm,hu⟩,ienv_to_tenv_extend]
    exact .cons ht hz (dis ..)

/- HOL4: (!ienv d tenv st1 st2 ienv'.
    infer_d ienv d st1 = (M_success ienv', st2) ∧
    env_rel tenv ienv ∧
    start_type_id ≤ st1.next_id
    ⇒
    ∃tenv'.
      type_d T tenv d (set_ids st1.next_id st2.next_id) tenv' ∧
      env_rel tenv' ienv' ∧
      (tenv = ienv_to_tenv ienv ⇒ tenv' = ienv_to_tenv ienv')) ∧
  (!ienv ds tenv st1 st2 ienv'.
    infer_ds ienv ds st1 = (M_success ienv', st2) ∧
    env_rel tenv ienv ∧
    start_type_id ≤ st1.next_id
    ⇒
    ∃tenv'.
      type_ds T tenv ds (set_ids st1.next_id st2.next_id) tenv' ∧
      env_rel tenv' ienv' ∧
      (tenv = ienv_to_tenv ienv ⇒ tenv' = ienv_to_tenv ienv')) -/
open HOL infer inferProps envRel typeSystem in
theorem infer_d_sound_worker :
    (∀ ienv d tenv st1 st2 ienv', infer.infer_d ienv d st1 = (ml_monadBase.M_success ienv', st2)
    ∧ envRel.env_rel tenv ienv ∧ infer.start_type_id ≤ st1.next_id
    → (∃ tenv', typeSystem.type_d True tenv d (inferSound.set_ids st1.next_id st2.next_id) tenv'
    ∧ envRel.env_rel tenv' ienv' ∧ (tenv = envRel.ienv_to_tenv ienv → tenv' = envRel.ienv_to_tenv ienv')))
    ∧ (∀ ienv ds tenv st1 st2 ienv', infer.infer_ds ienv ds st1 = (ml_monadBase.M_success ienv', st2)
    ∧ envRel.env_rel tenv ienv ∧ infer.start_type_id ≤ st1.next_id
    → (∃ tenv', typeSystem.type_ds True tenv ds (inferSound.set_ids st1.next_id st2.next_id) tenv'
    ∧ envRel.env_rel tenv' ienv' ∧ (tenv = envRel.ienv_to_tenv ienv → tenv' = envRel.ienv_to_tenv ienv'))) := by
  have basic {ie d tenv st u out} (h : infer_d ie d st = (ml_monadBase.M_success out,u))
      (hr : env_rel tenv ie) (hl : start_type_id ≤ st.next_id) (hf : ast.dopen_free_dec d) :
      ∃ t, type_d True tenv d (set_ids st.next_id u.next_id) t ∧ env_rel t out ∧
        (tenv = ienv_to_tenv ie → t = ienv_to_tenv out) :=
    ⟨_,infer_d_sound_no_open.1 _ _ _ _ _ _ ⟨h,hr,hl,hf⟩,
      env_rel_ienv_to_tenv _ (infer_d_check.1 _ _ _ _ _ ⟨h,hr.1⟩),fun _ => rfl⟩
  have dis (a b c) : DISJOINT (set_ids a b) (set_ids b c) :=
    (Aux.DISJOINT_iff ..).mpr (fun x h => (Nat.not_lt_of_ge h.2.1) h.1.2)
  apply infer_d.mutual_induct
  all_goals intros
  all_goals rename_i tenv st u out hh
  all_goals obtain ⟨h,hr,hl⟩ := hh
  all_goals first | (apply basic h hr hl; solve | simp [ast.dopen_free_dec]) | skip
  all_goals first | rw [infer_d] at h | rw [infer_ds] at h
  all_goals try simp only [infer.instMonadAction,bind,pure,st_ex_bind_success,st_ex_return_success] at h
  case case6 =>
    rename_i ie loc path
    cases ho : open_ienv path ie with
    | none => simp [infer_open,ho,failwith,ml_monadBase.st_ex_return] at h
    | some op =>
      obtain ⟨rfl,rfl⟩ := (by simpa [infer_open,ho,ml_monadBase.st_ex_return] using h : op = out ∧ st = u)
      obtain ⟨te,ht⟩ := env_rel_open_tenv_exists _ _ _ _ ⟨hr,ho⟩
      rw [set_ids_same]
      refine ⟨te,.dopen ht,env_rel_open _ _ _ _ _ ⟨hr,ht,ho⟩,?_⟩
      rintro rfl
      exact Option.some.inj (ht.symm.trans (ienv_to_tenv_open _ _ _ ho))
  case case8 =>
    rename_i ih
    obtain ⟨v,_,hv,rfl,rfl⟩ := h
    obtain ⟨t,ht,rt,ct⟩ := ih _ _ _ _ ⟨hv,hr,hl⟩
    exact ⟨_,.dmod ht,env_rel_lift _ _ _ rt,fun e => by rw [ienv_to_tenv_lift,ct e]⟩
  case case9 =>
    rename_i i1 i2
    obtain ⟨v,m,hv,hw⟩ := h
    obtain ⟨t,ht,rt,ct⟩ := i1 _ _ _ _ ⟨hv,hr,hl⟩
    have hm := infer_d_next_id_mono.2 _ _ _ _ _ hv
    have hu := infer_d_next_id_mono.2 _ _ _ _ _ hw
    obtain ⟨z,hz,rz,cz⟩ := i2 v _ _ _ _ ⟨hw,env_rel_extend _ _ _ _ ⟨rt,hr⟩,Nat.le_trans hl hm⟩
    rw [set_ids_eq_union _ _ _ ⟨hm,hu⟩]
    exact ⟨_,.dlocal ht hz (dis ..),rz,fun e => cz (by rw [ienv_to_tenv_extend,ct e,e])⟩
  case case10 =>
    obtain ⟨rfl,rfl⟩ := h
    rw [set_ids_same]
    refine ⟨_,.nil,env_rel_empty,fun _ => ?_⟩
    simp [ienv_to_tenv,namespaceProps.nsMap_nsEmpty]
  case case11 =>
    rename_i i1 i2
    obtain ⟨v,m,hv,w,_,hw,rfl,rfl⟩ := h
    obtain ⟨t,ht,rt,ct⟩ := i1 _ _ _ _ ⟨hv,hr,hl⟩
    have hm := infer_d_next_id_mono.1 _ _ _ _ _ hv
    have hu := infer_d_next_id_mono.2 _ _ _ _ _ hw
    obtain ⟨z,hz,rz,cz⟩ := i2 v _ _ _ _ ⟨hw,env_rel_extend _ _ _ _ ⟨rt,hr⟩,Nat.le_trans hl hm⟩
    rw [set_ids_eq_union _ _ _ ⟨hm,hu⟩]
    refine ⟨_,.cons ht hz (dis ..),env_rel_extend _ _ _ _ ⟨rz,rt⟩,?_⟩
    intro e
    rw [ienv_to_tenv_extend,cz (by rw [ienv_to_tenv_extend,ct e,e]),ct e]

/- HOL4: (!d tenv ienv st1 st2 ienv'.
    infer_d ienv d st1 = (M_success ienv', st2) ∧
    env_rel tenv ienv ∧
    start_type_id ≤ st1.next_id
    ⇒
    ∃tenv'.
      type_d T tenv d (set_ids st1.next_id st2.next_id) tenv' ∧
      env_rel tenv' ienv') ∧
  (!ds tenv ienv st1 st2 ienv'.
    infer_ds ienv ds st1 = (M_success ienv', st2) ∧
    env_rel tenv ienv ∧
    start_type_id ≤ st1.next_id
    ⇒
    ∃tenv'.
      type_ds T tenv ds (set_ids st1.next_id st2.next_id) tenv' ∧
      env_rel tenv' ienv') -/
theorem infer_d_sound :
    (∀ d tenv ienv st1 st2 ienv', infer.infer_d ienv d st1 = (ml_monadBase.M_success ienv', st2)
    ∧ envRel.env_rel tenv ienv ∧ infer.start_type_id ≤ st1.next_id
    → (∃ tenv', typeSystem.type_d True tenv d (inferSound.set_ids st1.next_id st2.next_id) tenv'
    ∧ envRel.env_rel tenv' ienv'))
    ∧ (∀ ds tenv ienv st1 st2 ienv', infer.infer_ds ienv ds st1 = (ml_monadBase.M_success ienv', st2)
    ∧ envRel.env_rel tenv ienv ∧ infer.start_type_id ≤ st1.next_id
    → (∃ tenv', typeSystem.type_ds True tenv ds (inferSound.set_ids st1.next_id st2.next_id) tenv'
    ∧ envRel.env_rel tenv' ienv')) := by
  constructor
  · intro d t i s u r h
    obtain ⟨t',ht,hr,_⟩ := infer_d_sound_worker.1 i d t s u r h
    exact ⟨t',ht,hr⟩
  · intro d t i s u r h
    obtain ⟨t',ht,hr,_⟩ := infer_d_sound_worker.2 i d t s u r h
    exact ⟨t',ht,hr⟩

/- HOL4: (!d ienv st1 st2 ienv'.
    infer_d ienv d st1 = (M_success ienv', st2) ∧
    ienv_ok {} ienv ∧
    start_type_id ≤ st1.next_id
    ⇒
    type_d T (ienv_to_tenv ienv) d
      (set_ids st1.next_id st2.next_id) (ienv_to_tenv ienv')) ∧
  (!ds ienv st1 st2 ienv'.
    infer_ds ienv ds st1 = (M_success ienv', st2) ∧
    ienv_ok {} ienv ∧
    start_type_id ≤ st1.next_id
    ⇒
    type_ds T (ienv_to_tenv ienv) ds
      (set_ids st1.next_id st2.next_id) (ienv_to_tenv ienv')) -/
theorem infer_d_sound_canonical :
    (∀ d ienv st1 st2 ienv', infer.infer_d ienv d st1 = (ml_monadBase.M_success ienv', st2)
    ∧ inferProps.ienv_ok HOL.EMPTY ienv ∧ infer.start_type_id ≤ st1.next_id
    → typeSystem.type_d True (envRel.ienv_to_tenv ienv) d (inferSound.set_ids st1.next_id st2.next_id) (envRel.ienv_to_tenv ienv'))
    ∧ (∀ ds ienv st1 st2 ienv', infer.infer_ds ienv ds st1 = (ml_monadBase.M_success ienv', st2)
    ∧ inferProps.ienv_ok HOL.EMPTY ienv ∧ infer.start_type_id ≤ st1.next_id
    → typeSystem.type_ds True (envRel.ienv_to_tenv ienv) ds (inferSound.set_ids st1.next_id st2.next_id) (envRel.ienv_to_tenv ienv')) := by
  constructor
  · rintro d i s u r ⟨he, hi, hn⟩
    obtain ⟨t, ht, _, hc⟩ := infer_d_sound_worker.1 i d _ s u r ⟨he, envRel.env_rel_ienv_to_tenv _ hi, hn⟩
    simpa [hc rfl] using ht
  · rintro d i s u r ⟨he, hi, hn⟩
    obtain ⟨t, ht, _, hc⟩ := infer_d_sound_worker.2 i d _ s u r ⟨he, envRel.env_rel_ienv_to_tenv _ hi, hn⟩
    simpa [hc rfl] using ht

/- HOL4: !initial_types ds output_types.
  ienv_ok {} (FST initial_types) /\ start_type_id <= SND initial_types /\
  infertype_prog_inc initial_types ds = M_success output_types ==>
  ienv_ok {} (FST output_types) /\ SND initial_types <= SND output_types /\
  ?out_tenv.
    type_ds T (ienv_to_tenv (FST initial_types)) ds
      (set_ids (SND initial_types) (SND output_types)) out_tenv /\
    ienv_to_tenv (FST output_types) =
      extend_dec_tenv out_tenv (ienv_to_tenv (FST initial_types)) -/
theorem infertype_prog_inc_sound :
    ∀ initial_types ds output_types, inferProps.ienv_ok HOL.EMPTY (Prod.fst initial_types)
    ∧ infer.start_type_id ≤ Prod.snd initial_types
    ∧ infer.infertype_prog_inc initial_types ds = ml_monadBase.M_success output_types
    → inferProps.ienv_ok HOL.EMPTY (Prod.fst output_types) ∧ Prod.snd initial_types ≤ Prod.snd output_types
    ∧ (∃ out_tenv, typeSystem.type_ds True (envRel.ienv_to_tenv (Prod.fst initial_types)) ds (inferSound.set_ids (Prod.snd initial_types) (Prod.snd output_types)) out_tenv
    ∧ envRel.ienv_to_tenv (Prod.fst output_types) = typeSystem.extend_dec_tenv out_tenv (envRel.ienv_to_tenv (Prod.fst initial_types))) := by
  rintro ⟨ie,id⟩ ds out ⟨hi,hn,he⟩
  let st : infer.infer_st := ⟨0,HOL.FEMPTY,id⟩
  rcases h : infer.infer_ds ie ds st with ⟨r,u⟩
  change (match infer.infer_ds ie ds st with | (.M_success env, st') => ml_monadBase.M_success (infer.extend_dec_ienv env ie, st'.next_id) | (.M_failure x, _) => .M_failure x) = _ at he
  rw [h] at he
  cases r with
  | M_failure => contradiction
  | M_success added =>
    cases he
    have ha := inferProps.infer_d_check.2 _ _ _ _ _ ⟨h,hi⟩
    exact ⟨inferProps.ienv_ok_extend_dec_ienv _ _ _ ⟨ha,hi⟩,inferProps.infer_d_next_id_mono.2 _ _ _ _ _ h,_,infer_d_sound_canonical.2 _ _ _ _ _ ⟨h,hi,hn⟩,envRel.ienv_to_tenv_extend _ _⟩

/- HOL4: (!t s tvs uvar n.
  t_wfs s ∧
  check_t tvs {} t
  ⇒
  (convert_t
    (t_walkstar s
       (infer_deBruijn_subst
          (MAP (λn. Infer_Tuvar n) (COUNT_LIST tvs))
          t)) =
   deBruijn_subst 0
    (MAP (convert_t o t_walkstar s)
       (MAP (λn. Infer_Tuvar n) (COUNT_LIST tvs)))
    (convert_t t))) ∧
 (!ts s tvs uvar n.
  t_wfs s ∧
  EVERY (\t. check_t tvs {} t) ts ⇒
  (MAP (convert_t o
       t_walkstar s o
       infer_deBruijn_subst (MAP (λn. Infer_Tuvar n) (COUNT_LIST tvs)))
      ts =
   MAP (deBruijn_subst 0 (MAP (convert_t o t_walkstar s) (MAP (λn. Infer_Tuvar n) (COUNT_LIST tvs))) o
       convert_t)
      ts)) -/
theorem db_subst_infer_subst_swap2 {α β γ δ : Type} :
    (∀ t s tvs (uvar : α) (n : β), unify.t_wfs s ∧ infer.check_t tvs HOL.EMPTY t
    → envRel.convert_t (unify.t_walkstar s (infer.infer_deBruijn_subst (HOL.MAP (fun n => infer_t.Infer_Tuvar n) (HOL.COUNT_LIST tvs)) t)) = typeSystem.deBruijn_subst 0 (HOL.MAP (envRel.convert_t ∘ unify.t_walkstar s) (HOL.MAP (fun n => infer_t.Infer_Tuvar n) (HOL.COUNT_LIST tvs))) (envRel.convert_t t))
    ∧ (∀ ts s tvs (uvar : γ) (n : δ), unify.t_wfs s ∧ HOL.EVERY (fun t => infer.check_t tvs HOL.EMPTY t) ts
    → HOL.MAP (envRel.convert_t ∘ unify.t_walkstar s ∘ infer.infer_deBruijn_subst (HOL.MAP (fun n => infer_t.Infer_Tuvar n) (HOL.COUNT_LIST tvs))) ts = HOL.MAP (typeSystem.deBruijn_subst 0 (HOL.MAP (envRel.convert_t ∘ unify.t_walkstar s) (HOL.MAP (fun n => infer_t.Infer_Tuvar n) (HOL.COUNT_LIST tvs))) ∘ envRel.convert_t) ts) := by
  have point (t s k inst) (hw : unify.t_wfs s) (hc : infer.check_t k HOL.EMPTY t) := envRel.db_subst_infer_subst_swap3 (envRel.convert_t t) k s inst ⟨hw, envRel.check_convert_freevars _ _ _ hc rfl⟩
  constructor
  · rintro t s k _ _ ⟨hw,hc⟩
    simpa only [envRel.check_t_empty_unconvert_convert_id t k hc] using point t s k _ hw hc
  · rintro ts s k _ _ ⟨hw,hc⟩
    apply List.map_congr_left
    intro t ht
    have h := (Aux.EVERY_iff _ _).mp hc t ht
    simpa only [Function.comp_apply, envRel.check_t_empty_unconvert_convert_id t k h] using point t s k _ hw h

end inferSound
