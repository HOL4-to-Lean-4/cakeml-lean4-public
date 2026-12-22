import CakeML.Compiler.Inference.Proofs.EnvRel

noncomputable section
open Classical

namespace infer_eSound


open HOL ast infer_t infer inferProps envRel typeSystem typeSysProps typeSoundInvariants unify ml_monadBase «namespace»

/- HOL4: !st t1 t2 s1 n ts s2 n.
  (t_unify st.subst t1 t2 = SOME s1) ∧
  sub_completion n (st.next_uvar + 1) s1 ts s2
  ⇒
  sub_completion n st.next_uvar st.subst ((t1,t2)::ts) s2 -/
theorem sub_completion_unify {α : Type} :
    ∀ (st : infer_st) t1 t2 s1 (unused : α) ts s2 n,
    (t_unify st.subst t1 t2 = some s1) ∧
    sub_completion n (st.next_uvar + 1) s1 ts s2
    →
    sub_completion n st.next_uvar st.subst ((t1,t2)::ts) s2 := by 
  rintro st x y m _ cs s n ⟨h, hp, hd, hg⟩
  exact ⟨⟨m,h,hp⟩,fun k hk => hd k (Nat.lt_succ_of_lt hk),hg⟩

/- HOL4: !t1 t2 s1 ts s2 n s3 next_uvar.
  (t_unify s1 t1 t2 = SOME s2) ∧
  sub_completion n next_uvar s2 ts s3
  ⇒
  sub_completion n next_uvar s1 ((t1,t2)::ts) s3 -/
theorem sub_completion_unify2 :
    ∀ t1 t2 s1 ts s2 n s3 next_uvar,
    (t_unify s1 t1 t2 = some s2) ∧
    sub_completion n next_uvar s2 ts s3
    →
    sub_completion n next_uvar s1 ((t1,t2)::ts) s3 := by 
  rintro x y s cs m n r k ⟨h,hp,hd,hg⟩
  exact ⟨⟨m,h,hp⟩,hd,hg⟩

/- HOL4: !l ienv e st1 t st2 n ts2 s.
  infer_e l ienv e st1 = (M_success t, st2) ∧
  sub_completion n st2.next_uvar st2.subst ts2 s
  ⇒
  ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s -/
theorem sub_completion_infer :
    ∀ l (ienv : inf_env) e (st1 : infer_st) t (st2 : infer_st) n ts2 s,
    infer_e l ienv e st1 = (M_success t, st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    →
    ∃ ts1, sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s := by 
  rintro l env e st t st' n ls s ⟨he,hp,hd,hg⟩
  obtain ⟨cs,hcs⟩ := infer_e_constraints.1 _ _ _ _ _ _ he
  have hm := infer_e_next_uvar_mono.1 _ _ _ _ _ _ he
  exact ⟨cs,(pure_add_constraints_append _ _ _ _).2 ⟨_,hcs,hp⟩,
    fun k hk => hd k (Nat.lt_of_lt_of_le hk hm),hg⟩

/- HOL4: !s1 ts1 s2 n next_uvar s3 ts2.
  pure_add_constraints s1 ts1 s2 ∧
  sub_completion n next_uvar s2 ts2 s3
  ⇒
  sub_completion n next_uvar s1 (ts1++ts2) s3 -/
theorem sub_completion_add_constraints :
    ∀ s1 ts1 s2 n next_uvar s3 ts2,
    pure_add_constraints s1 ts1 s2 ∧
    sub_completion n next_uvar s2 ts2 s3
    →
    sub_completion n next_uvar s1 (ts1 ++ ts2) s3 := by 
  rintro a xs b n k c ys ⟨hp,hq,hd,hg⟩
  exact ⟨(pure_add_constraints_append _ _ _ _).2 ⟨b,hp,hq⟩,hd,hg⟩

/- HOL4: !m n1 n2 s1 ts s2.
  sub_completion m (n1 + n2) s1 ts s2 ⇒ sub_completion m n1 s1 ts s2 -/
theorem sub_completion_more_vars :
    ∀ m n1 n2 s1 ts s2,
    sub_completion m (n1 + n2) s1 ts s2 → sub_completion m n1 s1 ts s2 := by 
  rintro m n k a cs b ⟨hp,hd,hg⟩
  exact ⟨hp,fun v hv => hd v (Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _)),hg⟩

/- HOL4: !l cenv es st1 t st2 n ts2 s.
  infer_es l cenv es st1 = (M_success t, st2) ∧
  sub_completion n st2.next_uvar st2.subst ts2 s
  ⇒
  ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s -/
theorem sub_completion_infer_es :
    ∀ l cenv es (st1 : infer_st) t (st2 : infer_st) n ts2 s,
    infer_es l cenv es st1 = (M_success t, st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    →
    ∃ ts1, sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s := by 
  rintro l env es st t st' n ls s ⟨he,hp,hd,hg⟩
  obtain ⟨cs,hcs⟩ := infer_e_constraints.2.1 _ _ _ _ _ _ he
  have hm := infer_e_next_uvar_mono.2.1 _ _ _ _ _ _ he
  exact ⟨cs,(pure_add_constraints_append _ _ _ _).2 ⟨_,hcs,hp⟩,
    fun k hk => hd k (Nat.lt_of_lt_of_le hk hm),hg⟩

/- HOL4: (!l cenv p st t env st' tvs extra_constraints s.
    infer_p l cenv p st = (M_success (t,env), st') ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    ?ts. sub_completion tvs st.next_uvar st.subst (ts++extra_constraints) s) ∧
  (!l cenv ps st ts env st' tvs extra_constraints s.
    infer_ps l cenv ps st = (M_success (ts,env), st') ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    ?ts. sub_completion tvs st.next_uvar st.subst (ts++extra_constraints) s) -/
theorem sub_completion_infer_p :
    (∀ l cenv p (st : infer_st) t env (st' : infer_st) tvs extra_constraints s,
    infer_p l cenv p st = (M_success (t,env), st') ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    →
    ∃ ts, sub_completion tvs st.next_uvar st.subst (ts ++ extra_constraints) s) ∧
    (∀ l cenv ps (st : infer_st) ts env (st' : infer_st) tvs extra_constraints s,
    infer_ps l cenv ps st = (M_success (ts,env), st') ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    →
    ∃ ts, sub_completion tvs st.next_uvar st.subst (ts ++ extra_constraints) s) := by 
  constructor
  · rintro l env p st t e st' n cs s ⟨he,hp,hd,hg⟩
    obtain ⟨cs,hcs⟩ := infer_p_constraints.1 _ _ _ _ _ _ _ he
    have hm := infer_p_next_uvar_mono.1 _ _ _ _ _ _ _ he
    exact ⟨cs,(pure_add_constraints_append _ _ _ _).2 ⟨_,hcs,hp⟩,
      fun k hk => hd k (Nat.lt_of_lt_of_le hk hm),hg⟩
  · rintro l env p st t e st' n cs s ⟨he,hp,hd,hg⟩
    obtain ⟨cs,hcs⟩ := infer_p_constraints.2 _ _ _ _ _ _ _ he
    have hm := infer_p_next_uvar_mono.2 _ _ _ _ _ _ _ he
    exact ⟨cs,(pure_add_constraints_append _ _ _ _).2 ⟨_,hcs,hp⟩,
      fun k hk => hd k (Nat.lt_of_lt_of_le hk hm),hg⟩

/- HOL4: !l ienv pes t1 t2 st1 t st2 n ts2 s.
  infer_pes l ienv pes t1 t2 st1 = (M_success (), st2) ∧
  sub_completion n st2.next_uvar st2.subst ts2 s
  ⇒
  ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s -/
theorem sub_completion_infer_pes {α : Type} :
    ∀ l (ienv : inf_env) pes t1 t2 (st1 : infer_st) (t : α) (st2 : infer_st) n ts2 s,
    infer_pes l ienv pes t1 t2 st1 = (M_success (), st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    →
    ∃ ts1, sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s := by 
  rintro l env pes x y st _ st' n ls s ⟨he,hp,hd,hg⟩
  obtain ⟨cs,hcs⟩ := infer_e_constraints.2.2.1 _ _ _ _ _ _ _ he
  have hm := infer_e_next_uvar_mono.2.2.1 _ _ _ _ _ _ _ he
  exact ⟨cs,(pure_add_constraints_append _ _ _ _).2 ⟨_,hcs,hp⟩,
    fun k hk => hd k (Nat.lt_of_lt_of_le hk hm),hg⟩

/- HOL4: !l ienv funs st1 t st2 n ts2 s.
  infer_funs l ienv funs st1 = (M_success t, st2) ∧
  sub_completion n st2.next_uvar st2.subst ts2 s
  ⇒
  ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s -/
theorem sub_completion_infer_funs :
    ∀ l (ienv : inf_env) funs (st1 : infer_st) t (st2 : infer_st) n ts2 s,
    infer_funs l ienv funs st1 = (M_success t, st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    →
    ∃ ts1, sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s := by 
  rintro l env fs st t st' n ls s ⟨he,hp,hd,hg⟩
  obtain ⟨cs,hcs⟩ := infer_e_constraints.2.2.2 _ _ _ _ _ _ he
  have hm := infer_e_next_uvar_mono.2.2.2 _ _ _ _ _ _ he
  exact ⟨cs,(pure_add_constraints_append _ _ _ _).2 ⟨_,hcs,hp⟩,
    fun k hk => hd k (Nat.lt_of_lt_of_le hk hm),hg⟩

/- HOL4: !n uvars s1 ts s2 t1 t2.
  t_wfs s1 ∧
  (t_walkstar s1 t1 = t_walkstar s1 t2) ∧
  sub_completion n uvars s1 ts s2
  ⇒
  (t_walkstar s2 t1 = t_walkstar s2 t2) -/
theorem sub_completion_apply :
    ∀ n uvars s1 ts s2 t1 t2,
    t_wfs s1 ∧
    (t_walkstar s1 t1 = t_walkstar s1 t2) ∧
    sub_completion n uvars s1 ts s2
    →
    (t_walkstar s2 t1 = t_walkstar s2 t2) := by 
  rintro n k a cs b x y ⟨hw,he,hp⟩
  exact pure_add_constraints_append2 _ _ _ _ _ ⟨hw,hp.1,he⟩

/- HOL4: !n uvars s1 ts s2 ts1 ts2.
  t_wfs s1 ∧
  (MAP (t_walkstar s1) ts1 = MAP (t_walkstar s1) ts2) ∧
  sub_completion n uvars s1 ts s2
  ⇒
  (MAP (t_walkstar s2) ts1 = MAP (t_walkstar s2) ts2) -/
theorem sub_completion_apply_list :
    ∀ n uvars s1 ts s2 ts1 ts2,
    t_wfs s1 ∧
    (MAP (t_walkstar s1) ts1 = MAP (t_walkstar s1) ts2) ∧
    sub_completion n uvars s1 ts s2
    →
    (MAP (t_walkstar s2) ts1 = MAP (t_walkstar s2) ts2) := by 
  intro n k a cs b xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [MAP]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp [MAP]
    | cons y ys =>
      rintro ⟨hw, he, hp⟩
      obtain ⟨hh,ht⟩ := List.cons.inj he
      simp only [MAP,List.map_cons,List.cons.injEq]
      exact ⟨sub_completion_apply _ _ _ _ _ _ _ ⟨hw,hh,hp⟩, ih ys ⟨hw,ht,hp⟩⟩

/- HOL4: !tvs m s uvar s' extra_constraints.
sub_completion m (uvar + tvs) s' extra_constraints s
⇒
EVERY (λn. check_freevars m [] (convert_t (t_walkstar s (Infer_Tuvar (uvar + n))))) (COUNT_LIST tvs) -/
theorem sub_completion_check :
    ∀ tvs m s uvar s' extra_constraints,
    sub_completion m (uvar + tvs) s' extra_constraints s
    →
    EVERY (fun n => check_freevars m [] (convert_t (t_walkstar s (Infer_Tuvar (uvar + n))))) (COUNT_LIST tvs) := by 
  rintro tvs m s k s' cs ⟨_,hd,hg⟩
  rw [Aux.EVERY_iff, Aux.COUNT_LIST_eq]
  intro j hj
  apply check_t_to_check_freevars _ EMPTY
  apply hg
  apply hd
  exact Nat.add_lt_add_left (List.mem_range.mp hj) k

/- HOL4: (!l ienv p st t tenv env st' tvs extra_constraints s.
    infer_p l ienv p st = (M_success (t,env), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    type_p tvs tenv p (convert_t (t_walkstar s t)) (convert_env s env)) ∧
  (!l ienv ps st ts tenv env st' tvs extra_constraints s.
    infer_ps l ienv ps st = (M_success (ts,env), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    type_ps tvs tenv ps (MAP (convert_t o t_walkstar s) ts) (convert_env s env)) -/
theorem infer_p_sound :
    (∀ l (ienv : inf_env) p (st : infer_st) t (tenv : type_env) env (st' : infer_st) tvs extra_constraints s,
    infer_p l ienv p st = (M_success (t,env), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    →
    type_p tvs tenv p (convert_t (t_walkstar s t)) (convert_env s env)) ∧
    (∀ l (ienv : inf_env) ps (st : infer_st) ts (tenv : type_env) env (st' : infer_st) tvs extra_constraints s,
    infer_ps l ienv ps st = (M_success (ts,env), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    →
    type_ps tvs tenv ps (MAP (convert_t ∘ t_walkstar s) ts) (convert_env s env)) := by
  have both (l : loc_err_info) (ienv : inf_env) (tenv : type_env) (n : Nat) (s : fmap Nat infer_t)
      (ctor : tenv_ctor_ok tenv.c) (hc : ienv.inf_c = tenv.c) (ht : ienv.inf_t = tenv.t)
      (ab : tenv_abbrev_ok tenv.t) := by
    let P (p : pat) := ∀ st t bs st' cs, infer_p l ienv p st = (M_success (t,bs),st') →
      t_wfs st.subst → sub_completion n st'.next_uvar st'.subst cs s →
      type_p n tenv p (convert_t (t_walkstar s t)) (convert_env s bs)
    let Q (ps : List pat) := ∀ st ts bs st' cs, infer_ps l ienv ps st = (M_success (ts,bs),st') →
      t_wfs st.subst → sub_completion n st'.next_uvar st'.subst cs s →
      type_ps n tenv ps (MAP (convert_t ∘ t_walkstar s) ts) (convert_env s bs)
    have nilQ : Q [] := by
      intro st t bs st' cs h w sub
      rw [infer_ps] at h
      cases h
      exact .nil
    have consQ {p ps} (ip : P p) (iq : Q ps) : Q (p::ps) := by
      intro st ts bs st' cs h w sub
      rw [infer_p_expand.2.2.2.2.2.2.2.2.2.2.2.2.2] at h
      split at h <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h)
      rename_i t b mid hp
      split at h <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h)
      rename_i ts' bs' last hps
      cases h
      obtain ⟨extra,hc'⟩ := sub_completion_infer_p.2 _ _ _ _ _ _ _ _ _ _ ⟨hps,sub⟩
      simpa [convert_env,MAP] using type_ps.cons (ip _ _ _ _ _ hp w hc')
        (iq _ _ _ _ _ hps (infer_p_wfs.1 _ _ _ _ _ _ _ ⟨w,hp⟩) sub)
    have allP (p : pat) : P p := by
      induction p using pat.rec (motive_2 := Q) with
      | nil => exact nilQ
      | cons _ _ ip iq => exact consQ ip iq
      | Pany | Pvar =>
        intro st t bs st' cs h w sub
        first | rw [infer_p_expand.2.1] at h | rw [infer_p_expand.1] at h
        simp only [fresh_uvar] at h
        cases h
        have checked := check_t_to_check_freevars n EMPTY _ (sub.2.2 _ (sub.2.1 _ (Nat.lt_succ_self _)))
        first | exact .pany checked | exact .pvar checked
      | Plit lit =>
        intro st t bs st' cs h w sub
        cases lit <;> simp only [infer_p,st_ex_return,failwith] at h <;> cases h
        all_goals have ws := pure_add_constraints_wfs _ _ _ ⟨sub.1,w⟩
        all_goals rw [(t_walkstar_eqn1 s 0 [] _ ws).2]
        all_goals simp only [MAP,List.map_nil,convert_t,convert_env]
        all_goals first | exact .plit_int | exact .plit_char | exact .plit_str | exact .plit_word8 | exact .plit_word64
      | Pref p ih =>
        intro st t bs st' cs h w sub
        rw [infer_p_expand.2.2.2.2.2.2.2.2.2.1] at h
        split at h <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h)
        rename_i ty b mid hp
        cases h
        have ws := pure_add_constraints_wfs _ _ _ ⟨sub.1,infer_p_wfs.1 _ _ _ _ _ _ _ ⟨w,hp⟩⟩
        rw [(t_walkstar_eqn1 s 0 _ _ ws).2]
        simpa [MAP,convert_t,Tref] using type_p.pref (ih _ _ _ _ _ hp w sub)
      | Pas p x ih =>
        intro st t bs st' cs h w sub
        rw [infer_p_expand.2.2.2.2.2.2.2.2.2.2.1] at h
        split at h <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h)
        rename_i ty b mid hp
        cases h
        simpa [convert_env,MAP] using type_p.pas (x := x) (ih _ _ _ _ _ hp w sub)
      | Ptannot p ty ih =>
        intro st t bs st' cs h w sub
        rw [infer_p] at h
        change st_ex_bind _ _ st = _ at h
        rw [ml_monadBase.st_ex_bind_success] at h
        obtain ⟨⟨u,b⟩,mid,hp,h⟩ := h
        change st_ex_bind (type_name_check_subst _ _ _ _ _) _ mid = _ at h
        rw [ml_monadBase.st_ex_bind_success] at h
        obtain ⟨ty',_,hn,h⟩ := h
        obtain ⟨rfl,rfl,hf,hnames⟩ := (type_name_check_subst_success.1 _ _ _ _ _ _ _ _).1 hn
        change st_ex_bind (add_constraint _ _ _) _ _ = _ at h
        rw [ml_monadBase.st_ex_bind_success] at h
        obtain ⟨⟨⟩,last,hu,hr⟩ := h
        cases hr
        obtain ⟨_,m,unif,rfl⟩ := (add_constraint_success _ _ _ _ _ _).1 hu
        have wm := infer_p_wfs.1 _ _ _ _ _ _ _ ⟨w,hp⟩
        obtain ⟨wm',_,he⟩ := t_unify_unifier _ _ _ _ ⟨wm,unif⟩
        have hs := sub_completion_apply _ _ _ _ _ _ _ ⟨wm',he,sub⟩
        have valid := check_freevars_type_name_subst [] ty n tenv.t ⟨ab,ht ▸ hnames,hf⟩
        rw [ht,(infer_type_subst_nil n).1 _ valid,t_walkstar_no_vars _ _ _
          ⟨pure_add_constraints_wfs _ _ _ ⟨sub.1,wm'⟩,check_freevars_to_check_t _ _ () valid⟩] at hs
        have eq := (congrArg convert_t hs).trans (check_freevars_empty_convert_unconvert_id _ _ valid)
        have inner := ih _ _ _ _ _ hp w (sub_completion_unify2 _ _ _ _ _ _ _ _ ⟨unif,sub⟩)
        rw [eq] at inner ⊢
        exact .ptannot hf (ht ▸ hnames) inner
      | Pcon opt ps ih =>
        intro st t bs st' cs h w sub
        rw [infer_p_expand.2.2.2.2.2.2.2.2.1] at h
        cases opt with
        | none =>
          dsimp only at h
          split at h <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h)
          rename_i ts b mid hp
          cases h
          have ws := pure_add_constraints_wfs _ _ _ ⟨sub.1,infer_p_wfs.2 _ _ _ _ _ _ _ ⟨w,hp⟩⟩
          rw [(t_walkstar_eqn1 s 0 _ _ ws).2]
          simpa [convert_t,MAP,List.map_map,Ttup] using type_p.pcon_none (ih _ _ _ _ _ hp w sub)
        | some cn =>
          dsimp only at h
          repeat' (split at h <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h))
          rename_i names tys tc start lookup _ args b mid hp _ fresh allocated halloc len _ last add
          cases h
          rw [lookup_st_ex_success] at lookup
          obtain ⟨lookup,rfl⟩ := lookup
          obtain ⟨rfl,rfl⟩ := (n_fresh_uvar_success _ _ _ _).1 halloc
          rw [add_constraints_success] at add
          obtain ⟨length,_,next,_,adds⟩ := add
          have wm := infer_p_wfs.2 _ _ _ _ _ _ _ ⟨w,hp⟩
          have wl := pure_add_constraints_wfs _ _ _ ⟨adds,wm⟩
          have ws := pure_add_constraints_wfs _ _ _ ⟨sub.1,wl⟩
          have sc : sub_completion n (mid.next_uvar + names.length) mid.subst _ s :=
            ⟨(pure_add_constraints_append _ _ _ _).2 ⟨_,adds,sub.1⟩,by change mid.next_uvar + names.length = st'.next_uvar at next; rw [next]; exact sub.2⟩
          have sc0 := sub_completion_more_vars _ _ _ _ _ _ sc
          have inner := ih _ _ _ _ _ hp w sc0
          have eqs := pure_add_constraints_apply _ _ _ ⟨wm,adds⟩
          rw [Aux.ZIP_eq] at eqs
          have proj (xs ys : List infer_t) (len : xs.length = ys.length) :
              MAP (t_walkstar st'.subst ∘ Prod.fst) (xs.zip ys) = MAP (t_walkstar st'.subst) xs ∧
              MAP (t_walkstar st'.subst ∘ Prod.snd) (xs.zip ys) = MAP (t_walkstar st'.subst) ys := by
            constructor <;> rw [MAP,← List.map_map]
            · rw [List.map_fst_zip (by omega)]
            · rw [List.map_snd_zip (by omega)]
          obtain ⟨ex,ey⟩ := proj _ _ length
          have eqs' := sub_completion_apply_list _ _ _ _ _ _ _ ⟨wl,ex.symm.trans (eqs.trans ey),sub⟩
          rw [subst_infer_subst_swap.2 _ _ _ _ ws] at eqs'
          rw [hc] at lookup
          have argsOK := ctor cn _ lookup
          have typesEq := (congrArg (MAP convert_t) eqs').trans
            (convert_t_subst.2 _ _ _ ⟨by simp [MAP,LENGTH,Aux.COUNT_LIST_eq],argsOK⟩)
          rw [(t_walkstar_eqn1 s 0 _ _ ws).2]
          simp only [convert_t]
          apply type_p.pcon_some (tvs' := names) (ts := tys) (tn := tc)
          · have ok := sub_completion_check _ _ _ _ _ _ sc
            simpa [convert_t,MAP,List.map_map,Aux.EVERY_iff,Function.comp_def] using ok
          · simp [convert_t,MAP,LENGTH,Aux.COUNT_LIST_eq]
          · have eq := typesEq
            simp only [MAP,List.map_map,Function.comp_def] at eq ⊢ inner
            rw [← eq]
            exact inner
          · exact lookup
    have allQ (ps : List pat) : Q ps := by
      induction ps with
      | nil => exact nilQ
      | cons p ps ih => exact consQ (allP p) ih
    exact And.intro allP allQ
  constructor <;> rintro l env p st t tenv b last n cs s ⟨run,w,ctor,hc,ht,ab,sub⟩
  · exact (both l env tenv n s ctor hc ht ab).1 p _ _ _ _ _ run w sub
  · exact (both l env tenv n s ctor hc ht ab).2 p _ _ _ _ _ run w sub

/- HOL4: (!l ienv sa t st1 st2 n ts2 s.
    infer_shape l ienv sa t st1 = (M_success (), st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    ⇒
    ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s) ∧
  (!l ienv sas ts st1 st2 n ts2 s.
    infer_shapes l ienv sas ts st1 = (M_success (), st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    ⇒
    ?ts1. sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s) -/
theorem sub_completion_infer_shape :
    (∀ l (ienv : inf_env) sa t (st1 : infer_st) (st2 : infer_st) n ts2 s,
    infer_shape l ienv sa t st1 = (M_success (), st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    →
    ∃ ts1, sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s) ∧
    (∀ l (ienv : inf_env) sas ts (st1 : infer_st) (st2 : infer_st) n ts2 s,
    infer_shapes l ienv sas ts st1 = (M_success (), st2) ∧
    sub_completion n st2.next_uvar st2.subst ts2 s
    →
    ∃ ts1, sub_completion n st1.next_uvar st1.subst (ts1 ++ ts2) s) := by 
  constructor
  · rintro l env sa t st st' n cs s ⟨he,hp,hd,hg⟩
    obtain ⟨cs,hcs⟩ := infer_shape_constraints.1 _ _ _ _ _ _ he
    have hm := infer_shape_next_uvar_mono.1 _ _ _ _ _ _ he
    exact ⟨cs,(pure_add_constraints_append _ _ _ _).2 ⟨_,hcs,hp⟩,
      fun k hk => hd k (Nat.lt_of_lt_of_le hk hm),hg⟩
  · rintro l env sa t st st' n cs s ⟨he,hp,hd,hg⟩
    obtain ⟨cs,hcs⟩ := infer_shape_constraints.2 _ _ _ _ _ _ he
    have hm := infer_shape_next_uvar_mono.2 _ _ _ _ _ _ he
    exact ⟨cs,(pure_add_constraints_append _ _ _ _).2 ⟨_,hcs,hp⟩,
      fun k hk => hd k (Nat.lt_of_lt_of_le hk hm),hg⟩

/- HOL4: (!l ienv sa t st st' tenv tvs extra_constraints s.
    infer_shape l ienv sa t st = (M_success (), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    type_shape tvs tenv sa (convert_t (t_walkstar s t))) ∧
  (!l ienv sas ts st st' tenv tvs extra_constraints s.
    infer_shapes l ienv sas ts st = (M_success (), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    ⇒
    type_shapes tvs tenv sas (MAP (convert_t o t_walkstar s) ts)) -/
theorem infer_shape_sound :
    (∀ l (ienv : inf_env) sa t (st : infer_st) (st' : infer_st) (tenv : type_env) tvs extra_constraints s,
    infer_shape l ienv sa t st = (M_success (), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    →
    type_shape tvs tenv sa (convert_t (t_walkstar s t))) ∧
    (∀ l (ienv : inf_env) sas ts (st : infer_st) (st' : infer_st) (tenv : type_env) tvs extra_constraints s,
    infer_shapes l ienv sas ts st = (M_success (), st') ∧
    t_wfs st.subst ∧
    tenv_ctor_ok tenv.c ∧
    ienv.inf_c = tenv.c ∧
    ienv.inf_t = tenv.t ∧
    tenv_abbrev_ok tenv.t ∧
    sub_completion tvs st'.next_uvar st'.subst extra_constraints s
    →
    type_shapes tvs tenv sas (MAP (convert_t ∘ t_walkstar s) ts)) := by 
  have both (l : loc_err_info) (env : inf_env) (tenv : type_env) (n : Nat) (s : fmap Nat infer_t)
      (hctor : tenv_ctor_ok tenv.c) (hc : env.inf_c = tenv.c) (ht : env.inf_t = tenv.t) (ha : tenv_abbrev_ok tenv.t) :
      (∀ sa t st st' cs, infer_shape l env sa t st = (M_success (),st') → t_wfs st.subst →
        sub_completion n st'.next_uvar st'.subst cs s → type_shape n tenv sa (convert_t (t_walkstar s t))) ∧
      (∀ sas ts st st' cs, infer_shapes l env sas ts st = (M_success (),st') → t_wfs st.subst →
        sub_completion n st'.next_uvar st'.subst cs s → type_shapes n tenv sas (MAP (convert_t ∘ t_walkstar s) ts)) := by
    let P (sa : shape_assert) := ∀ t st st' cs, infer_shape l env sa t st = (M_success (),st') →
      t_wfs st.subst → sub_completion n st'.next_uvar st'.subst cs s → type_shape n tenv sa (convert_t (t_walkstar s t))
    let Q (sas : List shape_assert) := ∀ ts st st' cs, infer_shapes l env sas ts st = (M_success (),st') →
      t_wfs st.subst → sub_completion n st'.next_uvar st'.subst cs s → type_shapes n tenv sas (MAP (convert_t ∘ t_walkstar s) ts)
    have add {t u st st' cs} (h : add_constraint l t u st = (M_success (),st')) (w : t_wfs st.subst)
        (hsub : sub_completion n st'.next_uvar st'.subst cs s) :
        t_wfs st'.subst ∧ t_wfs s ∧ t_walkstar s t = t_walkstar s u ∧
        sub_completion n st.next_uvar st.subst ((t,u)::cs) s := by
      obtain ⟨_,m,hu,rfl⟩ := (add_constraint_success _ _ _ _ _ _).1 h
      obtain ⟨wm,_,eq⟩ := t_unify_unifier _ _ _ _ ⟨w,hu⟩
      exact ⟨wm,pure_add_constraints_wfs _ _ _ ⟨hsub.1,wm⟩,sub_completion_apply _ _ _ _ _ _ _ ⟨wm,eq,hsub⟩,
        ⟨m,hu,hsub.1⟩,hsub.2⟩
    have nilQ : Q [] := by
      intro ts st st' cs h _ _
      cases ts with
      | nil => exact True.intro
      | cons => simp [infer_shapes,failwith] at h
    have consQ {sa sas} (hp : P sa) (hq : Q sas) : Q (sa::sas) := by
      intro ts st st' cs h w sub
      cases ts with
      | nil => simp [infer_shapes,failwith] at h
      | cons t ts =>
        rw [infer_shapes,st_ex_ignore_bind_success] at h
        obtain ⟨⟨⟩,m,h1,h2⟩ := h
        obtain ⟨extra,sub1⟩ := sub_completion_infer_shape.2 _ _ _ _ _ _ _ _ _ ⟨h2,sub⟩
        rw [show MAP (convert_t ∘ t_walkstar s) (t::ts) = _ :: MAP _ ts from rfl,type_shapes]
        exact ⟨hp _ _ _ _ h1 w sub1,hq _ _ _ _ h2 (infer_shape_wfs.1 _ _ _ _ _ _ ⟨h1,w⟩) sub⟩
    have allP (sa : shape_assert) : P sa := by
      induction sa using shape_assert.rec (motive_2 := Q) with
      | AnyA => intro t st st' cs h w sub; exact True.intro
      | PrimA ty =>
        intro t st st' cs h w sub
        rw [infer_shape_expand.2.1] at h
        obtain ⟨_,ws,he,_⟩ := add h w sub
        rw [type_shape,he,(t_walkstar_eqn1 _ 0 _ _ ws).2,t_of_t_num_of]
        simp [convert_t,MAP]
      | ConsA cn =>
        intro t st st' cs h w sub
        rw [infer_shape_expand.2.2.1] at h
        split at h <;> try (simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h)
        rename_i t' bindings m hm
        obtain ⟨_,_,he,sub1⟩ := add h (infer_p_wfs.1 _ _ _ _ _ _ _ ⟨w,hm⟩) sub
        rw [type_shape,he]
        exact ⟨_,_,infer_p_sound.1 _ _ _ _ _ _ _ _ _ _ _ ⟨hm,w,hctor,hc,ht,ha,sub1⟩⟩
      | TupleA sas ih =>
        intro t st st' cs h w sub
        rw [infer_shape_expand.2.2.2.1] at h
        split at h <;> try (simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h)
        rename_i ts st1 hf
        split at h <;> try (simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h)
        rename_i st2 hh
        obtain ⟨_,eq⟩ := (n_fresh_uvar_success _ _ _ _).1 hf
        obtain ⟨c,sub2⟩ := sub_completion_infer_shape.2 _ _ _ _ _ _ _ _ _ ⟨h,sub⟩
        obtain ⟨w2,ws,he,_⟩ := add hh (by simpa [eq] using w) sub2
        rw [type_shape,he,(t_walkstar_eqn1 _ 0 _ _ ws).2]
        refine ⟨_,?_,ih _ _ _ _ h w2 sub⟩
        simp [convert_t,Ttup,MAP,List.map_map]
      | ListA sa ih =>
        intro t st st' cs h w sub
        rw [infer_shape_expand.2.2.2.2.1] at h
        simp only [fresh_uvar] at h
        split at h <;> try (simp only [Prod.mk.injEq,reduceCtorEq,false_and] at h)
        rename_i st2 hh
        obtain ⟨c,sub2⟩ := sub_completion_infer_shape.1 _ _ _ _ _ _ _ _ _ ⟨h,sub⟩
        obtain ⟨w2,ws,he,_⟩ := add hh w sub2
        rw [type_shape,he,(t_walkstar_eqn1 _ 0 _ _ ws).2]
        refine ⟨_,?_,ih _ _ _ _ h w2 sub⟩
        simp [convert_t,Tlist,MAP]
      | nil => exact nilQ
      | cons _ _ ip iq => exact consQ ip iq
    have allQ (sas : List shape_assert) : Q sas := by
      induction sas with
      | nil => exact nilQ
      | cons sa sas ih => exact consQ (allP sa) ih
    exact And.intro allP allQ
  constructor
  · rintro l env sa t st st' tenv n cs s ⟨h,w,hc,he,ht,ha,hs⟩
    exact (both l env tenv n s hc he ht ha).1 sa _ _ _ _ h w hs
  · rintro l env sas ts st st' tenv n cs s ⟨h,w,hc,he,ht,ha,hs⟩
    exact (both l env tenv n s hc he ht ha).2 sas _ _ _ _ h w hs

/- HOL4: !funs funs_ts s st.
  (MAP (λn. convert_t (t_walkstar s (Infer_Tuvar (st.next_uvar + n)))) (COUNT_LIST (LENGTH funs)) =
   MAP (\t. convert_t (t_walkstar s t)) funs_ts)
  ⇒
  (MAP2 (λ(f,x,e) t. (f,t)) funs (MAP (λn. convert_t (t_walkstar s (Infer_Tuvar (st.next_uvar + n)))) (COUNT_LIST (LENGTH funs))) =
   MAP2 (λ(x,y,z) t. (x,convert_t (t_walkstar s t))) funs funs_ts) -/
theorem letrec_lemma {α β γ : Type} :
    ∀ (funs : List (α × β × γ)) funs_ts s (st : infer_st),
    (MAP (fun n => convert_t (t_walkstar s (Infer_Tuvar (st.next_uvar + n)))) (COUNT_LIST (LENGTH funs)) =
    MAP (fun t => convert_t (t_walkstar s t)) funs_ts)
    →
    (MAP2 (fun (f,x,e) t => (f,t)) funs (MAP (fun n => convert_t (t_walkstar s (Infer_Tuvar (st.next_uvar + n)))) (COUNT_LIST (LENGTH funs))) =
    MAP2 (fun (x,y,z) t => (x,convert_t (t_walkstar s t))) funs funs_ts) := by 
  intro fs ts s st he
  rw [he]
  clear he
  induction fs generalizing ts with
  | nil => rfl
  | cons x xs ih => cases ts <;> simp [MAP2, MAP, ih]

/- HOL4: !funs ts.
  (LENGTH funs = LENGTH ts)
  ⇒
  (MAP (λx. FST ((λ((x',y,z),t). (x',convert_t (t_walkstar s t))) x)) (ZIP (funs,ts))
   =
   MAP FST funs) -/
theorem map_zip_lem {α β γ : Type} (s : fmap Nat infer_t) :
    ∀ (funs : List (α × β × γ)) ts, LENGTH funs = LENGTH ts →
    MAP (fun x => Prod.fst ((fun ((x',_,_),t) => (x',convert_t (t_walkstar s t))) x)) (ZIP (funs,ts)) = MAP Prod.fst funs := by 
  intro fs
  induction fs with
  | nil => intro ts he; cases ts <;> simp_all [LENGTH, ZIP]
  | cons p fs ih =>
    intro ts he
    cases ts with
    | nil => simp [LENGTH] at he
    | cons t ts =>
      rcases p with ⟨a,b,c⟩
      simpa [ZIP, MAP] using congrArg (List.cons a) (ih ts (Nat.succ.inj he))

/- HOL4: (word_tc wz = Tword8_num ⇔ wz = W8) ∧
  (word_tc wz = Tword64_num ⇔ wz = W64) -/
theorem word_tc_cases :
    (word_tc wz = Tword8_num ↔ wz = W8) ∧
    (word_tc wz = Tword64_num ↔ wz = W64) := by cases wz <;> decide

/- HOL4: sub_completion (num_tvs tenv) st.next_uvar st.subst extra_constraints s ∧
 constrain_op l op ts st' = (M_success t,st)
 ⇒
 ∃c. sub_completion (num_tvs tenv) st'.next_uvar st'.subst c s -/
theorem constrain_op_sub_completion (st st' : infer_st) (op : ast.op) (t : infer_t) :
    sub_completion (num_tvs tenv) st.next_uvar st.subst extra_constraints s ∧
    constrain_op l op ts st' = (M_success t,st)
    →
    ∃ c, sub_completion (num_tvs tenv) st'.next_uvar st'.subst c s := by 
  rintro ⟨hc,he⟩
  let P {a : Type} (act : M infer_st a (Option ast.locs × mlstring.mlstring)) :=
    ∀ s₁ s₂ x cs, act s₁ = (M_success x,s₂) → sub_completion (num_tvs tenv) s₂.next_uvar s₂.subst cs s →
      ∃ c, sub_completion (num_tvs tenv) s₁.next_uvar s₁.subst c s
  have bindP {a b : Type} {f : M infer_st a (Option ast.locs × mlstring.mlstring)}
      {g : a → M infer_st b (Option ast.locs × mlstring.mlstring)} (hf : P f) (hg : ∀ x,P (g x)) :
      P (st_ex_bind f g) := by
    intro s₁ s₂ x cs h hs
    rw [ml_monadBase.st_ex_bind_success] at h
    obtain ⟨v,m,hf',hg'⟩ := h
    obtain ⟨c,hm⟩ := hg v _ _ _ _ hg' hs
    exact hf _ _ _ _ hf' hm
  have retP {a : Type} (x : a) : P (st_ex_return x) := by
    intro s₁ s₂ v cs h hs; cases h; exact ⟨_,hs⟩
  have failP {a : Type} (msg : mlstring.mlstring) : P (failwith (β := a) l msg) := by
    intro _ _ _ _ h; cases h
  have freshP : P fresh_uvar := by
    intro s₁ s₂ v cs h; cases h
    exact fun ⟨hp,hd,hg⟩ => ⟨cs,hp,fun k hk => hd k (Nat.lt_succ_of_lt hk),hg⟩
  have addP (a b) : P (add_constraint l a b) := by
    rintro s₁ s₂ v cs h
    obtain ⟨_,m,hu,rfl⟩ := (add_constraint_success _ _ _ _ _ _).1 h
    exact fun ⟨hp,hd,hg⟩ => ⟨(a,b)::cs,⟨m,hu,hp⟩,hd,hg⟩
  have addsP (a b) : P (add_constraints l a b) := by
    rintro s₁ s₂ v cs h ⟨hp,hd,hg⟩
    rw [add_constraints_success] at h
    obtain ⟨_,_,hn,_,hx⟩ := h
    exact ⟨ZIP (a,b) ++ cs,(pure_add_constraints_append _ _ _ _).2 ⟨_,hx,hp⟩,hn ▸ hd,hg⟩
  have ok : P (constrain_op l op ts) := by
    unfold constrain_op
    generalize hop : op_simple_constraints op = descr
    obtain ⟨flag,args,ret⟩ := descr
    dsimp only
    split
    · split
      · exact failP _
      · exact bindP (addsP _ _) (fun _ => retP _)
    · split <;>
        repeat first | exact retP _ | exact failP _ | exact freshP | exact addP _ _ | apply bindP | intro x
  exact ok st' st t extra_constraints he hc

/- HOL4: t_wfs st.subst ∧
 sub_completion (num_tvs tenv) st'.next_uvar st'.subst c s ∧
 constrain_op l op ts st = (M_success t,st')
 ⇒
 type_op op (MAP (convert_t o t_walkstar s) ts) (convert_t (t_walkstar s t)) -/
theorem constrain_op_sound (st st' : infer_st) (op : ast.op) (t : infer_t) :
    t_wfs st.subst ∧
    sub_completion (num_tvs tenv) st'.next_uvar st'.subst c s ∧
    constrain_op l op ts st = (M_success t,st')
    →
    type_op op (MAP (convert_t ∘ t_walkstar s) ts) (convert_t (t_walkstar s t)) := by 
  rintro ⟨hw,sub,run⟩
  have consC {s₁ s₂ : fmap Nat infer_t} {cs x y} (p : pure_add_constraints s₂ cs s)
      (u : t_unify s₁ x y = some s₂) : pure_add_constraints s₁ ((x,y)::cs) s := ⟨_,u,p⟩
  obtain arith | others := (constrain_op_success _ _ _ _ _ _).1 run
  · obtain ⟨a,ty,rfl,h⟩ := arith
    cases ha : supported_arith a ty with
    | none => simp [ha,failwith] at h
    | some arity =>
      let u := Infer_Tapp [] (t_num_of ty)
      rw [ha] at h
      dsimp only at h
      simp only [if_true] at h
      split at h
      · cases h
      · rw [ml_monadBase.st_ex_bind_success] at h
        obtain ⟨⟨⟩,m,hadd,hr⟩ := h
        cases hr
        rw [add_constraints_success] at hadd
        obtain ⟨hlen,_,_,_,hp⟩ := hadd
        have wm := pure_add_constraints_wfs _ _ _ ⟨hp,hw⟩
        have ws := pure_add_constraints_wfs _ _ _ ⟨sub.1,wm⟩
        have eqs := pure_add_constraints_apply _ _ _ ⟨hw,hp⟩
        rw [Aux.ZIP_eq] at eqs
        have len : ts.length = (REPLICATE arity u).length := hlen
        have eq' := congrArg (List.map (t_walkstar st'.subst)) (List.map_fst_zip (l₁ := ts) (l₂ := REPLICATE arity u) (by omega))
        have eq'' := congrArg (List.map (t_walkstar st'.subst)) (List.map_snd_zip (l₁ := ts) (l₂ := REPLICATE arity u) (by omega))
        simp only [List.map_map] at eq' eq''
        have eqm : MAP (t_walkstar st'.subst) ts = MAP (t_walkstar st'.subst) (REPLICATE arity u) :=
          eq'.symm.trans (eqs.trans eq'')
        have es := sub_completion_apply_list _ _ _ _ _ _ _ ⟨wm,eqm,sub⟩
        have conv := congrArg (List.map convert_t) es
        simp [u,MAP,Aux.REPLICATE_eq,List.map_map,(t_walkstar_eqn1 s 0 [] _ ws).2,convert_t] at conv
        simp only [type_op,MAP,List.map_map] 
        rw [conv]
        simp [Aux.EVERY_iff, t_of_t_num_of,ha,Aux.REPLICATE_eq,LENGTH,u,(t_walkstar_eqn1 s 0 [] _ ws).2,convert_t]
  · clear run
    rcases others with ⟨_, _, _, _, rfl, hs, rfl, h1, rfl, rfl⟩
      | ⟨_, _, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, _, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, _, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, rfl, hs, rfl, h1, h2, rfl, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, hf, h1, rfl⟩
      | ⟨_, _, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, rfl, rfl, rfl, rfl⟩
      | ⟨_, _, _, rfl, rfl, hf, h1, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, h1, h2, rfl, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, h1, h2, rfl, rfl⟩
      | ⟨_, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, rfl, rfl, h1, h2, h3, h4, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, rfl, rfl, h1, h2, h3, h4, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, rfl, rfl, h1, h2, h3, rfl, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, h1, h2, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, rfl, rfl, h1, h2, h3, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, rfl, rfl, h1, h2, h3, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, h1, h2, h3, h4, h5, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, rfl, rfl, h1, h2, h3, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, h1, h2, h3, h4, h5, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, rfl, rfl, hf, h1, h2, h3, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, hf, h1, h2, h3, h4, h5, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, rfl, rfl, hf, h1, h2, h3, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, hf, h1, h2, h3, h4, h5, rfl, rfl⟩
      | ⟨_, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, h1, h2, rfl, rfl⟩
      | ⟨_, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, rfl, rfl, h1, h2, h3, h4, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, _, _, rfl, rfl, h1, h2, h3, h4, rfl, rfl⟩
      | ⟨_, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, hf, h1, rfl, rfl⟩
      | ⟨_, _, _, _, _, rfl, rfl, hf, h1, h2, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, hf, h1, rfl, rfl⟩
      | ⟨_, _, _, rfl, rfl, h1, rfl, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, hf, h1, rfl, rfl⟩
      | ⟨_, _, _, _, _, rfl, rfl, hf, h1, h2, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, hf, h1, rfl, rfl⟩
      | ⟨_, _, _, _, _, rfl, rfl, h1, h2, rfl, rfl⟩
      | ⟨_, _, _, _, _, _, rfl, rfl, hf, h1, h2, rfl, rfl⟩
      | ⟨_, _, _, _, rfl, rfl, h1, h2, rfl, rfl⟩
      | ⟨_, _, _, _, _, rfl, rfl, h1, h2, rfl, rfl⟩
    all_goals
      try (simp only [fresh_uvar,Prod.mk.injEq,exc.M_success.injEq] at hf; obtain ⟨_,rfl⟩ := hf)
      first
      | have p := consC (consC (consC (consC (consC (sub.1) h5) h4) h3) h2) h1
      | have p := consC (consC (consC (consC (sub.1) h4) h3) h2) h1
      | have p := consC (consC (consC (sub.1) h3) h2) h1
      | have p := consC (consC (sub.1) h2) h1
      | have p := consC (sub.1) h1
      | have p := sub.1
      have ws := pure_add_constraints_wfs _ _ _ ⟨p,hw⟩
      have app (xs : List infer_t) (tc : Nat) := (t_walkstar_eqn1 s 0 xs tc ws).2
      have eqs := pure_add_constraints_apply _ _ _ ⟨hw,p⟩
      simp only [MAP,List.map_cons,Function.comp_apply,List.cons.injEq,Prod.fst,Prod.snd] at eqs
      repeat' obtain ⟨_,eqs⟩ := eqs
      simp [MAP,Function.comp_def, *, app, convert_t, type_op,t_of_t_num_of,
        Tbool,Tint,Tword8,Tword8array,Tstring,Tchar,Ttup,Tarray,Tvector,Tlist,Tref,Tfn]

/- HOL4: !ts t s.
    t_wfs s ⇒
    t_walkstar s (infer_deBruijn_subst (MAP (t_walkstar s) ts) t)
    =
    t_walkstar s (infer_deBruijn_subst ts t) -/
theorem infer_deBruijn_subst_walkstar :
    ∀ ts t s,
    t_wfs s →
    t_walkstar s (infer_deBruijn_subst (MAP (t_walkstar s) ts) t)
    =
    t_walkstar s (infer_deBruijn_subst ts t) := by 
  intro ts t s hw
  rw [t_walkstar_db_subst _ _ _ hw, t_walkstar_db_subst ts t s hw]
  simp [MAP, LENGTH, List.map_map, Function.comp_def, t_walkstar_idempotent s hw]

end infer_eSound

namespace Aux.M3PartD
open HOL ast infer_t infer inferProps envRel typeSystem typeSysProps typeSoundInvariants unify ml_monadBase «namespace» infer_eSound
variable {t : infer_t}

abbrev SoundPost (n : Nat) (s : fmap Nat infer_t) (st : infer_st) :=
  ∃ cs, sub_completion n st.next_uvar st.subst cs s

structure InferStep (a b : infer_st) : Prop where
  mono : a.next_uvar ≤ b.next_uvar
  adds : ∃ cs, pure_add_constraints a.subst cs b.subst

theorem step_back (h : InferStep a b) (hp : SoundPost n s b) : SoundPost n s a := by
  obtain ⟨xs,hx⟩ := h.adds
  obtain ⟨ys,hy,dom,g⟩ := hp
  exact ⟨xs++ys,(pure_add_constraints_append _ _ _ _).mpr ⟨_,hx,hy⟩,
    fun k hk => dom k (Nat.lt_of_lt_of_le hk h.mono),g⟩

theorem step_wf (h : InferStep a b) (hw : t_wfs a.subst) : t_wfs b.subst := by
  obtain ⟨_,hc⟩ := h.adds
  exact pure_add_constraints_wfs _ _ _ ⟨hc,hw⟩

theorem step_env (h : InferStep a b) (ok : ienv_ok (count a.next_uvar) env) : ienv_ok (count b.next_uvar) env :=
  ⟨check_env_more _ _ ok.1 _ h.mono,ok.2⟩

theorem post_wf (hw : t_wfs st.subst) (hp : SoundPost n s st) : t_wfs s := by
  obtain ⟨_,hc,_⟩ := hp; exact pure_add_constraints_wfs _ _ _ ⟨hc,hw⟩

theorem step_expr (h : infer_e l env e a = (M_success t,b)) : InferStep a b :=
  ⟨infer_e_next_uvar_mono.1 _ _ _ _ _ _ h,infer_e_constraints.1 _ _ _ _ _ _ h⟩

theorem step_exprs (h : infer_es l env es a = (M_success ts,b)) : InferStep a b :=
  ⟨infer_e_next_uvar_mono.2.1 _ _ _ _ _ _ h,infer_e_constraints.2.1 _ _ _ _ _ _ h⟩

theorem step_branches (h : infer_pes l env ps x y a = (M_success (),b)) : InferStep a b :=
  ⟨infer_e_next_uvar_mono.2.2.1 _ _ _ _ _ _ _ h,infer_e_constraints.2.2.1 _ _ _ _ _ _ _ h⟩

theorem step_funs (h : infer_funs l env fs a = (M_success ts,b)) : InferStep a b :=
  ⟨infer_e_next_uvar_mono.2.2.2 _ _ _ _ _ _ h,infer_e_constraints.2.2.2 _ _ _ _ _ _ h⟩

theorem step_pat (h : infer_p l env p a = (M_success (t,bs),b)) : InferStep a b :=
  ⟨infer_p_next_uvar_mono.1 _ _ _ _ _ _ _ h,infer_p_constraints.1 _ _ _ _ _ _ _ h⟩

theorem step_fresh (h : @fresh_uvar Diagnostic a = (M_success u,b)) : InferStep a b := by
  cases h
  exact ⟨Nat.le_succ _,[],rfl⟩

theorem step_unify (h : add_constraint l x y a = (M_success (),b)) : InferStep a b := by
  obtain ⟨_,m,hm,rfl⟩ := (add_constraint_success _ _ _ _ _ _).mp h
  exact ⟨Nat.le_refl _,[(x,y)],m,hm,rfl⟩

theorem post_unify (h : add_constraint l x y a = (M_success (),b)) (hw : t_wfs a.subst)
    (hp : SoundPost n s b) : convert_t (t_walkstar s x) = convert_t (t_walkstar s y) := by
  obtain ⟨_,m,hm,rfl⟩ := (add_constraint_success _ _ _ _ _ _).mp h
  obtain ⟨cs,hc⟩ := hp
  obtain ⟨w,_,he⟩ := t_unify_unifier _ _ _ _ ⟨hw,hm⟩
  exact congrArg convert_t (sub_completion_apply _ _ _ _ _ _ _ ⟨w,he,hc⟩)

theorem post_check (hw : t_wfs st.subst) (hp : SoundPost n s st) (ht : check_t 0 (count st.next_uvar) t) :
    check_freevars n [] (convert_t (t_walkstar s t)) := by
  obtain ⟨cs,hc⟩ := hp
  have h := check_t_more5.1 _ _ _ (check_t_more2.1 _ _ _ ht n) _ hc.2.1
  exact check_t_to_check_freevars _ EMPTY _ (check_t_walkstar.1 _ _ _ ⟨post_wf hw ⟨_,hc⟩,by simpa using h,hc.2.2⟩)

theorem bind_sound {st : infer_st} (ok : ienv_ok (count st.next_uvar) env) (hw : t_wfs st.subst)
    (post : SoundPost (num_tvs ev) s st) (ht : check_t 0 (count st.next_uvar) t)
    (rel : env_rel_sound s env tenv ev) (x : varN) :
    ienv_ok (count st.next_uvar) {env with inf_v := nsBind x (0,t) env.inf_v} ∧
    env_rel_sound s {env with inf_v := nsBind x (0,t) env.inf_v} tenv (.Bind_name x 0 (convert_t (t_walkstar s t)) ev) := by
  obtain ⟨cs,hc⟩ := post
  refine ⟨⟨namespaceProps.nsAll_nsBind _ _ _ _ ⟨ht,ok.1⟩,ok.2⟩,env_rel_sound_extend0 _ _ _ _ _ _
    ⟨rel,post_wf hw ⟨_,hc⟩,?_,hc.2.2⟩⟩
  simpa using check_t_more5.1 _ _ _ (check_t_more2.1 _ _ _ ht (num_tvs ev)) _ hc.2.1

abbrev SoundExpr (e : exp) := ∀ {l env a t b tenv ev s},
  infer_e l env e a = (M_success t,b) → ienv_ok (count a.next_uvar) env → env_rel_sound s env tenv ev →
  t_wfs a.subst → SoundPost (num_tvs ev) s b → type_e tenv ev e (convert_t (t_walkstar s t))
abbrev SoundExprs (es : List exp) := ∀ {l env a ts b tenv ev s},
  infer_es l env es a = (M_success ts,b) → ienv_ok (count a.next_uvar) env → env_rel_sound s env tenv ev →
  t_wfs a.subst → SoundPost (num_tvs ev) s b → type_es tenv ev es (MAP (convert_t ∘ t_walkstar s) ts)
abbrev SoundBranches (ps : List (pat × exp)) := ∀ {l env x y a b tenv ev s},
  infer_pes l env ps x y a = (M_success (),b) → ienv_ok (count a.next_uvar) env → env_rel_sound s env tenv ev →
  t_wfs a.subst → SoundPost (num_tvs ev) s b → type_pes (num_tvs ev) 0 tenv ev ps
    (convert_t (t_walkstar s x)) (convert_t (t_walkstar s y))
abbrev SoundFuns (fs : List (varN × varN × exp)) := ∀ {l env a ts b tenv ev s},
  infer_funs l env fs a = (M_success ts,b) → ienv_ok (count a.next_uvar) env → env_rel_sound s env tenv ev →
  t_wfs a.subst → SoundPost (num_tvs ev) s b → ALL_DISTINCT (MAP Prod.fst fs) →
  type_funs tenv ev fs (MAP2 (fun (x,_,_) t => (x,convert_t (t_walkstar s t))) fs ts)

theorem sound_log {op : lop} (h1 : SoundExpr e1) (h2 : SoundExpr e2) : SoundExpr (.Log op e1 e2) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ u m1 r1 _ v m2 r2 _ m3 ru _ m4 rv
  cases run
  have w1 := step_wf (step_expr r1) hw
  have w2 := step_wf (step_expr r2) w1
  have w3 := step_wf (step_unify ru) w2
  have p3 := step_back (step_unify rv) post
  have p2 := step_back (step_unify ru) p3
  have a1 := h1 r1 ok rel hw (step_back (step_expr r2) p2)
  have a2 := h2 r2 (step_env (step_expr r1) ok) rel w1 p2
  rw [post_unify ru w2 p3] at a1
  rw [post_unify rv w3 post] at a2
  have ws := post_wf (step_wf (step_unify rv) w3) post
  simp only [(t_walkstar_eqn1 s 0 [] Tbool_num ws).2,convert_t,MAP,List.map_nil] at a1 a2 ⊢
  exact .log a1 a2

theorem sound_ite (h1 : SoundExpr e1) (h2 : SoundExpr e2) (h3 : SoundExpr e3) : SoundExpr (.If e1 e2 e3) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ u m1 r1 _ m2 ru _ v m3 r2 _ z m4 r3 _ m5 rv
  cases run
  have w1 := step_wf (step_expr r1) hw
  have w2 := step_wf (step_unify ru) w1
  have w3 := step_wf (step_expr r2) w2
  have w4 := step_wf (step_expr r3) w3
  have p4 := step_back (step_unify rv) post
  have p3 := step_back (step_expr r3) p4
  have p2 := step_back (step_expr r2) p3
  have o2 := step_env (step_unify ru) (step_env (step_expr r1) ok)
  have a1 := h1 r1 ok rel hw (step_back (step_unify ru) p2)
  rw [post_unify ru w1 p2,(t_walkstar_eqn1 s 0 [] _ (post_wf w2 p2)).2] at a1
  exact .if (by simpa [Tbool,convert_t,MAP] using a1) (h2 r2 o2 rel w2 p3) ((post_unify rv w4 post).symm ▸ h3 r3 (step_env (step_expr r2) o2) rel w3 p4)

theorem sound_raise (ih : SoundExpr e) : SoundExpr (.Raise e) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ u m1 r1 _ m2 ru _ v m3 fresh
  cases run
  cases fresh
  have w1 := step_wf (step_expr r1) hw
  have w2 := step_wf (step_unify ru) w1
  have p2 := step_back (step_fresh (Diagnostic := Unit) (a := m2) rfl) post
  have h := ih r1 ok rel hw (step_back (step_unify ru) p2)
  rw [post_unify ru w1 p2,(t_walkstar_eqn1 s 0 [] _ (post_wf w2 p2)).2] at h
  obtain ⟨_,_,dom,g⟩ := post
  exact .raise (check_t_to_check_freevars _ EMPTY _ (g _ (dom _ (Nat.lt_succ_self _)))) (by simpa [Texn,convert_t,MAP] using h)

theorem sound_fun (ih : SoundExpr e) (x : varN) : SoundExpr (.Fun x e) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ u m1 fresh _ v m2 body
  cases run
  cases fresh
  have p1 := step_back (step_expr body) post
  have o1 := step_env (step_fresh (Diagnostic := Unit) (a := a) rfl) ok
  have ht : check_t 0 (count (a.next_uvar+1)) (Infer_Tuvar a.next_uvar) := by simpa [check_t,count]
  obtain ⟨oe,re⟩ := bind_sound o1 hw p1 ht rel x
  have inner := ih body oe re hw post
  rw [(t_walkstar_eqn1 s 0 _ _ (post_wf (st := {a with next_uvar := a.next_uvar+1}) hw p1)).2]
  simpa [convert_t,MAP,Tfn] using type_e.fn (post_check (st := {a with next_uvar := a.next_uvar+1}) hw p1 ht) inner

theorem sound_app (ih : SoundExprs es) (op : ast.op) : SoundExpr (.App op es) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ ts mid ls _ ty last prim
  cases run
  obtain ⟨cs,hc⟩ := post
  have wm := step_wf (step_exprs ls) hw
  have ps := constrain_op_sub_completion (tenv := ev) _ _ _ _ ⟨hc,prim⟩
  apply type_e.app (ih ls ok rel hw ps) (constrain_op_sound _ _ _ _ ⟨wm,hc,prim⟩)
  exact post_check (constrain_op_wfs _ () _ _ _ _ _ ⟨prim,wm⟩) ⟨_,hc⟩
    (constrain_op_check_t _ () _ _ _ _ _ ⟨prim,infer_e_check_t.2.1 _ _ _ _ _ _ ⟨ls,ok.1⟩⟩)

theorem sound_tuple (ih : SoundExprs es) : SoundExpr (.Con none es) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.1] at run
  dsimp only at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i ts mid ls
  cases run
  rw [(t_walkstar_eqn1 s 0 _ _ (post_wf (step_wf (step_exprs ls) hw) post)).2]
  simpa [MAP,convert_t,Ttup,List.map_map] using type_e.con_none (ih ls ok rel hw post)

theorem sound_annot (ih : SoundExpr e) (ty : ast_t) : SoundExpr (.Tannot e ty) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e] at run
  change st_ex_bind _ _ a = _ at run
  obtain ⟨u,m1,body,rest⟩ := (ml_monadBase.st_ex_bind_success _ _ _ _ _).mp run
  change st_ex_bind (type_name_check_subst _ _ _ _ _) _ m1 = _ at rest
  obtain ⟨z,m2,names,rest⟩ := (ml_monadBase.st_ex_bind_success _ _ _ _ _).mp rest
  change st_ex_bind (add_constraint _ _ _) _ m2 = _ at rest
  obtain ⟨⟨⟩,m3,add,ret⟩ := (ml_monadBase.st_ex_bind_success _ _ _ _ _).mp rest
  cases ret
  obtain ⟨rfl,rfl,hf,hn⟩ := (type_name_check_subst_success.1 _ _ _ _ _ _ _ _).1 names
  have wm := step_wf (step_expr body) hw
  have ws := post_wf (step_wf (step_unify add) wm) post
  have he := post_unify add wm post
  have inner := ih body ok rel hw (step_back (step_unify add) post)
  have ht := rel.1
  have valid := check_freevars_type_name_subst [] ty (num_tvs ev) tenv.t ⟨ht ▸ ok.2.2,ht ▸ hn,hf⟩
  rw [ht,(infer_type_subst_nil _).1 _ valid,t_walkstar_no_vars _ _ _ ⟨ws,check_freevars_to_check_t _ _ () valid⟩,
    check_freevars_empty_convert_unconvert_id _ _ valid] at he
  rw [he] at inner ⊢
  exact .tannot hf (ht ▸ hn) inner

theorem sound_assert (ih : SoundExpr e) (sa : shape_assert) : SoundExpr (.Assert e sa) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ u m1 body _ m2 sh
  cases run
  obtain ⟨cs,hc⟩ := post
  obtain ⟨_,back⟩ := sub_completion_infer_shape.1 _ _ _ _ _ _ _ _ _ ⟨sh,hc⟩
  exact .assert (ih body ok rel hw ⟨_,back⟩) (infer_shape_sound.1 _ _ _ _ _ _ _ _ _ _
    ⟨sh,step_wf (step_expr body) hw,rel.2.1 ▸ ok.2.1,rel.2.1,rel.1,rel.1 ▸ ok.2.2,hc⟩)

theorem branch_witness (h : type_pes n 0 tenv ev ps u v) :
    ∃ bs : pat × exp → List (varN × typeSystem.t),
      (∀ p ∈ ps, ALL_DISTINCT (pat_bindings p.1) ∧ type_p n tenv p.1 u (bs p)) ∧
      (∀ p ∈ ps, type_e tenv (bind_var_list 0 (bs p) ev) p.2 v) := by
  classical
  have atMem (p : pat × exp) (hp : p ∈ ps) := h p.1 p.2 hp
  let bs (p : pat × exp) := if hp : p ∈ ps then (atMem p hp).choose else []
  refine ⟨bs,?_,?_⟩ <;> intro p hp <;> simp only [bs,dif_pos hp]
  · exact ⟨(atMem p hp).choose_spec.1,(atMem p hp).choose_spec.2.1⟩
  · exact (atMem p hp).choose_spec.2.2

theorem sound_handle (ih : SoundExpr e) (ip : SoundBranches ps) : SoundExpr (.Handle e ps) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i nonempty _ t m body _ last br
  cases run
  have w := step_wf (step_expr body) hw
  have h := ip br (step_env (step_expr body) ok) rel w post
  rw [(t_walkstar_eqn1 s 0 [] Texn_num (post_wf (step_wf (step_branches br) w) post)).2] at h
  simp only [MAP,List.map_nil,convert_t] at h
  obtain ⟨bs,hp,he⟩ := branch_witness h
  exact .handle bs (ih body ok rel hw (step_back (step_branches br) post)) nonempty hp he

theorem sound_mat (ih : SoundExpr e) (ip : SoundBranches ps) : SoundExpr (.Mat e ps) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i nonempty _ t m body _ u m' fresh _ last br
  cases run
  have w := step_wf (step_fresh fresh) (step_wf (step_expr body) hw)
  have h := ip br (step_env (step_fresh fresh) (step_env (step_expr body) ok)) rel w post
  obtain ⟨bs,hp,he⟩ := branch_witness h
  exact .mat bs (ih body ok rel hw (step_back (step_fresh fresh) (step_back (step_branches br) post))) nonempty hp he

theorem sound_let (i1 : SoundExpr e1) (i2 : SoundExpr e2) : SoundExpr (.Let opt e1 e2) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ u m firstRun _ v last secondRun
  cases run
  have p := step_back (step_expr secondRun) post
  have w := step_wf (step_expr firstRun) hw
  have oe := step_env (step_expr firstRun) ok
  apply type_e.let (i1 firstRun ok rel hw p)
  cases opt with
  | none => exact i2 secondRun oe rel w post
  | some x =>
    obtain ⟨o,r⟩ := bind_sound oe w p (infer_e_check_t.1 _ _ _ _ _ _ ⟨firstRun,ok.1⟩) rel x
    exact i2 secondRun o r w post

theorem sound_es_cons (ih : SoundExpr e) (it : SoundExprs es) : SoundExprs (e::es) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ u m he _ vs last hs
  cases run
  exact type_es.cons (ih he ok rel hw (step_back (step_exprs hs) post))
    (it hs (step_env (step_expr he) ok) rel (step_wf (step_expr he) hw) post)

theorem sound_ident (id : «namespace».id modN varN) : SoundExpr (.Ident id) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ tv ty m lookup _ vars last fresh
  cases run
  rw [lookup_st_ex_success] at lookup
  obtain ⟨hl,rfl⟩ := lookup
  obtain ⟨rfl,rfl⟩ := (n_fresh_uvar_success _ _ _ _).1 fresh
  obtain ⟨cs,hc⟩ := post
  obtain ⟨tv',ty',valid,ht,approx⟩ := rel.2.2.2 _ _ hl
  have ws := pure_add_constraints_wfs _ _ _ ⟨hc.1,hw⟩
  let us := MAP (fun k => Infer_Tuvar (a.next_uvar + k)) (COUNT_LIST tv)
  have good : EVERY (check_t (num_tvs ev) EMPTY) (MAP (t_walkstar s) us) := by
    rw [Aux.EVERY_iff]
    intro z hz
    simp [us,MAP,Aux.COUNT_LIST_eq] at hz
    obtain ⟨k,hk,rfl⟩ := hz
    exact hc.2.2 _ (hc.2.1 _ (Nat.add_lt_add_left hk _))
  obtain ⟨inst,len,checked,eq⟩ := tscheme_approx_thm _ _ _ _ _ _ ws approx _ ⟨by simp [us,MAP,LENGTH,Aux.COUNT_LIST_eq],good⟩
  rw [infer_deBruijn_subst_walkstar us _ s ws] at eq
  rw [eq,db_subst_infer_subst_swap3 _ _ _ _ ⟨ws,valid⟩]
  apply type_e.var _ _ ht
  · simpa [MAP,LENGTH] using len.symm
  · rw [Aux.EVERY_iff] at checked ⊢
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact check_t_to_check_freevars _ EMPTY _ (check_t_walkstar.1 _ _ _ ⟨ws,checked _ hu,hc.2.2⟩)

theorem sound_open (ih : SoundExpr e) (path : List modN) : SoundExpr (.Open path e) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at run
  split at run <;> try (solve | cases run)
  rename_i opened mid hr
  obtain ⟨hi,rfl⟩ := (infer_open_success _ _ _ _ _ _).mp hr
  cases ht : open_tenv path tenv with
  | none => rw [(open_envs_none _ _ _ ⟨rel.2.2.1,rel.2.1,rel.1⟩).mpr ht] at hi; contradiction
  | some ot =>
    exact .open ht (ih run (ienv_ok_extend_dec_ienv _ _ _ ⟨ienv_ok_open_ienv _ _ _ _ ⟨ok,hi⟩,ok⟩)
      (env_rel_sound_open _ _ _ _ _ _ _ ⟨rel,hi,ht⟩) hw (by simpa only [num_tvs_tveMask] using post))

theorem step_unify_list (h : add_constraints l xs ys a = (M_success (),b)) : InferStep a b := by
  rw [add_constraints_success] at h
  exact ⟨Nat.le_of_eq h.2.2.1,_,h.2.2.2.2⟩

theorem post_unify_list (h : add_constraints l xs ys a = (M_success (),b))
    (hw : t_wfs a.subst) (hp : SoundPost n s b) : MAP (t_walkstar s) xs = MAP (t_walkstar s) ys := by
  obtain ⟨cs,hc⟩ := hp
  have wb := step_wf (step_unify_list h) hw
  rw [add_constraints_success] at h
  obtain ⟨len,_,_,_,adds⟩ := h
  have eq := pure_add_constraints_apply _ _ _ ⟨hw,adds⟩
  apply sub_completion_apply_list _ _ _ _ _ _ _ ⟨wb,_,hc⟩
  rw [Aux.ZIP_eq] at eq
  have equal : xs.length = ys.length := len
  simpa only [MAP,← List.map_map,List.map_fst_zip (Nat.le_of_eq equal),List.map_snd_zip (Nat.le_of_eq equal.symm)] using eq

theorem nodup_of_find {xs : List α} (h : find_dup xs = none) : ALL_DISTINCT xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [find_dup] at h
    split at h <;> first | contradiction | exact ⟨by assumption,ih h⟩

theorem sound_constructor (ih : SoundExprs es) (cn : «namespace».id modN conN) : SoundExpr (.Con (some cn) es) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.1] at run
  dsimp only at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ names tys tc start lookup _ args mid ls _ fresh allocated alloc len _ last add
  cases run
  rw [lookup_st_ex_success] at lookup
  obtain ⟨lookup,rfl⟩ := lookup
  obtain ⟨rfl,rfl⟩ := (n_fresh_uvar_success _ _ _ _).1 alloc
  have w := step_wf (step_exprs ls) hw
  have back := step_back (step_unify_list add) post
  obtain ⟨cs,hc⟩ := back
  have inner := ih ls ok rel hw ⟨cs,sub_completion_more_vars _ _ _ _ _ _ hc⟩
  have ws := pure_add_constraints_wfs _ _ _ ⟨hc.1,w⟩
  have eqs := post_unify_list add (by exact w) post
  rw [subst_infer_subst_swap.2 _ _ _ _ ws] at eqs
  rw [rel.2.1] at lookup
  have ctor := rel.2.1 ▸ ok.2.1
  have typesEq := (congrArg (MAP convert_t) eqs).trans
    (convert_t_subst.2 _ _ _ ⟨by simp [MAP,LENGTH,Aux.COUNT_LIST_eq],ctor cn _ lookup⟩)
  rw [(t_walkstar_eqn1 s 0 _ _ ws).2]
  simp only [convert_t]
  apply type_e.con_some (tvs := names) (ts := tys) (tn := tc)
  · simpa [convert_t,MAP,List.map_map,Aux.EVERY_iff,Function.comp_def] using sub_completion_check _ _ _ _ _ _ hc
  · simp [MAP,LENGTH,Aux.COUNT_LIST_eq]
  · simp only [MAP,List.map_map,Function.comp_def] at typesEq ⊢ inner
    rw [← typesEq]
    exact inner
  · exact lookup

theorem sound_branch_cons (ie : SoundExpr e) (ip : SoundBranches ps) (p : pat) : SoundBranches ((p,e)::ps) := by
  intro l env x y a b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ u bs m1 patRun _ dup _ m2 au _ v m3 body _ m4 av _ last tail
  cases run
  have w1 := step_wf (step_pat patRun) hw
  have w2 := step_wf (step_unify au) w1
  have w3 := step_wf (step_expr body) w2
  have w4 := step_wf (step_unify av) w3
  have p4 := step_back (step_branches tail) post
  have p3 := step_back (step_unify av) p4
  have p2 := step_back (step_expr body) p3
  have p1 := step_back (step_unify au) p2
  obtain ⟨cs,hc⟩ := p1
  have hp := infer_p_sound.1 _ _ _ _ _ _ _ _ _ _ _
    ⟨patRun,hw,rel.2.1 ▸ ok.2.1,rel.2.1,rel.1,rel.1 ▸ ok.2.2,hc⟩
  have oe := step_env (step_unify au) (step_env (step_pat patRun) ok)
  have check := (infer_p_check_t.1 _ _ _ _ _ _ _ patRun).1
  have domCheck : EVERY (fun (x,t) => check_t 0 (FDOM s) t) bs := by
    rw [Aux.EVERY_iff] at check ⊢
    exact fun z hz => check_t_more5.1 _ _ _ (check z hz) _ hc.2.1
  have extended := env_rel_sound_merge0 _ _ _ _ _ ⟨post_wf w2 p2,hc.2.2,domCheck,rel⟩
  have extendedOk : ienv_ok (count m2.next_uvar) {env with inf_v := nsAppend (alist_to_ns (bs.map (fun (k,u) => (k,0,u)))) env.inf_v} := by
    refine ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨namespaceProps.nsAll_alist_to_ns _ _ ?_,oe.1⟩,oe.2⟩
    rw [Aux.EVERY_iff]
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact check_t_more5.1 _ _ _ ((Aux.EVERY_iff _ _).mp check q hq) _ (fun k hk => Nat.lt_of_lt_of_le hk (step_unify au).mono)
  have inner := ie body extendedOk extended w2 (by simpa only [num_tvs_bind_var_list] using p3)
  apply (type_pes_cons ..).2
  refine ⟨?_,⟨_,(post_unify au w1 p2).symm ▸ hp,(post_unify av w3 p4).symm ▸ inner⟩,
    ip tail (step_env (step_unify av) (step_env (step_expr body) oe)) rel w4 post⟩
  rw [infer_p_bindings.1 _ _ _ _ _ _ _ patRun]
  exact nodup_of_find dup

theorem names_in_functions (fs : List (varN × varN × exp)) (ts : List infer_t)
    (f : infer_t → typeSystem.t) {k} :
    k ∈ (MAP2 (fun (x,_,_) u => (x,f u)) fs ts).map Prod.fst → k ∈ fs.map Prod.fst := by
  induction fs generalizing ts with
  | nil => cases ts <;> simp [MAP2]
  | cons p fs ih =>
    obtain ⟨x,y,e⟩ := p
    cases ts with
    | nil => simp [MAP2]
    | cons u ts =>
      simp only [MAP2,List.map_cons,List.mem_cons]
      exact Or.imp id (ih ts)

theorem sound_fun_cons (ie : SoundExpr e) (it : SoundFuns fs) (f x : varN) : SoundFuns ((f,x,e)::fs) := by
  intro l env a result b tenv ev s run ok rel hw post distinct
  have checks := infer_e_check_t.2.2.2 _ _ _ _ _ _ ⟨run,ok.1⟩
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ u m1 fresh _ v m2 body _ ts last tail
  cases run
  have w1 := step_wf (step_fresh fresh) hw
  have w2 := step_wf (step_expr body) w1
  have w := step_wf (step_funs tail) w2
  have p2 := step_back (step_funs tail) post
  have p1 := step_back (step_expr body) p2
  have o1 := step_env (step_fresh fresh) ok
  have ht : check_t 0 (count m1.next_uvar) u := by cases fresh; simp [check_t,count]
  obtain ⟨oe,re⟩ := bind_sound o1 w1 p1 ht rel x
  have typed := ie body oe re w1 p2
  have checked := post_check w post checks.1
  have ws := post_wf w post
  simp only [MAP2,(t_walkstar_eqn1 s 0 _ _ ws).2,MAP,List.map_cons,List.map_nil,convert_t] at checked ⊢
  apply type_funs.cons checked typed (it tail (step_env (step_expr body) o1) rel w2 post distinct.2)
  apply (namespaceProps.Aux.ALOOKUP_none_iff ..).mpr
  exact fun h => distinct.1 (names_in_functions _ _ _ h)

theorem sound_letrec (ifs : SoundFuns fs) (ie : SoundExpr e) : SoundExpr (.Letrec fs e) := by
  intro l env a result b tenv ev s run ok rel hw post
  rw [infer_e_expand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at run
  repeat' (split at run <;> try (solve | simp only [Prod.mk.injEq,reduceCtorEq,false_and] at run))
  rename_i _ dup _ us m1 fresh _ ts m2 funRun _ m3 add _ v last body
  cases run
  obtain ⟨rfl,rfl⟩ := (n_fresh_uvar_success _ _ _ _).mp fresh
  have w2 := step_wf (step_funs funRun) (by exact hw)
  have w3 := step_wf (step_unify_list add) w2
  have p3 := step_back (step_expr body) post
  have p2 := step_back (step_unify_list add) p3
  obtain ⟨cs,hc⟩ := step_back (step_funs funRun) p2
  have ws := pure_add_constraints_wfs _ _ _ ⟨hc.1,hw⟩
  have er := env_rel_e_sound_letrec_merge0 fs env tenv ev s a.next_uvar ⟨ws,hc.2.2,hc.2.1,rel⟩
  let vars := MAP (fun n => Infer_Tuvar (a.next_uvar+n)) (COUNT_LIST (LENGTH fs))
  let env' := {env with inf_v := nsAppend (alist_to_ns (MAP2 (fun (q : varN × varN × exp) (u : infer_t) => (q.1,0,u)) fs vars)) env.inf_v}
  have oe : ienv_ok (count (a.next_uvar+LENGTH fs)) env' := by
    refine ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨?_,check_env_more _ _ ok.1 _ (Nat.le_add_right _ _)⟩,ok.2⟩
    simpa [vars,Nat.add_comm] using check_env_letrec_lem (a.next_uvar+LENGTH fs) fs a.next_uvar (Or.inr (Nat.le_refl _))
  have funs := ifs funRun oe er hw (by simpa only [num_tvs_bind_var_list] using p2) (nodup_of_find dup)
  have inner := ie body (step_env (step_unify_list add) (step_env (step_funs funRun) oe)) er w3
    (by simpa only [num_tvs_bind_var_list] using post)
  have eq := congrArg (MAP convert_t) (post_unify_list add w2 p3)
  have same := letrec_lemma fs ts s a (by simpa [MAP,List.map_map,Function.comp_def] using eq)
  rw [← same] at funs
  exact .letrec funs inner

theorem expressions_sound (e : exp) : SoundExpr e := by
  induction e using exp.rec (motive_2 := SoundBranches) (motive_3 := SoundExprs) (motive_4 := SoundFuns)
      (motive_5 := fun x => SoundExpr x.2) (motive_6 := fun x => SoundExpr x.2.2) (motive_7 := fun x => SoundExpr x.2)
  case Raise _ ih => exact sound_raise ih
  case Handle _ _ ie ip => exact sound_handle ie ip
  case Lit lit =>
    intro l env a t b tenv ev s run _ _ w post
    cases lit <;> simp only [infer_e,st_ex_return] at run <;> cases run
    all_goals rw [(t_walkstar_eqn1 s 0 [] _ (post_wf w post)).2]
    all_goals simp only [MAP,List.map_nil,convert_t]
    all_goals first | exact .lit_int | exact .lit_char | exact .lit_str | exact .lit_word8 | exact .lit_word64 | exact .lit_float64
  case Ident id => exact sound_ident id
  case Con cn es ih => cases cn with | none => exact sound_tuple ih | some cn => exact sound_constructor ih cn
  case Fun x _ ih => exact sound_fun ih x
  case App op _ ih => exact sound_app ih op
  case Log _ _ _ i1 i2 => exact sound_log i1 i2
  case If _ _ _ i1 i2 i3 => exact sound_ite i1 i2 i3
  case Mat _ _ i1 i2 => exact sound_mat i1 i2
  case Let _ _ _ i1 i2 => exact sound_let i1 i2
  case Letrec _ _ ifs ie => exact sound_letrec ifs ie
  case Tannot _ ty ih => exact sound_annot ih ty
  case Lannot _ _ ih =>
    intro l env a t b tenv ev s run ok rel hw post
    rw [infer_e] at run
    exact .lannot (ih run ok rel hw post)
  case Open path _ ih => exact sound_open ih path
  case Assert _ sa ih => exact sound_assert ih sa
  next => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ p e h; cases h
  next pe _ ie ip => cases pe; exact sound_branch_cons ie ip _
  next => intros _ _ _ _ _ _ _ _ run; cases run; intros; exact .nil
  next _ _ ie ies => exact sound_es_cons ie ies
  next => intros _ _ _ _ _ _ _ _ run; cases run; intros; exact .nil
  next fe _ ie ifs => obtain ⟨f,x,e⟩ := fe; exact sound_fun_cons ie ifs f x
  next _ _ ih => exact ih
  next _ _ ih => exact ih
  next _ _ ih => exact ih

end Aux.M3PartD

namespace infer_eSound
open HOL ast infer_t infer inferProps envRel typeSystem typeSysProps typeSoundInvariants unify ml_monadBase «namespace»

/- HOL4: (!l ienv e st st' tenv tenvE t extra_constraints s.
    infer_e l ienv e st = (M_success t, st') ∧
    ienv_ok (count st.next_uvar) ienv ∧
    env_rel_sound s ienv tenv tenvE ∧
    t_wfs st.subst ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst extra_constraints s
    ⇒
    type_e tenv tenvE e (convert_t (t_walkstar s t))) ∧
 (!l ienv es st st' tenv tenvE ts extra_constraints s.
    infer_es l ienv es st = (M_success ts, st') ∧
    ienv_ok (count st.next_uvar) ienv ∧
    env_rel_sound s ienv tenv tenvE ∧
    t_wfs st.subst ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst extra_constraints s
    ⇒
    type_es tenv tenvE es (MAP (convert_t o t_walkstar s) ts)) ∧
 (!l ienv pes t1 t2 st st' tenv tenvE extra_constraints s.
    infer_pes l ienv pes t1 t2 st = (M_success (), st') ∧
    ienv_ok (count st.next_uvar) ienv ∧
    env_rel_sound s ienv tenv tenvE ∧
    t_wfs st.subst ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst extra_constraints s
    ⇒
    type_pes (num_tvs tenvE) 0 tenv tenvE pes (convert_t (t_walkstar s t1)) (convert_t (t_walkstar s t2))) ∧
 (!l ienv funs st st' tenv tenvE extra_constraints s ts.
    infer_funs l ienv funs st = (M_success ts, st') ∧
    ienv_ok (count st.next_uvar) ienv ∧
    env_rel_sound s ienv tenv tenvE ∧
    t_wfs st.subst ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst extra_constraints s ∧
    ALL_DISTINCT (MAP FST funs)
    ⇒
    type_funs tenv tenvE funs (MAP2 (\(x,y,z) t. (x, (convert_t o t_walkstar s) t)) funs ts)) -/
theorem infer_e_sound :
    (∀ l (ienv : inf_env) e (st : infer_st) (st' : infer_st) (tenv : type_env) tenvE t extra_constraints s,
    infer_e l ienv e st = (M_success t, st') ∧
    ienv_ok (count st.next_uvar) ienv ∧
    env_rel_sound s ienv tenv tenvE ∧
    t_wfs st.subst ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst extra_constraints s
    →
    type_e tenv tenvE e (convert_t (t_walkstar s t))) ∧
    (∀ l (ienv : inf_env) es (st : infer_st) (st' : infer_st) (tenv : type_env) tenvE ts extra_constraints s,
    infer_es l ienv es st = (M_success ts, st') ∧
    ienv_ok (count st.next_uvar) ienv ∧
    env_rel_sound s ienv tenv tenvE ∧
    t_wfs st.subst ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst extra_constraints s
    →
    type_es tenv tenvE es (MAP (convert_t ∘ t_walkstar s) ts)) ∧
    (∀ l (ienv : inf_env) pes t1 t2 (st : infer_st) (st' : infer_st) (tenv : type_env) tenvE extra_constraints s,
    infer_pes l ienv pes t1 t2 st = (M_success (), st') ∧
    ienv_ok (count st.next_uvar) ienv ∧
    env_rel_sound s ienv tenv tenvE ∧
    t_wfs st.subst ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst extra_constraints s
    →
    type_pes (num_tvs tenvE) 0 tenv tenvE pes (convert_t (t_walkstar s t1)) (convert_t (t_walkstar s t2))) ∧
    (∀ l (ienv : inf_env) funs (st : infer_st) (st' : infer_st) (tenv : type_env) tenvE extra_constraints s ts,
    infer_funs l ienv funs st = (M_success ts, st') ∧
    ienv_ok (count st.next_uvar) ienv ∧
    env_rel_sound s ienv tenv tenvE ∧
    t_wfs st.subst ∧
    sub_completion (num_tvs tenvE) st'.next_uvar st'.subst extra_constraints s ∧
    ALL_DISTINCT (MAP Prod.fst funs)
    →
    type_funs tenv tenvE funs (MAP2 (fun (x,y,z) t => (x, (convert_t ∘ t_walkstar s) t)) funs ts)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro l env e a b tenv ev t cs s ⟨run,ok,rel,w,hc⟩
    exact Aux.M3PartD.expressions_sound e run ok rel w ⟨cs,hc⟩
  · have ls (es : List exp) : Aux.M3PartD.SoundExprs es := by
      induction es with
      | nil => intro _ _ _ _ _ _ _ _ run; cases run; intros; exact .nil
      | cons e _ ih => exact Aux.M3PartD.sound_es_cons (Aux.M3PartD.expressions_sound e) ih
    rintro l env es a b tenv ev ts cs s ⟨run,ok,rel,w,hc⟩
    exact ls es run ok rel w ⟨cs,hc⟩
  · have branches (ps : List (pat × exp)) : Aux.M3PartD.SoundBranches ps := by
      induction ps with
      | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ p e h; cases h
      | cons pe ps ih => obtain ⟨p,e⟩ := pe; exact Aux.M3PartD.sound_branch_cons (Aux.M3PartD.expressions_sound e) ih p
    rintro l env ps u v a b tenv ev cs s ⟨run,ok,rel,w,hc⟩
    exact branches ps run ok rel w ⟨cs,hc⟩
  · have funcs (fs : List (varN × varN × exp)) : Aux.M3PartD.SoundFuns fs := by
      induction fs with
      | nil => intro _ _ _ _ _ _ _ _ run; cases run; intros; exact .nil
      | cons fe _ ih => obtain ⟨f,x,e⟩ := fe; exact Aux.M3PartD.sound_fun_cons (Aux.M3PartD.expressions_sound e) ih f x
    rintro l env fs a b tenv ev cs s ts ⟨run,ok,rel,w,hc,distinct⟩
    exact funcs fs run ok rel w ⟨cs,hc⟩ distinct

end infer_eSound
