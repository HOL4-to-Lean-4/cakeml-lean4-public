import CakeML.Candle.Prover.Compute.Compute
import CakeML.Candle.Prover.Compute.ComputeExecProof
import CakeML.Aux.M15PartC.Induction
import CakeML.Aux.M15PartC.MonadMap
import CakeML.Aux.M15PartE.Safe

noncomputable section
open Classical
namespace computeProof
open HOL mlstring holSyntax holKernel compute_syntax compute_eval compute_exec compute_syntaxProof compute_evalProof compute_execProof compute

open holKernelProof (STATE TERM THM)
open ml_monadBase (exc M_failure M_success)

/- HOL4: compute_init ths ∧
  STATE ctxt s ∧
  EVERY (THM ctxt) ths ⇒
    compute_thy_ok (thyof ctxt) -/
theorem compute_init_thy_ok (ctxt : List update) (s : hol_refs) (ths : List thm) :
    compute_init ths ∧ STATE ctxt s ∧ EVERY (THM ctxt) ths → compute_thy_ok (thyof ctxt) := by
  rintro ⟨hi,hs,hth⟩
  have ht := Aux.M24PartB.ctxTheory hs.2.1
  rw [compute_init] at hi
  rw [hi, compute_thms_def] at hth
  simp only [EVERY, THM, and_true] at hth
  simp only [compute_thy_ok, numeral_thy_ok, bool_thy_ok, and_assoc]
  exact ⟨ht,hth⟩

/- HOL4: STATE ctxt s ∧
  EVERY (THM ctxt) ths ∧
  TERM ctxt tm ⇒
  compute_add ths tm s = (res, s') ⇒
    s' = s ∧
    (∀th. res = M_success th ⇒ THM ctxt th) ∧
    (∀tm. res ≠ M_failure (Clash tm)) -/
theorem compute_add_thm (ctxt : List update) (s s' : hol_refs) (ths : List thm) (tm : term) (res : exc thm hol_exn) :
    STATE ctxt s ∧ EVERY (THM ctxt) ths ∧ TERM ctxt tm →
    compute_add ths tm s = (res,s') →
      s' = s ∧ (∀ th, res = M_success th → THM ctxt th) ∧
      (∀ t, res ≠ M_failure (Clash t)) := by
  rintro ⟨hs,hth,htm⟩ he
  suffices h : Aux.M15PartE.Safe s (THM ctxt) (compute_add ths tm s) by
    rw [he] at h
    exact ⟨h.1,h.2.2,h.2.1⟩
  clear he
  unfold compute_add
  split
  · exact Aux.M15PartE.safe_fail
  rename_i hi
  have hok := compute_init_thy_ok ctxt s ths ⟨Classical.not_not.mp hi,hs,hth⟩
  have hn := hok.1
  obtain ⟨_,_,_,_,oadd,_,_,_,_,_,_,_,_,_,_⟩ := numeral_thy_ok_terms_ok _ hn
  refine Aux.M15PartE.safe_otherwise ?_ Aux.M15PartE.safe_fail
  have hb : Aux.M15PartE.Safe s (fun p => TERM ctxt p.1 ∧ TERM ctxt p.2 ∧ tm = Comb (Comb _ADD_TM p.1) p.2)
      (dest_binary _ADD_TM tm s) := by
    rcases hr : dest_binary _ADD_TM tm s with ⟨r,t⟩
    obtain ⟨rfl,h⟩ := dest_binary_thm ctxt s t tm _ADD_TM r ⟨hs,htm,oadd⟩ hr
    refine ⟨rfl,?_,fun p hp => h p.1 p.2 hp⟩
    rintro u rfl
    exact Aux.M15PartE.dest_binary_clash hr
  have hnum : ∀ x, TERM ctxt x → Aux.M15PartE.Safe s
      (fun n => proves (thyof ctxt,[]) (x === num2bit n)) (dest_numeral x s) := by
    intro x hx
    rcases hr : dest_numeral x s with ⟨r,t⟩
    obtain ⟨rfl,h⟩ := dest_numeral_thm ctxt s t x r ⟨hs,hx⟩ hr
    refine ⟨rfl,?_,fun n hn' => ?_⟩
    · rintro u rfl
      exact Aux.M15PartE.dest_numeral_clash hr
    · obtain ⟨_,y,rfl,hy⟩ := h n hn'
      obtain ⟨oy,ty⟩ := (term_ok_NUMERAL (thyof ctxt) y hn).mp hx
      exact Aux.M15PartE.eqv_trans (NUMERAL_eqn _ y ⟨hn,oy,ty⟩) (Aux.M15PartE.eqv_sym (dest_num_num2bit _ hn _ _ hy))
  refine Aux.M15PartE.safe_bind hb fun p _ hp => ?_
  obtain ⟨l,r⟩ := p
  obtain ⟨hl,hr,rfl⟩ := hp
  refine Aux.M15PartE.safe_bind (hnum l hl) fun x _ hx => ?_
  refine Aux.M15PartE.safe_bind (hnum r hr) fun y _ hy => ?_
  refine Aux.M15PartE.safe_bind (Aux.M15PartE.safe_mk_eq htm (Aux.M15PartE.ok_numeral hn (x+y)) hs) fun c _ hc => ?_
  refine Aux.M15PartE.safe_ret ?_
  subst hc
  exact Aux.M15PartE.eqv_trans (Aux.M15PartE.eqv_two hx hy htm)
    (Aux.M15PartE.eqv_trans (ADD_num2bit _ x y hn) (Aux.M15PartE.eqv_sym (Aux.M15PartE.eqv_numeral hn (x+y))))

/- HOL4: ∀vs. set (const_list vs) = cexp_consts vs -/
theorem const_list_ok : ∀ vs, LIST_TO_SET (compute.const_list vs) = cexp_consts vs := by
  suffices h : ∀ vs x, x ∈ compute.const_list vs ↔ cexp_consts vs x by
    exact fun vs => funext (fun x => propext (h vs x))
  apply Aux.M15PartC.exp_induction
  all_goals intros
  all_goals simp_all [compute.const_list, cexp_consts, HOL.UNION, Aux.M15PartC.bigunion_map,
    List.mem_flatten, List.mem_map]
  all_goals first | rfl | grind

/- HOL4: ∀vs. set (var_list vs) = cexp_vars vs -/
theorem var_list_ok : ∀ vs, LIST_TO_SET (var_list vs) = cexp_vars vs := by
  suffices h : ∀ vs x, x ∈ var_list vs ↔ cexp_vars vs x by
    exact fun vs => funext (fun x => propext (h vs x))
  apply Aux.M15PartC.exp_induction
  all_goals intros
  all_goals simp_all [var_list, cexp_vars, HOL.UNION, Aux.M15PartC.bigunion_map,
    HOL.DIFF, Aux.M15PartC.filter_mem, List.mem_flatten, List.mem_map]
  all_goals first | rfl | grind

/- HOL4: ∀bvs v. check_cexp_closed bvs v ⇒ cexp_vars v DIFF set bvs = {} -/
theorem check_cexp_closed_correct :
    ∀ bvs v, check_cexp_closed bvs v → DIFF (cexp_vars v) (LIST_TO_SET bvs) = EMPTY := by
  suffices h : ∀ v bvs, check_cexp_closed bvs v → ∀ n, cexp_vars v n → n ∈ bvs by
    intro bvs v hv
    funext n
    exact propext ⟨fun hn => hn.2 (h v bvs hv n hn.1), False.elim⟩
  apply Aux.M15PartC.exp_induction
  all_goals intros
  all_goals simp_all [check_cexp_closed, cexp_vars, HOL.UNION, HOL.DIFF,
    Aux.M15PartC.bigunion_map]
  all_goals grind

/- HOL4: ∀tms s res s'.
    STATE ctxt s ∧
    EVERY (TERM ctxt) tms ∧
    map check_var tms s = (res, s') ⇒
      s = s' ∧
      (∀tm. res ≠ M_failure (Clash tm)) ∧
      ∀ns.
        res = M_success ns ⇒
        LIST_REL (λtm n. tm = Var n Cexp) tms ns -/
theorem map_check_var_thm (ctxt : List update) :
    ∀ tms s res s',
      STATE ctxt s ∧ EVERY (TERM ctxt) tms ∧ compute_eval.map check_var tms s = (res,s') →
        s = s' ∧ (∀ tm, res ≠ M_failure (Clash tm)) ∧
        ∀ ns, res = M_success ns → LIST_REL (fun tm n => tm = holSyntax.Var n Cexp) tms ns := by
  have hf : ∀ tm s res s', check_var tm s = (res,s') →
      s = s' ∧ (∀ t, res ≠ M_failure (Clash t)) ∧
      ∀ n, res = M_success n → tm = holSyntax.Var n Cexp := by
    intro tm s res s' he
    cases tm <;> simp only [check_var] at he
    all_goals try split at he
    all_goals cases he
    all_goals refine ⟨rfl,(fun _ h => nomatch h),?_⟩
    all_goals intro n hn; cases hn
    all_goals simp_all
  intro tms s res s' h
  exact Aux.M15PartC.map_preservation check_var _ hf tms s res s' h.2.2

/- HOL4: compute_thy_ok (thyof ctxt) ∧
  STATE ctxt s ∧
  THM ctxt th ∧
  check_eqn th s = (res, s') ⇒
    s = s' ∧
    (∀tm. res ≠ M_failure (Clash tm)) ∧
    ∀f vs r.
      res = M_success (f,vs,cv) ⇒
      ∃l r. ALL_DISTINCT vs ∧
            th = Sequent [] (l === r) ∧
            list_dest_comb [] l = Const f (app_type (LENGTH vs))::
                                  (MAP (λs. Var s Cexp) vs) ∧
            dest_cexp r = SOME cv ∧
            ∀v. v ∈ cexp_vars cv ⇒ MEM v vs -/
theorem check_eqn_thm {α : Type} [Nonempty α] (ctxt : List update) (s s' : hol_refs)
    (th : thm) (res : exc (mlstring × List mlstring × compute_exp) hol_exn) (cv : compute_exp) :
    compute_thy_ok (thyof ctxt) ∧ STATE ctxt s ∧ THM ctxt th ∧ check_eqn th s = (res,s') →
      s = s' ∧ (∀ tm, res ≠ M_failure (Clash tm)) ∧
      ∀ f vs (r : α), res = M_success (f,vs,cv) →
        ∃ l r, ALL_DISTINCT vs ∧ th = Sequent [] (l === r) ∧
          list_dest_comb [] l = Const f (app_type (LENGTH vs)) :: MAP (fun x => holSyntax.Var x Cexp) vs ∧
          dest_cexp r = some cv ∧ ∀ v, cexp_vars cv v → MEM v vs := by
  rintro ⟨hok,hs,hth,he⟩
  suffices h : Aux.M15PartE.Safe s (fun p : mlstring × List mlstring × compute_exp =>
      ∃ l r, ALL_DISTINCT p.2.1 ∧ th = Sequent [] (l === r) ∧
        list_dest_comb [] l = Const p.1 (app_type (LENGTH p.2.1)) :: MAP (fun x => holSyntax.Var x Cexp) p.2.1 ∧
        dest_cexp r = some p.2.2 ∧ ∀ v, cexp_vars p.2.2 v → MEM v p.2.1) (check_eqn th s) by
    rw [he] at h
    exact ⟨h.1.symm,h.2.1,fun f vs _ hr => h.2.2 (f,vs,cv) hr⟩
  clear he
  obtain ⟨hy,c⟩ := th
  unfold check_eqn
  dsimp only
  split
  · exact Aux.M15PartE.safe_fail
  rename_i hh
  have hh := Classical.not_not.mp hh
  subst hh
  have hc : TERM ctxt c := (holKernelProof.THM_thm _ _ _ hth).2
  refine Aux.M15PartE.safe_bind (Aux.M15PartE.safe_dest_eq hc hs) fun p _ hp => ?_
  obtain ⟨ls,r⟩ := p
  subst hp
  obtain ⟨ol,or,tyr⟩ := Aux.M15PartE.eqv_ok hth
  dsimp only at hth hc ol or tyr ⊢
  cases hsp : list_dest_comb [] ls with
  | nil => exact Aux.M15PartE.safe_fail
  | cons f vs =>
  dsimp only
  split
  · exact Aux.M15PartE.safe_fail
  rename_i hd
  have hd := Classical.not_not.mp hd
  refine Aux.M15PartE.safe_bind (Aux.M15PartE.safe_otherwise Aux.M15PartE.safe_dest_const Aux.M15PartE.safe_fail)
    fun p _ hp => ?_
  obtain ⟨nm,ty⟩ := p
  subst hp
  have hfold := Aux.M15PartE.list_dest_comb_fold _ hsp
  have hvars : Aux.M15PartE.Safe s (LIST_REL (fun tm n => tm = holSyntax.Var n Cexp) vs)
      (compute_eval.map check_var vs s) := by
    rcases hr : compute_eval.map check_var vs s with ⟨z,t⟩
    obtain ⟨rfl,h1,h2⟩ := map_check_var_thm ctxt vs s z t
      ⟨hs,Aux.PartA.everyMem.mpr (Aux.M15PartE.fold_args (hfold.symm ▸ ol)),hr⟩
    exact ⟨rfl,h1,h2⟩
  refine Aux.M15PartE.safe_bind hvars fun args _ ha => ?_
  have hv := Aux.M15PartE.vars_of_rel _ _ ha
  subst hv
  dsimp only
  cases hcv : dest_cexp r with
  | none => exact Aux.M15PartE.safe_fail
  | some cv =>
  dsimp only
  split
  · rename_i hev
    refine Aux.M15PartE.safe_ret ⟨ls,r,Aux.M15PartE.distinct_of_map hd,rfl,?_,hcv,?_⟩
    · have tr := (dest_cexp_thm _ hok r cv hcv or).2
      have hty := Aux.M15PartE.head_type args (Const nm ty) (hfold.symm ▸ ol) (by rw [hfold, ← tyr]; exact tr)
      rw [hsp]
      exact congrArg (fun t => Const nm t :: _) hty
    · intro v hv
      rw [← var_list_ok] at hv
      exact (Aux.M15PartC.every_iff _ _).mp hev v hv
  · exact Aux.M15PartE.safe_fail

/- HOL4: compute_thy_ok (thyof ctxt) ⇒
  ∀ceqs s res s'.
    STATE ctxt s ∧
    EVERY (THM ctxt) ceqs ∧
    map check_eqn ceqs s = (res, s') ⇒
      s = s' ∧
      (∀tm. res ≠ M_failure (Clash tm)) ∧
      ∀eqs. res = M_success eqs ⇒
        ∀n. n < LENGTH eqs ⇒
            ∃f vs cv l r.
              ALL_DISTINCT vs ∧
              EL n eqs = (f,vs,cv) ∧
              EL n ceqs = Sequent [] (l === r) ∧
              list_dest_comb [] l = Const f (app_type (LENGTH vs))::
                                    (MAP (λs. Var s Cexp) vs) ∧
              dest_cexp r = SOME cv ∧
              ∀v. v ∈ cexp_vars cv ⇒ MEM v vs -/
theorem map_check_eqn_thm (ctxt : List update) :
    compute_thy_ok (thyof ctxt) →
    ∀ ceqs s res s',
      STATE ctxt s ∧ EVERY (THM ctxt) ceqs ∧ compute_eval.map check_eqn ceqs s = (res,s') →
        s = s' ∧ (∀ tm, res ≠ M_failure (Clash tm)) ∧
        ∀ eqs, res = M_success eqs →
          ∀ n, n < LENGTH eqs →
            ∃ f vs cv l r, ALL_DISTINCT vs ∧
              EL n eqs = (f,vs,cv) ∧ EL n ceqs = Sequent [] (l === r) ∧
              list_dest_comb [] l = Const f (app_type (LENGTH vs)) :: MAP (fun x => holSyntax.Var x Cexp) vs ∧
              dest_cexp r = some cv ∧ ∀ v, cexp_vars cv v → MEM v vs := by
  rintro hok ceqs s res s' ⟨hs,hth,he⟩
  have h := Aux.M15PartE.safe_map (f := check_eqn) (s := s) (P := fun th p =>
      ∃ l r, ALL_DISTINCT p.2.1 ∧ th = Sequent [] (l === r) ∧
        list_dest_comb [] l = Const p.1 (app_type (LENGTH p.2.1)) :: MAP (fun x => holSyntax.Var x Cexp) p.2.1 ∧
        dest_cexp r = some p.2.2 ∧ ∀ v, cexp_vars p.2.2 v → MEM v p.2.1) ceqs (by
    intro th hm
    rcases hr : check_eqn th s with ⟨z,t⟩
    have h := fun cv => check_eqn_thm (α := Unit) ctxt s t th z cv
      ⟨hok,hs,(Aux.M15PartC.every_iff _ _).mp hth th hm,hr⟩
    exact ⟨(h default).1.symm,(h default).2.1,fun p hp => (h p.2.2).2.2 p.1 p.2.1 () hp⟩)
  rw [he] at h
  refine ⟨h.1.symm,h.2.1,fun eqs hr n hn => ?_⟩
  obtain ⟨l,r,h1,h2,h3⟩ := Aux.M15PartE.list_rel_el _ _ (h.2.2 eqs hr) n hn
  exact ⟨_,_,_,l,r,h1,rfl,h2,h3⟩

/- HOL4: STATE ctxt s ∧
  check_consts ars f r s = (res, s') ⇒
    s = s' ∧
    (∀tm. res ≠ M_failure (Clash tm)) ∧
    ∀u. res = M_success u ⇒ EVERY (λ(c,n). MEM (c,n) ars) (const_list r) -/
theorem check_consts_thm (ctxt : List update) (s s' : hol_refs) (ars : List (mlstring × Nat))
    (f : mlstring) (r : compute_exp) (res : exc Unit hol_exn) :
    STATE ctxt s ∧ check_consts ars f r s = (res,s') →
      s = s' ∧ (∀ tm, res ≠ M_failure (Clash tm)) ∧
      ∀ u, res = M_success u → EVERY (fun (c,n) => MEM (c,n) ars) (compute.const_list r) := by
  rintro ⟨_,h⟩
  unfold check_consts at h
  split at h
  · rename_i hc
    cases h
    exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ => hc)⟩
  · cases h
    exact ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/- HOL4: ∀ceqs s res s'.
    STATE ctxt s ∧
    map (λ(f,(n,r)). check_consts ars f r) ceqs s = (res, s') ⇒
      s = s' ∧
      (∀tm. res ≠ M_failure (Clash tm)) ∧
      ∀u. res = M_success u ⇒
        ∀f vs cv.
          MEM (f,vs,cv) ceqs ⇒
          EVERY (λ(c,n). MEM (c,n) ars) (const_list cv) -/
theorem map_check_consts_thm {α : Type} [Nonempty α] (ctxt : List update) (ars : List (mlstring × Nat)) :
    ∀ (ceqs : List (mlstring × α × compute_exp)) s res s',
      STATE ctxt s ∧ compute_eval.map (fun (f,_,r) => check_consts ars f r) ceqs s = (res,s') →
        s = s' ∧ (∀ tm, res ≠ M_failure (Clash tm)) ∧
        ∀ u, res = M_success u →
          ∀ f vs cv, MEM (f,vs,cv) ceqs →
            EVERY (fun (c,n) => MEM (c,n) ars) (compute.const_list cv) := by
  have hf : ∀ (a : mlstring × α × compute_exp) s res s', check_consts ars a.1 a.2.2 s = (res,s') →
      s = s' ∧ (∀ t, res ≠ M_failure (Clash t)) ∧
      ∀ u, res = M_success u → EVERY (fun p => p ∈ ars) (compute.const_list a.2.2) := by
    intro a s res s' he
    unfold check_consts at he
    split at he
    · rename_i hc
      cases he
      exact ⟨rfl,(fun _ h => nomatch h),fun _ _ => hc⟩
    · cases he
      exact ⟨rfl,(fun _ h => nomatch h),fun _ h => nomatch h⟩
  intro ceqs s res s' h
  obtain ⟨hs,hn,hr⟩ := Aux.M15PartC.map_preservation
    (fun (f,_,r) => check_consts ars f r)
    (fun a (_ : Unit) => EVERY (fun p => p ∈ ars) (compute.const_list a.2.2)) hf ceqs s res s' h.2
  refine ⟨hs,hn,?_⟩
  intro u hu f vs cv hc
  obtain ⟨_,_,hv⟩ := Aux.M15PartC.list_rel_mem_left _ _ _ (hr u hu) (f,vs,cv) hc
  exact hv

/- HOL4: ∀eqs cexp s u s'.
    check_consts (MAP (λ(f,vs,x) . (f,LENGTH vs)) eqs) fn cexp s =
      (M_success u, s') ⇒
      cexp_consts_ok eqs cexp -/
theorem check_consts_ok {α β : Type} [Nonempty α] [Nonempty β] (fn : mlstring) :
    ∀ (eqs : List (mlstring × List α × β)) cexp s u s',
      check_consts (MAP (fun (f,vs,_) => (f,LENGTH vs)) eqs) fn cexp s = (M_success u,s') →
        cexp_consts_ok eqs cexp := by
  intro eqs e s u s' h
  unfold check_consts at h
  split at h
  next hc =>
    have haux : ∀ cv, EVERY (fun p => p ∈ MAP (fun (f,vs,_) => (f,LENGTH vs)) eqs)
        (compute.const_list cv) → cexp_consts_ok eqs cv := by
      apply Aux.M15PartC.exp_induction
      all_goals intros
      all_goals simp_all [compute.const_list, cexp_consts_ok, Aux.M15PartC.every_iff,
        List.mem_append, List.mem_flatten, List.mem_map]
      all_goals grind
    exact haux e hc
  next hc => cases h

/- HOL4: ∀v. cexp2term (from_cv v) = cv2term v -/
theorem cexp2term_from_cv : ∀ v, cexp2term (from_cv v) = cv2term v := by
  intro v
  induction v <;> simp_all [from_cv, cv2term, cexp2term]

/- HOL4: ∀eqs cv.
    EVERY (λ(p1,p2). MEM (p1,p2) (MAP (λ(f,n,r). (f,LENGTH n)) eqs)) (const_list cv) ⇒
    cexp_consts_ok eqs cv -/
theorem const_list_imp_cexp_consts_ok {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (eqs : List (mlstring × List α × β)) cv,
      EVERY (fun (p1,p2) => MEM (p1,p2) (MAP (fun (f,n,_) => (f,LENGTH n)) eqs)) (compute.const_list cv) →
        cexp_consts_ok eqs cv := by
  intro eqs
  apply Aux.M15PartC.exp_induction
  all_goals intros
  all_goals simp_all [compute.const_list, cexp_consts_ok, Aux.M15PartC.every_iff,
    List.mem_append, List.mem_flatten, List.mem_map]
  all_goals grind

/- HOL4: STATE ctxt s ∧
  EVERY (THM ctxt) ths ∧
  EVERY (THM ctxt) ceqs ∧
  TERM ctxt tm ⇒
  compute (ths,ceqs) tm s = (res, s') ⇒
    s' = s ∧
    (∀th. res = M_success th ⇒ THM ctxt th) ∧
    (∀tm. res ≠ M_failure (Clash tm)) -/
theorem compute_thm (ctxt : List update) (s s' : hol_refs) (ths ceqs : List thm) (tm : term)
    (res : exc thm hol_exn) :
    STATE ctxt s ∧ EVERY (THM ctxt) ths ∧ EVERY (THM ctxt) ceqs ∧ TERM ctxt tm →
    compute (ths,ceqs) tm s = (res,s') →
      s' = s ∧ (∀ th, res = M_success th → THM ctxt th) ∧
      (∀ t, res ≠ M_failure (Clash t)) := by
  rintro ⟨hs,hth,hce,htm⟩ he
  suffices h : Aux.M15PartE.Safe s (THM ctxt) (compute (ths,ceqs) tm s) by
    rw [he] at h
    exact ⟨h.1,h.2.2,h.2.1⟩
  clear he
  unfold compute
  refine Aux.M15PartE.safe_handle ?_
  dsimp only
  split
  · exact Aux.M15PartE.safe_fail
  rename_i hi
  have hok := compute_init_thy_ok ctxt s ths ⟨Classical.not_not.mp hi,hs,hth⟩
  cases hcv : dest_cexp tm with
  | none => exact Aux.M15PartE.safe_fail
  | some e =>
  dsimp only
  have etm := (dest_cexp_thm _ hok tm e hcv htm).1
  split
  · exact Aux.M15PartE.safe_fail
  rename_i hcl
  have hcl : cexp_vars e = EMPTY := by
    have h := check_cexp_closed_correct [] e (Classical.not_not.mp hcl)
    funext x
    exact propext ⟨fun hx => (congrFun h x).mp ⟨hx,List.not_mem_nil⟩,False.elim⟩
  have heqs := Aux.M15PartE.safe_map (f := check_eqn) (s := s) (P := fun th p =>
      ∃ l r, ALL_DISTINCT p.2.1 ∧ th = Sequent [] (l === r) ∧
        list_dest_comb [] l = Const p.1 (app_type (LENGTH p.2.1)) :: MAP (fun x => holSyntax.Var x Cexp) p.2.1 ∧
        dest_cexp r = some p.2.2 ∧ ∀ v, cexp_vars p.2.2 v → MEM v p.2.1) ceqs (by
    intro th hm
    rcases hr : check_eqn th s with ⟨z,t⟩
    have h := fun cv => check_eqn_thm (α := Unit) ctxt s t th z cv
      ⟨hok,hs,(Aux.M15PartC.every_iff _ _).mp hce th hm,hr⟩
    exact ⟨(h default).1.symm,(h default).2.1,fun p hp => (h p.2.2).2.2 p.1 p.2.1 () hp⟩)
  refine Aux.M15PartE.safe_bind heqs fun eqs _ hrel => ?_
  dsimp only
  split
  · exact Aux.M15PartE.safe_fail
  rename_i hd
  have hd := Classical.not_not.mp hd
  have hc1 : Aux.M15PartE.Safe s (fun _ => cexp_consts_ok eqs e)
      (check_consts (eqs.map (fun (f,ns,_) => (f,ns.length))) (mlit "starting cexpr") e s) := by
    rcases hr : check_consts (eqs.map (fun (f,ns,_) => (f,ns.length))) (mlit "starting cexpr") e s with ⟨z,t⟩
    obtain ⟨rfl,h1,_⟩ := check_consts_thm ctxt s t _ _ e z ⟨hs,hr⟩
    have k : Aux.M15PartE.Safe s (fun _ => cexp_consts_ok eqs e) (z,s) :=
      ⟨rfl,h1,fun u hu => check_consts_ok (mlit "starting cexpr") eqs e s u s (by
        cases (hu : z = M_success u); exact hr)⟩
    rw [← hr] at k
    exact k
  refine Aux.M15PartE.safe_bind hc1 fun _ _ hce1 => ?_
  have hc2 : Aux.M15PartE.Safe s (fun _ => ∀ f vs cv, MEM (f,vs,cv) eqs → cexp_consts_ok eqs cv)
      (compute_eval.map (fun (f,_,r) => check_consts (eqs.map (fun (f,ns,_) => (f,ns.length))) f r) eqs s) := by
    rcases hr : compute_eval.map (fun (f,_,r) =>
      check_consts (eqs.map (fun (f,ns,_) => (f,ns.length))) f r) eqs s with ⟨z,t⟩
    obtain ⟨rfl,h1,h2⟩ := map_check_consts_thm ctxt _ eqs s z t ⟨hs,hr⟩
    have k : Aux.M15PartE.Safe s (fun _ => ∀ f vs cv, MEM (f,vs,cv) eqs → cexp_consts_ok eqs cv) (z,s) :=
      ⟨rfl,h1,fun u hu f vs cv hm => const_list_imp_cexp_consts_ok eqs cv (h2 u hu f vs cv hm)⟩
    rw [← hr] at k
    exact k
  refine Aux.M15PartE.safe_bind hc2 fun _ _ hce2 => ?_
  have hall : ∀ f vs cv, (f,vs,cv) ∈ eqs → ALL_DISTINCT vs ∧ cexp_consts_ok eqs cv ∧
      (∃ r, proves (thyof ctxt,[]) (cexp2term (.App f (MAP compute_syntax.Var vs)) === r) ∧
        dest_cexp r = some cv ∧ SUBSET (cexp_vars cv) (LIST_TO_SET vs)) := by
    intro f vs cv hm
    obtain ⟨th,hth',l,r,h1,rfl,h3,h4,h5⟩ := Aux.M15PartE.list_rel_right _ _ hrel _ hm
    refine ⟨h1,hce2 f vs cv hm,r,?_,h4,h5⟩
    have hp : proves (thyof ctxt,[]) (l === r) := (Aux.M15PartC.every_iff _ _).mp hce _ hth'
    rw [← Aux.M15PartE.list_dest_comb_fold _ h3] at hp
    simpa [cexp2term, List.map_map, Function.comp_def] using hp
  have hexec : Aux.M15PartE.Safe s (fun v => proves (thyof ctxt,[]) (cexp2term e === cv2term v))
      (exec (build_funs eqs) [] compute_default_clock (to_ce eqs [] e) s) := by
    have hev := compute_eval_eq_exec e eqs compute_default_clock s ⟨hcl,hce1,hd,
      (Aux.M15PartC.every_iff _ _).mpr fun ⟨f,vs,cv⟩ hm => by
        obtain ⟨h1,h2,_,_,_,h3⟩ := hall f vs cv hm
        exact ⟨h1,h3,h2⟩⟩
    rcases hr : exec (build_funs eqs) [] compute_default_clock (to_ce eqs [] e) s with ⟨z,t⟩
    rw [hr] at hev
    obtain ⟨h1,h2,h3⟩ := (compute_eval_thm (α := Unit) (β := Unit) (thyof ctxt) hok).1
      compute_default_clock eqs e s (from_res from_cv z) t () ⟨hev,(Aux.M15PartE.eqv_ok etm).1,hcl,hce1,hd,
        (Aux.M15PartC.every_iff _ _).mpr fun ⟨f,vs,cv⟩ hm => hall f vs cv hm⟩
    refine ⟨h1,?_,?_⟩
    · rintro u rfl
      exact nomatch h2 _ rfl
    · rintro v rfl
      have h := h3 _ rfl
      rwa [cexp2term_from_cv] at h
  refine Aux.M15PartE.safe_bind hexec fun v _ hv => ?_
  refine Aux.M15PartE.safe_bind (Aux.M15PartE.safe_mk_eq htm (Aux.M15PartE.eqv_ok hv).2.1 hs) fun c _ hc => ?_
  refine Aux.M15PartE.safe_ret ?_
  subst hc
  exact Aux.M15PartE.eqv_trans (Aux.M15PartE.eqv_sym etm) hv

end computeProof
