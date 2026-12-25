import CakeML.Candle.Prover.Compute.ComputeEval
import CakeML.Candle.Prover.Compute.ComputeSyntaxProof
import CakeML.Aux.M15PartC.Lookup
import CakeML.Aux.M15PartE.Dest
import CakeML.Aux.M15PartE.Sound

noncomputable section
open Classical
namespace compute_evalProof
open HOL mlstring compute_syntax

/- HOL4: Definition cexp_consts_ok_def:
  cexp_consts_ok eqs (Var s) = T ∧
  cexp_consts_ok eqs (Num n) = T ∧
  cexp_consts_ok eqs (Pair p q) =
    (cexp_consts_ok eqs p ∧ cexp_consts_ok eqs q) ∧
  cexp_consts_ok eqs (If p q r) =
    (cexp_consts_ok eqs p ∧ cexp_consts_ok eqs q ∧ cexp_consts_ok eqs r) ∧
  cexp_consts_ok eqs (Uop uop p) = cexp_consts_ok eqs p ∧
  cexp_consts_ok eqs (Binop bop p q) =
    (cexp_consts_ok eqs p ∧ cexp_consts_ok eqs q) ∧
  cexp_consts_ok eqs (Let s p q) =
    (cexp_consts_ok eqs p ∧ cexp_consts_ok eqs q) ∧
  cexp_consts_ok eqs (App f cs) =
    (MEM (f,LENGTH cs) (MAP (λ(f,n,x). (f,LENGTH n)) eqs) ∧
     EVERY (cexp_consts_ok eqs) cs) -/
def cexp_consts_ok (eqs : List (mlstring × List α × β)) : compute_exp → Prop
  | .Var _ | .Num _ => True
  | .Pair p q | .Binop _ p q | .Let _ p q => cexp_consts_ok eqs p ∧ cexp_consts_ok eqs q
  | .If p q r => cexp_consts_ok eqs p ∧ cexp_consts_ok eqs q ∧ cexp_consts_ok eqs r
  | .Uop _ p => cexp_consts_ok eqs p
  | .App f cs =>
    (f,cs.length) ∈ eqs.map (fun (g,ns,_) => (g,ns.length)) ∧
      ∀ c ∈ cs, cexp_consts_ok eqs c

open holSyntax compute_eval compute_syntaxProof ml_monadBase
open holKernel (hol_refs hol_exn Failure)
open holKernelProof (STATE TERM)

/- HOL4: do_fst p s = (res, s') ⇒
    s = s' ∧
    ∃q. res = M_success q ∧ cexp_consts q ⊆ cexp_consts p -/
theorem do_fst_thm {α β : Type} [Nonempty α] [Nonempty β]
    (p : compute_exp) (s s' : α) (res : exc compute_exp β) :
    do_fst p s = (res,s') → s = s' ∧
      ∃ q, res = M_success q ∧ SUBSET (cexp_consts q) (cexp_consts p) := by
  cases p <;>
    simp only [do_fst, st_ex_return, Prod.mk.injEq] <;>
    rintro ⟨rfl, rfl⟩ <;>
    refine ⟨rfl, _, rfl, ?_⟩
  all_goals simp [cexp_consts, HOL.SUBSET, HOL.UNION]
  exact fun _ _ h => Or.inl h

/- HOL4: do_snd p s = (res, s') ⇒
    s = s' ∧
    ∃q. res = M_success q ∧ cexp_consts q ⊆ cexp_consts p -/
theorem do_snd_thm {α β : Type} [Nonempty α] [Nonempty β]
    (p : compute_exp) (s s' : α) (res : exc compute_exp β) :
    do_snd p s = (res,s') → s = s' ∧
      ∃ q, res = M_success q ∧ SUBSET (cexp_consts q) (cexp_consts p) := by
  cases p <;>
    simp only [do_snd, st_ex_return, Prod.mk.injEq] <;>
    rintro ⟨rfl, rfl⟩ <;>
    refine ⟨rfl, _, rfl, ?_⟩
  all_goals simp [cexp_consts, HOL.SUBSET, HOL.UNION]
  exact fun _ _ h => Or.inr h

/- HOL4: do_ispair p s = (res, s') ⇒
    s = s' ∧
    ∃q. res = M_success q ∧ cexp_consts q ⊆ cexp_consts p -/
theorem do_ispair_thm {α β : Type} [Nonempty α] [Nonempty β]
    (p : compute_exp) (s s' : α) (res : exc compute_exp β) :
    do_ispair p s = (res,s') → s = s' ∧
      ∃ q, res = M_success q ∧ SUBSET (cexp_consts q) (cexp_consts p) := by
  cases p <;>
    simp only [do_ispair, st_ex_return, Prod.mk.injEq] <;>
    rintro ⟨rfl, rfl⟩ <;>
    refine ⟨rfl, _, rfl, ?_⟩
  all_goals simp [cexp_consts, HOL.SUBSET, HOL.UNION]

/- HOL4: ∀tms tm.
    term_ok sig (FOLDL Comb tm tms) ⇒
      term_ok sig tm ∧
      EVERY (term_ok sig) tms -/
theorem term_ok_FOLDL_Comb (sg : holSyntax.sig) :
    ∀ tms tm, term_ok sg (FOLDL Comb tm tms) →
      term_ok sg tm ∧ EVERY (term_ok sg) tms := by
  intro tms
  induction tms with
  | nil => exact fun tm h => ⟨h, True.intro⟩
  | cons t ts ih =>
    intro tm h
    obtain ⟨hc,hs⟩ := ih (Comb tm t) h
    exact ⟨hc.1, hc.2.1, hs⟩

/- HOL4: ∀env cv.
    term_ok ctxt (cexp2term cv) ∧
    EVERY (term_ok ctxt o cexp2term) (MAP SND env) ⇒
      term_ok ctxt (cexp2term (subst env cv)) -/
theorem subst_term_ok (ctxt : holSyntax.sig) :
    ∀ (env : List (mlstring × compute_exp)) cv,
      term_ok ctxt (cexp2term cv) ∧ EVERY (term_ok ctxt ∘ cexp2term) (MAP Prod.snd env) →
        term_ok ctxt (cexp2term (subst env cv)) := by
  have comb_ok (f x : term) (hf : term_ok ctxt f) (hx : term_ok ctxt x)
      (a b : type) (hft : has_type f (Fun a b)) (hxt : has_type x a) :
      term_ok ctxt (Comb f x) := by
    rw [term_ok]
    exact ⟨hf, hx, ⟨b, has_type.comb hft hxt⟩⟩
  rw [forall_comm]
  apply Aux.M15PartC.exp_induction (P := fun cv => ∀ env,
    term_ok ctxt (cexp2term cv) ∧ EVERY (term_ok ctxt ∘ cexp2term) (MAP Prod.snd env) →
      term_ok ctxt (cexp2term (subst env cv)))
  case hVar =>
    intro s env h
    rcases h with ⟨hs,henv⟩
    rw [subst]
    cases hl : ALOOKUP env s with
    | none => simpa [cexp2term] using hs
    | some v =>
      have hv := Aux.M15PartC.every_snd_lookup (term_ok ctxt ∘ cexp2term) env s v henv hl
      simpa [cexp2term] using hv
  case hNum =>
    intro n env h
    simpa [subst, cexp2term] using h.1
  case hPair =>
    intro p q hp hq env h
    simp only [subst, cexp2term]
    rcases h with ⟨h,hv⟩
    simp only [cexp2term] at h
    rw [term_ok] at h
    have hi := h.left
    rw [term_ok] at hi
    have hp' := hp env ⟨hi.2.1,hv⟩
    have hq' := hq env ⟨h.right.1,hv⟩
    have hi' := comb_ok _ _ hi.1 hp' Cexp (Fun Cexp Cexp)
      has_type.const (cexp2term_has_type _)
    exact comb_ok _ _ hi' hq' Cexp Cexp
      (has_type.comb has_type.const (cexp2term_has_type _)) (cexp2term_has_type _)
  case hUop =>
    intro op p hp env h
    cases op <;> simp only [subst, cexp2term, uop2term] at h ⊢ <;> rw [term_ok] at h
    all_goals
      exact comb_ok _ _ h.1.1 (hp env ⟨h.1.2.1,h.2⟩) Cexp Cexp
        has_type.const (cexp2term_has_type _)
  case hBinop =>
    intro op p q hp hq env h
    cases op <;> simp only [subst, cexp2term, bop2term] at h ⊢
    all_goals
      rcases h with ⟨h,hv⟩
      rw [term_ok] at h
      have hi := h.left
      rw [term_ok] at hi
      have hp' := hp env ⟨hi.2.1,hv⟩
      have hq' := hq env ⟨h.right.1,hv⟩
      have hi' := comb_ok _ _ hi.1 hp' Cexp (Fun Cexp Cexp)
        has_type.const (cexp2term_has_type _)
      exact comb_ok _ _ hi' hq' Cexp Cexp
        (has_type.comb has_type.const (cexp2term_has_type _)) (cexp2term_has_type _)
  case hIf =>
    intro p q r hp hq hr env h
    simp only [subst, cexp2term]
    rcases h with ⟨h,hv⟩
    simp only [cexp2term] at h
    rw [term_ok] at h
    have hi := h.left
    rw [term_ok] at hi
    have hip := hi.1
    rw [term_ok] at hip
    have hp' := hp env ⟨hip.2.1,hv⟩
    have hq' := hq env ⟨hi.2.1,hv⟩
    have hr' := hr env ⟨h.right.1,hv⟩
    have hi' := comb_ok _ _ hip.1 hp' Cexp (Fun Cexp (Fun Cexp Cexp))
      has_type.const (cexp2term_has_type _)
    have hi'' := comb_ok _ _ hi' hq' Cexp (Fun Cexp Cexp)
      (has_type.comb has_type.const (cexp2term_has_type _)) (cexp2term_has_type _)
    exact comb_ok _ _ hi'' hr' Cexp Cexp
      (has_type.comb (has_type.comb has_type.const (cexp2term_has_type _))
        (cexp2term_has_type _)) (cexp2term_has_type _)
  case hLet =>
    intro s p q hp hq env h
    simp only [subst, cexp2term]
    rcases h with ⟨h,hv⟩
    simp only [cexp2term] at h
    rw [term_ok] at h
    have hi := h.left
    rw [term_ok] at hi
    have habs := hi.2.1
    rw [term_ok] at habs
    rcases habs with ⟨x,ty,hs,hty,hq0⟩
    cases hs
    have hq' := hq (FILTER (fun p : mlstring × compute_exp => p.1 ≠ s) env)
      ⟨hq0, Aux.M15PartC.every_snd_filter
      (term_ok ctxt ∘ cexp2term) (fun p : mlstring × compute_exp => p.1 ≠ s) env hv⟩
    have habs' : term_ok ctxt (Abs (holSyntax.Var s Cexp)
        (cexp2term (subst (FILTER (fun p => p.1 ≠ s) env) q))) := by
      exact ⟨s, Cexp, rfl, hty, hq'⟩
    have hi' := comb_ok _ _ hi.1 habs' (Fun Cexp Cexp) (Fun Cexp Cexp)
      has_type.const (has_type.abs (cexp2term_has_type _))
    exact comb_ok _ _ hi' (hp env ⟨h.right.1,hv⟩) Cexp Cexp
      (has_type.comb has_type.const (has_type.abs (cexp2term_has_type _)))
      (cexp2term_has_type _)
  case hApp =>
    intro f cs ih env h
    have fold_ok : ∀ (xs : List compute_exp) (head : term) (n : Nat),
        n = xs.length → term_ok ctxt head → has_type head (app_type n) →
        EVERY (fun c => term_ok ctxt (cexp2term (subst env c))) xs →
        term_ok ctxt (FOLDL Comb head (MAP cexp2term (MAP (subst env) xs))) := by
      intro xs
      induction xs with
      | nil =>
        intro head n hn hh ht he
        simpa [FOLDL] using hh
      | cons c cs ihcs =>
        intro head n hn hh ht he
        have hn' : n = Nat.succ cs.length := by
          simpa [List.length_cons] using hn
        have hct := he.1
        have hrest := he.2
        have hhead : has_type head (Fun Cexp (app_type cs.length)) := by
          rw [← (app_type_thm cs.length).2, ← hn']
          exact ht
        have hc : has_type (cexp2term (subst env c)) Cexp :=
          cexp2term_has_type _
        have hcomb := comb_ok head (cexp2term (subst env c)) hh
          hct Cexp (app_type cs.length) hhead hc
        have hcomb_ty : has_type (Comb head (cexp2term (subst env c)))
            (app_type cs.length) := has_type.comb hhead hc
        have htail := ihcs (Comb head (cexp2term (subst env c)))
          cs.length rfl hcomb hcomb_ty hrest
        simpa [FOLDL, List.map_map, Function.comp_def] using htail
    rcases h with ⟨h,hv⟩
    have hfold := h
    simp only [cexp2term] at hfold
    have hf := term_ok_FOLDL_Comb ctxt (MAP cexp2term cs)
      (Const f (app_type cs.length)) hfold
    have hargs : EVERY (fun c => term_ok ctxt (cexp2term (subst env c))) cs := by
      rw [Aux.M15PartC.every_iff]
      intro c hc
      have hc' : cexp2term c ∈ MAP cexp2term cs :=
        List.mem_map.mpr ⟨c, hc, rfl⟩
      exact ih c hc env ⟨(Aux.M15PartC.every_iff _ _).mp hf.2 _ hc', hv⟩
    simpa [subst, cexp2term, List.map_map, Function.comp_def] using
      (fold_ok cs (Const f (app_type cs.length)) cs.length rfl hf.1
        has_type.const hargs)

/- HOL4: ∀opn x y s z s'.
    do_arith opn x y s = (M_success z, s') ⇒ cexp_value z -/
theorem do_arith_value {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ opn x y (s : α) z s', do_arith (ε := β) opn x y s = (M_success z,s') → cexp_value z := by
  intro opn x y s z s'
  cases x <;> cases y <;>
    simp only [do_arith, st_ex_return, Prod.mk.injEq, exc.M_success.injEq] <;>
    rintro ⟨rfl, _⟩ <;> trivial

/- HOL4: ∀opn x y s z s'.
    do_reln opn x y s = (M_success z, s') ⇒ cexp_value z -/
theorem do_reln_value {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ opn x y (s : α) z s', do_reln (ε := β) opn x y s = (M_success z,s') → cexp_value z := by
  intro opn x y s z s'
  cases x <;> cases y <;>
    simp only [do_reln, st_ex_return, Prod.mk.injEq, exc.M_success.injEq] <;>
    rintro ⟨rfl, _⟩ <;> trivial

/- HOL4: do_eq (x:compute_exp) y (s:'a) = (M_success z, s') ⇒ cexp_value z -/
theorem do_eq_value {α β : Type} [Nonempty α] [Nonempty β]
    (x y : compute_exp) (s s' : α) (z : compute_exp) :
    do_eq (ε := β) x y s = (M_success z,s') → cexp_value z := by
  simp only [do_eq, st_ex_return, Prod.mk.injEq, exc.M_success.injEq]
  rintro ⟨rfl, _⟩
  trivial

/- HOL4: ∀bop x y z s s'.
    do_binop bop x y s = (M_success z, s') ⇒ cexp_value z -/
theorem do_binop_value {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ bop x y z (s : α) s', do_binop (ε := β) bop x y s = (M_success z,s') → cexp_value z := by
  intro bop x y z s s'
  cases bop <;> simp only [do_binop]
  all_goals first | exact do_arith_value _ _ _ _ _ _ | exact do_reln_value _ _ _ _ _ _ | exact do_eq_value _ _ _ _ _

/- HOL4: (∀ck ceqs cv s x s'.
    compute_eval ck ceqs cv s = (M_success x, s') ⇒ cexp_value x) ∧
  (∀ck ceqs cvs s xs s'.
    compute_eval_list ck ceqs cvs s = (M_success xs, s') ⇒ EVERY cexp_value xs) -/
theorem compute_eval_value :
    (∀ ck ceqs cv s x s', compute_eval ck ceqs cv s = (M_success x,s') → cexp_value x) ∧
    (∀ ck ceqs cvs s xs s', compute_eval_list ck ceqs cvs s = (M_success xs,s') →
      EVERY cexp_value xs) := by
  have hu : ∀ u p (s : hol_refs) x s', cexp_value p →
      do_uop (ε := hol_exn) u p s = (M_success x,s') → cexp_value x := by
    intro u p s x s' hv he
    cases u <;> cases p <;>
      simp_all [do_uop, do_fst, do_snd, do_ispair, st_ex_return, cexp_value]
    all_goals obtain ⟨rfl,rfl⟩ := he; trivial
  have main : ∀ ck ceqs cv s x s', compute_eval ck ceqs cv s = (M_success x,s') → cexp_value x := by
    intro ck
    induction ck using Nat.strongRecOn with
    | ind ck ih =>
      intro eqs
      apply Aux.M15PartC.exp_induction
      case hVar => intro n s x s' he; rw [compute_eval] at he; cases he
      case hNum =>
        intro n s x s' he
        rw [compute_eval] at he
        cases he
        trivial
      case hPair =>
        intro p q hp hq s x s' he
        rw [compute_eval] at he
        obtain ⟨a,t,ha,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
        obtain ⟨b,u,hb,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
        cases he
        exact ⟨hp _ _ _ ha,hq _ _ _ hb⟩
      case hUop =>
        intro op p hp s x s' he
        rw [compute_eval] at he
        obtain ⟨a,t,ha,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
        exact hu op a t x s' (hp _ _ _ ha) he
      case hBinop =>
        intro op p q hp hq s x s' he
        rw [compute_eval] at he
        obtain ⟨a,t,ha,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
        obtain ⟨b,u,hb,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
        exact do_binop_value op a b x u s' he
      case hIf =>
        intro p q r hp hq hr s x s' he
        rw [compute_eval] at he
        obtain ⟨a,t,ha,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
        cases a <;> try (simp only [error] at he; cases he)
        · exact hr _ _ _ he
        · rename_i n
          cases n with
          | zero => exact hr _ _ _ he
          | succ n => exact hq _ _ _ he
      case hLet =>
        intro n p q hp hq s x s' he
        rw [compute_eval] at he
        split at he
        · simp only [timeout] at he; cases he
        · obtain ⟨a,t,ha,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
          exact ih (ck-1) (by omega) _ _ _ _ _ he
      case hApp =>
        intro f cs hc s x s' he
        rw [compute_eval] at he
        split at he
        · simp only [timeout] at he; cases he
        · obtain ⟨a,t,ha,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
          obtain ⟨b,u,hb,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
          obtain ⟨vs,w,hvs,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
          exact ih (ck-1) (by omega) _ _ _ _ _ he
  refine ⟨main,?_⟩
  intro ck eqs cvs
  induction cvs with
  | nil => intro s xs s' he; rw [compute_eval_list] at he; cases he; trivial
  | cons c cs ih =>
    intro s xs s' he
    rw [compute_eval_list] at he
    obtain ⟨a,t,ha,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
    obtain ⟨bs,u,hbs,he⟩ := Aux.M15PartC.bind_success _ _ _ _ _ he
    cases he
    exact ⟨main _ _ _ _ _ _ ha,ih _ _ _ hbs⟩

/- HOL4: STATE ctxt s ∧
  TERM ctxt tm ∧
  TERM ctxt tm' ⇒
  dest_binary tm' tm s = (res,s') ⇒
    s' = s ∧
    ∀l r. res = M_success (l,r) ⇒
          TERM ctxt l ∧ TERM ctxt r ∧
          tm = Comb (Comb tm' l) r -/
theorem dest_binary_thm (ctxt : List update) (s s' : hol_refs) (tm tm' : term)
    (res : exc (term × term) hol_exn) :
    STATE ctxt s ∧ TERM ctxt tm ∧ TERM ctxt tm' →
    dest_binary tm' tm s = (res,s') →
      s' = s ∧ ∀ l r, res = M_success (l,r) →
        TERM ctxt l ∧ TERM ctxt r ∧ tm = Comb (Comb tm' l) r := by
  rintro ⟨_,htm,_⟩ he
  cases tm with
  | Comb f r =>
    cases f with
    | Comb c l =>
      cases c with
      | Const n ty =>
        rw [dest_binary] at he
        split at he
        · rename_i hc
          subst tm'
          cases he
          refine ⟨rfl,?_⟩
          intro l' r' hr
          cases hr
          exact ⟨htm.1.2.1,htm.2.1,rfl⟩
        · cases he
          exact ⟨rfl,fun _ _ h => nomatch h⟩
      | _ =>
        change holKernel.failwith (mlit "dest_binary") s = (res,s') at he
        cases he
        exact ⟨rfl,fun _ _ h => nomatch h⟩
    | _ =>
      change holKernel.failwith (mlit "dest_binary") s = (res,s') at he
      cases he
      exact ⟨rfl,fun _ _ h => nomatch h⟩
  | _ =>
    change holKernel.failwith (mlit "dest_binary") s = (res,s') at he
    cases he
    exact ⟨rfl,fun _ _ h => nomatch h⟩

/- HOL4: STATE ctxt s ∧
  TERM ctxt tm ⇒
  dest_numeral tm s = (res,s') ⇒
    s' = s ∧
    ∀n. res = M_success n ⇒
        (numeral_thy_ok (thyof ctxt) ⇒ typeof tm = Num) ∧
        ∃tm'. tm = _NUMERAL tm' ∧ dest_num tm' = SOME n -/
theorem dest_numeral_thm (ctxt : List update) (s s' : hol_refs) (tm : term) (res : exc Nat hol_exn) :
    STATE ctxt s ∧ TERM ctxt tm →
    dest_numeral tm s = (res,s') →
      s' = s ∧ ∀ n, res = M_success n →
        (numeral_thy_ok (thyof ctxt) → typeof tm = NumTy) ∧
        ∃ tm', tm = _NUMERAL tm' ∧ dest_num tm' = some n := by
  rintro _ he
  cases tm with
  | Comb f r =>
    cases f with
    | Const c ty =>
      rw [dest_numeral] at he
      split at he
      · rename_i hc
        cases hr : dest_num r with
        | none => rw [hr] at he; cases he; exact ⟨rfl,fun _ h => nomatch h⟩
        | some k =>
          rw [hr] at he
          cases he
          refine ⟨rfl,fun n hn => ?_⟩
          cases hn
          rw [hc]
          exact ⟨fun _ => rfl,r,rfl,hr⟩
      · cases he
        exact ⟨rfl,fun _ h => nomatch h⟩
    | _ =>
      change holKernel.failwith (mlit "dest_numeral") s = (res,s') at he
      cases he
      exact ⟨rfl,fun _ h => nomatch h⟩
  | _ =>
    change holKernel.failwith (mlit "dest_numeral") s = (res,s') at he
    cases he
    exact ⟨rfl,fun _ h => nomatch h⟩

/- HOL4: numeral_thy_ok (thyof ctxt) ⇒
    TERM ctxt (num2bit x) -/
theorem num2bit_thm (ctxt : List update) (x : Nat) :
    numeral_thy_ok (thyof ctxt) → TERM ctxt (num2bit x) := by
  intro h
  exact num2bit_term_ok (thyof ctxt) x h

/- HOL4: numeral_thy_ok thy ⇒
  ∀x y.
    dest_num x = SOME y ⇒
      (thy,[]) |- num2bit y === x -/
theorem dest_num_num2bit (thy : holSyntax.thy) :
    numeral_thy_ok thy → ∀ x y, dest_num x = some y → proves (thy,[]) (num2bit y === x) := by
  exact Aux.M15PartE.dest_num_sound

/- HOL4: dest_numeral (_NUMERAL x) s = (M_success y, s') ∧
  numeral_thy_ok (thyof s.the_context) ⇒
    s = s' ∧ (thyof s.the_context,[]) |- num2bit y === x -/
theorem num2bit_dest_numeral (x : term) (y : Nat) (s s' : hol_refs) :
    dest_numeral (_NUMERAL x) s = (M_success y,s') ∧ numeral_thy_ok (thyof s.the_context) →
      s = s' ∧ proves (thyof s.the_context,[]) (num2bit y === x) := by
  rintro ⟨he,hn⟩
  rw [dest_numeral, if_pos rfl] at he
  cases hr : dest_num x with
  | none => rw [hr] at he; cases he
  | some k =>
    rw [hr] at he
    cases he
    exact ⟨rfl,dest_num_num2bit _ hn _ _ hr⟩

/- HOL4: dest_numeral_opt x = SOME y ∧
  compute_thy_ok thy ⇒
    (thy,[]) |- cexp2term (Num y) === _CEXP_NUM x -/
theorem cexp2term_dest_numeral_opt (x : term) (y : Nat) (thy : holSyntax.thy) :
    dest_numeral_opt x = some y ∧ compute_thy_ok thy →
      proves (thy,[]) (cexp2term (compute_syntax.Num y) === _CEXP_NUM x) := by
  exact fun h => Aux.M15PartE.dest_numeral_opt_sound h.2 h.1

/- HOL4: compute_thy_ok thy ⇒
    ∀tm cv.
      dest_cexp tm = SOME cv ⇒
      term_ok (sigof thy) tm ⇒
        (thy,[]) |- cexp2term cv === tm ∧
        typeof tm = Cexp -/
theorem dest_cexp_thm (thy : holSyntax.thy) :
    compute_thy_ok thy → ∀ tm cv, dest_cexp tm = some cv → term_ok (sigof thy) tm →
      proves (thy,[]) (cexp2term cv === tm) ∧ typeof tm = Cexp := by
  intro h tm cv hd ok
  have hp := Aux.M15PartE.dest_cexp_sound h _ tm rfl cv hd ok
  exact ⟨hp,(Aux.M15PartE.eqv_ok hp).2.2.trans (cexp2term_typeof cv)⟩

/- HOL4: ∀xs n.
    (∀x y. f x = f y ⇒ x = y) ⇒
      ALOOKUP (MAP (λ(k,v). (f k, g v)) xs) (f n) =
      ALOOKUP (MAP (λ(k,v). (k, g v)) xs) n -/
theorem ALOOKUP_MAP_3 {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (f : α → β) (g : γ → δ) :
    ∀ (xs : List (α × γ)) n, (∀ x y, f x = f y → x = y) →
      ALOOKUP (MAP (fun (k,v) => (f k,g v)) xs) (f n) =
      ALOOKUP (MAP (fun (k,v) => (k,g v)) xs) n := by
  intro xs n hf
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    have he : f k = f n ↔ k = n := ⟨hf k n, congrArg f⟩
    simp [MAP, ALOOKUP, he, ih]

/- HOL4: ∀v. cexp_value v ⇒ cexp_vars v = {} -/
theorem cexp_value_closed : ∀ v, cexp_value v → cexp_vars v = EMPTY := by
  intro v
  induction v using compute_exp.rec (motive_2 := fun _ => True) with
  | Pair p q hp hq =>
    intro h
    simp only [cexp_value] at h
    rw [cexp_vars, hp h.1, hq h.2]
    funext x
    exact propext ⟨fun h => h.elim id id, Or.inl⟩
  | Num n => intro _; rw [cexp_vars]; rfl
  | Var n => exact False.elim
  | App f cs ih => exact False.elim
  | If p q r hp hq hr => exact False.elim
  | Let s p q hp hq => exact False.elim
  | Uop op p hp => exact False.elim
  | Binop op p q hp hq => exact False.elim
  | _ => trivial

/- HOL4: ∀env v.
    EVERY cexp_value (MAP SND env) ⇒
      cexp_vars (subst env v) = cexp_vars v DIFF set (MAP FST env) -/
theorem closed_subst :
    ∀ (env : List (mlstring × compute_exp)) v, EVERY cexp_value (MAP Prod.snd env) →
      cexp_vars (subst env v) = DIFF (cexp_vars v) (LIST_TO_SET (MAP Prod.fst env)) := by
  suffices h : ∀ v env, EVERY cexp_value (MAP Prod.snd env) → ∀ x,
      cexp_vars (subst env v) x ↔ cexp_vars v x ∧ x ∉ env.map Prod.fst by
    intro env v hv
    exact funext (fun x => propext (h v env hv x))
  apply Aux.M15PartC.exp_induction
  case hVar =>
    intro s env hv x
    rw [subst]
    cases hl : ALOOKUP env s with
    | none =>
      have hn := (Aux.M15PartC.lookup_none env s).mp hl
      simp only [Option.getD_none, cexp_vars]
      grind
    | some v =>
      have hc := cexp_value_closed v (Aux.M15PartC.every_snd_lookup _ env s v hv hl)
      have hm : s ∈ env.map Prod.fst := List.mem_map.mpr ⟨(s,v),Aux.M15PartC.lookup_mem env s v hl,rfl⟩
      simp only [Option.getD_some, hc, EMPTY, cexp_vars]
      grind
  case hLet =>
    intro s p q hp hq env hv x
    rw [subst, cexp_vars, cexp_vars]
    simp only [UNION, DIFF, hp env hv x,
      hq _ (Aux.M15PartC.every_snd_filter _ _ _ hv) x, Aux.M15PartC.mem_keys_filter]
    grind
  case hApp =>
    intro f cs ih env hv x
    rw [subst, cexp_vars, cexp_vars]
    simp only [Aux.M15PartC.bigunion_map]
    constructor
    · rintro ⟨d,hd,hx⟩
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
      obtain ⟨hc',hn⟩ := (ih c hc env hv x).mp hx
      exact ⟨⟨c,hc,hc'⟩,hn⟩
    · rintro ⟨⟨c,hc,hx⟩,hn⟩
      exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(ih c hc env hv x).mpr ⟨hx,hn⟩⟩
  all_goals intros
  all_goals simp_all only [subst, cexp_vars, UNION, DIFF]
  all_goals grind

/- HOL4: EVERY cexp_value (MAP SND env) ∧
  cexp_vars v ⊆ set (MAP FST env) ⇒
    cexp_vars (subst env v) = {} -/
theorem closed_subst' (env : List (mlstring × compute_exp)) (v : compute_exp) :
    EVERY cexp_value (MAP Prod.snd env) ∧ SUBSET (cexp_vars v) (LIST_TO_SET (MAP Prod.fst env)) →
      cexp_vars (subst env v) = EMPTY := by
  rintro ⟨hv,hs⟩
  rw [closed_subst env v hv]
  funext x
  apply propext
  exact ⟨fun h => h.2 (hs x h.1), False.elim⟩

/- HOL4: ∀tms t.
    FOLDL Comb (VSUBST is t) (MAP (VSUBST is) tms) =
    VSUBST is (FOLDL Comb t tms) -/
theorem VSUBST_FOLDL_Comb_push (sub : List (term × term)) :
    ∀ tms t, FOLDL Comb (VSUBST sub t) (MAP (VSUBST sub) tms) =
      VSUBST sub (FOLDL Comb t tms) := by
  intro tms
  induction tms with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro t
    simpa only [MAP, List.map_cons, FOLDL, List.foldl_cons, VSUBST] using ih (Comb t x)

/- HOL4: VSUBST is (bop2term bop x y) = bop2term bop (VSUBST is x) (VSUBST is y) -/
theorem VSUBST_bop2term (sub : List (term × term)) (bop : binop) (x y : term) :
    VSUBST sub (bop2term bop x y) = bop2term bop (VSUBST sub x) (VSUBST sub y) := by
  cases bop <;> rfl

/- HOL4: VSUBST is (uop2term uop x) = uop2term uop (VSUBST is x) -/
theorem VSUBST_uop2term (sub : List (term × term)) (op : uop) (x : term) :
    VSUBST sub (uop2term op x) = uop2term op (VSUBST sub x) := by
  cases op <;> rfl

/- HOL4: ∀ts v t.
    VFREE_IN v (FOLDL Comb t ts) ⇔ EXISTS (VFREE_IN v) ts ∨ VFREE_IN v t -/
theorem VFREE_IN_FOLDL :
    ∀ ts v t, VFREE_IN v (FOLDL Comb t ts) ↔ EXISTS (VFREE_IN v) ts ∨ VFREE_IN v t := by
  intro ts
  induction ts with
  | nil => simp [FOLDL, EXISTS]
  | cons x xs ih =>
    intro v t
    simpa only [FOLDL, List.foldl_cons, ih, VFREE_IN, EXISTS] using
      (show (EXISTS (VFREE_IN v) xs ∨ (VFREE_IN v t ∨ VFREE_IN v x)) ↔
        ((VFREE_IN v x ∨ EXISTS (VFREE_IN v) xs) ∨ VFREE_IN v t) by
          constructor <;> intro h <;> rcases h with h | h
          · exact Or.inl (Or.inr h)
          · exact h.elim Or.inr (fun h => Or.inl (Or.inl h))
          · exact h.elim (fun h => Or.inr (Or.inr h)) Or.inl
          · exact Or.inr (Or.inl h))

/- HOL4: ∀v. cexp_vars v = {n | VFREE_IN (Var n Cexp) (cexp2term v) } -/
theorem VFREE_IN_cexp_vars :
    ∀ v, cexp_vars v = fun n => VFREE_IN (holSyntax.Var n Cexp) (cexp2term v) := by
  suffices h : ∀ v n, cexp_vars v n ↔ VFREE_IN (holSyntax.Var n Cexp) (cexp2term v) from
    fun v => funext fun n => propext (h v n)
  apply Aux.M15PartC.exp_induction
  case hPair => intro p q hp hq n; simp [cexp_vars, cexp2term, VFREE_IN, UNION, hp, hq]
  case hNum => intro k n; simp [cexp_vars, cexp2term, VFREE_IN, Aux.M15PartE.num2bit_closed]
  case hVar => intro s n; simp [cexp_vars, cexp2term, VFREE_IN, eq_comm]
  case hApp =>
    intro f cs ih n
    rw [cexp_vars, Aux.M15PartC.bigunion_map, cexp2term]
    refine Iff.trans ?_ (VFREE_IN_FOLDL _ _ _).symm
    rw [Aux.PartA.existsMem]
    simp only [VFREE_IN, reduceCtorEq, or_false, List.mem_map]
    constructor
    · rintro ⟨c,hc,hv⟩; exact ⟨_,⟨c,hc,rfl⟩,(ih c hc n).mp hv⟩
    · rintro ⟨_,⟨c,hc,rfl⟩,hv⟩; exact ⟨c,hc,(ih c hc n).mpr hv⟩
  case hIf => intro p q r hp hq hr n; simp [cexp_vars, cexp2term, VFREE_IN, UNION, hp, hq, hr]
  case hLet =>
    intro s p q hp hq n
    simp only [cexp_vars, cexp2term, VFREE_IN, UNION, DIFF, hp, hq]
    grind
  case hUop => intro op p hp n; cases op <;> simp [cexp_vars, cexp2term, uop2term, VFREE_IN, hp]
  case hBinop =>
    intro op p q hp hq n
    cases op <;> simp [cexp_vars, cexp2term, bop2term, VFREE_IN, UNION, hp, hq]

/- HOL4: ∀env x.
    EVERY (λv. cexp_vars v = {}) (MAP SND env) ⇒
      cexp2term (subst env x) =
      VSUBST (MAP (λ(s,v). (cexp2term v, Var s Cexp)) env) (cexp2term x) -/
theorem subst_VSUBST :
    ∀ (env : List (mlstring × compute_exp)) x,
      EVERY (fun v => cexp_vars v = EMPTY) (MAP Prod.snd env) →
        cexp2term (subst env x) =
          VSUBST (MAP (fun (s,v) => (cexp2term v,holSyntax.Var s Cexp)) env) (cexp2term x) := by
  suffices h : ∀ x (env : List (mlstring × compute_exp)),
      EVERY (fun v => cexp_vars v = EMPTY) (MAP Prod.snd env) →
        cexp2term (subst env x) =
          VSUBST (MAP (fun (s,v) => (cexp2term v,holSyntax.Var s Cexp)) env) (cexp2term x) from
    fun env x => h x env
  apply Aux.M15PartC.exp_induction
  case hPair => intro p q hp hq env hv; simp only [subst, cexp2term, VSUBST, hp env hv, hq env hv]
  case hNum => intro k env _; simp only [subst, cexp2term, VSUBST, Aux.M15PartE.num2bit_subst]
  case hVar =>
    intro s env _
    rw [subst, cexp2term, VSUBST]
    induction env with
    | nil => simp [ALOOKUP, holSyntaxLib.REV_ASSOCD, cexp2term]
    | cons p env ih =>
      rcases p with ⟨k,v⟩
      by_cases hk : k = s
      · simp [ALOOKUP, holSyntaxLib.REV_ASSOCD, hk]
      · simpa [ALOOKUP, holSyntaxLib.REV_ASSOCD, hk] using ih (by rename_i h; exact h.2)
  case hApp =>
    intro f cs ih env hv
    rw [subst, cexp2term, cexp2term, ← VSUBST_FOLDL_Comb_push, VSUBST]
    simp only [MAP, List.map_map, List.length_map]
    congr 1
    exact List.map_congr_left fun c hc => ih c hc env hv
  case hIf =>
    intro p q r hp hq hr env hv
    simp only [subst, cexp2term, VSUBST, hp env hv, hq env hv, hr env hv]
  case hLet =>
    intro s p q hp hq env hv
    have hf : ∀ env : List (mlstring × compute_exp),
        FILTER (fun p : term × term => ¬ (p.2 = holSyntax.Var s Cexp))
          (MAP (fun (s,v) => (cexp2term v,holSyntax.Var s Cexp)) env) =
        MAP (fun (s,v) => (cexp2term v,holSyntax.Var s Cexp)) (FILTER (fun p => p.1 ≠ s) env) := by
      intro env
      induction env with
      | nil => rfl
      | cons p env ih =>
        rcases p with ⟨k,v⟩
        by_cases hk : k = s
        · simpa [FILTER, hk] using ih
        · simpa [FILTER, hk] using ih
    have hv' := Aux.M15PartC.every_snd_filter (fun v => cexp_vars v = EMPTY) (fun p => p.1 ≠ s) env hv
    simp only [subst, cexp2term, VSUBST, hp env hv, hq _ hv', hf]
    rw [if_neg]
    intro he
    obtain ⟨d,hd,hf,_⟩ := Aux.PartA.existsMem.mp he
    obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp hd
    have hc : cexp_vars v = EMPTY := (Aux.M15PartC.every_iff _ _).mp hv' v (List.mem_map.mpr ⟨(k,v),hm,rfl⟩)
    have hc' : cexp_vars v s := by rw [VFREE_IN_cexp_vars]; exact hf
    rw [hc] at hc'
    exact hc'
  case hUop => intro op p hp env hv; simp only [subst, cexp2term, VSUBST_uop2term, hp env hv]
  case hBinop => intro op p q hp hq env hv; simp only [subst, cexp2term, VSUBST_bop2term, hp env hv, hq env hv]

/- HOL4: ∀xs ys.
   ALL_DISTINCT xs ∧
   LENGTH xs = LENGTH ys ⇒
     MAP (subst (ZIP(xs,ys))) (MAP Var xs) = ys -/
theorem MAP_subst_MAP_Var :
    ∀ xs ys, ALL_DISTINCT xs ∧ LENGTH xs = LENGTH ys →
      MAP (subst (ZIP (xs,ys))) (MAP compute_syntax.Var xs) = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys <;> simp_all [MAP, LENGTH]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [LENGTH] at h
    | cons y ys =>
      have hd : x ∉ xs ∧ ALL_DISTINCT xs := h.1
      have hl : LENGTH xs = LENGTH ys := Nat.succ.inj h.2
      simp only [MAP, List.map_map, Function.comp_def] at ih ⊢
      simp only [List.map_cons, ZIP, subst, ALOOKUP, ite_true, Option.getD_some]
      congr 1
      apply Eq.trans (b := xs.map (fun a => subst (ZIP (xs,ys)) (compute_syntax.Var a)))
      · apply List.map_congr_left
        intro a ha
        have hn : x ≠ a := fun he => hd.1 (he ▸ ha)
        simp [subst, ALOOKUP, hn]
      · exact ih ys ⟨hd.2,hl⟩

/- HOL4: 0 SAFEDIV n = 0 -/
theorem SAFEDIV_0 (n : Nat) : SAFEDIV 0 n = 0 := by
  simp [SAFEDIV]

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- _NUMERAL (_SUC _0) === _SUC (_NUMERAL _0) -/
theorem NUMERAL_ONE (thy : holSyntax.thy) :
    numeral_thy_ok thy → proves (thy,[]) (_NUMERAL (_SUC _0) === _SUC (_NUMERAL _0)) := by
  intro h
  rcases numeral_thy_ok_terms_ok thy h with
    ⟨_, _, _, _, _, _, _, _, _, _, hzero, hsuc, _, _, _⟩
  have hnum : proves (thy,[]) (_NUMERAL _0 === _0) :=
    NUMERAL_eqn thy _0 ⟨h, hzero, has_type_0⟩
  have hnum' : proves (thy,[]) (_0 === _NUMERAL _0) :=
    holSyntaxExtra.sym_equation _ _ _ hnum
  have hcomb : proves (thy,[]) (_SUC _0 === _SUC (_NUMERAL _0)) := by
    apply MK_COMB_simple _SUC_TM _0 _SUC_TM (_NUMERAL _0) thy NumTy
    exact ⟨proves.REFL (numeral_thy_ok_theory_ok thy h) hsuc, hnum',
      holSyntaxExtra.term_ok_welltyped _ _ hsuc, holSyntaxExtra.term_ok_welltyped _ _ hzero, by simp [typeof]⟩
  exact trans_equation_simple thy (_NUMERAL (_SUC _0)) (_SUC _0) (_SUC (_NUMERAL _0)) ⟨
    NUMERAL_eqn thy (_SUC _0) ⟨h, (term_ok_SUC thy _0 h).2 ⟨hzero, has_type_0⟩,
      (SUC_has_type _0).2 has_type_0⟩, hcomb⟩

/- HOL4: compute_thy_ok thy ⇒
    term_ok (sigof thy) (cexp2term p) ∧
    term_ok (sigof thy) (cexp2term q) ∧
    (thy,[]) |- cexp2term p === cexp2term x ∧ cexp_value x ∧
    (thy,[]) |- cexp2term q === cexp2term y ∧ cexp_value y ∧
    do_binop bop x y s = (res, s') ⇒
      s' = s ∧
      ∃cv. res = M_success cv ∧
           (thy,[]) |- bop2term bop (cexp2term p) (cexp2term q) === cexp2term cv -/
theorem do_binop_thm {α β : Type} [Nonempty α] [Nonempty β] (thy : holSyntax.thy)
    (p q x y : compute_exp) (bop : binop) (s s' : α) (res : exc compute_exp β) :
    compute_thy_ok thy →
    term_ok (sigof thy) (cexp2term p) ∧ term_ok (sigof thy) (cexp2term q) ∧
    proves (thy,[]) (cexp2term p === cexp2term x) ∧ cexp_value x ∧
    proves (thy,[]) (cexp2term q === cexp2term y) ∧ cexp_value y ∧
    do_binop bop x y s = (res,s') →
      s' = s ∧ ∃ cv, res = M_success cv ∧
        proves (thy,[]) (bop2term bop (cexp2term p) (cexp2term q) === cexp2term cv) := by
  rintro h ⟨op,oq,hp,hx,hq,hy,he⟩
  obtain ⟨cv,h1,h2⟩ := Aux.M15PartE.binop_value h bop x y hx hy
    (Aux.M15PartE.eqv_ok hp).2.1 (Aux.M15PartE.eqv_ok hq).2.1
  rw [h1] at he
  cases he
  exact ⟨rfl,cv,rfl,Aux.M15PartE.eqv_trans (Aux.M15PartE.eqv_bop hp hq
    (bop2term_term_ok thy bop _ _ h ⟨cexp2term_typeof p,cexp2term_typeof q,op,oq⟩)) h2⟩

/- HOL4: compute_thy_ok thy ⇒
    term_ok (sigof thy) (cexp2term p) ∧
    (thy,[]) |- cexp2term p === cexp2term x ∧ cexp_value x ∧
    do_uop uop x s = (res, s') ⇒
      s' = s ∧
      ∃cv. res = M_success cv ∧
           (thy,[]) |- uop2term uop (cexp2term p)=== cexp2term cv -/
theorem do_uop_thm {α β : Type} [Nonempty α] [Nonempty β] (thy : holSyntax.thy)
    (p x : compute_exp) (op : uop) (s s' : α) (res : exc compute_exp β) :
    compute_thy_ok thy →
    term_ok (sigof thy) (cexp2term p) ∧
    proves (thy,[]) (cexp2term p === cexp2term x) ∧ cexp_value x ∧
    do_uop op x s = (res,s') →
      s' = s ∧ ∃ cv, res = M_success cv ∧
        proves (thy,[]) (uop2term op (cexp2term p) === cexp2term cv) := by
  rintro h ⟨ok,hp,hx,he⟩
  obtain ⟨cv,h1,h2⟩ := Aux.M15PartE.uop_value h op x hx (Aux.M15PartE.eqv_ok hp).2.1
  rw [h1] at he
  cases he
  exact ⟨rfl,cv,rfl,Aux.M15PartE.eqv_trans (Aux.M15PartE.eqv_uop hp
    (uop2term_term_ok thy op _ h ⟨cexp2term_typeof p,ok⟩)) h2⟩

/- HOL4: term_ok sig (bop2term bop tm1 tm2) ⇒
    term_ok sig tm1 ∧ term_ok sig tm2 -/
theorem term_ok_bop2term (sg : holSyntax.sig) (bop : binop) (tm1 tm2 : term) :
    term_ok sg (bop2term bop tm1 tm2) → term_ok sg tm1 ∧ term_ok sg tm2 := by
  cases bop <;> exact fun h => ⟨h.1.2.1, h.2.1⟩

/- HOL4: term_ok sig (uop2term uop tm) ⇒
    term_ok sig tm -/
theorem term_ok_uop2term (sg : holSyntax.sig) (op : uop) (tm : term) :
    term_ok sg (uop2term op tm) → term_ok sg tm := by
  cases op <;> exact fun h => h.2.1

/- HOL4: ∀cvs s. compute_eval_list ck eqs cvs s = map (compute_eval ck eqs) cvs s -/
theorem compute_eval_list_map (ck : Nat) (eqs : Equations) :
    ∀ cvs s, compute_eval_list ck eqs cvs s = compute_eval.map (compute_eval ck eqs) cvs s := by
  intro cvs
  induction cvs with
  | nil => simp only [compute_eval_list, compute_eval.map]; exact fun _ => rfl
  | cons c cs ih =>
    have he : compute_eval_list ck eqs cs = compute_eval.map (compute_eval ck eqs) cs := funext ih
    simp only [compute_eval_list, compute_eval.map, he]
    exact fun _ => rfl

/- HOL4: compute_thy_ok thy ⇒ is_std_sig (sigof thy) -/
theorem compute_thy_ok_is_std_sig (thy : holSyntax.thy) : compute_thy_ok thy → is_std_sig (sigof thy) := by
  exact fun h => h.1.1.1.2.2

/- HOL4: ∀eqs cv.
    cexp_value cv ⇒
    cexp_consts_ok eqs cv -/
theorem cexp_consts_ok_value {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (eqs : List (mlstring × List α × β)) cv, cexp_value cv → cexp_consts_ok eqs cv := by
  intro eqs cv
  induction cv using compute_exp.rec (motive_2 := fun _ => True) with
  | Pair p q hp hq =>
    intro h
    rw [cexp_consts_ok]
    exact ⟨hp h.1, hq h.2⟩
  | Num n => simp only [cexp_consts_ok, implies_true]
  | Var n => exact False.elim
  | App f cs ih => exact False.elim
  | If p q r hp hq hr => exact False.elim
  | Let s p q hp hq => exact False.elim
  | Uop op p hp => exact False.elim
  | Binop op p q hp hq => exact False.elim
  | _ => trivial

/- HOL4: ∀xs x.
    cexp_consts_ok eqs x ∧
    EVERY (cexp_consts_ok eqs) (MAP SND xs) ⇒
      cexp_consts_ok eqs (subst xs x) -/
theorem cexp_consts_ok_subst {α β : Type} [Nonempty α] [Nonempty β] (eqs : List (mlstring × List α × β)) :
    ∀ xs x, cexp_consts_ok eqs x ∧ EVERY (cexp_consts_ok eqs) (MAP Prod.snd xs) →
      cexp_consts_ok eqs (subst xs x) := by
  suffices h : ∀ x xs, cexp_consts_ok eqs x → EVERY (cexp_consts_ok eqs) (MAP Prod.snd xs) →
      cexp_consts_ok eqs (subst xs x) from fun xs x hx => h x xs hx.1 hx.2
  apply Aux.M15PartC.exp_induction
  case hVar =>
    intro s xs _ hs
    rw [subst]
    cases hl : ALOOKUP xs s with
    | none => trivial
    | some v => exact Aux.M15PartC.every_snd_lookup _ xs s v hs hl
  case hLet =>
    intro s p q hp hq xs hx hs
    rw [cexp_consts_ok] at hx
    rw [subst, cexp_consts_ok]
    exact ⟨hp xs hx.1 hs, hq _ hx.2 (Aux.M15PartC.every_snd_filter _ _ _ hs)⟩
  case hApp =>
    intro f cs ih xs hx hs
    rw [cexp_consts_ok] at hx
    rw [subst, cexp_consts_ok]
    refine ⟨?_,?_⟩
    · simpa only [List.length_map] using hx.1
    · intro c hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact ih d hd xs (hx.2 d hd) hs
  case hPair =>
    intro p q hp hq xs hx hs
    rw [cexp_consts_ok] at hx
    rw [subst, cexp_consts_ok]
    exact ⟨hp xs hx.1 hs, hq xs hx.2 hs⟩
  case hBinop =>
    intro op p q hp hq xs hx hs
    rw [cexp_consts_ok] at hx
    rw [subst, cexp_consts_ok]
    exact ⟨hp xs hx.1 hs, hq xs hx.2 hs⟩
  case hIf =>
    intro p q r hp hq hr xs hx hs
    rw [cexp_consts_ok] at hx
    rw [subst, cexp_consts_ok]
    exact ⟨hp xs hx.1 hs, hq xs hx.2.1 hs, hr xs hx.2.2 hs⟩
  case hUop =>
    intro op p hp xs hx hs
    rw [cexp_consts_ok] at hx
    rw [subst, cexp_consts_ok]
    exact hp xs hx hs
  case hNum => intro n xs _ _; rw [subst, cexp_consts_ok]; trivial

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) q ∧ term_ok (sigof thy) p ∧ term_ok (sigof thy) r ∧
  (thy,[]) |- p === r ∧ p has_type Cexp ∧ q has_type Cexp ⇒
    (thy,[]) |- _LET (Abs (Var s Cexp) q) p === VSUBST [(r,Var s Cexp)] q -/
theorem LET_VSUBST (thy : holSyntax.thy) (p q r : term) (s : mlstring) :
    compute_thy_ok thy ∧
    term_ok (sigof thy) q ∧ term_ok (sigof thy) p ∧ term_ok (sigof thy) r ∧
    proves (thy,[]) (p === r) ∧ has_type p Cexp ∧ has_type q Cexp →
      proves (thy,[]) (_LET (Abs (holSyntax.Var s Cexp) q) p === VSUBST [(r,holSyntax.Var s Cexp)] q) := by
  rintro ⟨h,oq,op,or,hp,tp,tq⟩
  have ht := compute_thy_ok_theory_ok thy h
  have hty : type_ok (thy_tysof thy) Cexp :=
    (compute_thy_ok_terms_ok thy h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have oa : term_ok (sigof thy) (Abs (holSyntax.Var s Cexp) q) := (term_ok.eq_4 ..).mpr ⟨s,Cexp,rfl,hty,oq⟩
  have ta : has_type (Abs (holSyntax.Var s Cexp) q) (Fun Cexp Cexp) := .abs tq
  have tr : has_type r Cexp := Aux.M15PartE.has_of or
    ((Aux.M15PartE.eqv_ok hp).2.2.trans (holSyntaxExtra.WELLTYPED_LEMMA _ _ tp))
  have e1 := LET_eqn thy _ p ⟨h,oa,op,ta,tp⟩
  have e2 := Aux.M15PartE.eqv_arg hp (Aux.M15PartE.ok_comb oa op ta tp)
  have e3 := Aux.M15PartE.eqv_inst (l := [(r,holSyntax.Var s Cexp)]) (by
    intro a b hm
    cases List.mem_singleton.mp hm
    exact ⟨s,Cexp,rfl,tr,or⟩) (proves.BETA (x := s) ht hty oq)
  have e4 : VSUBST [(r,holSyntax.Var s Cexp)] (Comb (Abs (holSyntax.Var s Cexp) q) (holSyntax.Var s Cexp)) =
      Comb (Abs (holSyntax.Var s Cexp) q) r := by
    simp [VSUBST, FILTER, EXISTS, holSyntaxLib.REV_ASSOCD, holSyntaxExtra.VSUBST_NIL]
  rw [e4] at e3
  exact Aux.M15PartE.eqv_trans e1 (Aux.M15PartE.eqv_trans e2 e3)

/- HOL4: compute_thy_ok thy ⇒
    ((∀ck eqs cv s res s' tm.
      compute_eval ck eqs cv s = (res, s') ∧
      term_ok (sigof thy) (cexp2term cv) ∧
      cexp_vars cv = {} ∧
      cexp_consts_ok eqs cv ∧
      ALL_DISTINCT (MAP FST eqs) ∧
      EVERY (λ(f,vs,cv).
        ALL_DISTINCT vs ∧
        cexp_consts_ok eqs cv ∧
        ∃r. (thy,[]) |- cexp2term (App f (MAP Var vs)) === r ∧
            dest_cexp r = SOME cv ∧
            cexp_vars cv ⊆ set vs) eqs ⇒
        s' = s ∧
        (∀err. res = M_failure err ⇒ err = Failure «timeout») ∧
        ∀cv'. res = M_success cv' ⇒
          (thy,[]) |- cexp2term cv === cexp2term cv') ∧
    (∀ck eqs cvs s res s' tm.
      compute_eval_list ck eqs cvs s = (res, s') ∧
      EVERY (term_ok (sigof thy)) (MAP cexp2term cvs) ∧
      EVERY (λcv. cexp_vars cv = {}) cvs ∧
      EVERY (cexp_consts_ok eqs) cvs ∧
      ALL_DISTINCT (MAP FST eqs) ∧
      EVERY (λ(f,vs,cv).
        ALL_DISTINCT vs ∧
        cexp_consts_ok eqs cv ∧
        ∃r. (thy,[]) |- cexp2term (App f (MAP Var vs)) === r ∧
            dest_cexp r = SOME cv ∧
            cexp_vars cv ⊆ set vs) eqs ⇒
        s' = s ∧
        (∀err. res = M_failure err ⇒ err = Failure «timeout») ∧
        ∀cvs'. res = M_success cvs' ⇒
          LIST_REL (λcv cv'. (thy,[]) |- cexp2term cv === cexp2term cv')
                    cvs cvs')) -/
theorem compute_eval_thm {α β : Type} [Nonempty α] [Nonempty β] (thy : holSyntax.thy) :
    compute_thy_ok thy →
    (∀ ck eqs cv s res s' (tm : α),
      compute_eval ck eqs cv s = (res,s') ∧
      term_ok (sigof thy) (cexp2term cv) ∧ cexp_vars cv = EMPTY ∧
      cexp_consts_ok eqs cv ∧ ALL_DISTINCT (MAP Prod.fst eqs) ∧
      EVERY (fun (f,vs,e) =>
        ALL_DISTINCT vs ∧ cexp_consts_ok eqs e ∧
        ∃ r, proves (thy,[]) (cexp2term (App f (MAP compute_syntax.Var vs)) === r) ∧
          dest_cexp r = some e ∧ SUBSET (cexp_vars e) (LIST_TO_SET vs)) eqs →
        s' = s ∧ (∀ err, res = M_failure err → err = Failure (mlit "timeout")) ∧
        ∀ cv', res = M_success cv' → proves (thy,[]) (cexp2term cv === cexp2term cv')) ∧
    (∀ ck eqs cvs s res s' (tm : β),
      compute_eval_list ck eqs cvs s = (res,s') ∧
      EVERY (term_ok (sigof thy)) (MAP cexp2term cvs) ∧
      EVERY (fun cv => cexp_vars cv = EMPTY) cvs ∧
      EVERY (cexp_consts_ok eqs) cvs ∧ ALL_DISTINCT (MAP Prod.fst eqs) ∧
      EVERY (fun (f,vs,e) =>
        ALL_DISTINCT vs ∧ cexp_consts_ok eqs e ∧
        ∃ r, proves (thy,[]) (cexp2term (App f (MAP compute_syntax.Var vs)) === r) ∧
          dest_cexp r = some e ∧ SUBSET (cexp_vars e) (LIST_TO_SET vs)) eqs →
        s' = s ∧ (∀ err, res = M_failure err → err = Failure (mlit "timeout")) ∧
        ∀ cvs', res = M_success cvs' →
          LIST_REL (fun cv cv' => proves (thy,[]) (cexp2term cv === cexp2term cv')) cvs cvs') := by
  intro h
  have main : ∀ eqs : Equations, ALL_DISTINCT (MAP Prod.fst eqs) →
      EVERY (fun (f,vs,e) =>
        ALL_DISTINCT vs ∧ cexp_consts_ok eqs e ∧
        ∃ r, proves (thy,[]) (cexp2term (App f (MAP compute_syntax.Var vs)) === r) ∧
          dest_cexp r = some e ∧ SUBSET (cexp_vars e) (LIST_TO_SET vs)) eqs → ∀ ck cv,
      term_ok (sigof thy) (cexp2term cv) → cexp_vars cv = EMPTY → cexp_consts_ok eqs cv → ∀ s,
        Aux.M15PartE.Sound s (fun v => proves (thy,[]) (cexp2term cv === cexp2term v))
          (compute_eval ck eqs cv s) := by
    intro eqs hd he
    have ht := compute_thy_ok_theory_ok thy h
    intro ck
    induction ck using Nat.strongRecOn with
    | ind ck ih =>
    have step : ∀ (env : List (mlstring × compute_exp)) e, ck ≠ 0 → term_ok (sigof thy) (cexp2term e) →
        cexp_consts_ok eqs e → (∀ v ∈ MAP Prod.snd env, cexp_value v ∧ term_ok (sigof thy) (cexp2term v)) →
        SUBSET (cexp_vars e) (LIST_TO_SET (MAP Prod.fst env)) → ∀ s,
        Aux.M15PartE.Sound s (fun v => proves (thy,[]) (cexp2term (subst env e) === cexp2term v))
          (compute_eval (ck-1) eqs (subst env e) s) := by
      intro env e hk ok hc hv hs s
      refine ih (ck-1) (by omega) _ (subst_term_ok _ _ _ ⟨ok,?_⟩) (closed_subst' _ _ ⟨?_,hs⟩)
        (cexp_consts_ok_subst _ _ _ ⟨hc,?_⟩) s
      · exact (Aux.M15PartC.every_iff _ _).mpr fun v hm => (hv v hm).2
      · exact (Aux.M15PartC.every_iff _ _).mpr fun v hm => (hv v hm).1
      · exact (Aux.M15PartC.every_iff _ _).mpr fun v hm => cexp_consts_ok_value _ _ (hv v hm).1
    have closedV : ∀ env : List (mlstring × compute_exp),
        (∀ v ∈ MAP Prod.snd env, cexp_value v ∧ term_ok (sigof thy) (cexp2term v)) →
        EVERY (fun v => cexp_vars v = EMPTY) (MAP Prod.snd env) :=
      fun env hv => (Aux.M15PartC.every_iff _ _).mpr fun v hm => cexp_value_closed v (hv v hm).1
    apply Aux.M15PartC.exp_induction
    case hVar =>
      intro n _ hv
      rw [cexp_vars] at hv
      exact ((congrFun hv n).mp rfl).elim
    case hNum =>
      intro n ok _ _ s
      rw [compute_eval]
      exact Aux.M15PartE.sound_ret (Aux.M15PartE.eqv_refl ht ok)
    case hPair =>
      intro p q hp hq ok hv hc s
      rw [cexp2term] at ok
      rw [cexp_vars] at hv
      obtain ⟨v1,v2⟩ := Aux.M15PartE.union_empty hv
      rw [cexp_consts_ok] at hc
      rw [compute_eval]
      refine Aux.M15PartE.sound_bind (hp ok.1.2.1 v1 hc.1 s) fun a _ ha => ?_
      refine Aux.M15PartE.sound_bind (hq ok.2.1 v2 hc.2 s) fun b _ hb => ?_
      refine Aux.M15PartE.sound_ret ?_
      simp only [cexp2term]
      exact Aux.M15PartE.eqv_two ha hb ok
    case hUop =>
      intro op p hp ok hv hc s
      rw [cexp2term] at ok
      rw [cexp_vars] at hv
      rw [cexp_consts_ok] at hc
      have op' := term_ok_uop2term _ _ _ ok
      rw [compute_eval]
      refine Aux.M15PartE.sound_bind (hp op' hv hc s) fun a ea ha => ?_
      rcases hr : do_uop op a s with ⟨r,t⟩
      obtain ⟨rfl,cv,rfl,hcv⟩ := do_uop_thm thy p a op s t r h ⟨op',ha,compute_eval_value.1 _ _ _ _ _ _ ea,hr⟩
      refine Aux.M15PartE.sound_ret ?_
      rw [cexp2term]
      exact hcv
    case hBinop =>
      intro op p q hp hq ok hv hc s
      rw [cexp2term] at ok
      rw [cexp_vars] at hv
      rw [cexp_consts_ok] at hc
      obtain ⟨op',oq'⟩ := term_ok_bop2term _ _ _ _ ok
      obtain ⟨v1,v2⟩ := Aux.M15PartE.union_empty hv
      rw [compute_eval]
      refine Aux.M15PartE.sound_bind (hp op' v1 hc.1 s) fun a ea ha => ?_
      refine Aux.M15PartE.sound_bind (hq oq' v2 hc.2 s) fun b eb hb => ?_
      rcases hr : do_binop op a b s with ⟨r,t⟩
      obtain ⟨rfl,cv,rfl,hcv⟩ := do_binop_thm thy p q a b op s t r h ⟨op',oq',ha,
        compute_eval_value.1 _ _ _ _ _ _ ea,hb,compute_eval_value.1 _ _ _ _ _ _ eb,hr⟩
      refine Aux.M15PartE.sound_ret ?_
      rw [cexp2term]
      exact hcv
    case hIf =>
      intro p q r hp hq hr ok hv hc s
      rw [cexp2term] at ok
      rw [cexp_vars] at hv
      rw [cexp_consts_ok] at hc
      have op : term_ok (sigof thy) (cexp2term p) := ok.1.1.2.1
      have oq : term_ok (sigof thy) (cexp2term q) := ok.1.2.1
      have or : term_ok (sigof thy) (cexp2term r) := ok.2.1
      obtain ⟨v12,v3⟩ := Aux.M15PartE.union_empty hv
      obtain ⟨v1,v2⟩ := Aux.M15PartE.union_empty v12
      have tq := cexp2term_has_type q
      have tr := cexp2term_has_type r
      rw [compute_eval]
      refine Aux.M15PartE.sound_bind (hp op v1 hc.1 s) fun a ea ha => ?_
      have hva := compute_eval_value.1 _ _ _ _ _ _ ea
      have e1 := Aux.M15PartE.eqv_three ha (Aux.M15PartE.eqv_refl ht oq) (Aux.M15PartE.eqv_refl ht or) ok
      have fin : ∀ {t : compute_exp}, proves (thy,[]) (_CEXP_IF (cexp2term a) (cexp2term q) (cexp2term r) === cexp2term t) →
          ∀ {o}, Aux.M15PartE.Sound s (fun v => proves (thy,[]) (cexp2term t === cexp2term v)) o →
          Aux.M15PartE.Sound s (fun v => proves (thy,[]) (cexp2term (.If p q r) === cexp2term v)) o := by
        intro t e2 o hs
        refine ⟨hs.1,hs.2.1,fun v hv => ?_⟩
        rw [cexp2term]
        exact Aux.M15PartE.eqv_trans e1 (Aux.M15PartE.eqv_trans e2 (hs.2.2 v hv))
      cases a with
      | Num n =>
        cases n with
        | zero =>
          refine fin ?_ (hr or v3 hc.2.2 s)
          rw [Aux.M15PartE.num_zero]
          exact CEXP_IF_eqn3 thy _ _ ⟨h,oq,or,tq,tr⟩
        | succ n =>
          refine fin ?_ (hq oq v2 hc.2.1 s)
          have hn := h.1
          have e3 : proves (thy,[]) (_NUMERAL (num2bit (n+1)) === _SUC (num2term n)) :=
            Aux.M15PartE.eqv_trans (Aux.M15PartE.eqv_numeral hn _) (num2bit_num2term thy hn (n+1))
          have o3 := (Aux.M15PartE.eqv_ok e1).2.1
          have e4 := Aux.M15PartE.eqv_arg e3 (Aux.M15PartE.ok_cexp_num h (Aux.M15PartE.ok_numeral hn (n+1))
            (Aux.M15PartE.ty_numeral (n+1)))
          rw [cexp2term] at o3 ⊢
          exact Aux.M15PartE.eqv_trans
            (Aux.M15PartE.eqv_three e4 (Aux.M15PartE.eqv_refl ht oq) (Aux.M15PartE.eqv_refl ht or) o3)
            (CEXP_IF_eqn1 thy _ _ _ ⟨h,num2term_term_ok thy n hn,oq,or,num2term_has_type n,tq,tr⟩)
      | Pair b c =>
        refine fin ?_ (hr or v3 hc.2.2 s)
        have o3 := (Aux.M15PartE.eqv_ok ha).2.1
        rw [cexp2term] at o3 ⊢
        exact CEXP_IF_eqn2 thy _ _ _ _ ⟨h,oq,or,o3.1.2.1,o3.2.1,tq,tr,cexp2term_has_type b,cexp2term_has_type c⟩
      | Var => exact hva.elim
      | App => exact hva.elim
      | If => exact hva.elim
      | Let => exact hva.elim
      | Uop => exact hva.elim
      | Binop => exact hva.elim
    case hLet =>
      intro n p q hp hq ok hv hc s
      rw [cexp2term] at ok
      rw [cexp_vars] at hv
      rw [cexp_consts_ok] at hc
      have op : term_ok (sigof thy) (cexp2term p) := ok.2.1
      have oq : term_ok (sigof thy) (cexp2term q) := by
        obtain ⟨_,_,_,_,o⟩ := (term_ok.eq_4 ..).mp ok.1.2.1; exact o
      obtain ⟨v1,v2⟩ := Aux.M15PartE.union_empty hv
      rw [compute_eval]
      by_cases hk : ck = 0
      · rw [if_pos hk]; exact Aux.M15PartE.sound_timeout
      rw [if_neg hk]
      refine Aux.M15PartE.sound_bind (hp op v1 hc.1 s) fun a ea ha => ?_
      have oa := (Aux.M15PartE.eqv_ok ha).2.1
      have hva : ∀ v ∈ MAP Prod.snd [(n,a)], cexp_value v ∧ term_ok (sigof thy) (cexp2term v) := by
        intro v hm
        cases List.mem_singleton.mp hm
        exact ⟨compute_eval_value.1 _ _ _ _ _ _ ea,oa⟩
      have hs := step [(n,a)] q hk oq hc.2 hva (fun x hx => by
        by_cases hn : x = n
        · exact List.mem_singleton.mpr hn
        · exact ((congrFun v2 x).mp ⟨hx,hn⟩).elim) s
      refine ⟨hs.1,hs.2.1,fun v hv => ?_⟩
      have e1 := LET_VSUBST thy (cexp2term p) (cexp2term q) (cexp2term a) n
        ⟨h,oq,op,oa,ha,cexp2term_has_type p,cexp2term_has_type q⟩
      have e2 := subst_VSUBST [(n,a)] q (closedV _ hva)
      have e3 := hs.2.2 v hv
      rw [e2] at e3
      rw [cexp2term]
      exact Aux.M15PartE.eqv_trans e1 e3
    case hApp =>
      intro f cs hcs ok hv hc s
      rw [cexp_consts_ok] at hc
      obtain ⟨⟨g,vs,e⟩,hm,hg⟩ := List.mem_map.mp hc.1
      obtain ⟨rfl,hl⟩ : f = g ∧ vs.length = cs.length := ⟨(congrArg Prod.fst hg).symm,congrArg Prod.snd hg⟩
      obtain ⟨dvs,ce,r,er,hr,hsub⟩ := (Aux.M15PartC.every_iff _ _).mp he _ hm
      rw [compute_eval]
      by_cases hk : ck = 0
      · rw [if_pos hk]; exact Aux.M15PartE.sound_timeout
      rw [if_neg hk]
      have h1 : option (ALOOKUP eqs) f s = (M_success (vs,e),s) := by
        rw [option, Aux.M15PartE.lookup_distinct hd hm]; rfl
      refine Aux.M15PartE.sound_step h1 ?_
      have h2 : check (vs.length = cs.length) s = (M_success (),s) := by rw [check, if_pos hl]; rfl
      refine Aux.M15PartE.sound_step h2 ?_
      have ok' := ok
      rw [cexp2term] at ok'
      have hlist := Aux.M15PartE.list_sound cs fun c hc' => hcs c hc'
        (Aux.M15PartE.fold_args ok' _ (List.mem_map.mpr ⟨c,hc',rfl⟩))
        (funext fun x => propext ⟨fun hx => (congrFun hv x).mp (by
          rw [cexp_vars]; exact (Aux.M15PartC.bigunion_map _ _ _).mpr ⟨c,hc',hx⟩),False.elim⟩) (hc.2 c hc')
      refine Aux.M15PartE.sound_bind (hlist s) fun ws ews hws => ?_
      have hlw : vs.length = ws.length := hl.trans (Aux.M15PartE.list_rel_length _ _ hws)
      have hvw := (Aux.M15PartC.every_iff _ _).mp (compute_eval_value.2 _ _ _ _ _ _ ews)
      have how : ∀ w ∈ ws, term_ok (sigof thy) (cexp2term w) := by
        intro w hw
        obtain ⟨c,_,hcw⟩ := Aux.M15PartE.list_rel_right _ _ hws w hw
        exact (Aux.M15PartE.eqv_ok hcw).2.1
      have hz1 := Aux.M15PartE.zip_fst vs ws hlw
      have hz2 := Aux.M15PartE.zip_snd vs ws hlw
      have hva : ∀ v ∈ MAP Prod.snd (ZIP (vs,ws)), cexp_value v ∧ term_ok (sigof thy) (cexp2term v) := by
        rw [hz2]; exact fun w hw => ⟨hvw w hw,how w hw⟩
      have ee := (dest_cexp_thm thy h r e hr (Aux.M15PartE.eqv_ok er).2.1).1
      have hs := step (ZIP (vs,ws)) e hk (Aux.M15PartE.eqv_ok ee).1 ce hva (by rw [hz1]; exact hsub) s
      refine ⟨hs.1,hs.2.1,fun v hv => ?_⟩
      have e1 := Aux.M15PartE.eqv_inst (l := MAP (fun (s,v) => (cexp2term v,holSyntax.Var s Cexp)) (ZIP (vs,ws))) (by
        intro a b hm
        obtain ⟨⟨x,w⟩,hw,hxw⟩ := List.mem_map.mp hm
        cases hxw
        exact ⟨x,Cexp,rfl,cexp2term_has_type w,(hva w (List.mem_map.mpr ⟨(x,w),hw,rfl⟩)).2⟩)
        (Aux.M15PartE.eqv_trans er (Aux.M15PartE.eqv_sym ee))
      have hz : List.map (subst (ZIP (vs,ws))) (List.map compute_syntax.Var vs) = ws :=
        MAP_subst_MAP_Var vs ws ⟨dvs,hlw⟩
      rw [← subst_VSUBST _ _ (closedV _ hva), ← subst_VSUBST _ _ (closedV _ hva), subst, hz] at e1
      have e0 : proves (thy,[]) (cexp2term (.App f cs) === cexp2term (.App f ws)) := by
        rw [cexp2term, cexp2term, ← Aux.M15PartE.list_rel_length _ _ hws]
        exact Aux.M15PartE.eqv_fold _ (Aux.M15PartE.list_rel_map _ _ hws)
          (Aux.M15PartE.eqv_refl ht (Aux.M15PartE.fold_head ok')) ok'
      exact Aux.M15PartE.eqv_trans e0 (Aux.M15PartE.eqv_trans e1 (hs.2.2 v hv))
  constructor
  · rintro ck eqs cv s res s' _ ⟨hr,ok,hv,hc,hd,he⟩
    have hs := main eqs hd he ck cv ok hv hc s
    rw [hr] at hs
    exact hs
  · rintro ck eqs cvs s res s' _ ⟨hr,ok,hv,hc,hd,he⟩
    rw [Aux.M15PartC.every_iff] at ok hv hc
    have hs := Aux.M15PartE.list_sound cvs (fun c hm => main eqs hd he ck c
      (ok _ (List.mem_map.mpr ⟨c,hm,rfl⟩)) (hv c hm) (hc c hm)) s
    rw [hr] at hs
    exact hs

end compute_evalProof
