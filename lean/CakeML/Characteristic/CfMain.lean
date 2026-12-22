import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.MlProg
import CakeML.Characteristic.CfHeaps
import CakeML.Characteristic.Cf
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Evaluate
import CakeML.Translator.EvaluateDec

noncomputable section
open Classical
namespace cfMain
open HOL cfHeapsBase set_sep semanticPrimitives mlstring
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀Q. FFI_part_hprop Q ⇔ ∀h. Q h ⇒ ∃s u ns us. FFI_part s u ns us ∈ h -/
def FFI_part_hprop (q : hprop) := ∀ h, q h → ∃ s u ns us, FFI_part s u ns us ∈ h


open ast «namespace» ffi ml_prog evaluateProps evaluate_dec cfStore cfApp
open ml_translator hiding Eq And

/- HOL4: Decls env1 st1 prog env2 st2 ==>
 lookup_var fname env2 = SOME fv ==>
  app p fv [Conv NONE []] P (POSTv uv. &UNIT_TYPE () uv * Q) ==>
    SPLIT (st2heap p st2) (h1,h2) /\ P h1 ==>
    ∃st3.
      (?ck1 ck2. evaluate_dec_list (st1 with clock := ck1) env1
                   (SNOC ^main_call prog) =
                   (st3 with clock := ck2, Rval env2)) /\
      (?h3 h4. SPLIT3 (st2heap p st3) (h3,h2,h4) /\ Q h3) -/
theorem call_main_thm1 (env1 env2 : sem_env v) (st1 st2 : state φ)
    (prog : List dec) (fname : varN) (fv : v) (p : ffi_proj φ)
    (P Q : hprop) (h1 h2 : heap) :
    Decls env1 st1 prog env2 st2 →
    lookup_var fname env2 = some fv →
    app p fv [Conv none []] P (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) Q) →
    SPLIT (st2heap p st2) (h1, h2) ∧ P h1 →
    ∃ st3 : state φ,
      (∃ ck1 ck2, evaluate_dec_list { st1 with clock := ck1 } env1
        (SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Var (Short fname), Con none []])) prog) =
          ({ st3 with clock := ck2 }, Rval env2)) ∧
      (∃ h3 h4, SPLIT3 (st2heap p st3) (h3, h2, h4) ∧ Q h3) := by
  rintro ⟨_,_,i,j,h⟩ l a ⟨sp,hp⟩
  rw [app] at a
  obtain ⟨env,body,r,u,g,b,hs,op,post,ev⟩ := a h1 h2 st2 sp hp
  cases r <;> simp only [POSTv,POST,set_sep.cond] at post <;> try exact False.elim post.2
  rename_i x
  obtain ⟨m,n,⟨he,_⟩,⟨rfl,hx⟩,hq⟩ := post
  have hn : n = u := by funext z; simpa [UNION,EMPTY] using congrFun he z
  subst n
  change x = Conv none [] at hx
  subst x
  obtain ⟨k,t,ev,_,_,ht⟩ := ev
  subst b
  unfold evaluate_ck at ev
  have h1' := evaluate_dec_list_add_to_clock _ _ _ _ _ (k+1) ⟨h,by simp⟩
  have h2' := evaluate_add_to_clock _ _ _ _ _ j ⟨ev,by simp⟩
  dsimp only at h1' h2'
  rw [show j+(k+1) = (k+j)+1 by omega] at h1'
  have look : nsLookup (env2 +++ env1).v (Short fname) = some fv := by
    change nsLookup (nsAppend env2.v env1.v) (Short fname) = _
    unfold lookup_var at l
    rw [nsLookup_nsAppend_Short,l]
  have sn (d : dec) (ds : List dec) : SNOC d ds = ds ++ [d] := by
    induction ds <;> simp [SNOC, *]
  refine ⟨t,⟨i+(k+1),t.clock+j,?_⟩,u,g,hs,hq⟩
  rw [sn,evaluate_dec_list_append,h1']
  simp only [evaluate_dec_list,pat_bindings,pats_bindings,ALL_DISTINCT,if_true]
  have args (s : state φ) : evaluate.evaluate s (env2 +++ env1)
      (REVERSE [Var (Short fname), Con none []]) = (s,Rval [Conv none [],fv]) := by
    change evaluate.evaluate s _ [Con none [],Var (Short fname)] = _
    rw [evaluate.evaluate]
    have var : evaluate.evaluate s (env2 +++ env1) [Var (Short fname)] = (s,Rval [fv]) := by
      rw [evaluate.evaluate,look]
    have nil : evaluate.evaluate s (env2 +++ env1) (REVERSE []) = (s,Rval []) := by change evaluate.evaluate s _ [] = _; rw [evaluate.evaluate]
    have con : evaluate.evaluate s (env2 +++ env1) [Con none []] = (s,Rval [Conv none []]) := by
      rw [evaluate.evaluate]
      rw [if_pos (by trivial),nil]
      rfl
    rw [con]
    simp [evaluate.fix_clock,var,HD]
  rw [evaluate.evaluate]
  rw [args]
  simp [evaluate.fix_clock,REVERSE,op,evaluate.dec_clock,h2']
  change Rval (extend_dec_env {v := nsEmpty,c := nsEmpty} env2) = _
  simp [extend_dec_env,(namespaceProps.nsAppend_nsEmpty _).2]

/- HOL4: !init_env inp prog st c r env2 s2.
     (?ck1 ck2. evaluate_dec_list (inp with clock := ck1) init_env prog =
                 (s2 with clock := ck2, Rval env2)) ==>
     (semantics_dec_list_determ inp init_env prog (Terminate Success s2.ffi.io_events)) -/
theorem prog_to_semantics_dec_list_determ :
    ∀ init_env (inp : state φ) prog (_st : α) (_c : β) (_r : γ) env2 (s2 : state φ),
      (∃ ck1 ck2, evaluate_dec_list { inp with clock := ck1 } init_env prog =
        ({ s2 with clock := ck2 }, Rval env2)) →
      semantics_dec_list_determ inp init_env prog (Terminate Success s2.ffi.io_events) := by
  rintro e st prog _ _ _ env s ⟨i,j,h⟩
  rw [semantics_dec_list_determ]
  exact ⟨i, s.ffi, Rval env, by simp [evaluate_dec_list_with_clock,h], by simp, rfl, by simp⟩

/- HOL4: ∀c. st with clock := a = st2 with clock := b ==>
      st with clock := c = st2 with clock := c -/
theorem clock_eq_lemma (st st2 : state φ) (a b : Nat) :
    ∀ c, { st with clock := a } = { st2 with clock := b } →
      { st with clock := c } = { st2 with clock := c } := by
  intro c h
  exact congrArg (fun s : state φ => {s with clock := c}) h

/- HOL4: st with clock := a = st2 with clock := b ==>
   semantics_dec_list_determ st env prog r = semantics_dec_list_determ st2 env prog r -/
theorem state_eq_semantics_dec_list_determ (st st2 : state φ) (a b : Nat)
    (env : sem_env v) (prog : List dec) (r : behaviour) :
    { st with clock := a } = { st2 with clock := b } →
    (semantics_dec_list_determ st env prog r ↔ semantics_dec_list_determ st2 env prog r) := by
  intro h
  have eq : evaluate_dec_list_with_clock st env = evaluate_dec_list_with_clock st2 env := by
    funext k ds
    unfold evaluate_dec_list_with_clock
    rw [clock_eq_lemma st st2 a b k h]
  cases r <;> simp only [semantics_dec_list_determ, eq]

/- HOL4: ∀prog1 init_env decl st1 c outcome events env2 st2.
    Decls init_env st1 prog1 env2 st2 ∧
    semantics_dec_list_determ st2 (merge_env env2 init_env) [decl] (Terminate outcome events)
    ==>
    semantics_dec_list_determ st1 init_env (SNOC decl prog1) (Terminate outcome events) -/
theorem prog_SNOC_semantics_dec_list_determ :
    ∀ prog1 init_env decl (st1 : state φ) (_c : α) outcome events env2 st2,
      Decls init_env st1 prog1 env2 st2 ∧
      semantics_dec_list_determ st2 (merge_env env2 init_env) [decl] (Terminate outcome events) →
      semantics_dec_list_determ st1 init_env (SNOC decl prog1) (Terminate outcome events) := by
  rintro xs env d s _ oc io e t ⟨⟨_,_,i,j,h⟩,g⟩
  rw [semantics_dec_list_determ] at g ⊢
  obtain ⟨k,f,r,hr,ho,hi,hn⟩ := g
  unfold evaluate_dec_list_with_clock at hr
  generalize hx : evaluate_dec_list {t with clock := k} (merge_env e env) [d] = z at hr
  obtain ⟨u,w⟩ := z
  injection hr with ef er
  subst f r
  have hw : w ≠ Rerr (Rabort Rtimeout_error) := by
    intro eq
    subst w
    simp at ho
  have h1 := evaluate_dec_list_add_to_clock _ _ _ _ _ k ⟨h,by simp⟩
  have h2 := evaluate_dec_list_add_to_clock _ _ _ _ _ j ⟨hx,hw⟩
  dsimp only at h1 h2
  rw [Nat.add_comm k j] at h2
  refine ⟨i+k,u.ffi,combine_dec_result e w,?_,?_,hi,?_⟩
  · have sn (l : List dec) : SNOC d l = l ++ [d] := by induction l <;> simp [SNOC, *]
    unfold evaluate_dec_list_with_clock
    rw [sn]
    rw [evaluate_dec_list_append, h1]
    simp only
    rw [show e +++ env = merge_env e env from rfl,h2]
  · cases w <;> simp [combine_dec_result] at ho ⊢ <;> assumption
  · cases w <;> simp_all only [combine_dec_result, ne_eq, reduceCtorEq, not_false_eq_true]

/- HOL4: FFI_part_hprop P \/ FFI_part_hprop Q ==> FFI_part_hprop (P * Q) -/
theorem FFI_part_hprop_STAR (P Q : hprop) :
    FFI_part_hprop P ∨ FFI_part_hprop Q → FFI_part_hprop (STAR P Q) := by
  rintro hp s ⟨a,b,⟨e,_⟩,h,g⟩
  change UNION a b = s at e
  subst s
  rcases hp with hp|hp
  · obtain ⟨x,y,n,t,k⟩ := hp a h
    exact ⟨x,y,n,t,Or.inl k⟩
  · obtain ⟨x,y,n,t,k⟩ := hp b g
    exact ⟨x,y,n,t,Or.inr k⟩

/- HOL4: (∀x. FFI_part_hprop (P x)) ⇒ FFI_part_hprop (SEP_EXISTS x. P x) -/
theorem FFI_part_hprop_SEP_EXISTS (P : α → hprop) :
    (∀ x, FFI_part_hprop (P x)) → FFI_part_hprop (SEP_EXISTS P) := by
  rintro h s ⟨x,g⟩
  exact h x s g

/- HOL4: Decls env1 st1 prog env2 st2 ==>
  lookup_var fname env2 = SOME fv ==>
  app (proj1, proj2) fv [Conv NONE []] P (POSTv uv. &UNIT_TYPE () uv * Q) ==>
  FFI_part_hprop Q ==>
  SPLIT (st2heap (proj1, proj2) st2) (h1,h2) /\ P h1
  ==>
  ∃st3.
    semantics_dec_list_determ st1 env1 (SNOC ^main_call prog)
      (Terminate Success st3.ffi.io_events) /\
    (∃h3 h4. SPLIT3 (st2heap (proj1, proj2) st3) (h3,h2,h4) /\ Q h3) /\
    call_FFI_rel^* st1.ffi st3.ffi -/
theorem call_main_thm2_determ (env1 env2 : sem_env v) (st1 st2 : state φ)
    (prog : List dec) (fname : varN) (fv : v)
    (proj1 : φ → fmap mlstring cfFFIType.ffi) (proj2 : List (List mlstring × ffi_next))
    (P : hprop) (Q : hprop) (h1 h2 : heap) :
    Decls env1 st1 prog env2 st2 →
    lookup_var fname env2 = some fv →
    app (proj1, proj2) fv [Conv none []] P
      (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) Q) →
    FFI_part_hprop Q →
    SPLIT (st2heap (proj1, proj2) st2) (h1, h2) ∧ P h1 →
    ∃ (st3 : state φ),
      semantics_dec_list_determ st1 env1
        (SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Var (Short fname), Con none []])) prog)
        (Terminate Success st3.ffi.io_events) ∧
        (∃ h3 h4, SPLIT3 (st2heap (proj1, proj2) st3) (h3, h2, h4) ∧ Q h3) ∧
        RTC call_FFI_rel st1.ffi st3.ffi := by
  intro d l a _ g
  obtain ⟨st,⟨i,j,h⟩,k⟩ := call_main_thm1 _ _ _ _ _ _ _ _ _ _ _ _ d l a g
  refine ⟨st,?_,k,evaluate_dec_list_call_FFI_rel_imp {st1 with clock := i} _ _ {st with clock := j} _ h⟩
  exact prog_to_semantics_dec_list_determ _ _ _ () () () env2 st ⟨i,j,h⟩

/- HOL4: Decls env1 st1 prog env2 st2 ==>
   lookup_var fname env2 = SOME fv ==>
  app (proj1, proj2) fv [Conv NONE []] P (POSTf n. λ c b. Q n c b) ==>
  SPLIT (st2heap (proj1, proj2) st2) (h1,h2) /\ P h1
  ==>
    ∃st3 n c b.
    semantics_dec_list_determ st1 env1 (SNOC ^main_call prog)
      [HOL4 proof text removed]
                 st3.ffi.io_events) /\
    (?h3 h4. SPLIT3 (st2heap (proj1, proj2) st3) (h3,h2,h4) /\ Q n c b h3) /\
    call_FFI_rel^* st1.ffi st3.ffi -/
theorem call_main_thm2_ffidiv_determ (env1 env2 : sem_env v) (st1 st2 : state φ)
    (prog : List dec) (fname : varN) (fv : v)
    (proj1 : φ → fmap mlstring cfFFIType.ffi) (proj2 : List (List mlstring × ffi_next))
    (P : hprop) (Q : mlstring → List word8 → List word8 → hprop) (h1 h2 : heap) :
    Decls env1 st1 prog env2 st2 →
    lookup_var fname env2 = some fv →
    app (proj1, proj2) fv [Conv none []] P
      (POSTf fun n c b => Q n c b) →
    SPLIT (st2heap (proj1, proj2) st2) (h1, h2) ∧ P h1 →
    ∃ (st3 : state φ), ∃ n c b,
      semantics_dec_list_determ st1 env1
        (SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Var (Short fname), Con none []])) prog)
        (Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged)) st3.ffi.io_events) ∧
        (∃ h3 h4, SPLIT3 (st2heap (proj1, proj2) st3) (h3, h2, h4) ∧ Q n c b h3) ∧
        RTC call_FFI_rel st1.ffi st3.ffi := by
  rintro ⟨_,_,i,j,h⟩ l a ⟨sp,hp⟩
  rw [app] at a
  obtain ⟨env,body,r,u,g,b,hs,op,post,ev⟩ := a h1 h2 st2 sp hp
  cases r <;> simp only [POSTf,POST,set_sep.cond] at post <;> try exact False.elim post.2
  rename_i n c bs
  obtain ⟨k,t,ev,_,_,ht⟩ := ev
  subst b
  unfold evaluate_ck at ev
  have h1' := evaluate_dec_list_add_to_clock _ _ _ _ _ (k+1) ⟨h,by simp⟩
  have h2' := evaluate_add_to_clock _ _ _ _ _ j ⟨ev,by simp⟩
  dsimp only at h1' h2'
  rw [show j+(k+1) = (k+j)+1 by omega] at h1'
  have look : nsLookup (env2 +++ env1).v (Short fname) = some fv := by
    change nsLookup (nsAppend env2.v env1.v) (Short fname) = _
    unfold lookup_var at l
    rw [nsLookup_nsAppend_Short,l]
  have sn (d : dec) (ds : List dec) : SNOC d ds = ds ++ [d] := by
    induction ds <;> simp [SNOC, *]
  let d := Dlet NoLocs (Pcon none []) (App Opapp [Var (Short fname), Con none []])
  have e : evaluate_dec_list {st1 with clock := i+(k+1)} env1 (SNOC d prog) =
      ({t with clock := t.clock+j}, Rerr (Rabort (Rffi_error (Final_event (ExtCall n) c bs FFI_diverged)))) := by
    unfold d
    rw [sn,evaluate_dec_list_append,h1']
    simp only [evaluate_dec_list,pat_bindings,pats_bindings,ALL_DISTINCT,if_true]
    have args (s : state φ) : evaluate.evaluate s (env2 +++ env1)
        (REVERSE [Var (Short fname), Con none []]) = (s,Rval [Conv none [],fv]) := by
      change evaluate.evaluate s _ [Con none [],Var (Short fname)] = _
      rw [evaluate.evaluate]
      have var : evaluate.evaluate s (env2 +++ env1) [Var (Short fname)] = (s,Rval [fv]) := by
        rw [evaluate.evaluate,look]
      have nil : evaluate.evaluate s (env2 +++ env1) (REVERSE []) = (s,Rval []) := by change evaluate.evaluate s _ [] = _; rw [evaluate.evaluate]
      have con : evaluate.evaluate s (env2 +++ env1) [Con none []] = (s,Rval [Conv none []]) := by
        rw [evaluate.evaluate]
        rw [if_pos (by trivial),nil]
        rfl
      rw [con]
      simp [evaluate.fix_clock,var,HD]
    rw [evaluate.evaluate]
    rw [args]
    simp [evaluate.fix_clock,REVERSE,op,evaluate.dec_clock,h2']
    rfl
  have rtc := evaluate_dec_list_call_FFI_rel_imp _ _ _ _ _ e
  refine ⟨t,n,c,bs,?_,⟨u,g,hs,post⟩,rtc⟩
  rw [semantics_dec_list_determ]
  refine ⟨i+(k+1),t.ffi,Rerr (Rabort (Rffi_error (Final_event (ExtCall n) c bs FFI_diverged))),?_,rfl,rfl,by simp⟩
  unfold evaluate_dec_list_with_clock
  unfold d at e
  rw [e]

/- HOL4: evaluate_dec_list (st with clock := ck1) env prog = (s1,r1) ∧
  r1 ≠ Rerr (Rabort Rtimeout_error) ∧
  evaluate_dec_list (st with clock := ck2) env prog = (s2,r2) ∧
  r2 ≠ Rerr (Rabort Rtimeout_error) ⇒
  s1.ffi = s2.ffi ∧ r1 = r2 -/
theorem evaluate_dec_list_clock_result (st s1 s2 : state φ) (ck1 ck2 : Nat)
    (env : sem_env v) (prog : List dec) (r1 r2 : result (sem_env v) v) :
    evaluate_dec_list { st with clock := ck1 } env prog = (s1, r1) ∧
    r1 ≠ Rerr (Rabort Rtimeout_error) ∧
    evaluate_dec_list { st with clock := ck2 } env prog = (s2, r2) ∧
    r2 ≠ Rerr (Rabort Rtimeout_error) →
    s1.ffi = s2.ffi ∧ r1 = r2 := by
  rintro ⟨h,n,g,m⟩
  have ha := evaluate_dec_list_add_to_clock _ _ _ _ _ ck2 ⟨h,n⟩
  have hb := evaluate_dec_list_add_to_clock _ _ _ _ _ ck1 ⟨g,m⟩
  simp only [Nat.add_comm ck2 ck1] at hb
  obtain ⟨e,t⟩ := Prod.mk.inj (ha.symm.trans hb)
  have z := congrArg state.ffi e
  exact ⟨z,t⟩

/- HOL4: semantics_dec_list_determ st env prog (Terminate outcome io) ∧
  semantics_dec_list_determ st env prog behavior ⇒
  behavior = Terminate outcome io -/
theorem semantics_dec_list_determ_terminate_unique (st : state φ) (env : sem_env v)
    (prog : List dec) (oc : outcome) (io : List io_event) (behavior : behaviour) :
    semantics_dec_list_determ st env prog (Terminate oc io) ∧
    semantics_dec_list_determ st env prog behavior →
    behavior = Terminate oc io := by
  rintro ⟨h,g⟩
  rw [semantics_dec_list_determ] at h
  obtain ⟨i,f,r,e,ho,hi,hn⟩ := h
  have nr : r ≠ Rerr (Rabort Rtimeout_error) := by
    intro t; subst r; simp at ho
  have uniq (j : Nat) (f' : ffi_state φ) (r' : result (sem_env v) v)
      (eq : evaluate_dec_list_with_clock st env j prog = (f',r'))
      (ng : r' ≠ Rerr (Rabort Rtimeout_error)) : f = f' ∧ r = r' := by
    unfold evaluate_dec_list_with_clock at e eq
    generalize ha : evaluate_dec_list {st with clock := i} env prog = a at e
    generalize hb : evaluate_dec_list {st with clock := j} env prog = b at eq
    obtain ⟨sa,ra⟩ := a
    obtain ⟨sb,rb⟩ := b
    cases e; cases eq
    exact evaluate_dec_list_clock_result _ _ _ _ _ _ _ _ _ ⟨ha,nr,hb,ng⟩
  cases behavior <;> rw [semantics_dec_list_determ] at g
  case Terminate =>
    obtain ⟨j,f',r',e',ho',hi',_⟩ := g
    have nr' : r' ≠ Rerr (Rabort Rtimeout_error) := by
      intro t; subst r'; simp at ho'
    obtain ⟨rfl,rfl⟩ := uniq _ _ _ e' nr'
    split at ho <;> simp_all
  case Diverge =>
    obtain ⟨_,eq⟩ := g.1 i
    exact absurd (Prod.mk.inj (e.symm.trans eq)).2 nr
  case Fail =>
    obtain ⟨j,hj⟩ := g
    exact absurd (uniq j (evaluate_dec_list_with_clock st env j prog).1 (Rerr (Rabort Rtype_error)) (Prod.ext rfl hj) (by simp)).2 hn

/- HOL4: (∀po eo. ∃outcome io.
    semantics_dec_list_determ
      (st with <| ptr_eq_oracle := po; eval_oracle := eo |>) env prog
      (Terminate outcome io) ∧ R (Terminate outcome io)) ⇒
  semantics_dec_list st env prog ≠ ∅ ∧
  ∀behavior. semantics_dec_list st env prog behavior ⇒ R behavior -/
theorem semantics_dec_list_all_terminate (st : state φ) (env : sem_env v)
    (prog : List dec) (R : behaviour → Prop) :
    (∀ po eo, ∃ oc io,
      semantics_dec_list_determ { st with ptr_eq_oracle := po, eval_oracle := eo }
        env prog (Terminate oc io) ∧ R (Terminate oc io)) →
    semantics_dec_list st env prog ≠ EMPTY ∧
    ∀ behavior, semantics_dec_list st env prog behavior → R behavior := by
  intro h
  constructor
  · obtain ⟨oc,io,g,_⟩ := h st.ptr_eq_oracle st.eval_oracle
    intro e
    have t : semantics_dec_list st env prog (Terminate oc io) := ⟨_,_,g⟩
    rw [e] at t
    exact t
  · rintro b ⟨p,q,g⟩
    obtain ⟨oc,io,t,u⟩ := h p q
    rw [semantics_dec_list_determ_terminate_unique _ _ _ _ _ _ ⟨t,g⟩]
    exact u

/- HOL4: Decls env1 st1 prog env2 st2 ⇒
  lookup_var fname env2 = SOME fv ⇒
  app (proj1,proj2) fv [Conv NONE []] P (POSTv uv. &UNIT_TYPE () uv * Q) ⇒
  FFI_part_hprop Q ⇒
  SPLIT (st2heap (proj1,proj2) st2) (h1,h2) ∧ P h1
  ⇒
  sem_satisfies (semantics_dec_list st1 env1 (SNOC ^main_call prog))
    (λbehavior.
      ∃st3.
        behavior = Terminate Success st3.ffi.io_events ∧
        (∃h3 h4. SPLIT3 (st2heap (proj1,proj2) st3) (h3,h2,h4) ∧ Q h3) ∧
        call_FFI_rel^* st1.ffi st3.ffi) -/
theorem call_main_thm2 (env1 env2 : sem_env v) (st1 st2 : state φ)
    (prog : List dec) (fname : varN) (fv : v)
    (proj1 : φ → fmap mlstring cfFFIType.ffi) (proj2 : List (List mlstring × ffi_next))
    (P : hprop) (Q : hprop) (h1 h2 : heap) :
    Decls env1 st1 prog env2 st2 →
    lookup_var fname env2 = some fv →
    app (proj1, proj2) fv [Conv none []] P
      (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) Q) →
    FFI_part_hprop Q →
    SPLIT (st2heap (proj1, proj2) st2) (h1, h2) ∧ P h1 →
    semanticsProps.sem_satisfies (semantics_dec_list st1 env1
      (SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Var (Short fname), Con none []])) prog))
      (fun behavior => ∃ (st3 : state φ),
        behavior = Terminate Success st3.ffi.io_events ∧
        (∃ h3 h4, SPLIT3 (st2heap (proj1, proj2) st3) (h3, h2, h4) ∧ Q h3) ∧
        RTC call_FFI_rel st1.ffi st3.ffi) := by
  intro h l a q g
  apply semantics_dec_list_all_terminate
  intro po eo
  obtain ⟨s,t,k⟩ := call_main_thm2_determ _ _ _ _ _ _ _ proj1 proj2 _ _ _ _
    (Decls_with_oracles _ _ _ _ _ po eo h) l a q g
  exact ⟨_,_,t,s,rfl,k⟩

/- HOL4: Decls env1 st1 prog env2 st2 ⇒
  lookup_var fname env2 = SOME fv ⇒
  app (proj1,proj2) fv [Conv NONE []] P (POSTf n. λc b. Q n c b) ⇒
  SPLIT (st2heap (proj1,proj2) st2) (h1,h2) ∧ P h1
  ⇒
  sem_satisfies (semantics_dec_list st1 env1 (SNOC ^main_call prog))
    (λbehavior.
      ∃st3 n c b.
        behavior = Terminate
          (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged))
          st3.ffi.io_events ∧
        (∃h3 h4. SPLIT3 (st2heap (proj1,proj2) st3) (h3,h2,h4) ∧ Q n c b h3) ∧
        call_FFI_rel^* st1.ffi st3.ffi) -/
theorem call_main_thm2_ffidiv (env1 env2 : sem_env v) (st1 st2 : state φ)
    (prog : List dec) (fname : varN) (fv : v)
    (proj1 : φ → fmap mlstring cfFFIType.ffi) (proj2 : List (List mlstring × ffi_next))
    (P : hprop) (Q : mlstring → List word8 → List word8 → hprop) (h1 h2 : heap) :
    Decls env1 st1 prog env2 st2 →
    lookup_var fname env2 = some fv →
    app (proj1, proj2) fv [Conv none []] P
      (POSTf fun n c b => Q n c b) →
    SPLIT (st2heap (proj1, proj2) st2) (h1, h2) ∧ P h1 →
    semanticsProps.sem_satisfies (semantics_dec_list st1 env1
      (SNOC (Dlet NoLocs (Pcon none []) (App Opapp [Var (Short fname), Con none []])) prog))
      (fun behavior => ∃ (st3 : state φ), ∃ n c b,
        behavior = Terminate (FFI_outcome (Final_event (ExtCall n) c b FFI_diverged)) st3.ffi.io_events ∧
        (∃ h3 h4, SPLIT3 (st2heap (proj1, proj2) st3) (h3, h2, h4) ∧ Q n c b h3) ∧
        RTC call_FFI_rel st1.ffi st3.ffi) := by
  intro h l a g
  apply semantics_dec_list_all_terminate
  intro po eo
  obtain ⟨s,n,c,b,t,k⟩ := call_main_thm2_ffidiv_determ _ _ _ _ _ _ _ proj1 proj2 _ _ _ _
    (Decls_with_oracles _ _ _ _ _ po eo h) l a g
  exact ⟨_,_,t,s,n,c,b,rfl,k⟩

end cfMain
