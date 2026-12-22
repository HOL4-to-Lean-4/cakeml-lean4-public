import CakeML.Translator.Monadic.MlMonadTranslatorBase
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Characteristic.CfHeapsBase
import CakeML.Characteristic.CfStore
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Translator.MlTranslator

noncomputable section
open Classical
namespace cfMonad
open HOL 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}




open mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfStore cfApp
open ml_monadBase ml_monad_translatorBase ml_monad_translator
open ml_translator (UNIT_TYPE)

/- HOL4: SPLIT (st2heap (p : 'ffi ffi_proj)  st) (h1, h2) /\ H refs h1 ==> REFS_PRED (H,p) refs st -/
theorem REFS_PRED_lemma (p : ffi_proj φ) (st : state φ) (h1 h2 : heap)
    (H : α → hprop) (refs : α) :
    SPLIT (st2heap p st) (h1, h2) ∧ H refs h1 → REFS_PRED (H, p) refs st := by
  rintro ⟨hs,hh⟩
  exact ⟨h1,h2,hs,hh,fun _ => True,trivial⟩

/- HOL4: (H1 * H2 * H3) h ==> ?h1 h2 h3. SPLIT3 h (h1, h2, h3) /\ H1 h1 /\ H2 h2 /\ H3 h3 -/
theorem HPROP_SPLIT3 (H1 H2 H3 : set (set α)) (h : set α) :
    STAR (STAR H1 H2) H3 h →
    ∃ h1 h2 h3, SPLIT3 h (h1, h2, h3) ∧ H1 h1 ∧ H2 h2 ∧ H3 h3 := by
  rintro ⟨_,c,⟨he,hd⟩,⟨a,b,⟨rfl,hab⟩,ha,hb⟩,hc⟩
  refine ⟨a,b,c,⟨he,hab,?_,?_⟩,ha,hb,hc⟩ <;>
    funext x <;> have hx := congrFun hd x <;>
    simp only [INTER, UNION, EMPTY] at hx ⊢ <;> grind

/- HOL4: (H1 * H2 * H3) (st2heap p st) ==>
 ?h1 h2 h3. SPLIT3 (st2heap p (st with clock := 0)) (h1, h2, h3) /\ H1 h1 /\ H2 h2 /\ H3 h3 -/
theorem HPROP_SPLIT3_clock0 (H1 H2 H3 : hprop) (p : ffi_proj φ) (st : state φ) :
    STAR (STAR H1 H2) H3 (st2heap p st) →
    ∃ h1 h2 h3, SPLIT3 (st2heap p {st with clock := 0}) (h1, h2, h3) ∧ H1 h1 ∧ H2 h2 ∧ H3 h3 := by
  exact HPROP_SPLIT3 _ _ _ _

/- HOL4: !state (st : 'ffi semanticPrimitives$state) H p h1 h2.
   H state h1 ==>
   SPLIT (st2heap p st) (h1,h2) ==>
   REFS_PRED (H,p) state st -/
theorem REFS_PRED_from_SPLIT :
    ∀ (s : α) (st : state φ) (H : α → hprop) p h1 h2,
      H s h1 → SPLIT (st2heap p st) (h1, h2) → REFS_PRED (H, p) s st := by
  intro s st H p a b hh hs
  exact REFS_PRED_lemma p st a b H s ⟨hs,hh⟩

/- HOL4: !A B f fv x1 xv1 xv2 xvl H Q ro state p.
     A x1 xv1 ==>
     (!gv. B (f x1) gv ==>
     app (p : 'ffi ffi_proj) gv (xv2::xvl) (H state) (Q state)) ==>
     ArrowP ro (H,p) (PURE A) (PURE B) f fv ==>
     app p fv (xv1::xv2::xvl) (H state) (Q state) -/
theorem ArrowP_PURE_to_app :
    ∀ (A : α → v → Prop) (B : β → v → Prop) (f : α → β) fv x1 xv1 xv2 xvl
      (H : γ → hprop) (Q : γ → res → hprop) ro s (p : ffi_proj φ),
    A x1 xv1 →
    (∀ gv, B (f x1) gv → app p gv (xv2 :: xvl) (H s) (Q s)) →
    ArrowP ro (H, p) (PURE A) (PURE B) f fv →
    app p fv (xv1 :: xv2 :: xvl) (H s) (Q s) := by
  intro A B f fv x xv y ys H Q ro refs p ha cont hp
  rw [app]
  intro i k s hs hi
  obtain ⟨w,env,e,_,hw,op,run⟩ := hp x refs s refs (Rval [xv])
    ⟨⟨xv,rfl,rfl,ha⟩, REFS_PRED_from_SPLIT _ _ _ _ _ _ hi hs⟩
  cases hw
  obtain ⟨u,t,r,n,ev,hp',_,ht,hx,frame⟩ := run []
  simp only [List.append_nil] at ev
  obtain ⟨j,b,g,sp,hj,rfl,_⟩ := HPROP_SPLIT3 _ _ _ _
    (frame (fun b => b = k) ⟨i,k,hs,hi,rfl⟩)
  obtain ⟨gv,rfl,rfl,hb⟩ := hp'
  refine ⟨env,e,cfHeapsBase.Val gv,j,g,_,sp,op,?_,n,t,ev,ht,hx,rfl⟩
  exact ⟨H refs,j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hj,rfl,cont gv hb⟩

/- HOL4: !A B C f fv H x xv ro refs p.
     A x xv ==>
     ArrowP ro (H,p) (PURE A) (MONAD B C) f fv ==>
     app (p : 'ffi ffi_proj) fv [xv] (H refs)
     (POSTve
        (\rv. SEP_EXISTS refs' r. H refs' *
              &(f x refs = (M_success r, refs')) * &(B r rv))
        (\ev. SEP_EXISTS refs' e. H refs' *
              &(f x refs = (M_failure e, refs')) * &(C e ev))) -/
theorem ArrowP_MONAD_to_app :
    ∀ (A : α → v → Prop) (B : β → v → Prop) (C : γ → v → Prop)
      (f : α → M δ β γ) fv (H : δ → hprop) x xv ro refs (p : ffi_proj φ),
    A x xv →
    ArrowP ro (H, p) (PURE A) (MONAD B C) f fv →
    app p fv [xv] (H refs)
      (POSTve
        (fun rv => SEP_EXISTS fun refs' => SEP_EXISTS fun r =>
          STAR (STAR (H refs') (set_sep.cond (f x refs = (M_success r, refs'))))
            (set_sep.cond (B r rv)))
        (fun ev => SEP_EXISTS fun refs' => SEP_EXISTS fun e =>
          STAR (STAR (H refs') (set_sep.cond (f x refs = (M_failure e, refs'))))
            (set_sep.cond (C e ev)))) := by
  intro A B C f fv H x xv ro refs p ha hp
  rw [app]
  intro i k s hs hi
  obtain ⟨w,env,e,_,hw,op,run⟩ := hp x refs s refs (Rval [xv])
    ⟨⟨xv,rfl,rfl,ha⟩, REFS_PRED_from_SPLIT _ _ _ _ _ _ hi hs⟩
  cases hw
  obtain ⟨u,t,r,n,ev,hp',_,ht,hx,frame⟩ := run []
  simp only [List.append_nil] at ev
  obtain ⟨j,b,g,sp,hj,rfl,_⟩ := HPROP_SPLIT3 _ _ _ _
    (frame (fun b => b = k) ⟨i,k,hs,hi,rfl⟩)
  simp only [MONAD] at hp'
  generalize he : f x refs = z at hp'
  split at hp' <;> try contradiction
  · obtain ⟨rfl,hb⟩ := hp'
    refine ⟨env,e,cfHeapsBase.Val _,j,g,_,sp,op,?_,n,t,ev,ht,hx,rfl⟩
    exact ⟨_,_,j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,
      ⟨j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hj,rfl,rfl⟩,rfl,hb⟩
  · obtain ⟨rfl,hc⟩ := hp'
    refine ⟨env,e,Exn _,j,g,_,sp,op,?_,n,t,ev,ht,hx,rfl⟩
    exact ⟨_,_,j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,
      ⟨j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hj,rfl,rfl⟩,rfl,hc⟩

/- HOL4: !A B C f fv H x xv ro refs p.
     A x xv ==>
     ArrowP ro (H,p) (EqSt (PURE A) refs) (MONAD B C) f fv ==>
     app (p : 'ffi ffi_proj) fv [xv] (H refs)
     (POSTve
          (\rv. SEP_EXISTS refs' r. H refs' *
                &(f x refs = (M_success r, refs')) * &(B r rv))
          (\ev. SEP_EXISTS refs' e. H refs' *
                &(f x refs = (M_failure e, refs')) * &(C e ev))) -/
theorem ArrowP_MONAD_EqSt_to_app :
    ∀ (A : α → v → Prop) (B : β → v → Prop) (C : γ → v → Prop)
      (f : α → M δ β γ) fv (H : δ → hprop) x xv ro refs (p : ffi_proj φ),
    A x xv →
    ArrowP ro (H, p) (EqSt (PURE A) refs) (MONAD B C) f fv →
    app p fv [xv] (H refs)
      (POSTve
        (fun rv => SEP_EXISTS fun refs' => SEP_EXISTS fun r =>
          STAR (STAR (H refs') (set_sep.cond (f x refs = (M_success r, refs'))))
            (set_sep.cond (B r rv)))
        (fun ev => SEP_EXISTS fun refs' => SEP_EXISTS fun e =>
          STAR (STAR (H refs') (set_sep.cond (f x refs = (M_failure e, refs'))))
            (set_sep.cond (C e ev)))) := by
  intro A B C f fv H x xv ro refs p ha hp
  rw [app]
  intro i k s hs hi
  obtain ⟨w,env,e,_,hw,op,run⟩ := hp x refs s refs (Rval [xv])
    ⟨⟨rfl, ⟨xv,rfl,rfl,ha⟩⟩, REFS_PRED_from_SPLIT _ _ _ _ _ _ hi hs⟩
  cases hw
  obtain ⟨u,t,r,n,ev,hp',_,ht,hx,frame⟩ := run []
  simp only [List.append_nil] at ev
  obtain ⟨j,b,g,sp,hj,rfl,_⟩ := HPROP_SPLIT3 _ _ _ _
    (frame (fun b => b = k) ⟨i,k,hs,hi,rfl⟩)
  simp only [MONAD] at hp'
  generalize he : f x refs = z at hp'
  split at hp' <;> try contradiction
  · obtain ⟨rfl,hb⟩ := hp'
    refine ⟨env,e,cfHeapsBase.Val _,j,g,_,sp,op,?_,n,t,ev,ht,hx,rfl⟩
    exact ⟨_,_,j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,
      ⟨j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hj,rfl,rfl⟩,rfl,hb⟩
  · obtain ⟨rfl,hc⟩ := hp'
    refine ⟨env,e,Exn _,j,g,_,sp,op,?_,n,t,ev,ht,hx,rfl⟩
    exact ⟨_,_,j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,
      ⟨j,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hj,rfl,rfl⟩,rfl,hc⟩

/- HOL4: st2heap p (s with clock := c) = st2heap p s -/
theorem st2heap_with_clock (p : ffi_proj φ) (s : state φ) (c : Nat) :
    st2heap p {s with clock := c} = st2heap p s := by
  rfl

/- HOL4: !x s1 s2 s3 p1 p2 p3.
    p1 s1 /\ p2 s2 /\ p3 s3 /\ SPLIT3 x (s1,s2,s3) ==> (p1 * p2 * p3) x -/
theorem SPLIT3_IMP_STAR_STAR :
    ∀ (x s1 s2 s3 : set α) (p1 p2 p3 : set (set α)),
    p1 s1 ∧ p2 s2 ∧ p3 s3 ∧ SPLIT3 x (s1, s2, s3) → STAR (STAR p1 p2) p3 x := by
  rintro x a b c p q r ⟨ha,hb,hc,he,hab,hbc,hac⟩
  refine ⟨UNION a b,c,⟨he,?_⟩,⟨a,b,⟨rfl,hab⟩,ha,hb⟩,hc⟩
  funext y
  have h1 := congrFun hbc y
  have h2 := congrFun hac y
  simp only [INTER, UNION, EMPTY] at h1 h2 ⊢
  grind

/- HOL4: !x. GC x -/
theorem GC_T : ∀ x, GC x := by
  exact fun _ => ⟨fun _ => True,trivial⟩

/- HOL4: !(st:'ffi semanticPrimitives$state) new_refs p.
      ?x. (st2heap p (st with refs := st.refs ++ new_refs) = st2heap p st UNION x) /\
          DISJOINT (st2heap p st) x -/
theorem st2heap_new_refs_UNION :
    ∀ (st : state φ) (new_refs : store v) p,
    ∃ x, st2heap p {st with refs := st.refs ++ new_refs} = UNION (st2heap p st) x ∧
      DISJOINT (st2heap p st) x := by
  intro st xs p
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil =>
    refine ⟨EMPTY,?_,by funext x; simp [INTER,EMPTY]⟩
    simp only [List.reverse_nil,List.append_nil]
    funext x; simp [UNION,EMPTY]
  | cons v ys ih =>
    rw [List.reverse_cons]
    generalize ys.reverse = xs at *
    obtain ⟨z,he,hd⟩ := ih
    let m := Mem (st.refs ++ xs).length v
    have hn : m ∉ st2heap p st := by
      rintro (h|h)
      · have := store2heap_IN_LENGTH _ _ _ h
        exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) (by simpa [LENGTH] using this : st.refs.length + xs.length < st.refs.length)
      · exact Mem_NOT_IN_ffi2heap _ _ _ _ h
    refine ⟨INSERT m z,?_,?_⟩
    · unfold st2heap at *
      rw [← List.append_assoc, store2heap_append]
      funext y
      have hh := congrFun he y
      simp only [UNION,INSERT,m,LENGTH] at hh ⊢
      grind
    · funext y
      change ¬ st2heap p st m at hn
      have hy := congrFun hd y
      simp only [INTER,INSERT,EMPTY] at hy ⊢
      grind

/- HOL4: !(eff_v:v) ARG_TYPE EXC_TYPE P.
   (!x s. ?r t. f x s = (M_success r, t)) /\
   (!x xv s ret new_s.
     P s ==>
     ARG_TYPE x xv ==>
     (f x s = (M_success ret, new_s)) ==>
     app (p: 'ffi ffi_proj) fun_v [xv] (H s)
       (POSTv rv. &RET_TYPE ret rv * (H new_s)))
   ==>
   P st /\
   Eval env fun_exp (ARG_TYPE x) /\
   (nsLookup env.v fun_name = SOME fun_v) ==>
   EvalM F env st (App Opapp [Var fun_name; fun_exp])
    (MONAD RET_TYPE EXC_TYPE (f x))
    (H, p) -/
theorem EvalM_from_app_gen (f : α → M δ β γ) (p : ffi_proj φ) (fun_v : v)
    (H : δ → hprop) (RET_TYPE : β → v → Prop) (st : δ) (env : sem_env v)
    (fun_exp : exp) (x : α) (fun_name : «namespace».id mlstring mlstring) :
    ∀ (_eff_v : v) (ARG_TYPE : α → v → Prop) (EXC_TYPE : γ → v → Prop) (P : δ → Prop),
    (∀ x s, ∃ r t, f x s = (M_success r, t)) ∧
    (∀ x xv s ret new_s, P s → ARG_TYPE x xv → f x s = (M_success ret, new_s) →
      app p fun_v [xv] (H s)
        (POSTv fun rv => STAR (set_sep.cond (RET_TYPE ret rv)) (H new_s))) →
    P st ∧ ml_translator.Eval env fun_exp (ARG_TYPE x) ∧ nsLookup env.v fun_name = some fun_v →
    EvalM False env st (App Opapp [Var fun_name, fun_exp])
      (MONAD RET_TYPE EXC_TYPE (f x)) (H, p) := by
  rintro _ A C P ⟨total,spec⟩ ⟨hp,ha,look⟩ s pre
  obtain ⟨ret,u,hu⟩ := total x st
  obtain ⟨xv,more,po,harg,hx⟩ := ha s.refs s.ptr_eq_oracle
  have arg := ml_translator.evaluate_empty_state_IMP s _ _ _ _ _ harg
  let t := {s with refs := s.refs ++ more, ptr_eq_oracle := po}
  obtain ⟨_,_,_,he⟩ := arg
  have call := spec x xv st ret u hp hx hu
  rw [app] at call
  obtain ⟨extra,union,disj⟩ := st2heap_new_refs_UNION s more p
  change st2heap p t = _ at union
  let body := App Opapp [Var fun_name,fun_exp]
  have run (F : hprop) (hf : STAR (H st) F (st2heap p s)) :
      ∃ k z rv, evaluate_ck k s env [body] = (z,Rval [rv]) ∧ RET_TYPE ret rv ∧
        z.next_type_stamp = s.next_type_stamp ∧ z.next_exn_stamp = s.next_exn_stamp ∧
        STAR (STAR (H u) F) GC (st2heap p z) := by
    obtain ⟨i,b,⟨hs,hd⟩,hi,hb⟩ := hf
    have sp : SPLIT (st2heap p t) (i,UNION b extra) := by
      rw [union,← hs]
      constructor <;> funext a <;>
        have h := congrFun hd a <;> have g := congrFun disj a <;>
        rw [← hs] at g <;> simp only [EMPTY,UNION,INTER] at * <;> grind
    obtain ⟨e,a,r,j,g,h,hsp,op,post,ev⟩ := call i _ t sp hi
    have pp : ∃ rv, r = cfHeapsBase.Val rv ∧ STAR (set_sep.cond (RET_TYPE ret rv)) (H u) j := by
      cases r <;> simp [POSTv,POST,set_sep.cond] at post ⊢
      exact post
    obtain ⟨rv,rfl,b0,j',hs',⟨rfl,hret⟩,hj⟩ := pp
    have hj' := (SPLIT_emp1 _ _).mp hs'
    subst j'
    obtain ⟨n,z,hz,hnt,hne,rfl⟩ := ev
    obtain ⟨k,hk⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by intro h; cases h⟩ (n+1)
    refine ⟨k,z,rv,?_,hret,hnt,hne,?_⟩
    · unfold body evaluate_ck
      rw [evaluate.evaluate, (evaluate.fix_clock_evaluate _ _ _ []).1]
      rw [show REVERSE [Var fun_name,fun_exp] = [fun_exp, Var fun_name] by rfl]
      rw [evaluate.evaluate.eq_2, (evaluate.fix_clock_evaluate _ _ _ []).1,hk]
      simp only [HD]
      rw [evaluate.evaluate.eq_7,look]
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,if_true,op,Nat.succ_ne_zero,if_false]
      exact hz
    · apply SPLIT3_IMP_STAR_STAR _ j b (UNION extra g)
      refine ⟨hj,hb,GC_T _,?_⟩
      obtain ⟨hh,hab,hbc,hac⟩ := hsp
      refine ⟨?_,?_,?_,?_⟩ <;> funext a <;>
        have ha1 := congrFun hh a <;> have ha2 := congrFun hab a <;>
        have ha3 := congrFun hbc a <;> have ha4 := congrFun hac a <;>
        have ha5 := congrFun disj a <;> rw [← hs] at ha5 <;>
        simp only [INTER,UNION,EMPTY] at ha1 ha2 ha3 ha4 ha5 ⊢ <;> grind
  obtain ⟨k,z,rv,ev,hr,ht,hex,_⟩ := run GC pre
  refine ⟨z,Rval [rv],u,k,ev,?_,by simp,ht,hex,?_⟩
  · simp [MONAD,hu,hr]
  · intro F hf
    obtain ⟨k',z',rv',ev',_,_,_,fr⟩ := run F hf
    have eq := (ml_translator.eval_rel_11 s {z with clock := s.clock} {z' with clock := s.clock}
      env body rv rv' ⟨⟨rfl,k,z.clock,ev⟩,⟨rfl,k',z'.clock,ev'⟩⟩).1
    change STAR (STAR (H u) F) GC (st2heap p {z with clock := s.clock})
    rw [eq]
    exact fr

/- HOL4: !(eff_v:v) ARG_TYPE EXC_TYPE.
   (!x s. ?r t. f x s = (M_success r, t)) /\
   (!x xv s ret new_s.
     ARG_TYPE x xv ==>
     (f x s = (M_success ret, new_s)) ==>
     app (p: 'ffi ffi_proj) fun_v [xv] (H s)
       (POSTv rv. &RET_TYPE ret rv * (H new_s)))
   ==>
   Eval env fun_exp (ARG_TYPE x) /\
   (nsLookup env.v fun_name = SOME fun_v) ==>
   EvalM F env st (App Opapp [Var fun_name; fun_exp])
    (MONAD RET_TYPE EXC_TYPE (f x))
    (H, p) -/
theorem EvalM_from_app (f : α → M δ β γ) (p : ffi_proj φ) (fun_v : v)
    (H : δ → hprop) (RET_TYPE : β → v → Prop) (st : δ) (env : sem_env v)
    (fun_exp : exp) (x : α) (fun_name : «namespace».id mlstring mlstring) :
    ∀ (_eff_v : v) (ARG_TYPE : α → v → Prop) (EXC_TYPE : γ → v → Prop),
    (∀ x s, ∃ r t, f x s = (M_success r, t)) ∧
    (∀ x xv s ret new_s, ARG_TYPE x xv → f x s = (M_success ret, new_s) →
      app p fun_v [xv] (H s)
        (POSTv fun rv => STAR (set_sep.cond (RET_TYPE ret rv)) (H new_s))) →
    ml_translator.Eval env fun_exp (ARG_TYPE x) ∧ nsLookup env.v fun_name = some fun_v →
    EvalM False env st (App Opapp [Var fun_name, fun_exp])
      (MONAD RET_TYPE EXC_TYPE (f x)) (H, p) := by
  rintro ev a c ⟨hs,ha⟩ h
  exact EvalM_from_app_gen f p fun_v H RET_TYPE st env fun_exp x fun_name ev a c (fun _ => True)
    ⟨hs, fun x xv s r t _ => ha x xv s r t⟩ ⟨trivial,h⟩

/- HOL4: !(eff_v:v) EXC_TYPE P.
   (!s. ?r t. f s = (M_success r, t)) /\
   (!xv s ret new_s.
     P s ==>
     UNIT_TYPE () xv ==>
     (f s = (M_success ret, new_s)) ==>
     app (p: 'ffi ffi_proj) fun_v [xv] (H s)
       (POSTv rv. &RET_TYPE ret rv * (H new_s)))
   ==>
   P st /\
   Eval env fun_exp (UNIT_TYPE ()) /\
   (nsLookup env.v fun_name = SOME fun_v) ==>
   EvalM F env st (App Opapp [Var fun_name; fun_exp])
    (MONAD RET_TYPE EXC_TYPE f)
    (H, p) -/
theorem EvalM_from_app_unit_gen (f : M δ β γ) (p : ffi_proj φ) (fun_v : v)
    (H : δ → hprop) (RET_TYPE : β → v → Prop) (st : δ) (env : sem_env v)
    (fun_exp : exp) (fun_name : «namespace».id mlstring mlstring) :
    ∀ (_eff_v : v) (EXC_TYPE : γ → v → Prop) (P : δ → Prop),
    (∀ s, ∃ r t, f s = (M_success r, t)) ∧
    (∀ xv s ret new_s, P s → UNIT_TYPE () xv → f s = (M_success ret, new_s) →
      app p fun_v [xv] (H s)
        (POSTv fun rv => STAR (set_sep.cond (RET_TYPE ret rv)) (H new_s))) →
    P st ∧ ml_translator.Eval env fun_exp (UNIT_TYPE ()) ∧ nsLookup env.v fun_name = some fun_v →
    EvalM False env st (App Opapp [Var fun_name, fun_exp])
      (MONAD RET_TYPE EXC_TYPE f) (H, p) := by
  rintro ev c P ⟨hs,ha⟩ h
  exact EvalM_from_app_gen (fun _ : Unit => f) p fun_v H RET_TYPE st env fun_exp () fun_name ev UNIT_TYPE c P
    ⟨fun _ => hs, fun _ => ha⟩ h

/- HOL4: !(eff_v:v) EXC_TYPE.
   (!s. ?r t. f s = (M_success r, t)) /\
   (!xv s ret new_s.
     UNIT_TYPE () xv ==>
     (f s = (M_success ret, new_s)) ==>
     app (p: 'ffi ffi_proj) fun_v [xv] (H s)
       (POSTv rv. &RET_TYPE ret rv * (H new_s)))
   ==>
   Eval env fun_exp (UNIT_TYPE ()) /\
   (nsLookup env.v fun_name = SOME fun_v) ==>
   EvalM F env st (App Opapp [Var fun_name; fun_exp])
    (MONAD RET_TYPE EXC_TYPE f)
    (H, p) -/
theorem EvalM_from_app_unit (f : M δ β γ) (p : ffi_proj φ) (fun_v : v)
    (H : δ → hprop) (RET_TYPE : β → v → Prop) (st : δ) (env : sem_env v)
    (fun_exp : exp) (fun_name : «namespace».id mlstring mlstring) :
    ∀ (_eff_v : v) (EXC_TYPE : γ → v → Prop),
    (∀ s, ∃ r t, f s = (M_success r, t)) ∧
    (∀ xv s ret new_s, UNIT_TYPE () xv → f s = (M_success ret, new_s) →
      app p fun_v [xv] (H s)
        (POSTv fun rv => STAR (set_sep.cond (RET_TYPE ret rv)) (H new_s))) →
    ml_translator.Eval env fun_exp (UNIT_TYPE ()) ∧ nsLookup env.v fun_name = some fun_v →
    EvalM False env st (App Opapp [Var fun_name, fun_exp])
      (MONAD RET_TYPE EXC_TYPE f) (H, p) := by
  rintro ev c ⟨hs,ha⟩ h
  exact EvalM_from_app (fun _ : Unit => f) p fun_v H RET_TYPE st env fun_exp () fun_name ev UNIT_TYPE c
    ⟨fun _ => hs, fun _ => ha⟩ h

end cfMonad
