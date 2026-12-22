import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Translator.Monadic.MlMonadTranslatorBase
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.SemanticPrimitives

noncomputable section
open Classical
namespace ml_monad_oracle
open HOL ml_monadBase ml_monad_translatorBase semanticPrimitives cfHeapsBase ast
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

variable {σ : Type}
/- HOL4: ∀get H st s. ORACLE_REFS_PRED get H st s ⇔ REFS_PRED H st s ∧ get st = s.ptr_eq_oracle 0 -/
def ORACLE_REFS_PRED (get : σ → Nat → Prop) (h : (σ → hprop) × ffi_proj φ) (t : σ) (s : state φ) := REFS_PRED h t s ∧ get t = s.ptr_eq_oracle 0
/- HOL4: ∀get ro H st s st' s'.
    ORACLE_REFS_FRAME get ro H (st,s) (st',s') ⇔ REFS_PRED_FRAME ro H (st,s) (st',s') ∧ get st' = s'.ptr_eq_oracle 0 -/
def ORACLE_REFS_FRAME (get : σ → Nat → Prop) (ro : Prop) (h : (σ → hprop) × ffi_proj φ) (x y : σ × state φ) :=
  REFS_PRED_FRAME ro h x y ∧ get y.1 = y.2.ptr_eq_oracle 0
/- HOL4: ∀get ro env st exp P H.
    EvalOM get ro env st exp P H ⇔
    ∀s. ORACLE_REFS_PRED get H st s ⇒
        ∃s2 res st2 ck.
          evaluate (s with clock := ck) env [exp] = (s2,res) ∧ P st (st2,res) ∧
          ORACLE_REFS_FRAME get ro H (st,s) (st2,s2) -/
def EvalOM (get : σ → Nat → Prop) (ro : Prop) (env : sem_env v) (t : σ) (e : exp) (p : σ → σ × result (List v) v → Prop) (h : (σ → hprop) × ffi_proj φ) :=
  ∀ s, ORACLE_REFS_PRED get h t s → ∃ s' r t' k, evaluate.evaluate {s with clock := k} env [e] = (s',r) ∧ p t (t',r) ∧ ORACLE_REFS_FRAME get ro h (t,s) (t',s')
/- HOL4: ∀get put H. ORACLE_ACCESSORS get put H ⇔ ∀st oracle. get (put oracle st) = oracle ∧ FST H (put oracle st) = FST H st -/
def ORACLE_ACCESSORS (get : σ → α) (put : α → σ → σ) (h : (σ → β) × γ) :=
  ∀ s o, get (put o s) = o ∧ h.1 (put o s) = h.1 s
/- HOL4: ∀get ro H a b exn f closure.
    ArrowOM get ro H a b exn f closure ⇔
    ∀x v st.
      a x v ⇒ ∃env body. do_opapp [closure; v] = SOME (env,body) ∧ EvalOM get ro env st body (MONAD b exn (f x)) H -/
def ArrowOM (get : σ → Nat → Prop) (ro : Prop) (h : (σ → hprop) × ffi_proj φ) (a : α → v → Prop) (b : β → v → Prop) (exn : γ → v → Prop) (f : α → M σ β γ) (c : v) :=
  ∀ x w t, a x w → ∃ env e, do_opapp [c,w] = some (env,e) ∧ EvalOM get ro env t e (ml_monad_translator.MONAD b exn (f x)) h


open «namespace» evaluate evaluateProps ml_monad_translator
open ml_translator (Eval BOOL EqualityType)

/- HOL4: ORACLE_REFS_PRED get H st s /\
  ORACLE_REFS_FRAME get ro H (st,s) (st',s') ==>
  ORACLE_REFS_PRED get H st' s' -/
theorem ORACLE_REFS_FRAME_imp (get : σ → Nat → Prop) (ro : Prop) (H : (σ → hprop) × ffi_proj φ)
    (st st' : σ) (s s' : state φ) :
    ORACLE_REFS_PRED get H st s ∧ ORACLE_REFS_FRAME get ro H (st, s) (st', s') →
    ORACLE_REFS_PRED get H st' s' := by
  rintro ⟨⟨h,_⟩,hf,hg⟩
  exact ⟨REFS_PRED_FRAME_imp ro _ _ _ _ _ h hf,hg⟩

/- HOL4: ORACLE_REFS_FRAME get ro H (st1,s1) (st2,s2) /\
  ORACLE_REFS_FRAME get ro H (st2,s2) (st3,s3) ==>
  ORACLE_REFS_FRAME get ro H (st1,s1) (st3,s3) -/
theorem ORACLE_REFS_FRAME_trans (get : σ → Nat → Prop) (ro : Prop) (H : (σ → hprop) × ffi_proj φ)
    (st1 st2 st3 : σ) (s1 s2 s3 : state φ) :
    ORACLE_REFS_FRAME get ro H (st1, s1) (st2, s2) ∧ ORACLE_REFS_FRAME get ro H (st2, s2) (st3, s3) →
    ORACLE_REFS_FRAME get ro H (st1, s1) (st3, s3) := by
  rintro ⟨⟨h,_⟩,hf,hg⟩
  exact ⟨REFS_PRED_FRAME_trans ro H _ _ _ _ _ _ h hf,hg⟩

/- HOL4: nsLookup env.v n1 = SOME v1 /\ nsLookup env.v n2 = SOME v2 /\
  do_eq v1 v2 = Eq_val b ==>
  evaluate (s:'ffi state) env [App PtrEq [Var n1; Var n2]] =
    (s with ptr_eq_oracle :=
       (0 =+ shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle,
     Rval [Boolv (b /\ s.ptr_eq_oracle 0 0)]) -/
theorem evaluate_PtrEq_vars (s : state φ) (env : sem_env v) (n1 n2 : «namespace».id modN varN)
    (v1 v2 : v) (b : Prop) :
    nsLookup env.v n1 = some v1 ∧ nsLookup env.v n2 = some v2 ∧ do_eq v1 v2 = Eq_val b →
    evaluate s env [App PtrEq [Var n1, Var n2]] =
      ({s with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle},
        Rval [Boolv (b ∧ s.ptr_eq_oracle 0 0)]) := by
  rintro ⟨h1,h2,he⟩
  rw [evaluate,show REVERSE [Var n1,Var n2] = [Var n2,Var n1] by rfl]
  rw [(fix_clock_evaluate _ _ _ []).1]
  have ev : evaluate s env [Var n2,Var n1] = (s,Rval [v2,v1]) := by
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,evaluate]
    rw [h2]
    simp only
    rw [evaluate,h1]
    rfl
  rw [ev]
  simp [he,show REVERSE [v2,v1] = [v1,v2] by rfl]

/- HOL4: ORACLE_ACCESSORS get put (H:('s -> hprop) # 'ffi ffi_proj) /\
  nsLookup env.v n1 = SOME v1 /\ nsLookup env.v n2 = SOME v2 /\
  do_eq v1 v2 = Eq_val (x = y) ==>
  EvalOM get ro env st (App PtrEq [Var n1; Var n2])
    (MONAD BOOL exn (Mptr_eq get put x y)) H -/
theorem EvalOM_PtrEq (get : σ → Nat → Prop) (ro : Prop) (H : (σ → hprop) × ffi_proj φ)
    (put : (Nat → Prop) → σ → σ) (env : sem_env v) (n1 n2 : «namespace».id modN varN)
    (v1 v2 : v) (x y : α) (st : σ) (exn : β → v → Prop) :
    ORACLE_ACCESSORS get put H ∧ nsLookup env.v n1 = some v1 ∧ nsLookup env.v n2 = some v2 ∧
    do_eq v1 v2 = Eq_val (x = y) →
    EvalOM get ro env st (App PtrEq [Var n1, Var n2]) (MONAD BOOL exn (Mptr_eq get put x y)) H := by
  rintro ⟨acc,h1,h2,he⟩ s ⟨hs,hg⟩
  let o := misc.shift_seq 1 (s.ptr_eq_oracle 0)
  let po := UPDATE 0 o s.ptr_eq_oracle
  let t := {s with ptr_eq_oracle := po}
  refine ⟨t,_,put o st,s.clock,evaluate_PtrEq_vars s env n1 n2 v1 v2 _ ⟨h1,h2,he⟩,?_,?_,?_⟩
  · simp only [MONAD,Mptr_eq,hg]
    exact ⟨rfl,rfl⟩
  · refine ⟨fun _ => ⟨s.refs,po,rfl⟩,rfl,rfl,?_⟩
    intro F hf
    change set_sep.STAR (set_sep.STAR (H.1 (put o st)) F) GC (cfStore.st2heap H.2 s)
    rw [(acc st o).2]
    exact ⟨_,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hf,⟨set_sep.emp,rfl⟩⟩
  · simp [t,po,UPDATE,(acc st o).1]

/- HOL4: evaluate (s with clock := ck1) env [e1] = (s1,Rval [v]) /\
  evaluate (s1 with clock := ck2) (write name v env) [e2] = (s2,res) ==>
  ?ck. evaluate (s with clock := ck) env [Let (SOME name) e1 e2] =
       (s2,res) -/
theorem evaluate_Let_clocks (s s1 s2 : state φ) (ck1 ck2 : Nat) (env : sem_env v)
    (e1 e2 : exp) (name : varN) (u : v) (res : result (List v) v) :
    evaluate {s with clock := ck1} env [e1] = (s1, Rval [u]) ∧
    evaluate {s1 with clock := ck2} (ml_prog.write name u env) [e2] = (s2, res) →
    ∃ ck, evaluate {s with clock := ck} env [Let (some name) e1 e2] = (s2, res) := by
  rintro ⟨h1,h2⟩
  obtain ⟨ck,hk⟩ := evaluate_set_clock _ _ _ _ _ ⟨h1,by simp⟩ ck2
  refine ⟨ck,?_⟩
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1]
  simp only at hk
  rw [hk]
  exact h2

/- HOL4: EvalOM get ro env st e1 (MONAD b exn x) H /\
  (!z v. b z v ==>
    EvalOM get ro (write name v env) (SND (x st)) e2
      (MONAD a exn (f z)) H) ==>
  EvalOM get ro env st (Let (SOME name) e1 e2)
    (MONAD a exn (st_ex_bind x f)) H -/
theorem EvalOM_bind (get : σ → Nat → Prop) (ro : Prop) (H : (σ → hprop) × ffi_proj φ)
    (env : sem_env v) (st : σ) (e1 e2 : exp) (name : varN)
    (a : α → v → Prop) (b : β → v → Prop) (exn : γ → v → Prop)
    (x : M σ β γ) (f : β → M σ α γ) :
    EvalOM get ro env st e1 (MONAD b exn x) H ∧
    (∀ z u, b z u → EvalOM get ro (ml_prog.write name u env) (x st).2 e2 (MONAD a exn (f z)) H) →
    EvalOM get ro env st (Let (some name) e1 e2) (MONAD a exn (st_ex_bind x f)) H := by
  rintro ⟨he,hf⟩ s hs
  obtain ⟨s1,r,t,k,ev,hp,fr⟩ := he s hs
  simp only [MONAD] at hp
  split at hp
  · rename_i z t' u hx
    obtain ⟨rfl,hb⟩ := hp
    obtain ⟨s2,r2,t2,k2,e2,hp2,fr2⟩ :=
      hf z u hb s1 (by rw [hx]; exact ORACLE_REFS_FRAME_imp _ _ _ _ _ _ _ ⟨hs,fr⟩)
    rw [hx] at hp2 fr2
    obtain ⟨ck,ec⟩ := evaluate_Let_clocks _ _ _ _ _ _ _ _ _ _ _ ⟨ev,e2⟩
    refine ⟨s2,r2,t2,ck,ec,?_,ORACLE_REFS_FRAME_trans _ _ _ _ _ _ _ _ _ ⟨fr,fr2⟩⟩
    simpa only [MONAD,st_ex_bind,hx] using hp2
  · rename_i z t' u hx
    obtain ⟨rfl,hb⟩ := hp
    refine ⟨s1,Rerr (Rraise u),_,k,?_,?_,fr⟩
    · rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ev]
    · simp [MONAD,st_ex_bind,hx,hb]
  · contradiction

/- HOL4: EvalM ro env st exp P H /\ no_ptr_eq exp /\
  (!st2 res. P st (st2,res) ==> get st2 = get st) ==>
  EvalOM get ro env st exp P H -/
theorem EvalOM_from_EvalM (get : σ → Nat → Prop) (ro : Prop) (H : (σ → hprop) × ffi_proj φ)
    (env : sem_env v) (st : σ) (e : exp) (P : σ → σ × result (List v) v → Prop) :
    EvalM ro env st e P H ∧ no_ptr_eq e ∧ (∀ st2 res, P st (st2, res) → get st2 = get st) →
    EvalOM get ro env st e P H := by
  rintro ⟨he,hn,hg⟩ s ⟨hs,ho⟩
  obtain ⟨t,r,u,k,ev,hp,hf⟩ := he s hs
  refine ⟨t,r,u,k,ev,hp,hf,?_⟩
  rw [hg u r hp,ho,evaluate_no_ptr_eq_preserves_oracle _ _ _ _ _ ⟨hn,ev⟩]

/- HOL4: Eval env exp (a x) /\ no_ptr_eq exp ==>
  EvalOM get ro env st exp (MONAD a exn (st_ex_return x)) H -/
theorem EvalOM_return (get : σ → Nat → Prop) (ro : Prop) (H : (σ → hprop) × ffi_proj φ)
    (env : sem_env v) (st : σ) (e : exp) (a : α → v → Prop) (x : α) (exn : β → v → Prop) :
    Eval env e (a x) ∧ no_ptr_eq e →
    EvalOM get ro env st e (MONAD a exn (st_ex_return x)) H := by
  rintro ⟨he,hn⟩
  refine EvalOM_from_EvalM get ro H env st e _ ⟨EvalM_return ro env st a x e H exn he,hn,?_⟩
  intro t r hp
  simp only [MONAD,st_ex_return] at hp
  split at hp <;> simp_all

/- HOL4: ORACLE_ACCESSORS get put H /\ EqualityType a /\
  Eval env (Var n1) (a x) /\ Eval env (Var n2) (a y) ==>
  EvalOM get ro env st (App PtrEq [Var n1; Var n2])
    (MONAD BOOL exn (Mptr_eq get put x y)) H -/
theorem EvalOM_PtrEq_Eval (get : σ → Nat → Prop) (ro : Prop) (H : (σ → hprop) × ffi_proj φ)
    (put : (Nat → Prop) → σ → σ) (env : sem_env v) (n1 n2 : «namespace».id modN varN)
    (a : α → v → Prop) (x y : α) (st : σ) (exn : β → v → Prop) :
    ORACLE_ACCESSORS get put H ∧ EqualityType a ∧ Eval env (Var n1) (a x) ∧ Eval env (Var n2) (a y) →
    EvalOM get ro env st (App PtrEq [Var n1, Var n2]) (MONAD BOOL exn (Mptr_eq get put x y)) H := by
  rintro ⟨hg,ha,hx,hy⟩
  obtain ⟨u,hu,au⟩ := Aux.M5PartA.varIff.mp hx
  obtain ⟨v,hv,av⟩ := Aux.M5PartA.varIff.mp hy
  refine EvalOM_PtrEq get ro H put env n1 n2 u v x y st exn ⟨hg,hu,hv,?_⟩
  rw [Aux.M5PartA.eqVal u v (ha.2.2 _ _ _ _ ⟨au,av⟩),propext (ha.2.1 _ _ _ _ ⟨au,av⟩)]

/- HOL4: (!x v st. a x v ==>
    EvalOM get ro (write name v env) st body (MONAD b exn (f x)) H) ==>
  Eval env (Fun name body) (ArrowOM get ro H a b exn f) -/
theorem Eval_ArrowOM (get : σ → Nat → Prop) (ro : Prop) (H : (σ → hprop) × ffi_proj φ)
    (env : sem_env v) (name : varN) (body : exp) (a : α → v → Prop) (b : β → v → Prop)
    (exn : γ → v → Prop) (f : α → M σ β γ) :
    (∀ x u st, a x u → EvalOM get ro (ml_prog.write name u env) st body (MONAD b exn (f x)) H) →
    Eval env (Fun name body) (ArrowOM get ro H a b exn f) := by
  intro h rs po
  refine ⟨Closure env name body,[],po,?_,?_⟩
  · rw [List.append_nil]
    exact ⟨rfl,0,0,by simp [evaluate]⟩
  · intro x w t hw
    exact ⟨ml_prog.write name w env,body,rfl,h x w t hw⟩

/- HOL4: Eval env (Var name) (BOOL test) /\
  (test ==> EvalOM get ro env st e1 (MONAD a exn x) H) /\
  (~test ==> EvalOM get ro env st e2 (MONAD a exn y) H) ==>
  EvalOM get ro env st (If (Var name) e1 e2)
    (MONAD a exn (if test then x else y)) H -/
theorem EvalOM_If_Var (get : σ → Nat → Prop) (ro : Prop) (H : (σ → hprop) × ffi_proj φ)
    (env : sem_env v) (st : σ) (name : «namespace».id modN varN) (test : Prop) (e1 e2 : exp)
    (a : α → v → Prop) (exn : β → v → Prop) (x y : M σ α β) :
    Eval env (Var name) (BOOL test) ∧ (test → EvalOM get ro env st e1 (MONAD a exn x) H) ∧
    (¬ test → EvalOM get ro env st e2 (MONAD a exn y) H) →
    EvalOM get ro env st (If (Var name) e1 e2) (MONAD a exn (if test then x else y)) H := by
  rintro ⟨ht,hy,hn⟩ s hs
  obtain ⟨v,hv,bv⟩ := Aux.M5PartA.varIff.mp ht
  obtain rfl : v = Boolv test := bv
  by_cases h : test
  · obtain ⟨t,r,u,k,e,hp,hf⟩ := hy h s hs
    rw [if_pos h]
    exact ⟨t,r,u,k,by rw [evaluate,(fix_clock_evaluate _ _ _ []).1,evaluate,hv]; simp only [HD]; rw [show do_if (Boolv test) e1 e2 =  (if test then e1 else e2) by by_cases hb : test <;> simp [hb,do_if,Boolv]]; simpa only [h,if_true,if_false] using e,hp,hf⟩
  · obtain ⟨t,r,u,k,e,hp,hf⟩ := hn h s hs
    rw [if_neg h]
    exact ⟨t,r,u,k,by rw [evaluate,(fix_clock_evaluate _ _ _ []).1,evaluate,hv]; simp only [HD]; rw [show do_if (Boolv test) e1 e2 =  (if test then e1 else e2) by by_cases hb : test <;> simp [hb,do_if,Boolv]]; simpa only [h,if_true,if_false] using e,hp,hf⟩

end ml_monad_oracle
