import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.AltSemantics.Proofs.Determ
import CakeML.Aux.M3PartC.FiniteTrace
import CakeML.Aux.M3PartC.OperandLimit

namespace Aux.M3PartC
open HOL semanticPrimitives smallStep

theorem path_after_step {φ : Type} {a b q : small_state φ} (step : e_step a = Estep b)
    (stop : e_step q ≠ Estep b) : RTC e_step_reln a q ↔ RTC e_step_reln b q := by
  constructor
  · intro h
    cases h with
    | refl => exact (stop step).elim
    | step _ c _ first rest =>
      have eq : Estep b = Estep c := step.symm.trans first
      cases eq
      exact rest
  · exact RTC.step _ _ _ step

theorem eval_after_step {φ : Type} {en en' : sem_env v} {s s' : small_store φ}
    {e e' : ast.exp} {c c' : List ctxt} {r}
    (step : e_step (en,s,smallStep.Exp e,c) = Estep (en',s',smallStep.Exp e',c')) :
    small_eval en s e c r ↔ small_eval en' s' e' c' r := by
  rcases r with ⟨st,v | (v | a)⟩
  · exact exists_congr fun _ => path_after_step step (by intro h; cases h)
  · exact exists_congr fun _ => path_after_step step (by intro h; cases h)
  · apply exists_congr; intro env
    apply exists_congr; intro ev
    apply exists_congr; intro cs
    apply and_congr_left
    intro h
    exact path_after_step step (by rw [h]; simp)

def extends_step {φ : Type} (tail : List ctxt) (r r' : e_step_result φ) : Prop :=
  match r with
  | Estep (en,s,ev,cs) => r' = Estep (en,s,ev,cs ++ tail)
  | Eabort a => r' = Eabort a
  | Estuck => True

theorem application_extends {φ : Type} (op) (env) (s : small_store φ) (vs) (c tail : List ctxt) :
    extends_step tail (application op env s vs c) (application op env s vs (c ++ tail)) := by
  unfold application
  repeat' first | rfl | (split <;> try simp_all only [«return», List.cons_append])

theorem application_progress {φ : Type} (op) (env) (s : small_store φ) (vs) (c : List ctxt) :
    application op env s vs c ≠ Estuck ∧ application op env s vs c ≠ Eabort Rtimeout_error := by
  unfold application
  repeat' first | (solve | simp [«return»]) | (split <;> try simp_all only [«return», reduceCtorEq, not_false_eq_true, true_and, e_step_result.Eabort.injEq])
  all_goals
    constructor
    · intro h; cases h
    · intro h; cases h
      exact semanticPrimitivesProps.do_app_not_timeout _ _ _ _ _ (by assumption) rfl

theorem step_progress {φ : Type} (env) (s : small_store φ) (ev) (c : List ctxt)
    (nonfinal : ¬ ((∃ v, ev = smallStep.Val v ∨ ev = Exn v) ∧ c = [])) :
    e_step (env,s,ev,c) ≠ Estuck ∧ e_step (env,s,ev,c) ≠ Eabort Rtimeout_error := by
  cases ev with
  | Exp e =>
    cases e <;> simp only [e_step,push,«return»]
    all_goals repeat' first | exact application_progress .. | (solve | simp) | (split <;> try simp_all only)
  | Exn v =>
    cases c with
    | nil => exact (nonfinal ⟨⟨v,.inr rfl⟩,rfl⟩).elim
    | cons h c => rcases h with ⟨f,en⟩; cases f <;> simp [e_step]
  | Val v =>
    cases c with
    | nil => exact (nonfinal ⟨⟨v,.inl rfl⟩,rfl⟩).elim
    | cons hd cs =>
      rcases hd with ⟨f,en⟩
      cases f <;> simp only [e_step,«continue»,push,«return»]
      all_goals repeat' first | exact application_progress .. | (solve | simp) | (split <;> try simp_all only)

theorem step_extends {φ : Type} (env) (s : small_store φ) (ev) (c tail : List ctxt) :
    extends_step tail (e_step (env,s,ev,c)) (e_step (env,s,ev,c ++ tail)) := by
  cases ev with
  | Exp e =>
    cases e <;> simp only [e_step,push,«return»]
    all_goals repeat' first | rfl | exact application_extends .. | (split <;> try simp_all only)
  | Exn v =>
    cases c with
    | nil => trivial
    | cons hd cs => rcases hd with ⟨f,en⟩; cases f <;> rfl
  | Val v =>
    cases c with
    | nil => trivial
    | cons hd cs =>
      rcases hd with ⟨f,en⟩
      cases f <;> simp only [List.cons_append,e_step,«continue»,push,«return»]
      all_goals repeat' first | rfl | exact application_extends .. | (split <;> try simp_all only)

end Aux.M3PartC

namespace smallStepProps
open HOL ast semanticPrimitives smallStep «namespace»

/- HOL4: (!env s. small_eval_list env s [] (s, Rval [])) ∧
  (!s1 env e es v vs s2 s3 env'.
     e_step_reln^* (env,s1,Exp e,[]) (env',s2,Val v,[]) ∧
     small_eval_list env s2 es (s3, Rval vs)
     ⇒
     small_eval_list env s1 (e::es) (s3, Rval (v::vs))) ∧
  (!s1 env e es env' s2 s3 v err_v.
     e_step_reln^* (env,s1,Exp e,[]) (env',s3,Exn err_v,[]) ∨
     (e_step_reln^* (env,s1,Exp e,[]) (env',s2,Val v,[]) ∧
      small_eval_list env s2 es (s3, Rerr (Rraise err_v)))
     ⇒
     (small_eval_list env s1 (e::es) (s3, Rerr (Rraise err_v)))) ∧
  (!s1 env e es e' c' env' s2 v s3.
     (e_step_reln^* (env,s1,Exp e,[]) (env',s3,e',c') ∧
      (e_step (env',s3,e',c') = Eabort ( a))) ∨
     (e_step_reln^* (env,s1,Exp e,[]) (env',s2,Val v,[]) ∧
      small_eval_list env s2 es (s3,  Rerr (Rabort a)))
     ⇒
     (small_eval_list env s1 (e::es) (s3,  Rerr (Rabort a)))) -/
inductive small_eval_list {φ : Type} (env : sem_env v) :
    small_store φ → List exp → small_store φ × result (List v) v → Prop where
  | nil : small_eval_list env s [] (s, Rval [])
  | cons : small_eval env s₁ e [] (s₂, Rval x) →
      small_eval_list env s₂ es (s₃, Rval xs) →
      small_eval_list env s₁ (e :: es) (s₃, Rval (x :: xs))
  | headError : small_eval env s₁ e [] (s₂, Rerr err) →
      small_eval_list env s₁ (e :: es) (s₂, Rerr err)
  | tailError : small_eval env s₁ e [] (s₂, Rval x) →
      small_eval_list env s₂ es (s₃, Rerr err) →
      small_eval_list env s₁ (e :: es) (s₃, Rerr err)

/- HOL4: (!env s err_v v. small_eval_match env s v [] err_v (s,  Rerr (Rraise err_v))) ∧
  (!env s p e pes r v err_v.
     ALL_DISTINCT (pat_bindings p) ∧
     pmatch env.c (FST s) p v [] = Match env' ∧
     small_eval (env with v := nsAppend (alist_to_ns env') env.v) s e [] r
     ⇒
     small_eval_match env s v ((p,e)::pes) err_v r) ∧
  (!env s e p pes r v err_v.
     ALL_DISTINCT (pat_bindings p) ∧
     (pmatch env.c (FST s) p v [] = No_match) ∧
     small_eval_match env s v pes err_v r
     ⇒
     small_eval_match env s v ((p,e)::pes) err_v r) ∧
  (!env s p e pes v err_v.
     ¬(ALL_DISTINCT (pat_bindings p))
     ⇒
     small_eval_match env s v ((p,e)::pes) err_v (s,  Rerr (Rabort Rtype_error))) ∧
  (!env s p e pes v err_v.
     (pmatch env.c (FST s) p v [] = Match_type_error)
     ⇒
     small_eval_match env s v ((p,e)::pes) err_v (s,  Rerr (Rabort Rtype_error))) -/
inductive small_eval_match {φ : Type} (env : sem_env v) (s : small_store φ) (x : v) :
    List (pat × exp) → v → small_store φ × result v v → Prop where
  | nil : small_eval_match env s x [] err_v (s, Rerr (Rraise err_v))
  | matched : ALL_DISTINCT (pat_bindings p) → pmatch env.c s.1 p x [] = Match bindings →
      small_eval {env with v := nsAppend (alist_to_ns bindings) env.v} s e [] r →
      small_eval_match env s x ((p, e) :: pes) err_v r
  | noMatch : ALL_DISTINCT (pat_bindings p) → pmatch env.c s.1 p x [] = No_match →
      small_eval_match env s x pes err_v r →
      small_eval_match env s x ((p, e) :: pes) err_v r
  | duplicate : ¬ ALL_DISTINCT (pat_bindings p) →
      small_eval_match env s x ((p, e) :: pes) err_v (s, Rerr (Rabort Rtype_error))
  | matchError : pmatch env.c s.1 p x [] = Match_type_error →
      small_eval_match env s x ((p, e) :: pes) err_v (s, Rerr (Rabort Rtype_error))

/- HOL4: (alt_small_eval env s1 e c (s2,  Rval v) ⇔
     ∃env'. e_step_reln^* (env,s1,e,c) (env',s2,Val v,[])) ∧
  (alt_small_eval env s1 e c (s2,  Rerr (Rraise err_v)) ⇔
     ∃env'.
       e_step_reln^* (env,s1,e,c) (env',s2,Exn err_v,[])) ∧
  (alt_small_eval env s1 e c (s2,  Rerr (Rabort a)) ⇔
     ∃env' e' c' .
       e_step_reln^* (env,s1,e,c) (env',s2,e',c') ∧
       (e_step (env',s2,e',c') = Eabort (a))) -/
def alt_small_eval (env : sem_env v) (s : small_store φ) (ev : exp_val_exn) (cs : List ctxt) :
    small_store φ × result v v → Prop
  | (s', .Rval x) => ∃ env', RTC e_step_reln (env, s, ev, cs) (env', s', .Val x, [])
  | (s', .Rerr (.Rraise x)) => ∃ env', RTC e_step_reln (env, s, ev, cs) (env', s', .Exn x, [])
  | (s', .Rerr (.Rabort a)) => ∃ env' ev' cs',
      RTC e_step_reln (env, s, ev, cs) (env', s', ev', cs') ∧
      e_step (env', s', ev', cs') = .Eabort a

/- HOL4: (ALL_DISTINCT (pat_bindings p) ∧
   pmatch env.c (FST s) p v [] = Match env' ∧
   RTC e_step_reln (env with v := nsAppend (alist_to_ns env') env.v, s,  Exp e, [])
    (env'', s', ev, cs)
  ⇒ e_step_to_match env s v ((p,e)::pes) s') ∧

  (ALL_DISTINCT (pat_bindings p) ∧
   pmatch env.c (FST s) p v [] = No_match ∧
   e_step_to_match env s v pes s'
  ⇒ e_step_to_match env s v ((p,e)::pes) s' ) -/
inductive e_step_to_match {φ : Type} (env : sem_env v) (s : small_store φ) (x : v) :
    List (pat × exp) → small_store φ → Prop where
  | matched : ALL_DISTINCT (pat_bindings p) → pmatch env.c s.1 p x [] = Match bindings →
      RTC e_step_reln ({env with v := nsAppend (alist_to_ns bindings) env.v}, s, .Exp e, [])
        (env', s', ev, cs) → e_step_to_match env s x ((p, e) :: pes) s'
  | noMatch : ALL_DISTINCT (pat_bindings p) → pmatch env.c s.1 p x [] = No_match →
      e_step_to_match env s x pes s' → e_step_to_match env s x ((p, e) :: pes) s'

/- HOL4: small_eval_decs benv st [] (st, Rval empty_dec_env) ∧

  (small_eval_dec benv (st, Decl d, []) (st', Rval env) ∧
   small_eval_decs (env +++ benv) st' ds (st'', r)
      ⇒ small_eval_decs benv st (d::ds) (st'', combine_dec_result env r)) ∧

  (small_eval_dec benv (st, Decl d, []) (st', Rerr e)
      ⇒ small_eval_decs benv st (d::ds) (st', Rerr e)) -/
inductive small_eval_decs {φ : Type} :
    sem_env v → state φ → List dec → state φ × result (sem_env v) v → Prop where
  | nil : small_eval_decs benv st [] (st, Rval empty_dec_env)
  | cons : small_eval_dec benv (st, .Decl d, []) (st', Rval env) →
      small_eval_decs (env +++ benv) st' ds (st'', r) →
      small_eval_decs benv st (d :: ds) (st'', combine_dec_result env r)
  | error : small_eval_dec benv (st, .Decl d, []) (st', Rerr err) →
      small_eval_decs benv st (d :: ds) (st', Rerr err)

open Classical ffi mlstring determ

set_option autoImplicit false

/- HOL4: ∀op env s vs c.
    application op env s vs c =
    if op = Opapp then case do_opapp vs of NONE => Eabort Rtype_error | SOME (env,e) => Estep (env,s,Exp e,c)
    else if op = ThunkOp ForceThunk then
      case vs of
        [] => Eabort Rtype_error
      | Litv v20::v5 => Eabort Rtype_error
      | Conv v21 v22::v5 => Eabort Rtype_error
      | Closure v23 v24 v25::v5 => Eabort Rtype_error
      | Recclosure v26 v27 v28::v5 => Eabort Rtype_error
      | [Loc b n] =>
        (case dest_thunk [Loc b n] (FST s) of
           BadRef => Eabort Rtype_error
         | NotThunk => Eabort Rtype_error
         | IsThunk Evaluated v => Estep (env,s,Val v,c)
         | IsThunk NotEvaluated v => Estep (env,s,Val v,(Capp Opapp [Conv NONE []] () [],env)::(Cforce n,env)::c))
      | Loc b n::v36::v37 => Eabort Rtype_error
      | Vectorv v31::v5 => Eabort Rtype_error
      | Env v32 v33::v5 => Eabort Rtype_error
    else if op = PtrEq then
      case vs of
        [] => Eabort Rtype_error
      | [v1] => Eabort Rtype_error
      | [v1; v2] =>
        (case do_eq v1 v2 of
           Eq_val b =>
             (let po = SND (SND s) in return env (FST s,FST (SND s),po⦇0 ↦ shift_seq 1 (po 0)⦈) (Boolv (b ∧ po 0 0)) c)
         | Eq_type_error => Eabort Rtype_error)
      | v1::v2::v12::v13 => Eabort Rtype_error
    else
      case do_app (FST s,FST (SND s)) op vs of
        NONE => Eabort Rtype_error
      | SOME ((refs',ffi'),r) =>
        (let
           s' = (refs',ffi',SND (SND s))
         in
           case r of
             Rval v' => return env s' v' c
           | Rerr (Rraise v) => Estep (env,s',Exn v,c)
           | Rerr (Rabort a) => Eabort a) -/
theorem application_thm {φ : Type} :
    ∀ op env s vs c, application (φ := φ) op env s vs c = (if op = Opapp then (match do_opapp vs with
      | none => Eabort Rtype_error
      | some (env, e) => Estep (env, s, smallStep.Exp e, c)) else if op = ThunkOp ForceThunk then (match vs with
      | [] => Eabort Rtype_error
      | Litv v20 :: v5 => Eabort Rtype_error
      | Conv v21 v22 :: v5 => Eabort Rtype_error
      | Closure v23 v24 v25 :: v5 => Eabort Rtype_error
      | Recclosure v26 v27 v28 :: v5 => Eabort Rtype_error
      | [Loc b n] => (match dest_thunk [Loc b n] (Prod.fst s) with
        | BadRef => Eabort Rtype_error
        | NotThunk => Eabort Rtype_error
        | IsThunk Evaluated v => Estep (env, s, smallStep.Val v, c)
        | IsThunk NotEvaluated v => Estep (env, s, smallStep.Val v, (Capp Opapp [Conv none []] () [], env)
          :: (Cforce n, env) :: c))
      | Loc b n :: v36 :: v37 => Eabort Rtype_error
      | Vectorv v31 :: v5 => Eabort Rtype_error
      | semanticPrimitives.Env v32 v33 :: v5 => Eabort Rtype_error) else if op = PtrEq then (match vs with
      | [] => Eabort Rtype_error
      | [v1] => Eabort Rtype_error
      | [v1, v2] => (match do_eq v1 v2 with
        | Eq_val b => (let po := Prod.snd (Prod.snd s); smallStep.«return» env (Prod.fst s, Prod.fst (Prod.snd
          s), UPDATE 0 (misc.shift_seq 1 (po 0)) po) (Boolv (b ∧ po 0 0)) c)
        | Eq_type_error => Eabort Rtype_error)
      | v1 :: v2 :: v12 :: v13 => Eabort Rtype_error) else (match do_app (φ := φ) (Prod.fst s, Prod.fst (Prod.snd
        s)) op vs with
      | none => Eabort Rtype_error
      | some ((refs', ffi'), r) => (let s' := (refs', ffi', Prod.snd (Prod.snd s)); (match r with
        | Rval v' => smallStep.«return» env s' v' c
        | Rerr (Rraise v) => Estep (env, s', Exn v, c)
        | Rerr (Rabort a) => Eabort a)))) := by
  intro op en s vs cs
  unfold application
  split
  · simp; split <;> simp_all
  · simp
    cases vs with
    | nil => rfl
    | cons v vs =>
      cases v <;> try rfl
      cases vs <;> try rfl
      rename_i b n
      cases h : dest_thunk [Loc b n] s.1 with
      | BadRef => simp [h]
      | NotThunk => simp [h]
      | IsThunk status val => cases status <;> simp [h]
  · simp
    cases vs with
    | nil => rfl
    | cons a vs =>
      cases vs with
      | nil => rfl
      | cons b vs => 
        cases vs with
        | nil => cases h : do_eq a b <;> simp [h]
        | cons => rfl
  · rename_i h1 h2 h3
    simp only [if_neg h1,if_neg h2,if_neg h3]
    split <;> simp_all only
    split <;> simp_all only

/- HOL4: !l. l = [] ∨ ?x l'. l = l' ++ [x] -/
theorem list_end_case {α : Type} :
    ∀ (l : List α), l = [] ∨ (∃ x l', l = l' ++ [x]) := by
  intro l
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    right
    rcases ih with rfl | ⟨x,q,rfl⟩
    · exact ⟨a, [], rfl⟩
    · exact ⟨x, a :: q, rfl⟩

/- HOL4: ∀s env e c cenv' s' env' e' c' r.
    e_step_reln^* (env,s,Exp e,c) (env',s',Exp e',c') ∧
    small_eval env' s' e' c' r
    ⇒
    small_eval env s e c r -/
theorem small_eval_prefix {φ α : Type} :
    ∀ s env e c (cenv' : α) s' env' e' c' r, RTC (e_step_reln (φ := φ)) (env, s, smallStep.Exp e, c) (env', s',
      smallStep.Exp e', c') ∧ small_eval (φ := φ) env' s' e' c' r → small_eval (φ := φ) env s e c r := by
  rintro s env e c _ s' env' e' c' ⟨st,r⟩ ⟨path,h⟩
  rcases r with v | (v | a)
  · obtain ⟨env'',k⟩ := h; exact ⟨env'', Aux.M3PartC.rtc_join path k⟩
  · obtain ⟨env'',k⟩ := h; exact ⟨env'', Aux.M3PartC.rtc_join path k⟩
  · obtain ⟨env'',ev,cs,k,he⟩ := h; exact ⟨env'',ev,cs,Aux.M3PartC.rtc_join path k,he⟩

/- HOL4: !s env e c s' env' e' c' c''.
    (e_step (env,s,e,c) = Estep (env',s',e',c'))
    ⇒
    (e_step (env,s,e,c++c'') = Estep (env',s',e',c'++c'')) -/
theorem e_single_step_add_ctxt {φ : Type} :
    ∀ s env e c s' env' e' c' c'', e_step (φ := φ) (env, s, e, c) = Estep (env', s', e', c') →
      e_step (φ := φ) (env, s, e, c ++ c'') = Estep (env', s', e', c' ++ c'') := by
  intro s env ev c s' en' ev' c' tail h
  have k := Aux.M3PartC.step_extends env s ev c tail
  rwa [h] at k

/- HOL4: !env s fp e c c'.
    (e_step (env,s,e,c) = Eabort a)
    ⇒
    (e_step (env,s,e,c++c') = Eabort a) -/
theorem e_single_error_add_ctxt {φ α : Type} :
    ∀ a, ∀ env s (fp : α) e c c', e_step (φ := φ) (env, s, e, c) = Eabort a → e_step (φ := φ) (env, s, e, c ++
      c') = Eabort a := by
  intro a env s _ ev c tail h
  have k := Aux.M3PartC.step_extends env s ev c tail
  rwa [h] at k

/- HOL4: !env s e c c'.
    (e_step (env,s,e,c) = Eabort a)
    ⇒
    (e_step (env,s,e,c++c') = Eabort a) -/
theorem e_single_error_add_ctxt_optimise {φ : Type} :
    ∀ a, ∀ env s e c c', e_step (φ := φ) (env, s, e, c) = Eabort a → e_step (φ := φ) (env, s, e, c ++ c') = Eabort
      a := by
  exact fun a env s => e_single_error_add_ctxt a env s ()

/- HOL4: !st1 st2.
    e_step_reln^* st1 st2 ⇒
    !s1 env1 e1 c1 s2 env2 e2 c2 c'.
      (st1 = (env1,s1,e1,c1)) ∧ (st2 = (env2,s2,e2,c2))
      ⇒
      e_step_reln^* (env1,s1,e1,c1++c') (env2,s2,e2,c2++c') -/
theorem e_step_add_ctxt_help {φ : Type} :
    ∀ st1 st2, RTC (e_step_reln (φ := φ)) st1 st2 → (∀ s1 env1 e1 c1 s2 env2 e2 c2 c', st1 = (env1, s1, e1, c1) ∧
      st2 = (env2, s2, e2, c2) → RTC (e_step_reln (φ := φ)) (env1, s1, e1, c1 ++ c') (env2, s2, e2, c2 ++ c')) := by
  intro st1 st2 h
  induction h with
  | refl =>
    rintro s env e c s' env' e' c' tail ⟨rfl,h⟩
    cases h
    exact .refl _
  | step a b z hab hbz ih =>
    rintro s env e c s' env' e' c' tail ⟨rfl,rfl⟩
    rcases b with ⟨en,st,ev,cs⟩
    exact .step _ _ _ (e_single_step_add_ctxt _ _ _ _ _ _ _ _ _ hab)
      (ih _ _ _ _ _ _ _ _ tail ⟨rfl,rfl⟩)

/- HOL4: !s1 env1 e1 c1 s2 env2 e2 c2 c'.
    e_step_reln^* (env1,s1,e1,c1) (env2,s2,e2,c2)
    ⇒
    e_step_reln^* (env1,s1,e1,c1++c') (env2,s2,e2,c2++c') -/
theorem e_step_add_ctxt {φ : Type} :
    ∀ s1 env1 e1 c1 s2 env2 e2 c2 c', RTC (e_step_reln (φ := φ)) (env1, s1, e1, c1) (env2, s2, e2, c2) →
      RTC (e_step_reln (φ := φ)) (env1, s1, e1, c1 ++ c') (env2, s2, e2, c2 ++ c') := by
  intros s en e c s' en' e' c' tail h
  exact e_step_add_ctxt_help _ _ h _ _ _ _ _ _ _ _ tail ⟨rfl,rfl⟩

/- HOL4: !s env fp c v.
    EVERY (\c. (¬?pes env. c = (Chandle () pes, env)) ) c ∧
    (c ≠ [])
    ⇒
    e_step_reln^* (env,s,Exn v,c) (env,s,Exn v,[]) -/
theorem e_step_raise_lemma {φ α : Type} :
    ∀ s env (fp : α) c v, EVERY (fun c => ¬ (∃ pes env, c = (Chandle () pes, env))) c ∧
      c ≠ [] → RTC (e_step_reln (φ := φ)) (env, s, Exn v, c) (env, s, Exn v, []) := by
  intro s env _ cs v ⟨h,hn⟩
  clear hn
  induction cs with
  | nil => exact .refl _
  | cons f cs ih =>
    rcases f with ⟨fr,en⟩
    obtain ⟨hf,ht⟩ := h
    apply RTC.step _ (env,s,Exn v,cs) _ _ (ih ht)
    cases fr <;> first | rfl | exact (hf ⟨_,_,rfl⟩).elim

/- HOL4: !s env e c err c' s'.
    EVERY (\c. (¬?pes env. c = (Chandle () pes, env))) c'
    ⇒
    small_eval env s e c (s', Rerr err) ⇒ small_eval env s e (c++c') (s', Rerr err) -/
theorem small_eval_err_add_ctxt_226 {φ : Type} :
    ∀ s env e c err c' s', EVERY (fun c => ¬ (∃ pes env, c = (Chandle () pes, env))) c' →
      small_eval (φ := φ) env s e c (s', Rerr err) → small_eval (φ := φ) env s e (c ++ c') (s', Rerr err) := by
  intro s env e c err tail st h eval
  cases err with
  | Rraise v =>
    obtain ⟨en,path⟩ := eval
    refine ⟨en, Aux.M3PartC.rtc_join (e_step_add_ctxt _ _ _ _ _ _ _ _ tail path) ?_⟩
    by_cases he : tail = []
    · subst tail; exact .refl _
    · exact e_step_raise_lemma _ _ () _ _ ⟨h,he⟩
  | Rabort a =>
    obtain ⟨en,ev,cs,path,he⟩ := eval
    exact ⟨en,ev,cs++tail,e_step_add_ctxt _ _ _ _ _ _ _ _ tail path,
      e_single_error_add_ctxt_optimise _ _ _ _ _ _ he⟩

/- HOL4: ∀s env e c err c' s'.
    EVERY (λc. ∀pes env. c ≠ (Chandle () pes,env)) c' ∧ small_eval env s e c (s',Rerr err) ⇒
    small_eval env s e (c ++ c') (s',Rerr err) -/
theorem small_eval_err_add_ctxt {φ : Type} :
    ∀ s env e c err c' s', EVERY (fun c => ∀ pes env, c ≠ (Chandle () pes, env)) c' ∧
      small_eval (φ := φ) env s e c (s', Rerr err) → small_eval (φ := φ) env s e (c ++ c') (s', Rerr err) := by
  rintro s en e c err tail s' ⟨h,k⟩
  apply small_eval_err_add_ctxt_226 _ _ _ _ _ _ _ _ k
  rw [Aux.EVERY_iff] at h ⊢
  rintro a ha ⟨p,en',he⟩
  exact h a ha p en' he

/- HOL4: !s env cn e1 pes c r.
    small_eval env s (Raise e1) c r =
    small_eval env s e1 ((Craise (),env)::c) r -/
theorem small_eval_raise {φ α β : Type} :
    ∀ s env (cn : α) e1 (pes : β) c r, small_eval (φ := φ) env s (Raise e1) c r ↔
      small_eval (φ := φ) env s e1 ((Craise (), env) :: c) r := by
  intros; exact Aux.M3PartC.eval_after_step rfl

/- HOL4: !env s cn e1 pes c r.
    small_eval env s (Handle e1 pes) c r =
    small_eval env s e1 ((Chandle () pes,env)::c) r -/
theorem small_eval_handle {φ α : Type} :
    ∀ env s (cn : α) e1 pes c r, small_eval (φ := φ) env s (Handle e1 pes) c r ↔
      small_eval (φ := φ) env s e1 ((Chandle () pes, env) :: c) r := by
  intros; exact Aux.M3PartC.eval_after_step rfl

/- HOL4: !env s cn e1 es ns c r.
    do_con_check env.c cn (LENGTH (es++[e1]))
    ⇒
    (small_eval env s (Con cn (es++[e1])) c r =
     small_eval env s e1 ((Ccon cn [] () (REVERSE es),env)::c) r) -/
theorem small_eval_con {φ α : Type} :
    ∀ env s cn e1 es (ns : α) c r, do_con_check env.c cn (LENGTH (es ++ [e1])) →
      (small_eval (φ := φ) env s (Con cn (es ++ [e1])) c r ↔ small_eval (φ := φ) env s e1 ((Ccon cn [] () (REVERSE
      es), env) :: c) r) := by
  intro env s cn e es _ c r h
  apply Aux.M3PartC.eval_after_step
  simp only [e_step, show do_con_check env.c cn (es ++ [e]).length from h, if_true,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, REVERSE]
  rfl

/- HOL4: !env s op es c r.
    small_eval env s (App op es) c r ⇔
      (es = [] ∧ small_eval env s (App op []) c r) ∨
      (?e es'. (es = es'++[e]) ∧ small_eval env s e ((Capp op [] () (REVERSE es'),env)::c) r) -/
theorem small_eval_app {φ : Type} :
    ∀ env s op es c r, small_eval (φ := φ) env s (App op es) c r ↔ es = [] ∧ small_eval (φ := φ) env s (App op
      []) c r ∨ (∃ e es', es = es' ++ [e] ∧ small_eval (φ := φ) env s e ((Capp op [] () (REVERSE es'), env)
      :: c) r) := by
  intro env s op es c r
  have one (xs : List exp) (e : exp) :
      small_eval env s (App op (xs ++ [e])) c r ↔ small_eval env s e ((Capp op [] () (REVERSE xs),env)::c) r := by
    apply Aux.M3PartC.eval_after_step
    simp [e_step,push,REVERSE]
  constructor
  · intro h
    rcases list_end_case es with rfl | ⟨x,xs,rfl⟩
    · exact .inl ⟨rfl,h⟩
    · exact .inr ⟨x,xs,rfl,(one xs x).1 h⟩
  · rintro (⟨rfl,h⟩ | ⟨x,xs,rfl,h⟩)
    · exact h
    · exact (one xs x).2 h

/- HOL4: !env s op e1 e2 c r.
    small_eval env s (Log op e1 e2) c r =
    small_eval env s e1 ((Clog op () e2,env)::c) r -/
theorem small_eval_log {φ : Type} :
    ∀ env s op e1 e2 c r, small_eval (φ := φ) env s (Log op e1 e2) c r ↔ small_eval (φ := φ) env s e1 ((Clog op
      () e2, env) :: c) r := by
  intros; exact Aux.M3PartC.eval_after_step rfl

/- HOL4: !env s e1 e2 e3 c r.
    small_eval env s (If e1 e2 e3) c r =
    small_eval env s e1 ((Cif () e2 e3,env)::c) r -/
theorem small_eval_if {φ : Type} :
    ∀ env s e1 e2 e3 c r, small_eval (φ := φ) env s (If e1 e2 e3) c r ↔ small_eval (φ := φ) env s e1 ((Cif () e2
      e3, env) :: c) r := by
  intros; exact Aux.M3PartC.eval_after_step rfl

/- HOL4: !env s e1 pes c r err_v.
    small_eval env s (Mat e1 pes) c r =
    small_eval env s e1 ((Cmat_check () pes (Conv (SOME bind_stamp) []),env)::c) r -/
theorem small_eval_Mat_iff {φ α : Type} :
    ∀ env s e1 pes c r (err_v : α), small_eval (φ := φ) env s (Mat e1 pes) c r ↔
      small_eval (φ := φ) env s e1 ((Cmat_check () pes (Conv (some bind_stamp) []), env) :: c) r := by
  intros; exact Aux.M3PartC.eval_after_step rfl

/- HOL4: !env s n e1 e2 c r.
    small_eval env s (Let n e1 e2) c r =
    small_eval env s e1 ((Clet n () e2,env)::c) r -/
theorem small_eval_let {φ : Type} :
    ∀ env s n e1 e2 c r, small_eval (φ := φ) env s (Let n e1 e2) c r ↔ small_eval (φ := φ) env s e1 ((Clet n ()
      e2, env) :: c) r := by
  intros; exact Aux.M3PartC.eval_after_step rfl

/- HOL4: !menv cenv env s funs e1 c r.
    ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ⇒
    (small_eval env s (Letrec funs e1) c r =
     small_eval (env with v := build_rec_env funs env env.v) s e1 c r) -/
theorem small_eval_letrec {φ α β : Type} :
    ∀ (menv : α) (cenv : β) env s funs e1 c r, ALL_DISTINCT (MAP (fun (x, y, z) => x) funs) →
      (small_eval (φ := φ) env s (Letrec funs e1) c r ↔ small_eval (φ := φ) { env with v := build_rec_env funs env env.v }
      s e1 c r) := by
  intro _ _ env s funs e c r h
  apply Aux.M3PartC.eval_after_step
  simpa [e_step] using h

/- HOL4: !env s e1 t c r.
    small_eval env s (Tannot e1 t) c r =
    small_eval env s e1 ((Ctannot () t,env)::c) r -/
theorem small_eval_tannot {φ : Type} :
    ∀ env s e1 t c r, small_eval (φ := φ) env s (Tannot e1 t) c r ↔ small_eval (φ := φ) env s e1 ((Ctannot () t,
      env) :: c) r := by
  intros; exact Aux.M3PartC.eval_after_step rfl

/- HOL4: !env s e1 l c r.
    small_eval env s (Lannot e1 l) c r =
    small_eval env s e1 ((Clannot () l,env)::c) r -/
theorem small_eval_lannot {φ : Type} :
    ∀ env s e1 l c r, small_eval (φ := φ) env s (Lannot e1 l) c r ↔ small_eval (φ := φ) env s e1 ((Clannot () l,
      env) :: c) r := by
  intros; exact Aux.M3PartC.eval_after_step rfl

/- HOL4: !env s e1 sa c r.
    small_eval env s (Assert e1 sa) c r =
    small_eval env s e1 ((Cassert () sa,env)::c) r -/
theorem small_eval_assert {φ : Type} :
    ∀ env s e1 sa c r, small_eval (φ := φ) env s (Assert e1 sa) c r ↔ small_eval (φ := φ) env s e1 ((Cassert ()
      sa, env) :: c) r := by
  intros; exact Aux.M3PartC.eval_after_step rfl

/- HOL4: !env s1 es r. small_eval_list env s1 es r ⇒
                !vs s2 . (r = (s2,  Rval vs)) ⇒ (LENGTH es = LENGTH vs) -/
theorem small_eval_list_length {φ : Type} :
    ∀ env s1 es r, small_eval_list (φ := φ) env s1 es r → (∀ vs s2, r = (s2, Rval vs) →
      LENGTH es = LENGTH vs) := by
  intro en s es r h
  induction h <;> intros <;> simp_all [LENGTH] <;> grind

/- HOL4: !env s2 es r.
    small_eval_list env s2 es r ⇒
    (!e v vs cn vs' env' s1 s3 v_con.
       do_con_check env.c cn (LENGTH vs' + 1 + LENGTH vs) ∧
       (build_conv env.c cn (REVERSE (REVERSE vs'++[v]++vs)) = SOME v_con) ∧
       (r = (s3,  Rval vs)) ∧ e_step_reln^* (env,s1,Exp e,[]) (env',s2,Val v,[]) ⇒
       e_step_reln^* (env,s1,Exp e,[(Ccon cn vs' () es,env)])
                  (env,s3,Val v_con,[])) -/
end smallStepProps

namespace Aux.M3PartC
open HOL ast semanticPrimitives smallStep smallStepProps

theorem eval_operands {φ : Type} (en : sem_env v) (frame : List v → List exp → ctxt_frame)
    (arity : Nat) (next : ∀ (st : small_store φ) en' v vs e es, vs.length + 2 + es.length = arity →
      e_step_reln (en',st,smallStep.Val v,[(frame vs (e::es),en)])
        (en,st,smallStep.Exp e,[(frame (v::vs) es,en)]))
    (skip : ∀ vs es ps, frame vs es ≠ Chandle () ps)
    {s es out} (h : small_eval_list (φ := φ) en s es out) (en' : sem_env v) (x : v) (vs : List v)
    (length : vs.length + 1 + es.length = arity) :
    match out.2 with
    | Rval vals => ∃ en'' y ys, y::ys = vals.reverse ++ x::vs ∧
        RTC e_step_reln (en',s,smallStep.Val x,[(frame vs es,en)])
          (en'',out.1,smallStep.Val y,[(frame ys [],en)])
    | Rerr err => alt_small_eval en' s (smallStep.Val x) [(frame vs es,en)] (out.1,Rerr err) := by
  induction h generalizing en' x vs with
  | nil => exact ⟨en',x,vs,rfl,.refl _⟩
  | @cons si e sm v es sf vals head _ ih =>
    obtain ⟨ef,path⟩ := head
    have start := RTC.step _ _ _ (next si en' x vs e es (by simp only [List.length_cons] at *; omega))
      (e_step_add_ctxt _ _ _ [] _ _ _ [] [(frame (x::vs) _,en)] path)
    obtain ⟨en'',y,ys,hy,rest⟩ := ih ef _ (x::vs) (by simp only [List.length_cons] at *; omega)
    exact ⟨en'',y,ys,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hy,rtc_join start rest⟩
  | @headError si e sf err es head =>
    have start := next si en' x vs e es (by simp only [List.length_cons] at *; omega)
    have he := small_eval_err_add_ctxt si en e [] err [(frame (x::vs) es,en)] sf ⟨by simp [EVERY,skip],head⟩
    cases err with
    | Rraise v => obtain ⟨ef,p⟩ := he; exact ⟨ef,.step _ _ _ start p⟩
    | Rabort a => obtain ⟨ef,ev,c,p,k⟩ := he; exact ⟨ef,ev,c,.step _ _ _ start p,k⟩
  | @tailError si e sm v es sf err head _ ih =>
    obtain ⟨ef,path⟩ := head
    have start := RTC.step _ _ _ (next si en' x vs e es (by simp only [List.length_cons] at *; omega))
      (e_step_add_ctxt _ _ _ [] _ _ _ [] [(frame (x::vs) es,en)] path)
    have rest := ih ef v (x::vs) (by simp only [List.length_cons] at *; omega)
    cases err with
    | Rraise v => obtain ⟨ef,p⟩ := rest; exact ⟨ef,rtc_join start p⟩
    | Rabort a => obtain ⟨ef,ev,c,p,k⟩ := rest; exact ⟨ef,ev,c,rtc_join start p,k⟩

end Aux.M3PartC

namespace smallStepProps
open HOL ast semanticPrimitives smallStep «namespace» Classical ffi mlstring determ

theorem small_eval_list_step {φ : Type} :
    ∀ env s2 es r, small_eval_list (φ := φ) env s2 es r → (∀ e v vs cn vs' env' s1 s3 v_con, do_con_check env.c
      cn (LENGTH vs' + 1 + LENGTH vs) ∧ build_conv env.c cn (REVERSE ((REVERSE vs' ++ [v]) ++ vs)) = some v_con ∧
      r = (s3, Rval vs) ∧ RTC (e_step_reln (φ := φ)) (env, s1, smallStep.Exp e, []) (env', s2, smallStep.Val
      v, []) → RTC (e_step_reln (φ := φ)) (env, s1, smallStep.Exp e, [(Ccon cn vs' () es, env)]) (env, s3,
      smallStep.Val v_con, [])) := by
  rintro env s es _ h e v vals cn acc en si sf cv ⟨hc,hb,rfl,p⟩
  have hl := small_eval_list_length _ _ _ _ h _ _ rfl
  simp only [LENGTH] at hc hl
  rw [← hl] at hc
  obtain ⟨ef,y,ys,hy,path⟩ := Aux.M3PartC.eval_operands env (fun vs es => Ccon cn vs () es) _ (by
      intro st en x vs e es hl
      simp [e_step_reln,e_step,smallStep.«continue»,push,show do_con_check env.c cn (vs.length + 1 + 1 + es.length) by rw [show vs.length + 1 + 1 + es.length = vs.length + 2 + es.length by omega,hl]; exact hc])
      (by intros; simp) h en v acc rfl
  have len := congrArg List.length hy
  simp at len
  have count : do_con_check env.c cn (ys.length + 1) := by rwa [show ys.length + 1 = acc.length + 1 + es.length by omega]
  have build : build_conv env.c cn (y::ys) = some cv := by simpa [REVERSE,hy] using hb
  have start := e_step_add_ctxt _ _ _ [] _ _ _ [] [(Ccon cn acc () es,env)] p
  exact Aux.M3PartC.rtc_join start (Aux.M3PartC.rtc_join path (.step _ _ _ (by simp [e_step_reln,e_step,smallStep.«continue»,count,build,smallStep.«return»]) (.refl _)))

/- HOL4: !env s2 es r. small_eval_list env s2 es r ⇒
                (!e v err_v cn vs' env' s1 s3 .
                   do_con_check env.c cn (LENGTH vs' + 1 + LENGTH es) ∧
                   (r = (s3,  Rerr (Rraise err_v))) ∧
                   e_step_reln^* (env,s1,e,[]) (env',s2,Val v,[]) ⇒
                   ?env''. e_step_reln^* (env,s1,e,[(Ccon cn vs' () es,env)])
                                             (env'',s3,Exn err_v,[])) -/
theorem small_eval_list_err {φ : Type} :
    ∀ env s2 es r, small_eval_list (φ := φ) env s2 es r → (∀ e v err_v cn vs' env' s1 s3, do_con_check env.c cn
      (LENGTH vs' + 1 + LENGTH es) ∧ r = (s3, Rerr (Rraise err_v)) ∧ RTC (e_step_reln (φ := φ)) (env, s1, e,
      []) (env', s2, smallStep.Val v, []) → (∃ env'', RTC (e_step_reln (φ := φ)) (env, s1, e, [(Ccon cn vs'
      () es, env)]) (env'', s3, Exn err_v, []))) := by
  rintro env s es _ h e v ex cn acc en si sf ⟨hc,rfl,p⟩
  simp only [LENGTH] at hc
  have tail := Aux.M3PartC.eval_operands env (fun vs es => Ccon cn vs () es) _ (by
      intro st en x vs e es hl
      simp [e_step_reln,e_step,smallStep.«continue»,push,show do_con_check env.c cn (vs.length + 1 + 1 + es.length) by rw [show vs.length + 1 + 1 + es.length = vs.length + 2 + es.length by omega,hl]; exact hc])
      (by intros; simp) h en v acc rfl
  have start := e_step_add_ctxt _ _ _ [] _ _ _ [] [(Ccon cn acc () es,env)] p
  obtain ⟨ef,path⟩ := tail
  exact ⟨ef,Aux.M3PartC.rtc_join start path⟩

/- HOL4: !env s2 es r.
    small_eval_list env s2 es r ⇒
    (!e v err cn vs' env' s1 s3 .
       do_con_check env.c cn (LENGTH vs' + 1 + LENGTH es) ∧
       (r = (s3,  Rerr (Rabort a))) ∧
       e_step_reln^* (env,s1,e,[]) (env',s2,Val v,[]) ⇒
       ?env'' e' c' . e_step_reln^* (env,s1,e,[(Ccon cn vs' () es,env)])
                                    [HOL4 proof text removed]
                         (e_step (env'',s3,e',c') = (Eabort (a)))) -/
theorem small_eval_list_terr {φ α : Type} :
    ∀ a, ∀ env s2 es r, small_eval_list (φ := φ) env s2 es r → (∀ e v (err : α) cn vs' env' s1 s3, do_con_check
      env.c cn (LENGTH vs' + 1 + LENGTH es) ∧ r = (s3, Rerr (Rabort a)) ∧ RTC (e_step_reln (φ := φ)) (env,
      s1, e, []) (env', s2, smallStep.Val v, []) → (∃ env'' e' c', RTC (e_step_reln (φ := φ)) (env, s1, e,
      [(Ccon cn vs' () es, env)]) (env'', s3, e', c') ∧ e_step (φ := φ) (env'', s3, e', c') = Eabort a)) := by
  rintro a env s es _ h e v _ cn acc en si sf ⟨hc,rfl,p⟩
  simp only [LENGTH] at hc
  have tail := Aux.M3PartC.eval_operands env (fun vs es => Ccon cn vs () es) _ (by
      intro st en x vs e es hl
      simp [e_step_reln,e_step,smallStep.«continue»,push,show do_con_check env.c cn (vs.length + 1 + 1 + es.length) by rw [show vs.length + 1 + 1 + es.length = vs.length + 2 + es.length by omega,hl]; exact hc])
      (by intros; simp) h en v acc rfl
  have start := e_step_add_ctxt _ _ _ [] _ _ _ [] [(Ccon cn acc () es,env)] p
  obtain ⟨ef,ev,cs,path,k⟩ := tail
  exact ⟨ef,ev,cs,Aux.M3PartC.rtc_join start path,k⟩

/- HOL4: !env s v pes err_v r.
    small_eval_match env s v pes err_v r ⇒
    !env2. alt_small_eval env2 s (Val v) [(Cmat () pes err_v,env)] r -/
theorem small_eval_match_thm {φ : Type} :
    ∀ env s v pes err_v r, small_eval_match (φ := φ) env s v pes err_v r → (∀ env2, alt_small_eval (φ := φ) env2
      s (smallStep.Val v) [(Cmat () pes err_v, env)] r) := by
  have prepend {a b : small_state φ} (h : e_step_reln a b) (r) :
      alt_small_eval b.1 b.2.1 b.2.2.1 b.2.2.2 r → alt_small_eval a.1 a.2.1 a.2.2.1 a.2.2.2 r := by
    rcases r with ⟨s,v | (v | e)⟩
    · rintro ⟨en,p⟩; exact ⟨en,.step _ _ _ h p⟩
    · rintro ⟨en,p⟩; exact ⟨en,.step _ _ _ h p⟩
    · rintro ⟨en,ev,c,p,k⟩; exact ⟨en,ev,c,.step _ _ _ h p,k⟩
  intro env s v pes err r h
  induction h with
  | nil => intro en; exact ⟨env,.step _ _ _ (by rfl) (.refl _)⟩
  | @matched p bs e r pes err hd hp he =>
    intro en
    apply prepend (a := (en,s,smallStep.Val v,[(Cmat () ((p,e)::pes) err, env)]))
      (b := ({env with v := nsAppend (alist_to_ns bs) env.v},s,smallStep.Exp e,[]))
      (by simp [e_step_reln,e_step,smallStep.«continue»,hd,hp])
    rcases r with ⟨st,v | (v | a)⟩ <;> exact he
  | @noMatch p pes err r e hd hp _ ih =>
    intro en
    exact prepend (a := (en,s,smallStep.Val v,[(Cmat () ((p,e)::pes) err,env)]))
      (b := (env,s,smallStep.Val v,[(Cmat () pes err,env)]))
      (by simp [e_step_reln,e_step,smallStep.«continue»,hd,hp]) r (ih env)
  | duplicate hd => intro en; exact ⟨_,_,_,.refl _,by simp [e_step,smallStep.«continue»,hd]⟩
  | matchError hp => intro en; exact ⟨_,_,_,.refl _,by simp [e_step,smallStep.«continue»,hp,ite_self]⟩

/- HOL4: ∀env s es res.
    small_eval_list env s es res ⇒
    ∀s' vs.
      res = (s', Rval vs) ⇒
      ∀env0 v1 v0.
        LENGTH es + LENGTH v0 ≠ 1 ⇒
        ∃env' e' c'.
          e_step_reln^* (env0,s,Val v1,[Capp Opapp v0 () es,env]) (env',s',e',c') ∧
          e_step (env',s',e',c') = Eabort (Rtype_error) -/
theorem small_eval_opapp_err {φ : Type} :
    ∀ env s es res, small_eval_list (φ := φ) env s es res → (∀ s' vs, res = (s', Rval vs) →
      (∀ env0 v1 v0, LENGTH es + LENGTH v0 ≠ 1 → (∃ env' e' c', RTC (e_step_reln (φ := φ)) (env0, s, smallStep.Val
      v1, [(Capp Opapp v0 () es, env)]) (env', s', e', c') ∧ e_step (φ := φ) (env', s', e', c') = Eabort Rtype_error))) := by
  rintro env s es _ h sf vals rfl en x acc hn
  obtain ⟨ef,y,ys,hy,p⟩ := Aux.M3PartC.eval_operands env (fun vs es => Capp Opapp vs () es) _ (by intros; rfl) (by intros; simp) h en x acc rfl
  have len := congrArg List.length hy
  have hl := small_eval_list_length _ _ _ _ h _ _ rfl
  simp [LENGTH] at len hl hn
  refine ⟨ef,_,_,p,?_⟩
  have bad : ys.length ≠ 1 := by omega
  have none : do_opapp (y::ys) = none := by
    unfold do_opapp
    split <;> grind
  simp [e_step,smallStep.«continue»,application,none]

/- HOL4: ∀env s es res.
    small_eval_list env s es res ⇒
    ∀s' vs.
      res = (s', Rval vs) ⇒
      ∀op env0 v1 v0.
        LENGTH es + LENGTH v0 > 2 ∧ op ≠ Opapp ∧ op ≠ AallocFixed
        ∧ op ≠ CopyStrStr ∧ op ≠ CopyStrAw8 ∧ op ≠ CopyAw8Str ∧ op ≠ CopyAw8Aw8
        ∧ op ≠ Aw8ScanEq ∧ op ≠ Aw8ScanNeq
        ∧ op ≠ StrScanEq ∧ op ≠ StrScanNeq
        ∧ op ≠ CopyVecVec ∧ op ≠ CopyVecArr ∧ op ≠ CopyArrVec ∧ op ≠ CopyArrArr
        ∧ op ≠ Arith FMA Float64T
        ∧ (∀a. op ≠ UnsafeIndexArith a)
        ∧ (∀test. op ≠ UnsafeIndexTest test)
        ⇒
        ∃env' e' c'.
          e_step_reln^* (env0,s,Val v1,[Capp op v0 () es,env]) (env',s',e',c') ∧
          e_step (env',s',e',c') = Eabort Rtype_error -/
theorem small_eval_app_err {φ : Type} :
    ∀ env s es res, small_eval_list (φ := φ) env s es res → (∀ s' vs, res = (s', Rval vs) →
      (∀ op env0 v1 v0, LENGTH es + LENGTH v0 > 2 ∧ op ≠ Opapp ∧ op ≠ AallocFixed ∧
      op ≠ CopyStrStr ∧ op ≠ CopyStrAw8 ∧ op ≠ CopyAw8Str ∧ op ≠ CopyAw8Aw8 ∧
      op ≠ Aw8ScanEq ∧ op ≠ Aw8ScanNeq ∧ op ≠ StrScanEq ∧ op ≠ StrScanNeq ∧
      op ≠ CopyVecVec ∧ op ≠ CopyVecArr ∧ op ≠ CopyArrVec ∧ op ≠ CopyArrArr ∧
      op ≠ Arith FMA Float64T ∧ (∀ a, op ≠ UnsafeIndexArith a) ∧ (∀ test, op ≠ UnsafeIndexTest test) →
      (∃ env' e' c', RTC (e_step_reln (φ := φ)) (env0, s, smallStep.Val v1, [(Capp op v0 () es, env)]) (env',
      s', e', c') ∧ e_step (φ := φ) (env', s', e', c') = Eabort Rtype_error))) := by
  rintro env s es _ h sf vals rfl op en x acc ⟨hn,hop,hfixed,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  obtain ⟨ef,y,ys,hy,p⟩ := Aux.M3PartC.eval_operands env (fun vs es => Capp op vs () es) _ (by intros; rfl) (by intros; simp) h en x acc rfl
  have len := congrArg List.length hy
  have hl := small_eval_list_length _ _ _ _ h _ _ rfl
  simp [LENGTH] at len hl hn
  have long : 2 < ys.length := by omega
  refine ⟨ef,_,_,p,?_⟩
  have hb : Aux.M3PartC.operand_limit op (y::ys).length = 3 := by
    unfold Aux.M3PartC.operand_limit
    split <;> simp_all
  have none := Aux.M3PartC.do_app_over_limit (sf.1,sf.2.1) op (y::ys) (by rw [hb]; simp; omega)
  simp only [e_step,smallStep.«continue»,application_thm,if_neg hop]
  cases ys with
  | nil => simp at long
  | cons b ys =>
    cases ys with
    | nil => simp at long
    | cons c ys =>
      cases y <;> simp_all [smallStep.«return»]

/- HOL4: ∀s op v vs.
    LENGTH vs > 4 ∧ op ≠ AallocFixed ⇒ do_app s op (v::vs) = NONE -/
theorem do_app_long_args {φ : Type} :
    ∀ s op v vs, LENGTH vs > 4 ∧ op ≠ AallocFixed → do_app (φ := φ) s op (v :: vs) = none := by
  rintro s op x xs ⟨hl,hn⟩
  apply Aux.M3PartC.do_app_over_limit
  unfold Aux.M3PartC.operand_limit
  simp only [LENGTH] at hl
  split <;> simp_all <;> omega

/- HOL4: ∀env s es res.
    small_eval_list env s es res ⇒
    ∀s' vs.
      res = (s', Rval vs) ⇒
      ∀op env0 v1 v0.
        LENGTH es + LENGTH v0 > 4 ∧ op ≠ Opapp ∧ op ≠ AallocFixed
        ⇒
        ∃env' e' c' .
          e_step_reln^* (env0,s,Val v1,[Capp op v0 () es,env]) (env',s',e',c') ∧
          e_step (env',s',e',c') = Eabort Rtype_error -/
theorem small_eval_app_err_more {φ : Type} :
    ∀ env s es res, small_eval_list (φ := φ) env s es res → (∀ s' vs, res = (s', Rval vs) →
      (∀ op env0 v1 v0, LENGTH es + LENGTH v0 > 4 ∧ op ≠ Opapp ∧ op ≠ AallocFixed →
      (∃ env' e' c', RTC (e_step_reln (φ := φ)) (env0, s, smallStep.Val v1, [(Capp op v0 () es, env)]) (env',
      s', e', c') ∧ e_step (φ := φ) (env', s', e', c') = Eabort Rtype_error))) := by
  rintro env s es _ h sf vals rfl op en x acc ⟨hn,hop,hfixed⟩
  obtain ⟨ef,y,ys,hy,p⟩ := Aux.M3PartC.eval_operands env (fun vs es => Capp op vs () es) _ (by intros; rfl) (by intros; simp) h en x acc rfl
  have len := congrArg List.length hy
  have hl := small_eval_list_length _ _ _ _ h _ _ rfl
  simp [LENGTH] at len hl hn
  have long : 4 < ys.length := by omega
  refine ⟨ef,_,_,p,?_⟩
  have none := do_app_long_args (sf.1,sf.2.1) op y ys ⟨long,hfixed⟩
  simp only [e_step,smallStep.«continue»,application_thm,if_neg hop]
  cases ys with
  | nil => simp at long
  | cons b ys =>
    cases ys with
    | nil => simp at long
    | cons c ys =>
      cases y <;> simp_all [smallStep.«return»]

/- HOL4: e_step (env',s3,e',c') = Eabort a ⇒ a ≠ Rtimeout_error -/
theorem step_e_not_timeout {φ : Type} :
    ∀ env' s3 e' c' a, e_step (φ := φ) (env', s3, e', c') = Eabort a → a ≠ Rtimeout_error := by
  rintro env s ev cs _ he rfl
  by_cases h : (∃ v, ev = smallStep.Val v ∨ ev = Exn v) ∧ cs = []
  · rcases h with ⟨⟨v,rfl | rfl⟩,rfl⟩ <;> cases he
  · exact (Aux.M3PartC.step_progress env s ev cs h).2 he

/- HOL4: ∀env s es res. small_eval_list env s es res ⇒
                 SND res ≠ Rerr (Rabort Rtimeout_error) -/
theorem small_eval_list_not_timeout {φ : Type} :
    ∀ env s es res, small_eval_list (φ := φ) env s es res → Prod.snd res ≠ Rerr (Rabort Rtimeout_error) := by
  intro en s es r h
  induction h with
  | nil => simp
  | cons => simp
  | headError h =>
    intro he
    cases he
    obtain ⟨en,ev,cs,_,hab⟩ := h
    exact step_e_not_timeout _ _ _ _ _ hab rfl
  | tailError _ _ ih => exact ih

/- HOL4: ∀env s es res.
    small_eval_list env s es res ⇒
    ∀s' err.
      res = (s', Rerr (Rabort a)) ⇒
      ∀op env0 v1 v0.
        ∃env' e' c'.
          e_step_reln^* (env0,s,Val v1,[Capp op v0 () es,env]) (env',s',e',c') ∧
          e_step (env',s',e',c') = Eabort a -/
theorem small_eval_list_app_type_error {φ α : Type} :
    ∀ a, ∀ env s es res, small_eval_list (φ := φ) env s es res → (∀ s' (err : α), res = (s', Rerr (Rabort a)) →
      (∀ op env0 v1 v0, ∃ env' e' c', RTC (e_step_reln (φ := φ)) (env0, s, smallStep.Val v1, [(Capp op v0 ()
      es, env)]) (env', s', e', c') ∧ e_step (φ := φ) (env', s', e', c') = Eabort a)) := by
  rintro a env s es _ h sf _ rfl op en x acc
  exact Aux.M3PartC.eval_operands env (fun vs es => Capp op vs () es) _ (by intros; rfl) (by intros; simp) h en x acc rfl

/- HOL4: ∀env s es res.
    small_eval_list env s es res ⇒
    ∀s' v.
      res = (s',Rerr (Rraise v)) ⇒
      ∀op env0 v1 v0.
        ∃env' env''.
          e_step_reln^* (env0,s,Val v1,[Capp op v0 () es,env]) (env',s',Exn v,[]) -/
theorem small_eval_list_app_error {φ α : Type} [Nonempty α] :
    ∀ env s es res, small_eval_list (φ := φ) env s es res → (∀ s' v, res = (s', Rerr (Rraise v)) →
      (∀ op env0 v1 v0, ∃ env', ∃ env'' : α, RTC (e_step_reln (φ := φ)) (env0, s, smallStep.Val v1, [(Capp
      op v0 () es, env)]) (env', s', Exn v, []))) := by
  rintro env s es _ h sf v rfl op en x acc
  obtain ⟨ef,p⟩ := Aux.M3PartC.eval_operands env (fun vs es => Capp op vs () es) _ (by intros; rfl) (by intros; simp) h en x acc rfl
  exact ⟨ef,Classical.ofNonempty,p⟩

/- HOL4: ∀env s v pes s'.  e_step_to_match env s v pes s'  ⇒
  ∀env''. ∃ev env' cs.
    RTC e_step_reln (env'', s,  Val v, [(Cmat () pes v, env)]) (env', s', ev, cs) -/
theorem e_step_to_match_Cmat {φ : Type} :
    ∀ env s v pes s', e_step_to_match (φ := φ) env s v pes s' → (∀ env'', ∃ ev env' cs, RTC (e_step_reln (φ :=
      φ)) (env'', s, smallStep.Val v, [(Cmat () pes v, env)]) (env', s', ev, cs)) := by
  intro env s v pes st h
  induction h with
  | matched hd hp path =>
    intro en
    exact ⟨_,_,_,.step _ _ _ (by simp [e_step_reln,e_step,smallStep.«continue»,hd,hp]) path⟩
  | noMatch hd hp _ ih =>
    intro en
    obtain ⟨ev,en',cs,path⟩ := ih env
    exact ⟨_,_,_,.step _ _ _ (by simp [e_step_reln,e_step,smallStep.«continue»,hd,hp]) path⟩

/- HOL4: ∀left mid right env s e sm vals cn vs.
    small_eval_list env s (e::left) (sm,Rval vals) ∧
    do_con_check env.c cn (LENGTH left + LENGTH right + LENGTH vs + 2)
    ⇒
    RTC e_step_reln
        (env,s,Exp e,[Ccon cn vs () (left ++ [mid] ++ right),env])
        (env,sm,Exp mid,[Ccon cn (REVERSE vals ++ vs) () right,env]) -/
theorem e_step_to_Con {φ : Type} :
    ∀ left mid right env s e sm vals cn vs, small_eval_list (φ := φ) env s (e :: left) (sm, Rval vals) ∧
      do_con_check env.c cn (LENGTH left + LENGTH right + LENGTH vs + 2) → RTC (e_step_reln (φ := φ)) (env,
      s, smallStep.Exp e, [(Ccon cn vs () ((left ++ [mid]) ++ right), env)]) (env, sm, smallStep.Exp mid, [(Ccon
      cn (REVERSE vals ++ vs) () right, env)]) := by
  rintro left mid right env s e sf vals cn acc ⟨h,hc⟩
  cases h with
  | cons head tail =>
    rename_i sm x xs
    obtain ⟨en,p⟩ := head
    let frame := fun (vs : List v) (es : List exp) => Ccon cn vs () (es ++ mid :: right)
    have init := e_step_add_ctxt _ _ _ [] _ _ _ [] [(frame acc left,env)] p
    obtain ⟨ef,y,ys,hy,path⟩ := Aux.M3PartC.eval_operands env frame (acc.length + 1 + left.length) (by
      intro st en' z vs hd tl hn
      have hc' : do_con_check env.c cn (vs.length + 1 + 1 + (tl ++ mid :: right).length) := by
        simp only [LENGTH] at hc
        rw [show vs.length + 1 + 1 + (tl ++ mid :: right).length = left.length + right.length + acc.length + 2 by simp only [List.length_append,List.length_cons]; omega]
        exact hc
      change (if do_con_check env.c cn _ then _ else _) = _
      split <;> first | rfl | contradiction) (by intros; simp [frame]) tail en x acc rfl
    have valsEq : y::ys = REVERSE (x::xs) ++ acc := by simpa [REVERSE] using hy
    have start := Aux.M3PartC.rtc_join init path
    apply Aux.M3PartC.rtc_join (by simpa only [List.append_assoc,List.singleton_append] using start)
    apply RTC.step _ _ _ _ (.refl _)
    have size := congrArg List.length hy
    have len := small_eval_list_length _ _ _ _ tail _ _ rfl
    have hc' : do_con_check env.c cn (ys.length + 1 + 1 + right.length) := by
      simp [LENGTH] at hc size len
      rwa [show ys.length + 1 + 1 + right.length = left.length + right.length + acc.length + 2 by omega]
    simp [e_step_reln,e_step,frame,smallStep.«continue»,hc',push,valsEq]

/- HOL4: ∀left mid right env s e sm vals op vs.
  small_eval_list env s (e::left) (sm, Rval vals) ⇒
  RTC e_step_reln
    (env,s,Exp e,[Capp op vs () (left ++ [mid] ++ right),env])
    (env,sm,Exp mid,[Capp op (REVERSE vals ++ vs) () right,env]) -/
theorem e_step_to_App_mid {φ : Type} :
    ∀ left mid right env s e sm vals op vs, small_eval_list (φ := φ) env s (e :: left) (sm, Rval vals) →
      RTC (e_step_reln (φ := φ)) (env, s, smallStep.Exp e, [(Capp op vs () ((left ++ [mid]) ++ right), env)])
      (env, sm, smallStep.Exp mid, [(Capp op (REVERSE vals ++ vs) () right, env)]) := by
  rintro left mid right env s e sf vals op acc h
  cases h with
  | cons head tail =>
    rename_i sm x xs
    obtain ⟨en,p⟩ := head
    let frame := fun (vs : List v) (es : List exp) => Capp op vs () (es ++ mid :: right)
    have init := e_step_add_ctxt _ _ _ [] _ _ _ [] [(frame acc left,env)] p
    obtain ⟨ef,y,ys,hy,path⟩ := Aux.M3PartC.eval_operands env frame _ (by
      intros; rfl) (by intros; simp [frame]) tail en x acc rfl
    have valsEq : y::ys = REVERSE (x::xs) ++ acc := by simpa [REVERSE] using hy
    have start := Aux.M3PartC.rtc_join init path
    apply Aux.M3PartC.rtc_join (by simpa only [List.append_assoc,List.singleton_append] using start)
    apply RTC.step _ _ _ _ (.refl _)
    simp [e_step_reln,e_step,frame,smallStep.«continue»,push,valsEq]

/- HOL4: small_eval_list env s (left ++ right) (s', Rval vs) ⇔
  ∃lvs rvs sl. vs = lvs ++ rvs ∧
    small_eval_list env s left (sl, Rval lvs) ∧
    small_eval_list env sl right (s', Rval rvs) -/
theorem small_eval_list_Rval_APPEND {φ : Type} :
    ∀ env s left right s' vs, small_eval_list (φ := φ) env s (left ++ right) (s', Rval vs) ↔
      (∃ lvs rvs sl, vs = lvs ++ rvs ∧ small_eval_list (φ := φ) env s left (sl, Rval lvs) ∧
      small_eval_list (φ := φ) env sl right (s', Rval rvs)) := by
  intro env s left
  induction left generalizing s with
  | nil =>
    intro right st vs
    constructor
    · intro h; exact ⟨[],vs,s,rfl,.nil,h⟩
    · rintro ⟨_,_,_,rfl,hl,hr⟩; cases hl; exact hr
  | cons e es ih =>
    intro right st vs
    constructor
    · intro h
      cases h with
      | cons hv hvs =>
        obtain ⟨lv,rv,sl,rfl,hl,hr⟩ := (ih _ _ _ _).1 hvs
        exact ⟨_::lv,rv,sl,rfl,.cons hv hl,hr⟩
    · rintro ⟨_,rv,sl,rfl,hl,hr⟩
      cases hl with
      | cons hv hvs => exact .cons hv ((ih _ _ _ _).2 ⟨_,_,_,rfl,hvs,hr⟩)

/- HOL4: ∀env s e es s' vals vs.
    small_eval_list env s (e::es) (s', Rval vals) ∧
    do_opapp (REVERSE vals ++ vs) = SOME (env', ea) ⇒
  RTC e_step_reln
    (env,s,Exp e,[Capp Opapp vs () es,env])
    (env',s',Exp ea,[]) -/
theorem e_step_over_App_Opapp {φ : Type} :
    ∀ env' ea, ∀ env s e es s' vals vs, small_eval_list (φ := φ) env s (e :: es) (s', Rval vals) ∧
      do_opapp (REVERSE vals ++ vs) = some (env', ea) → RTC (e_step_reln (φ := φ)) (env, s, smallStep.Exp e,
      [(Capp Opapp vs () es, env)]) (env', s', smallStep.Exp ea, []) := by
  rintro envf ea env s e left sf vals acc ⟨h,ha⟩
  cases h with
  | cons head tail =>
    rename_i sm x xs
    obtain ⟨en,p⟩ := head
    let frame := fun (vs : List v) (es : List exp) => Capp Opapp vs () es
    have init := e_step_add_ctxt _ _ _ [] _ _ _ [] [(frame acc left,env)] p
    obtain ⟨ef,y,ys,hy,path⟩ := Aux.M3PartC.eval_operands env frame _ (by
      intros; rfl) (by intros; simp [frame]) tail en x acc rfl
    have valsEq : y::ys = REVERSE (x::xs) ++ acc := by simpa [REVERSE] using hy
    have start := Aux.M3PartC.rtc_join init path
    rw [← valsEq] at ha
    exact Aux.M3PartC.rtc_join start (.step _ _ _ (by simp [frame,e_step_reln,e_step,smallStep.«continue»,application,ha]) (.refl _))

/- HOL4: ∀env s e c.
    (e_step (env,s,e,c) = Estuck) ⇔ (∃v. e = Val v ∨ e = Exn v) ∧ c = [] -/
theorem untyped_safety_exp_step {φ : Type} :
    ∀ env s e c, e_step (φ := φ) (env, s, e, c) = Estuck ↔ (∃ v, e = smallStep.Val v ∨
      e = Exn v) ∧ c = [] := by
  intro env s e cs
  constructor
  · intro he
    apply Classical.byContradiction
    intro hn
    exact (Aux.M3PartC.step_progress env s e cs hn).1 he
  · rintro ⟨⟨v,rfl | rfl⟩,rfl⟩ <;> rfl

/- HOL4: ∀s env e r.
    ¬(e_diverges env s e ∧ ∃r. small_eval env s e [] r) -/
theorem small_exp_safety1 {φ α : Type} :
    ∀ s env e (r : α), ¬ (e_diverges (φ := φ) env s e ∧ (∃ r, small_eval (φ := φ) env s e [] r)) := by
  rintro s env e _ ⟨div,⟨⟨st,r⟩,he⟩⟩
  rcases r with v | (v | a)
  · obtain ⟨en,path⟩ := he
    obtain ⟨q,hq⟩ := div _ path
    have hk := (untyped_safety_exp_step en st (.Val v) []).2 ⟨⟨v,.inl rfl⟩,rfl⟩
    simp [e_step_reln,hk] at hq
  · obtain ⟨en,path⟩ := he
    obtain ⟨q,hq⟩ := div _ path
    have hk := (untyped_safety_exp_step en st (.Exn v) []).2 ⟨⟨v,.inr rfl⟩,rfl⟩
    simp [e_step_reln,hk] at hq
  · obtain ⟨en,ev,cs,path,hk⟩ := he
    obtain ⟨q,hq⟩ := div _ path
    simp [e_step_reln,hk] at hq

/- HOL4: ∀menv cenv s env e. e_diverges env s e ∨ ∃r. small_eval env s e [] r -/
theorem small_exp_safety2 {φ α β : Type} :
    ∀ (menv : α) (cenv : β) s env e, e_diverges (φ := φ) env s e ∨ (∃ r, small_eval (φ := φ) env s e [] r) := by
  intro _ _ s env e
  classical
  by_cases h : e_diverges env s e
  · exact .inl h
  right
  unfold e_diverges at h
  simp only [Classical.not_forall, not_exists, not_imp] at h
  obtain ⟨⟨en,st,ev,cs⟩,path,hn⟩ := h
  cases hs : e_step (en,st,ev,cs) with
  | Estep q => exact (hn q hs).elim
  | Eabort a => exact ⟨(st,Rerr (Rabort a)),en,ev,cs,path,hs⟩
  | Estuck =>
    obtain ⟨⟨v,hv | hv⟩,rfl⟩ := (untyped_safety_exp_step _ _ _ _).1 hs
    · subst ev; exact ⟨(st,Rval v),en,path⟩
    · subst ev; exact ⟨(st,Rerr (Rraise v)),en,path⟩

/- HOL4: ∀s env e. (∃r. small_eval env s e [] r) = ¬e_diverges env s e -/
theorem untyped_safety_exp {φ : Type} :
    ∀ s env e, (∃ r, small_eval (φ := φ) env s e [] r) ↔ ¬ e_diverges (φ := φ) env s e := by
  intro s env e
  constructor
  · intro h d; exact small_exp_safety1 s env e () ⟨d,h⟩
  · intro hn
    exact (small_exp_safety2 () () s env e).resolve_left hn

/- HOL4: ∀env st ds r1 r2.
    small_eval_decs env st ds r1 ∧ small_eval_decs env st ds r2 ⇒ r1 = r2 -/
theorem small_eval_decs_determ {φ : Type} :
    ∀ env st ds r1 r2, small_eval_decs (φ := φ) env st ds r1 ∧ small_eval_decs (φ := φ) env st ds r2 →
      r1 = r2 := by
  rintro env st ds r1 r2 ⟨h1,h2⟩
  induction h1 generalizing r2 with
  | nil => cases h2; rfl
  | cons h k ih =>
    cases h2 with
    | cons h' k' =>
      have eq := small_eval_dec_determ _ _ _ _ ⟨h,h'⟩
      cases eq
      cases ih _ k'
      rfl
    | error h' => cases small_eval_dec_determ _ _ _ _ ⟨h,h'⟩
  | error h =>
    cases h2 with
    | cons h' _ => cases small_eval_dec_determ _ _ _ _ ⟨h,h'⟩
    | error h' => exact small_eval_dec_determ _ _ _ _ ⟨h,h'⟩

/- HOL4: decl_step env (st, dev, ds) = Ddone ⇔
  ∃e. dev = Env e ∧ ds = [] -/
theorem decl_step_to_Ddone {φ : Type} :
    ∀ env st dev ds, decl_step (φ := φ) env (st, dev, ds) = Ddone ↔ (∃ e, dev = smallStep.Env e ∧
      ds = []) := by
  intro env st dev ds
  cases dev with
  | Env e =>
    cases ds with
    | nil => simp [decl_step,decl_continue]
    | cons f cs =>
      cases f with
      | Cdmod mn en ls => cases ls <;> simp [decl_step,decl_continue]
      | CdlocalL en ls gs => cases ls <;> simp [decl_step,decl_continue]
      | CdlocalG en g ls => cases ls <;> simp [decl_step,decl_continue]
  | Decl d =>
    cases d <;> simp [decl_step] <;> split <;> simp
  | ExpVal en ev cs loc p =>
    cases ev <;> cases cs <;> simp [decl_step]
    all_goals repeat' split <;> simp_all [untyped_safety_exp_step]
    · by_cases h : ALL_DISTINCT (pat_bindings p) <;> simp [h]
      split <;> simp

/- HOL4: ∀env a.
    (∀b. ¬small_eval_dec env a b) ⇔
    small_decl_diverges env a -/
theorem small_decl_total {φ : Type} :
    ∀ env a, (∀ b, ¬ small_eval_dec (φ := φ) env a b) ↔ small_decl_diverges (φ := φ) env a := by
  intro env a
  constructor
  · intro hn q path
    rcases q with ⟨s,d,cs⟩
    cases h : decl_step env (s,d,cs) with
    | Dstep q => exact ⟨q,h⟩
    | Ddone =>
      obtain ⟨v,rfl,rfl⟩ := (decl_step_to_Ddone ..).1 h
      exact (hn (s,Rval v) path).elim
    | Draise v => exact (hn (s,Rerr (Rraise v)) ⟨d,cs,path,h⟩).elim
    | Dabort b => exact (hn (s,Rerr (Rabort b)) ⟨d,cs,path,h⟩).elim
  · rintro div ⟨s,r⟩ he
    rcases r with v | (v | b)
    · obtain ⟨q,h⟩ := div _ he
      cases h
    · obtain ⟨d,cs,path,k⟩ := he
      obtain ⟨q,h⟩ := div _ path
      simp [decl_step_reln,k] at h
    · obtain ⟨d,cs,path,k⟩ := he
      obtain ⟨q,h⟩ := div _ path
      simp [decl_step_reln,k] at h

/- HOL4: (∀env. env +++ empty_dec_env = env) ∧
  (∀env. empty_dec_env +++ env = env) -/
theorem extend_dec_env_empty_dec_env :
    (∀ env, extend_dec_env env empty_dec_env = env) ∧ (∀ env, extend_dec_env empty_dec_env env = env) := by
  constructor <;> rintro ⟨v,c⟩ <;> cases v <;> cases c <;> simp [extend_dec_env, empty_dec_env, nsEmpty, nsAppend]

/- HOL4: (∀benv. collapse_env benv [] =  benv) ∧
  (∀benv mn env ds cs. collapse_env benv (Cdmod mn env ds :: cs) =
    env +++ (collapse_env benv cs)) ∧
  (∀benv lenv lds gds cs. collapse_env benv (CdlocalL lenv lds gds :: cs) =
    lenv +++ (collapse_env benv cs)) ∧
  (∀benv lenv genv gds cs. collapse_env benv (CdlocalG lenv genv gds :: cs) =
    genv +++ lenv +++ (collapse_env benv cs)) -/
theorem collapse_env_def :
    (∀ benv, collapse_env benv [] = benv) ∧ (∀ benv mn env ds cs, collapse_env benv (Cdmod mn env ds :: cs) = extend_dec_env
      env (collapse_env benv cs)) ∧ (∀ benv lenv lds gds cs, collapse_env benv (CdlocalL lenv lds gds :: cs)
      = extend_dec_env lenv (collapse_env benv cs)) ∧ (∀ benv lenv genv gds cs, collapse_env benv (CdlocalG
      lenv genv gds :: cs) = extend_dec_env (extend_dec_env genv lenv) (collapse_env benv cs)) := by
  exact ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/- HOL4: ∀c1 c2 benv.
    collapse_env benv (c1 ++ c2) =
      collapse_env (collapse_env benv c2) c1 -/
theorem collapse_env_APPEND :
    ∀ c1 c2 benv, collapse_env benv (c1 ++ c2) = collapse_env (collapse_env benv c2) c1 := by
  intro c1 c2 benv
  induction c1 with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [collapse_env, ih]

/- HOL4: ∀c benv env.
    (collapse_env env c) +++ benv =
    collapse_env (extend_dec_env env benv) c -/
theorem extend_collapse_env :
    ∀ c benv env, extend_dec_env (collapse_env env c) benv = collapse_env (extend_dec_env env benv) c := by
  intro c benv env
  induction c with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [collapse_env, ← semanticPrimitivesProps.extend_dec_env_assoc, ih]

/- HOL4: ∀c benv. collapse_env benv c = benv ⇔ collapse_env empty_dec_env c = empty_dec_env -/
theorem collapse_env_unchanged :
    ∀ c benv, collapse_env benv c = benv ↔ collapse_env empty_dec_env c = empty_dec_env := by
  intro c b
  have h := extend_collapse_env c b empty_dec_env
  rw [extend_dec_env_empty_dec_env.2] at h
  rw [← h]
  generalize collapse_env empty_dec_env c = a
  rcases a with ⟨⟨av,am⟩,⟨ac,an⟩⟩
  rcases b with ⟨⟨bv,bm⟩,⟨bc,bn⟩⟩
  simp [extend_dec_env,empty_dec_env,nsEmpty,nsAppend]

/- HOL4: ∀benv env. collapse_env benv env =
    extend_dec_env (collapse_env empty_dec_env env) benv -/
theorem collapse_env_split :
    ∀ benv env, collapse_env benv env = extend_dec_env (collapse_env empty_dec_env env) benv := by
  intro benv cs
  rw [extend_collapse_env, extend_dec_env_empty_dec_env.2]

/- HOL4: ∀c1 c2 benv.
    collapse_env benv (c1 ++ c2) =
      extend_dec_env (collapse_env empty_dec_env c1) (collapse_env benv c2) -/
theorem collapse_env_APPEND_alt :
    ∀ c1 c2 benv, collapse_env benv (c1 ++ c2) = extend_dec_env (collapse_env empty_dec_env c1) (collapse_env benv
      c2) := by
  intro c1 c2 benv
  rw [collapse_env_APPEND]
  exact collapse_env_split _ _

/- HOL4: ∀benv dst dst' res.
    (decl_step_reln benv)꙳ dst dst' ⇒
    small_eval_dec benv dst' res
  ⇒ small_eval_dec benv dst res -/
theorem small_eval_dec_prefix {φ : Type} :
    ∀ benv dst dst' res, RTC (decl_step_reln (φ := φ) benv) dst dst' → small_eval_dec (φ := φ) benv dst' res →
      small_eval_dec (φ := φ) benv dst res := by
  intro env a b r path h
  rw [small_eval_dec_cases env a () r]
  obtain ⟨q,k,hs⟩ := (small_eval_dec_cases env b () r).1 h
  exact ⟨q,Aux.M3PartC.rtc_join path k,hs⟩

/- HOL4: ∀benv extra (st:'ffi state) dev c s' dev' c'.
    decl_step (collapse_env benv extra) (st, dev, c) = Dstep (s', dev', c')
  ⇒ decl_step benv (st, dev, c ++ extra) = Dstep (s', dev', c' ++ extra) -/
end smallStepProps

namespace Aux.M3PartC
open HOL ast smallStep semanticPrimitives smallStepProps

def extends_decl {φ : Type} (extra : decl_ctxt) (r r' : decl_step_result φ) : Prop :=
  match r with
  | Dstep (s,d,c) => r' = Dstep (s,d,c ++ extra)
  | Dabort a => r' = Dabort a
  | Draise v => r' = Draise v
  | Ddone => True

theorem decl_extends {φ : Type} (env) (extra) (s : state φ) (d) (c) :
    extends_decl extra (decl_step (collapse_env env extra) (s,d,c)) (decl_step env (s,d,c ++ extra)) := by
  cases d with
  | Env v =>
    cases c with
    | nil => trivial
    | cons frame cs =>
      cases frame with
      | Cdmod mn env ds => cases ds <;> rfl
      | CdlocalL env ds gs => cases ds <;> rfl
      | CdlocalG env g ds => cases ds <;> rfl
  | Decl d =>
    cases d <;> simp only [decl_step,collapse_env_APPEND]
    all_goals repeat' first | rfl | (split <;> try simp_all only)
    all_goals simp_all [collapse_env_APPEND]
  | ExpVal en ev ec loc pat =>
    cases ev <;> cases ec <;> simp only [decl_step,collapse_env_APPEND]
    all_goals repeat' first | rfl | trivial | (split <;> try simp_all only)

end Aux.M3PartC

namespace smallStepProps
open HOL ast semanticPrimitives smallStep «namespace» Classical ffi mlstring determ

theorem decl_step_ctxt_weaken_Dstep {φ : Type} :
    ∀ benv extra st dev c s' dev' c', decl_step (φ := φ) (collapse_env benv extra) (st, dev, c) = Dstep (s', dev',
      c') → decl_step (φ := φ) benv (st, dev, c ++ extra) = Dstep (s', dev', c' ++ extra) := by
  intro env extra s d cs st d' cs' h
  have k := Aux.M3PartC.decl_extends env extra s d cs
  rwa [h] at k

/- HOL4: ∀benv extra (st:'ffi state) dev c s' dev' c' a.
    decl_step (collapse_env benv extra) (st, dev, c) = Dabort a
  ⇒ decl_step benv (st, dev, c ++ extra) = Dabort a -/
theorem decl_step_ctxt_weaken_Dabort {φ α β γ : Type} :
    ∀ benv extra st dev c (s' : α) (dev' : β) (c' : γ) a, decl_step (φ := φ) (collapse_env benv extra) (st, dev,
      c) = Dabort a → decl_step (φ := φ) benv (st, dev, c ++ extra) = Dabort a := by
  intro env extra s d cs _ _ _ a h
  have k := Aux.M3PartC.decl_extends env extra s d cs
  rwa [h] at k

/- HOL4: ∀benv extra (st:'ffi state) dev c s' dev' c' a.
    decl_step (collapse_env benv extra) (st, dev, c) = Draise a
  ⇒ decl_step benv (st, dev, c ++ extra) = Draise a -/
theorem decl_step_ctxt_weaken_Draise {φ α β γ : Type} :
    ∀ benv extra st dev c (s' : α) (dev' : β) (c' : γ) a, decl_step (φ := φ) (collapse_env benv extra) (st, dev,
      c) = Draise a → decl_step (φ := φ) benv (st, dev, c ++ extra) = Draise a := by
  intro env extra s d cs _ _ _ v h
  have k := Aux.M3PartC.decl_extends env extra s d cs
  rwa [h] at k

/- HOL4: ∀benv extra (st:'ffi state) dev c s' dev' c' a .
    decl_step (collapse_env benv extra) (st, dev, c) = Rerr_to_decl_step_result a
  ⇒ decl_step benv (st, dev, c ++ extra) = Rerr_to_decl_step_result a -/
theorem decl_step_ctxt_weaken_err {φ α β γ : Type} :
    ∀ benv extra st dev c (s' : α) (dev' : β) (c' : γ) a, decl_step (φ := φ) (collapse_env benv extra) (st, dev,
      c) = determ.Rerr_to_decl_step_result a → decl_step (φ := φ) benv (st, dev, c ++ extra) = determ.Rerr_to_decl_step_result
      a := by
  intro env extra st dev c s' dev' c' err h
  cases err with
  | Rraise v => exact decl_step_ctxt_weaken_Draise _ _ _ _ _ s' dev' c' _ h
  | Rabort a => exact decl_step_ctxt_weaken_Dabort _ _ _ _ _ s' dev' c' _ h

/- HOL4: ∀benv extra (st : 'ffi state) dev c s' dev' c'.
    (decl_step_reln (collapse_env benv extra))꙳ (st, dev, c) (s', dev', c')
  ⇒ (decl_step_reln benv)꙳ (st, dev, c ++ extra) (s', dev', c' ++ extra) -/
theorem RTC_decl_step_reln_ctxt_weaken {φ : Type} :
    ∀ benv extra st dev c s' dev' c', RTC (decl_step_reln (φ := φ) (collapse_env benv extra)) (st, dev, c) (s',
      dev', c') → RTC (decl_step_reln (φ := φ) benv) (st, dev, c ++ extra) (s', dev', c' ++ extra) := by
  intro env extra st dev cs st' dev' cs' path
  have aux {a b : small_decl_state φ} (p : RTC (decl_step_reln (collapse_env env extra)) a b) :
      RTC (decl_step_reln env) (a.1,a.2.1,a.2.2 ++ extra) (b.1,b.2.1,b.2.2 ++ extra) := by
    induction p with
    | refl => exact .refl _
    | step a b _ hs _ ih =>
      exact .step _ _ _ (decl_step_ctxt_weaken_Dstep env extra a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 hs) ih
  exact aux path

/- HOL4: ∀env (st:'ffi state) dev c ex .
    decl_step env (st, dev, c) = Draise ex ⇔
      (∃env' v locs p.
        dev = ExpVal env' (Val v) [] locs p ∧
        ALL_DISTINCT (pat_bindings p) ∧
        pmatch (collapse_env env c).c st.refs p v [] = No_match ∧
        ex = bind_exn_v) ∨
      (∃env' v env'' locs p.
        dev = ExpVal env' (Exn v) [] locs p ∧ ex = v) -/
theorem decl_step_to_Draise {φ α : Type} [Nonempty α] :
    ∀ env st dev c ex, decl_step (φ := φ) env (st, dev, c) = Draise ex ↔ (∃ env' v locs p, dev = ExpVal env' (smallStep.Val
      v) [] locs p ∧ ALL_DISTINCT (pat_bindings p) ∧ pmatch (collapse_env env c).c st.refs p v [] = No_match ∧
      ex = bind_exn_v) ∨ (∃ env', ∃ v, ∃ env'' : α, ∃ locs, ∃ p, dev = ExpVal env' (Exn v) [] locs p ∧
      ex = v) := by
  intro env st dev c ex
  cases dev with
  | Env e =>
    cases c with
    | nil => simp [decl_step,decl_continue]
    | cons f cs =>
      cases f with
      | Cdmod mn en ls => cases ls <;> simp [decl_step,decl_continue]
      | CdlocalL en ls gs => cases ls <;> simp [decl_step,decl_continue]
      | CdlocalG en g ls => cases ls <;> simp [decl_step,decl_continue]
  | Decl d =>
    cases d <;> simp [decl_step] <;> split <;> simp
  | ExpVal en ev cs loc p =>
    cases ev <;> cases cs <;> simp [decl_step]
    all_goals repeat' split <;> simp_all [eq_comm]
    all_goals grind

/- HOL4: ∀env (stffi:'ffi small_store) ev cs env' stffi' ev' cs'
    benv (st:'ffi state) locs p dcs.
  e_step_reln꙳ (env, stffi,  ev, cs) (env', stffi', ev', cs')
  ⇒ (decl_step_reln benv)꙳
      (st with <| refs := FST stffi ; ffi := FST (SND stffi); ptr_eq_oracle := SND (SND stffi); |>,
          ExpVal env ev cs locs p, dcs)
      (st with <| refs := FST stffi' ; ffi := FST (SND stffi'); ptr_eq_oracle := SND (SND stffi'); |>,
          ExpVal env' ev' cs' locs p, dcs) -/
theorem e_step_reln_decl_step_reln {φ : Type} :
    ∀ env stffi ev cs env' stffi' ev' cs' benv (st : state φ) locs p dcs, RTC (e_step_reln (φ := φ)) (env, stffi,
      ev, cs) (env', stffi', ev', cs') → RTC (decl_step_reln (φ := φ) benv) ({ st with refs := Prod.fst stffi, ffi := Prod.fst (Prod.snd stffi), ptr_eq_oracle := Prod.snd (Prod.snd stffi) },
      ExpVal env ev cs locs p, dcs) ({ st with refs := Prod.fst stffi', ffi := Prod.fst (Prod.snd stffi'), ptr_eq_oracle := Prod.snd (Prod.snd stffi') },
      ExpVal env' ev' cs' locs p, dcs) := by
  intro en s ev cs en' s' ev' cs' base st loc p ds path
  let lift (q : small_state φ) : small_decl_state φ :=
    ({st with refs := q.2.1.1,ffi := q.2.1.2.1,ptr_eq_oracle := q.2.1.2.2},ExpVal q.1 q.2.2.1 q.2.2.2 loc p,ds)
  have one {a b : small_state φ} (h : e_step_reln a b) : decl_step_reln base (lift a) (lift b) := by
    rcases a with ⟨en,⟨rs,ff,po⟩,ev,cs⟩
    rcases b with ⟨en',⟨rs',ff',po'⟩,ev',cs'⟩
    unfold e_step_reln at h
    cases ev <;> cases cs <;> first | contradiction | (simp [lift,decl_step_reln,decl_step,h])
  have go {a b : small_state φ} (h : RTC e_step_reln a b) : RTC (decl_step_reln base) (lift a) (lift b) := by
    induction h with
    | refl => exact .refl _
    | step _ _ _ h _ ih => exact .step _ _ _ (one h) ih
  exact go path

/- HOL4: ∀env (st:'ffi state) decs st' new_env envc envb enva mn.
    small_eval_decs env st decs (st', Rval new_env) ∧
    env = envc +++ envb +++ enva
  ⇒ (decl_step_reln enva)꙳ (st,Env envc,[Cdmod mn envb decs])
     (st', Env $ lift_dec_env mn (new_env +++ envc +++ envb), []) -/
end smallStepProps

namespace Aux.M3PartC
open HOL ast semanticPrimitives smallStep smallStepProps determ

theorem run_declarations {φ : Type} (base ambient : sem_env v)
    (frame : sem_env v → List dec → decl_ctxt_frame) (finish : sem_env v → decl_eval × decl_ctxt)
    (scope : ∀ a ds, collapse_env base [frame a ds] = extend_dec_env a ambient)
    (next : ∀ (st : state φ) e a d ds, decl_step_reln base (st,smallStep.Env e,[frame a (d::ds)])
      (st,Decl d,[frame (extend_dec_env e a) ds]))
    (last : ∀ (st : state φ) e a, decl_step_reln base (st,smallStep.Env e,[frame a []])
      (st,finish (extend_dec_env e a)))
    {en s ds out} (h : small_eval_decs (φ := φ) en s ds out) (e a : sem_env v)
    (he : en = extend_dec_env (extend_dec_env e a) ambient) :
    match out.2 with
    | Rval v => RTC (decl_step_reln base) (s,smallStep.Env e,[frame a ds])
        (out.1,finish (extend_dec_env (extend_dec_env v e) a))
    | Rerr err => ∃ q, RTC (decl_step_reln base) (s,smallStep.Env e,[frame a ds]) (out.1,q) ∧
        decl_step base (out.1,q) = Rerr_to_decl_step_result err := by
  induction h generalizing e a with
  | nil =>
    dsimp only
    rw [extend_dec_env_empty_dec_env.2]
    exact .step _ _ _ (last _ _ _) (.refl _)
  | @cons en s d sm v ds sf r head _ ih =>
    let extra := [frame (extend_dec_env e a) ds]
    have eq : en = collapse_env base extra := he.trans (scope _ _).symm
    rw [eq] at head
    have path := RTC_decl_step_reln_ctxt_weaken base extra s (Decl d) [] sm (smallStep.Env v) [] head
    have start := RTC.step _ _ _ (next s e a d ds) path
    have rest := ih v (extend_dec_env e a) (by rw [he,semanticPrimitivesProps.extend_dec_env_assoc])
    cases r with
    | Rval v' =>
      apply rtc_join start
      simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using rest
    | Rerr err =>
      obtain ⟨q,p,k⟩ := rest
      exact ⟨q,rtc_join start p,k⟩
  | @error en s d sf err ds head =>
    let extra := [frame (extend_dec_env e a) ds]
    have eq : en = collapse_env base extra := he.trans (scope _ _).symm
    rw [eq] at head
    obtain ⟨⟨ev,cs⟩,p,k⟩ := (small_eval_dec_def (φ := φ)).2 _ _ _ _ |>.1 head
    exact ⟨(ev,cs ++ extra),.step _ _ _ (next s e a d ds)
      (RTC_decl_step_reln_ctxt_weaken base extra _ _ [] _ _ _ p),
      decl_step_ctxt_weaken_err base extra _ _ _ () () () err k⟩

end Aux.M3PartC

namespace smallStepProps
open HOL ast semanticPrimitives smallStep «namespace» Classical ffi mlstring determ

theorem small_eval_decs_Rval_Dmod_lemma {φ : Type} :
    ∀ env st decs st' new_env envc envb enva mn, small_eval_decs (φ := φ) env st decs (st', Rval new_env) ∧
      env = extend_dec_env (extend_dec_env envc envb) enva → RTC (decl_step_reln (φ := φ) enva) (st, smallStep.Env
      envc, [Cdmod mn envb decs]) (st', smallStep.Env (lift_dec_env mn (extend_dec_env (extend_dec_env new_env
      envc) envb)), []) := by
  rintro env st ds sf r ec eb ea mn ⟨h,he⟩
  exact Aux.M3PartC.run_declarations ea ea (Cdmod mn) (fun b => (smallStep.Env (lift_dec_env mn b),[])) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) h ec eb (by simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using he)

/- HOL4: ∀env st ds res st' new_env mn.
   small_eval_decs env st ds (st', Rval new_env)
  ⇒ small_eval_dec env (st, Decl (Dmod mn ds), [])
      (st', Rval $ lift_dec_env mn new_env) -/
theorem small_eval_decs_Rval_Dmod {φ α : Type} :
    ∀ env st ds (res : α) st' new_env mn, small_eval_decs (φ := φ) env st ds (st', Rval new_env) →
      small_eval_dec (φ := φ) env (st, Decl (Dmod mn ds), []) (st', Rval (lift_dec_env mn new_env)) := by
  intro env st ds _ st' newEnv mn h
  apply RTC.step _ (st,smallStep.Env empty_dec_env,[Cdmod mn empty_dec_env ds]) _ (by rfl)
  have k := small_eval_decs_Rval_Dmod_lemma env st ds st' newEnv empty_dec_env empty_dec_env env mn
    ⟨h,by rw [extend_dec_env_empty_dec_env.1,extend_dec_env_empty_dec_env.2]⟩
  simpa only [extend_dec_env_empty_dec_env.1] using k

/- HOL4: ∀env (st:'ffi state) decs st' err envc envb enva mn.
    small_eval_decs env st decs (st', Rerr err) ∧
    env = envc +++ envb +++ enva
  ⇒ ∃dst.
     (decl_step_reln enva)꙳ (st,Env envc,[Cdmod mn envb decs]) (st',dst) ∧
     decl_step enva (st',dst) = Rerr_to_decl_step_result err -/
theorem small_eval_decs_Rerr_Dmod_lemma {φ : Type} :
    ∀ env st decs st' err envc envb enva mn, small_eval_decs (φ := φ) env st decs (st', Rerr err) ∧
      env = extend_dec_env (extend_dec_env envc envb) enva → (∃ dst, RTC (decl_step_reln (φ := φ) enva) (st,
      smallStep.Env envc, [Cdmod mn envb decs]) (st', dst) ∧ decl_step (φ := φ) enva (st', dst) = determ.Rerr_to_decl_step_result
      err) := by
  rintro env st ds sf r ec eb ea mn ⟨h,he⟩
  exact Aux.M3PartC.run_declarations ea ea (Cdmod mn) (fun b => (smallStep.Env (lift_dec_env mn b),[])) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) h ec eb (by simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using he)

/- HOL4: ∀env st ds res st' err mn.
   small_eval_decs env st ds (st', Rerr err)
  ⇒ small_eval_dec env (st, Decl (Dmod mn ds), []) (st', Rerr err) -/
theorem small_eval_decs_Rerr_Dmod {φ α : Type} :
    ∀ env st ds (res : α) st' err mn, small_eval_decs (φ := φ) env st ds (st', Rerr err) →
      small_eval_dec (φ := φ) env (st, Decl (Dmod mn ds), []) (st', Rerr err) := by
  intro env st ds _ st' err mn h
  apply (small_eval_dec_def (φ := φ)).2 .. |>.2
  obtain ⟨dst,p,k⟩ := small_eval_decs_Rerr_Dmod_lemma env st ds st' err empty_dec_env empty_dec_env env mn
    ⟨h,by rw [extend_dec_env_empty_dec_env.1,extend_dec_env_empty_dec_env.2]⟩
  exact ⟨dst,.step _ _ _ (by rfl) p,k⟩

/- HOL4: ∀env (st:'ffi state) decs st' new_env envc envb enva gds.
    small_eval_decs env st decs (st', Rval new_env) ∧
    env = envc +++ envb +++ enva
  ⇒ (decl_step_reln enva)꙳ (st,Env envc,[CdlocalL envb decs gds])
     (st', Env empty_dec_env,
      [CdlocalG (new_env +++ envc +++ envb) empty_dec_env gds]) -/
theorem small_eval_decs_Rval_Dlocal_lemma_1 {φ : Type} :
    ∀ env st decs st' new_env envc envb enva gds, small_eval_decs (φ := φ) env st decs (st', Rval new_env) ∧
      env = extend_dec_env (extend_dec_env envc envb) enva → RTC (decl_step_reln (φ := φ) enva) (st, smallStep.Env
      envc, [CdlocalL envb decs gds]) (st', smallStep.Env empty_dec_env, [CdlocalG (extend_dec_env (extend_dec_env
      new_env envc) envb) empty_dec_env gds]) := by
  rintro env st ds sf r ec eb ea gs ⟨h,he⟩
  exact Aux.M3PartC.run_declarations ea ea (fun b ds => CdlocalL b ds gs) (fun b => (smallStep.Env empty_dec_env,[CdlocalG b empty_dec_env gs])) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) h ec eb (by simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using he)

/- HOL4: ∀env (st:'ffi state) decs st' new_env envc lenv genv enva.
    small_eval_decs env st decs (st', Rval new_env) ∧
    env = envc +++ genv +++ lenv +++ enva
  ⇒ (decl_step_reln enva)꙳ (st,Env envc,[CdlocalG lenv genv decs])
     (st', Env $ new_env +++ envc +++ genv, []) -/
theorem small_eval_decs_Rval_Dlocal_lemma_2 {φ : Type} :
    ∀ env st decs st' new_env envc lenv genv enva, small_eval_decs (φ := φ) env st decs (st', Rval new_env) ∧
      env = extend_dec_env (extend_dec_env (extend_dec_env envc genv) lenv) enva →
      RTC (decl_step_reln (φ := φ) enva) (st, smallStep.Env envc, [CdlocalG lenv genv decs]) (st', smallStep.Env
      (extend_dec_env (extend_dec_env new_env envc) genv), []) := by
  rintro env st ds sf r ec le ge ea ⟨h,he⟩
  exact Aux.M3PartC.run_declarations ea (extend_dec_env le ea) (CdlocalG le) (fun b => (smallStep.Env b,[])) (by intros; simp [collapse_env,semanticPrimitivesProps.extend_dec_env_assoc])
    (by intros; rfl) (by intros; rfl) h ec ge (by simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using he)

/- HOL4: ∀env (st:'ffi state) lds st' lenv gds st'' genv.
   small_eval_decs env st lds (st', Rval lenv) ∧
   small_eval_decs (lenv +++ env) st' gds (st'', Rval genv)
  ⇒ small_eval_dec env (st, Decl (Dlocal lds gds), []) (st'', Rval $ genv) -/
theorem small_eval_decs_Rval_Dlocal {φ : Type} :
    ∀ env st lds st' lenv gds st'' genv, small_eval_decs (φ := φ) env st lds (st', Rval lenv) ∧
      small_eval_decs (φ := φ) (extend_dec_env lenv env) st' gds (st'', Rval genv) →
      small_eval_dec (φ := φ) env (st, Decl (Dlocal lds gds), []) (st'', Rval genv) := by
  rintro env st lds st' le gds st'' ge ⟨hl,hg⟩
  have e := extend_dec_env_empty_dec_env
  have p := small_eval_decs_Rval_Dlocal_lemma_1 env st lds st' le empty_dec_env empty_dec_env env gds
    ⟨hl,by simp only [e.1,e.2]⟩
  have q := small_eval_decs_Rval_Dlocal_lemma_2 (extend_dec_env le env) st' gds st'' ge empty_dec_env le empty_dec_env env
    ⟨hg,by simp only [e.1,e.2]⟩
  simp only [e.1,e.2] at p q
  exact .step _ _ _ (by rfl) (Aux.M3PartC.rtc_join p q)

/- HOL4: ∀env (st:'ffi state) decs st' err envc envb enva gds.
    small_eval_decs env st decs (st', Rerr err) ∧
    env = envc +++ envb +++ enva
  ⇒ ∃dst.
      (decl_step_reln enva)꙳ (st,Env envc,[CdlocalL envb decs gds]) (st', dst) ∧
      decl_step enva (st', dst) = Rerr_to_decl_step_result err -/
theorem small_eval_decs_Rerr_Dlocal_lemma_1 {φ : Type} :
    ∀ env st decs st' err envc envb enva gds, small_eval_decs (φ := φ) env st decs (st', Rerr err) ∧
      env = extend_dec_env (extend_dec_env envc envb) enva → (∃ dst, RTC (decl_step_reln (φ := φ) enva) (st,
      smallStep.Env envc, [CdlocalL envb decs gds]) (st', dst) ∧ decl_step (φ := φ) enva (st', dst) = determ.Rerr_to_decl_step_result
      err) := by
  rintro env st ds sf r ec eb ea gs ⟨h,he⟩
  exact Aux.M3PartC.run_declarations ea ea (fun b ds => CdlocalL b ds gs) (fun b => (smallStep.Env empty_dec_env,[CdlocalG b empty_dec_env gs])) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) h ec eb (by simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using he)

/- HOL4: ∀env (st:'ffi state) decs st' err envc lenv genv enva.
    small_eval_decs env st decs (st', Rerr err) ∧
    env = envc +++ genv +++ lenv +++ enva
  ⇒ ∃dst.
      (decl_step_reln enva)꙳ (st,Env envc,[CdlocalG lenv genv decs]) (st',dst) ∧
      decl_step enva (st',dst) = Rerr_to_decl_step_result err -/
theorem small_eval_decs_Rerr_Dlocal_lemma_2 {φ : Type} :
    ∀ env st decs st' err envc lenv genv enva, small_eval_decs (φ := φ) env st decs (st', Rerr err) ∧
      env = extend_dec_env (extend_dec_env (extend_dec_env envc genv) lenv) enva →
      (∃ dst, RTC (decl_step_reln (φ := φ) enva) (st, smallStep.Env envc, [CdlocalG lenv genv decs]) (st',
      dst) ∧ decl_step (φ := φ) enva (st', dst) = determ.Rerr_to_decl_step_result err) := by
  rintro env st ds sf r ec le ge ea ⟨h,he⟩
  exact Aux.M3PartC.run_declarations ea (extend_dec_env le ea) (CdlocalG le) (fun b => (smallStep.Env b,[])) (by intros; simp [collapse_env,semanticPrimitivesProps.extend_dec_env_assoc])
    (by intros; rfl) (by intros; rfl) h ec ge (by simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using he)

/- HOL4: ∀env st lds gds st' err.
   (small_eval_decs env st lds (st', Rerr err) ∨
    ∃st'' new_env.
      small_eval_decs env st lds (st'', Rval new_env) ∧
      small_eval_decs (new_env +++ env) st'' gds (st', Rerr err))
  ⇒ small_eval_dec env (st, Decl (Dlocal lds gds), []) (st', Rerr err) -/
theorem small_eval_decs_Rerr_Dlocal {φ : Type} :
    ∀ env st lds gds st' err, small_eval_decs (φ := φ) env st lds (st', Rerr err) ∨
      (∃ st'' new_env, small_eval_decs (φ := φ) env st lds (st'', Rval new_env) ∧
      small_eval_decs (φ := φ) (extend_dec_env new_env env) st'' gds (st', Rerr err)) →
      small_eval_dec (φ := φ) env (st, Decl (Dlocal lds gds), []) (st', Rerr err) := by
  intro env st lds gds st' err h
  apply (small_eval_dec_def (φ := φ)).2 .. |>.2
  have e := extend_dec_env_empty_dec_env
  rcases h with hl | ⟨sl,le,hl,hg⟩
  · obtain ⟨dst,p,k⟩ := small_eval_decs_Rerr_Dlocal_lemma_1 env st lds st' err empty_dec_env empty_dec_env env gds
      ⟨hl,by simp only [e.1,e.2]⟩
    exact ⟨dst,.step _ _ _ (by rfl) p,k⟩
  · have p := small_eval_decs_Rval_Dlocal_lemma_1 env st lds sl le empty_dec_env empty_dec_env env gds
      ⟨hl,by simp only [e.1,e.2]⟩
    obtain ⟨dst,q,k⟩ := small_eval_decs_Rerr_Dlocal_lemma_2 (extend_dec_env le env) sl gds st' err empty_dec_env le empty_dec_env env
      ⟨hg,by simp only [e.1,e.2]⟩
    simp only [e.1,e.2] at p
    exact ⟨dst,.step _ _ _ (by rfl) (Aux.M3PartC.rtc_join p q),k⟩

/- HOL4: ∀env a b.
    (decl_step_reln env)꙳ a b ∧
    small_decl_diverges env b
  ⇒ small_decl_diverges env a -/
theorem small_decl_diverges_prefix {φ : Type} :
    ∀ env a b, RTC (decl_step_reln (φ := φ) env) a b ∧ small_decl_diverges (φ := φ) env b →
      small_decl_diverges (φ := φ) env a := by
  rintro env a b ⟨p,h⟩ q k
  rcases Aux.M3PartC.rtc_comparable (decl_step_reln_functional env) p k with path | path
  · exact h q path
  · cases path with
    | refl => exact h _ (.refl _)
    | step _ y _ hs _ => exact ⟨y,hs⟩

/- HOL4: ∀env a b.
    (decl_step_reln env)꙳ b a ∧
    small_decl_diverges env b
  ⇒ small_decl_diverges env a -/
theorem small_decl_diverges_suffix {φ : Type} :
    ∀ env a b, RTC (decl_step_reln (φ := φ) env) b a ∧ small_decl_diverges (φ := φ) env b →
      small_decl_diverges (φ := φ) env a := by
  rintro env a b ⟨p,h⟩ q k
  exact h q (Aux.M3PartC.rtc_join p k)

/- HOL4: ∀benv (st:'ffi state) env ev cs locs p dcs b.
    (decl_step_reln benv)꙳ (st,ExpVal env ev cs locs p,dcs) b ∧
    (∀res. (e_step_reln꙳ (env,(st.refs,st.ffi,st.ptr_eq_oracle),ev,cs) res ⇒
      ∃res'. e_step_reln res res'))
  ⇒ ∃c. decl_step_reln benv b c -/
theorem small_decl_diverges_ExpVal_lemma {φ : Type} :
    ∀ benv st env ev cs locs p dcs b, RTC (decl_step_reln (φ := φ) benv) (st, ExpVal env ev cs locs p, dcs) b ∧
      (∀ res, RTC (e_step_reln (φ := φ)) (env, (st.refs, st.ffi, st.ptr_eq_oracle), ev, cs) res →
      (∃ res', e_step_reln (φ := φ) res res')) → (∃ c, decl_step_reln (φ := φ) benv b c) := by
  rintro base st en ev cs loc pat ds final ⟨path,hd⟩
  let lift (q : small_state φ) : small_decl_state φ :=
    ({st with refs := q.2.1.1,ffi := q.2.1.2.1,ptr_eq_oracle := q.2.1.2.2},ExpVal q.1 q.2.2.1 q.2.2.2 loc pat,ds)
  have one {a b : small_state φ} (h : e_step_reln a b) : decl_step_reln base (lift a) (lift b) := by
    rcases a with ⟨en,⟨rs,ff,po⟩,ev,cs⟩
    rcases b with ⟨en',⟨rs',ff',po'⟩,ev',cs'⟩
    unfold e_step_reln at h
    cases ev <;> cases cs <;> first | contradiction | (simp [lift,decl_step_reln,decl_step,h])
  let init : small_state φ := (en,(st.refs,st.ffi,st.ptr_eq_oracle),ev,cs)
  have go {a b : small_decl_state φ} (p : RTC (decl_step_reln base) a b) :
      ∀ q, RTC e_step_reln init q → a = lift q → ∃ c, decl_step_reln base b c := by
    induction p with
    | refl =>
      rintro q reach rfl
      obtain ⟨r,h⟩ := hd q reach
      exact ⟨_,one h⟩
    | step a b _ first _ ih =>
      rintro q reach rfl
      obtain ⟨r,h⟩ := hd q reach
      have eq := decl_step_reln_functional base _ _ _ ⟨first,one h⟩
      exact ih r (Aux.M3PartC.rtc_join reach (.step _ _ _ h (.refl _))) eq
  exact go path init (.refl _) rfl

/- HOL4: ∀env (st:'ffi state) e benv env e locs pat dcs.
    e_diverges env (st.refs,st.ffi,st.ptr_eq_oracle) e
  ⇒ small_decl_diverges benv (st, ExpVal env (Exp e) [] locs pat, dcs) -/
theorem small_decl_diverges_ExpVal {φ α β : Type} :
    ∀ (env : α) st (e : β) benv env e locs pat dcs, e_diverges (φ := φ) env (st.refs, st.ffi, st.ptr_eq_oracle)
      e → small_decl_diverges (φ := φ) benv (st, ExpVal env (smallStep.Exp e) [] locs pat, dcs) := by
  intro _ st _ benv env e locs pat dcs h b path
  exact small_decl_diverges_ExpVal_lemma _ _ _ _ _ _ _ _ _ ⟨path,h⟩

/- HOL4: ∀left mid right env (s:'ffi state) sm envm envc envb enva mn.
    small_eval_decs env s left (sm, Rval envm) ∧
    env = envc +++ envb +++ enva
  ⇒ RTC (decl_step_reln enva)
      (s, Env envc, [Cdmod mn envb (left ++ [mid] ++ right)])
      (sm, Decl mid, [Cdmod mn (envm +++ envc +++ envb) right]) -/
theorem decl_step_to_Dmod {φ : Type} :
    ∀ left mid right env s sm envm envc envb enva mn, small_eval_decs (φ := φ) env s left (sm, Rval envm) ∧
      env = extend_dec_env (extend_dec_env envc envb) enva → RTC (decl_step_reln (φ := φ) enva) (s, smallStep.Env
      envc, [Cdmod mn envb ((left ++ [mid]) ++ right)]) (sm, Decl mid, [Cdmod mn (extend_dec_env (extend_dec_env
      envm envc) envb) right]) := by
  rintro left mid right env s sm em ec eb ea mn ⟨h,he⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    Aux.M3PartC.run_declarations ea ea (fun b ds => Cdmod mn b (ds ++ mid :: right)) (fun b => (Decl mid,[Cdmod mn b right])) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) h ec eb (by simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using he)

/- HOL4: ∀left mid right env (s:'ffi state) sm envm envd envc envb enva.
    small_eval_decs env s left (sm, Rval envm) ∧
    env = envd +++ envc +++ envb +++ enva
  ⇒ RTC (decl_step_reln enva)
      (s, Env envd, [CdlocalG envb envc (left ++ [mid] ++ right)])
      (sm, Decl mid, [CdlocalG envb (envm +++ envd +++ envc) right]) -/
theorem decl_step_to_Dlocal_global {φ : Type} :
    ∀ left mid right env s sm envm envd envc envb enva, small_eval_decs (φ := φ) env s left (sm, Rval envm) ∧
      env = extend_dec_env (extend_dec_env (extend_dec_env envd envc) envb) enva →
      RTC (decl_step_reln (φ := φ) enva) (s, smallStep.Env envd, [CdlocalG envb envc ((left ++ [mid]) ++ right)])
      (sm, Decl mid, [CdlocalG envb (extend_dec_env (extend_dec_env envm envd) envc) right]) := by
  rintro left mid right env s sm em ec ge le ea ⟨h,he⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    Aux.M3PartC.run_declarations ea (extend_dec_env le ea) (fun b ds => CdlocalG le b (ds ++ mid :: right)) (fun b => (Decl mid,[CdlocalG le b right])) (by intros; simp [collapse_env,semanticPrimitivesProps.extend_dec_env_assoc])
      (by intros; rfl) (by intros; rfl) h ec ge (by simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using he)

/- HOL4: ∀left mid right env (s:'ffi state) sm envm envc envb enva ds.
    small_eval_decs env s left (sm, Rval envm) ∧
    env = envc +++ envb +++ enva
  ⇒ RTC (decl_step_reln enva)
      (s, Env envc, [CdlocalL envb (left ++ [mid] ++ right) ds])
      (sm, Decl mid, [CdlocalL (envm +++ envc +++ envb) right ds]) -/
theorem decl_step_to_Dlocal_local {φ : Type} :
    ∀ left mid right env s sm envm envc envb enva ds, small_eval_decs (φ := φ) env s left (sm, Rval envm) ∧
      env = extend_dec_env (extend_dec_env envc envb) enva → RTC (decl_step_reln (φ := φ) enva) (s, smallStep.Env
      envc, [CdlocalL envb ((left ++ [mid]) ++ right) ds]) (sm, Decl mid, [CdlocalL (extend_dec_env (extend_dec_env
      envm envc) envb) right ds]) := by
  rintro left mid right env s sm em ec eb ea gs ⟨h,he⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    Aux.M3PartC.run_declarations ea ea (fun b ds => CdlocalL b (ds ++ mid :: right) gs) (fun b => (Decl mid,[CdlocalL b right gs])) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) h ec eb (by simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using he)

/- HOL4: decl_step env (st,dev,dcs) = Dstep (st',dev',dcs') ⇒
  decl_step env (st with clock := clk,dev,dcs) = Dstep (st' with clock := clk,dev',dcs') -/
theorem decl_step_ignore_clock {φ : Type} :
    ∀ env st dev dcs st' dev' dcs' clk, decl_step (φ := φ) env (st, dev, dcs) = Dstep (st', dev', dcs') →
      decl_step (φ := φ) env ({ st with clock := clk }, dev, dcs) = Dstep ({ st' with clock := clk }, dev',
      dcs') := by
  intro env st dev c st' dev' c' clk h
  have go (s : state φ) (d : decl_eval) (cs : decl_ctxt) :
      decl_step env ({s with clock := clk},d,cs) =
        (match decl_step env (s,d,cs) with
        | Dstep (t,e,k) => Dstep ({t with clock := clk},e,k)
        | Dabort a => Dabort a | Draise v => Draise v | Ddone => Ddone) := by
    cases d with
    | Env v =>
      cases cs with
      | nil => rfl
      | cons hd cs =>
        cases hd with
        | Cdmod _ _ ds => cases ds <;> rfl
        | CdlocalL _ ds _ => cases ds <;> rfl
        | CdlocalG _ _ ds => cases ds <;> rfl
    | Decl d =>
      cases d <;> simp only [decl_step]
      all_goals repeat' first | rfl | (split <;> try simp_all only)
    | ExpVal en ev ec loc p =>
      cases ev <;> cases ec <;> simp only [decl_step]
      all_goals repeat' first | rfl | (split <;> try simp_all only)
  rw [go,h]

/- HOL4: ∀env clk st dev dcs st' dev' dcs'.
    RTC (decl_step_reln env) (st,dev,dcs) (st',dev',dcs') ⇒
    RTC (decl_step_reln env)
      (st with clock := clk,dev,dcs) (st' with clock := clk,dev',dcs') -/
theorem RTC_decl_step_reln_ignore_clock {φ : Type} :
    ∀ env clk st dev dcs st' dev' dcs', RTC (decl_step_reln (φ := φ) env) (st, dev, dcs) (st', dev', dcs') →
      RTC (decl_step_reln (φ := φ) env) ({ st with clock := clk }, dev, dcs) ({ st' with clock := clk }, dev',
      dcs') := by
  intro env clk st dev c st' dev' c' h
  have aux {a b : small_decl_state φ} (p : RTC (decl_step_reln env) a b) :
      RTC (decl_step_reln env) ({a.1 with clock := clk},a.2) ({b.1 with clock := clk},b.2) := by
    induction p with
    | refl => exact .refl _
    | step a b _ hs _ ih =>
      exact .step _ _ _ (decl_step_ignore_clock _ a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 clk hs) ih
  exact aux h

/- HOL4: ∀op env st ffi po vs cs env' st' ffi' po' ev cs'.
    (∀s. op ≠ FFI s) ∧
    application op env (st, ffi, po) vs cs = Estep (env', (st', ffi', po'), ev, cs')
  ⇒ ffi = ffi' -/
theorem application_ffi_unchanged {φ : Type} :
    ∀ op env st ffi po vs cs env' st' ffi' po' ev cs', (∀ s, op ≠ FFI s) ∧ application (φ := φ) op env (st, ffi,
      po) vs cs = Estep (env', (st', ffi', po'), ev, cs') → ffi = ffi' := by
  rintro op en refs ff po vs cs en' refs' ff' po' ev cs' ⟨hn,hs⟩
  have hdo := semanticPrimitivesProps.do_app_ffi_unchanged refs ff op vs
  unfold application at hs
  revert hs
  repeat' split
  all_goals simp only [smallStep.«return»,reduceCtorEq,e_step_result.Estep.injEq,Prod.mk.injEq,
    false_implies,forall_const]
  all_goals grind

/- HOL4: ∀env st ffi po ev cs ffi' env' st' po' ev' cs'.
  e_step (env, (st, ffi, po),  ev, cs) = Estep (env', (st', ffi', po'), ev', cs') ∧
  ffi ≠ ffi' ⇒
  ∃ s conf lnum ccs ws ffi_st ws' b.
    ev = Val (Litv (StrLit conf)) ∧
    cs = (Capp (FFI s) [Loc b lnum] () [], env') :: ccs ∧
    store_lookup lnum st = SOME (W8array ws) ∧
    s ≠ «» ∧
    ffi.oracle
       (ExtCall s) ffi.ffi_state (MAP (λc. n2w $ ORD c) (explode conf)) ws =
       Oracle_return ffi_st ws' ∧
    LENGTH ws = LENGTH ws' ∧
    ev' = Val (Conv NONE []) ∧
    cs' = ccs ∧
    st' = LUPDATE (W8array ws') lnum st ∧
    ffi'.oracle = ffi.oracle ∧
    ffi'.ffi_state = ffi_st ∧
    ffi'.io_events =
      ffi.io_events ++
        [IO_event (ExtCall s) (MAP (λc. n2w $ ORD c) (explode conf))
                  (ZIP (ws,ws'))] -/
theorem e_step_ffi_changed {φ : Type} :
    ∀ env st ffi po ev cs ffi' env' st' po' ev' cs', e_step (φ := φ) (env, (st, ffi, po), ev, cs) = Estep (env',
      (st', ffi', po'), ev', cs') ∧ ffi ≠ ffi' → (∃ s conf lnum ccs ws ffi_st ws' b, ev = smallStep.Val (Litv
      (StrLit conf)) ∧ cs = (Capp (FFI s) [Loc b lnum] () [], env') :: ccs ∧
      store_lookup lnum st = some (W8array ws) ∧ s ≠ (mlstring.mlit "") ∧ ffi.oracle (ExtCall s) ffi.ffi_state
      (MAP (fun c => HOL.n2w (α := Fin 8) (ORD c)) (explode conf)) ws = Oracle_return ffi_st ws' ∧
      LENGTH ws = LENGTH ws' ∧ ev' = smallStep.Val (Conv none []) ∧ cs' = ccs ∧
      st' = LUPDATE (W8array ws') lnum st ∧ ffi'.oracle = ffi.oracle ∧ ffi'.ffi_state = ffi_st ∧
      ffi'.io_events = ffi.io_events ++ [IO_event (ExtCall s) (MAP (fun c => HOL.n2w (α := Fin 8) (ORD c))
      (explode conf)) (ZIP (ws, ws'))]) := by
  rintro env st ff po ev cs ff' en' st' po' ev' cs' ⟨hs,ne⟩
  have app (op : ast.op) (en : sem_env v) (vs : List v) (c : List ctxt)
      (ha : application op en (st,ff,po) vs c = Estep (en',(st',ff',po'),ev',cs')) :
      ∃ name conf n ws fs ws' b, op = FFI name ∧ vs = [Litv (StrLit conf),Loc b n] ∧
        store_lookup n st = some (W8array ws) ∧ name ≠ mlit "" ∧
        ff.oracle (ExtCall name) ff.ffi_state (MAP (fun ch => HOL.n2w (α := Fin 8) (ORD ch)) (explode conf)) ws = Oracle_return fs ws' ∧
        LENGTH ws = LENGTH ws' ∧ en = en' ∧ ev' = smallStep.Val (Conv none []) ∧ c = cs' ∧
        st' = LUPDATE (W8array ws') n st ∧ ff'.oracle = ff.oracle ∧ ff'.ffi_state = fs ∧
        ff'.io_events = ff.io_events ++ [IO_event (ExtCall name) (MAP (fun ch => HOL.n2w (α := Fin 8) (ORD ch)) (explode conf)) (ZIP (ws,ws'))] := by
    have ex : ∃ n, op = FFI n := by
      apply Classical.byContradiction
      intro hn
      exact ne (application_ffi_unchanged _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨fun n eq => hn ⟨n,eq⟩,ha⟩)
    obtain ⟨n,rfl⟩ := ex
    simp only [application] at ha
    rcases Aux.foreignCases st n vs with h | ⟨conf,l,ws,b,hvs,hl,h⟩
    · rw [h φ ff] at ha; cases ha
    · rw [h φ ff] at ha
      rcases Aux.foreignOutcomes st ff n conf l ws with k | ⟨oc,k⟩ | ⟨fs,bs,hn,hor,hlen,k⟩
      · rw [k φ ff] at ha; cases ha; contradiction
      · rw [k] at ha; cases ha
      · rw [k] at ha; cases ha
        exact ⟨n,conf,l,ws,fs,bs,b,rfl,hvs,hl,hn,hor,hlen,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases ev with
  | Exp e =>
    cases e <;> simp only [e_step] at hs
    all_goals repeat' split at hs
    all_goals first | (cases hs <;> exact (ne rfl).elim) | (obtain ⟨_,_,_,_,_,_,_,_,bad,_⟩ := app _ _ _ _ hs; cases bad)
  | Exn v =>
    simp only [e_step] at hs
    repeat' split at hs
    all_goals cases hs <;> contradiction
  | Val v =>
    cases cs with
    | nil => cases hs
    | cons frame cs =>
      rcases frame with ⟨f,en⟩
      cases f <;> simp only [e_step,smallStep.«continue»] at hs
      all_goals repeat' split at hs
      all_goals try contradiction
      all_goals try (cases hs <;> exact (ne rfl).elim)
      obtain ⟨n,conf,l,ws,fs,bs,b,rfl,hvs,hl,hn,hor,hlen,rfl,hv,hcs,hr,ho,hf,he⟩ := app _ _ _ _ hs
      cases hvs
      exact ⟨n,conf,l,cs,ws,fs,bs,b,rfl,by grind,hl,hn,hor,hlen,hv,hcs.symm,hr,ho,hf,he⟩

/- HOL4: decl_step benv (st, dev, dcs) = Dstep (st', dev', dcs') ∧ st.ffi ≠ st'.ffi ⇒
  ∃env conf s lnum env' ccs locs pat ws ffi_st ws' b.
    dev = ExpVal env (Val (Litv (StrLit conf)))
            ((Capp (FFI s) [Loc b lnum] () [], env')::ccs) locs pat ∧
    store_lookup lnum st.refs = SOME (W8array ws) ∧
    s ≠ «» ∧
    st.ffi.oracle (ExtCall s) st.ffi.ffi_state
      (MAP (λc. n2w $ ORD c) (explode conf)) ws =
      Oracle_return ffi_st ws' ∧
    LENGTH ws = LENGTH ws' ∧
    dev' = ExpVal env' (Val (Conv NONE [])) ccs locs pat ∧
    st' = st with <|
            refs := LUPDATE (W8array ws') lnum st.refs;
            ffi := st.ffi with <|
              ffi_state := ffi_st;
              io_events := st.ffi.io_events ++
                 [IO_event (ExtCall s) (MAP (λc. n2w $ ORD c) (explode conf))
                           (ZIP (ws,ws'))] |>
            |> ∧
    dcs = dcs' -/
theorem decl_step_ffi_changed {φ : Type} :
    ∀ benv st dev dcs st' dev' dcs', decl_step (φ := φ) benv (st, dev, dcs) = Dstep (st', dev', dcs') ∧
      st.ffi ≠ st'.ffi → (∃ env conf s lnum env' ccs locs pat ws ffi_st ws' b, dev = ExpVal env (smallStep.Val
      (Litv (StrLit conf))) ((Capp (FFI s) [Loc b lnum] () [], env') :: ccs) locs pat ∧
      store_lookup lnum st.refs = some (W8array ws) ∧ s ≠ (mlstring.mlit "") ∧
      st.ffi.oracle (ExtCall s) st.ffi.ffi_state (MAP (fun c => HOL.n2w (α := Fin 8) (ORD c)) (explode conf))
      ws = Oracle_return ffi_st ws' ∧ LENGTH ws = LENGTH ws' ∧ dev' = ExpVal env' (smallStep.Val (Conv none
      [])) ccs locs pat ∧ st' = { st with refs := LUPDATE (W8array ws') lnum st.refs, ffi := { st.ffi with ffi_state := ffi_st, io_events := st.ffi.io_events ++ [IO_event (ExtCall s) (MAP (fun c => HOL.n2w (α := Fin 8) (ORD c)) (explode conf)) (ZIP (ws, ws'))] } } ∧
      dcs = dcs') := by
  rintro base st dev ds sf dv' ds' ⟨hs,ne⟩
  cases dev with
  | Env e =>
    cases ds with
    | nil => cases hs
    | cons f cs =>
      cases f with
      | Cdmod _ _ ls => cases ls <;> cases hs <;> contradiction
      | CdlocalL _ ls _ => cases ls <;> cases hs <;> contradiction
      | CdlocalG _ _ ls => cases ls <;> cases hs <;> contradiction
  | Decl d =>
    cases d <;> simp only [decl_step] at hs
    all_goals repeat' split at hs
    all_goals cases hs <;> exact (ne rfl).elim
  | ExpVal en ev cs loc p =>
    simp only [decl_step] at hs
    split at hs
    · repeat' split at hs
      all_goals cases hs <;> exact (ne rfl).elim
    · cases hs
    · split at hs <;> try contradiction
      rename_i en' rs ff po ev' cs' he
      cases hs
      obtain ⟨name,conf,l,tl,ws,fs,bs,b,rfl,rfl,hl,hn,hor,hlen,rfl,rfl,hr,ho,hf,hist⟩ :=
        e_step_ffi_changed _ _ _ _ _ _ _ _ _ _ _ _ ⟨he,ne⟩
      have heq : po = st.ptr_eq_oracle := by
        simp only [e_step,smallStep.«continue»,application] at he
        repeat' split at he
        all_goals cases he <;> rfl
      subst po
      refine ⟨en,conf,name,l,en',_,loc,p,ws,fs,bs,b,rfl,hl,hn,hor,hlen,rfl,?_,rfl⟩
      cases ff; simp only at ho hf hist; subst_vars; rfl

/- HOL4: e_step e1 = Estep e2 ⇒
  io_events_mono (FST $ SND $ FST $ SND e1) (FST $ SND $ FST $ SND e2) -/
theorem io_events_mono_e_step {φ : Type} :
    ∀ e1 e2, e_step (φ := φ) e1 = Estep e2 → evaluateProps.io_events_mono (Prod.fst (Prod.snd (Prod.fst (Prod.snd
      e1)))) (Prod.fst (Prod.snd (Prod.fst (Prod.snd e2)))) := by
  rintro ⟨en,⟨refs,ff,po⟩,ev,cs⟩ ⟨en',⟨refs',ff',po'⟩,ev',cs'⟩ h
  by_cases same : ff = ff'
  · subst ff'; exact evaluateProps.io_events_mono_refl _
  obtain ⟨op,conf,n,tail,ws,fs,ws',b,_,_,_,_,_,_,_,_,_,_,_,events⟩ :=
    e_step_ffi_changed _ _ _ _ _ _ _ _ _ _ _ _ ⟨h,same⟩
  refine ⟨(evaluateProps.Aux.isPREFIX_iff _ _).2 ⟨_,events⟩,?_⟩
  intro eq
  have len := congrArg List.length (events.symm.trans eq)
  simp at len

/- HOL4: decl_step env dst1 = Dstep dst2 ⇒
  io_events_mono (FST dst1).ffi (FST dst2).ffi -/
theorem io_events_mono_decl_step {φ : Type} :
    ∀ env dst1 dst2, decl_step (φ := φ) env dst1 = Dstep dst2 → evaluateProps.io_events_mono (Prod.fst dst1).ffi
      (Prod.fst dst2).ffi := by
  rintro env ⟨st,d,c⟩ ⟨st',d',c'⟩ h
  by_cases same : st.ffi = st'.ffi
  · change evaluateProps.io_events_mono st.ffi st'.ffi
    rw [same]; exact evaluateProps.io_events_mono_refl _
  obtain ⟨en,conf,op,n,en',cs,loc,p,ws,fs,ws',b,_,_,_,_,_,_,rfl,_⟩ :=
    decl_step_ffi_changed env st d c st' d' c' ⟨h,same⟩
  exact ⟨(evaluateProps.Aux.isPREFIX_iff _ _).2 ⟨_,rfl⟩, fun eq => False.elim (by
    have len := congrArg List.length eq
    simp at len)⟩

/- HOL4: ∀env s ev cs env' s' ev' cs'.
    RTC e_step_reln (env,s,ev,cs) (env',s',ev',cs')
  ⇒ io_events_mono (FST (SND s)) (FST (SND s')) -/
theorem RTC_e_step_reln_io_events_mono {φ : Type} :
    ∀ env s ev cs env' s' ev' cs', RTC (e_step_reln (φ := φ)) (env, s, ev, cs) (env', s', ev', cs') →
      evaluateProps.io_events_mono (Prod.fst (Prod.snd s)) (Prod.fst (Prod.snd s')) := by
  have aux {a b : small_state φ} (h : RTC e_step_reln a b) :
      evaluateProps.io_events_mono a.2.1.2.1 b.2.1.2.1 := by
    induction h with
    | refl => exact evaluateProps.io_events_mono_refl _
    | step _ _ _ h _ ih => exact evaluateProps.io_events_mono_trans _ _ _ ⟨io_events_mono_e_step _ _ h,ih⟩
  intro en s ev cs en2 s2 ev2 cs2 h; exact aux h

/- HOL4: ∀env s s'.
    RTC (decl_step_reln env) s s'
  ⇒ io_events_mono (FST s).ffi (FST s').ffi -/
theorem RTC_decl_step_reln_io_events_mono {φ : Type} :
    ∀ env s s', RTC (decl_step_reln (φ := φ) env) s s' → evaluateProps.io_events_mono (Prod.fst s).ffi (Prod.fst
      s').ffi := by
  intro env
  have aux {a b : small_decl_state φ} (h : RTC (decl_step_reln env) a b) :
      evaluateProps.io_events_mono a.1.ffi b.1.ffi := by
    induction h with
    | refl => exact evaluateProps.io_events_mono_refl _
    | step _ _ _ h _ ih => exact evaluateProps.io_events_mono_trans _ _ _ ⟨io_events_mono_decl_step _ _ _ h,ih⟩
  intros; apply aux; assumption

/- HOL4: lprefix_chain
    { fromList (FST st').ffi.io_events | RTC (decl_step_reln env) st st' } -/
theorem lprefix_chain_RTC_decl_step_reln {φ : Type} :
    ∀ env st, lprefix_chain (fun trace => ∃ st', trace = HOL.llist.fromList (Prod.fst st').ffi.io_events ∧
      RTC (decl_step_reln (φ := φ) env) st st') := by
  rintro env st _ _ ⟨q,rfl,p⟩ ⟨r,rfl,k⟩
  rcases Aux.M3PartC.rtc_comparable (decl_step_reln_functional env) p k with h | h
  · exact .inl (Aux.M3PartC.list_prefix_lazy (RTC_decl_step_reln_io_events_mono _ _ _ h).1)
  · exact .inr (Aux.M3PartC.list_prefix_lazy (RTC_decl_step_reln_io_events_mono _ _ _ h).1)

end smallStepProps
