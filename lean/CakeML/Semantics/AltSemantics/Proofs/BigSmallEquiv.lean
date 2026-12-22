import CakeML.Semantics.AltSemantics.Proofs.BigSmallInvariants
import CakeML.Semantics.AltSemantics.Proofs.SmallStepProps
import CakeML.Semantics.AltSemantics.Proofs.BigStepProps
import CakeML.Semantics.AltSemantics.Proofs.FunBigStepEquiv
import CakeML.Aux.M3PartC.DeclarationSafety
import CakeML.Aux.M3PartC.FiniteTrace
import CakeML.Aux.M3PartC.ApplicationAbort
import CakeML.Aux.M3PartC.TimeoutPaths
import CakeML.Aux.M3PartC.ForwardEvaluation
import CakeML.Aux.M3PartC.BackwardEvaluation

namespace bigSmallEquiv
open semanticPrimitives smallStep

/- HOL4: to_small_st s = (s.refs,s.ffi,s.ptr_eq_oracle) -/
def to_small_st (s : state φ) : small_store φ := (s.refs, s.ffi, s.ptr_eq_oracle)

/- HOL4: to_small_res r = (to_small_st (FST r), SND r) -/
def to_small_res (r : state φ × α) : small_store φ × α := (to_small_st r.1, r.2)

open Classical HOL ast bigStep bigSmallInvariants smallStepProps ffi

set_option autoImplicit false

/- HOL4: !r.
    (?s v. r = (s, Rval v)) ∨
    (?s v. r = (s, Rerr (Rraise v))) ∨
    (?s a. r = (s, Rerr (Rabort a))) -/
theorem result_cases {α β γ : Type} :
    ∀ (r : α × result β γ), (∃ s v, r = (s, Rval v)) ∨ (∃ s v, r = (s, Rerr (Rraise v))) ∨
      (∃ s a, r = (s, Rerr (Rabort a))) := by
  rintro ⟨s,v | (e | a)⟩ <;> simp

/- HOL4: to_small_st (s with clock := ck) = to_small_st s -/
theorem to_small_st_with_clock {φ : Type} :
    ∀ s ck, to_small_st (φ := φ) { s with clock := ck } = to_small_st (φ := φ) s := by
  intros; rfl

/- HOL4: !vs'. do_opapp (REVERSE (v''::vs') ++ [v'] ++ [v]) = NONE -/
theorem do_opapp_too_many :
    ∀ v'' v' v, ∀ vs', do_opapp ((REVERSE (v'' :: vs') ++ [v']) ++ [v]) = none := by
  intro x y z xs
  have h : ((REVERSE (x :: xs) ++ [y]) ++ [z]).length ≥ 3 := by simp [REVERSE]
  generalize he : ((REVERSE (x :: xs) ++ [y]) ++ [z]) = vs at *
  cases vs with
  | nil => simp at h
  | cons a vs =>
    cases vs with
    | nil => simp at h
    | cons b vs => cases vs with
      | nil => simp at h
      | cons c vs => cases a <;> rfl

/- HOL4: do_app s PtrEq vs = NONE -/
theorem do_app_PtrEq {φ : Type} :
    ∀ s vs, do_app (φ := φ) s PtrEq vs = none := by
  rintro ⟨s,t⟩ vs; rfl

/- HOL4: (∀ck env ^s e r.
     evaluate ck env s e r ⇒
     (ck = F) ⇒ small_eval env (to_small_st s) e [] (to_small_res r)) ∧
  (∀ck env ^s es r.
     evaluate_list ck env s es r ⇒
     (ck = F) ⇒ small_eval_list env (to_small_st s) es (to_small_res r)) ∧
  (∀ck env ^s v pes err_v r.
     evaluate_match ck env s v pes err_v r ⇒
     (ck = F) ⇒ small_eval_match env (to_small_st s) v pes err_v (to_small_res r)) -/
theorem big_exp_to_small_exp {φ : Type} :
    (∀ ck env s e r, bigStep.evaluate (φ := φ) ck env s e r → (ck ↔ False) → small_eval (φ := φ) env (to_small_st
      (φ := φ) s) e [] (to_small_res r)) ∧ (∀ ck env s es r, bigStep.evaluate_list (φ := φ) ck env s es r →
      (ck ↔ False) → small_eval_list (φ := φ) env (to_small_st (φ := φ) s) es (to_small_res r)) ∧
      (∀ ck env s v pes err_v r, bigStep.evaluate_match (φ := φ) ck env s v pes err_v r →
      (ck ↔ False) → small_eval_match (φ := φ) env (to_small_st (φ := φ) s) v pes err_v (to_small_res r)) := by
  obtain ⟨expr,operands,matching⟩ := Aux.M3PartC.expression_simulation (φ := φ)
  refine ⟨?_,?_,?_⟩
  · intro ck en s e r he hc
    rw [propext hc] at he
    exact Aux.M3PartC.finishes_exp.1 (expr _ _ _ _ he)
  · intro ck en s es r he hc
    rw [propext hc] at he
    exact operands _ _ _ _ he
  · intro ck en s x ps err r he hc
    rw [propext hc] at he
    exact matching _ _ _ _ _ _ he

/- HOL4: !ck s1 f cs res1 bv.
    evaluate_ctxts ck s1 (f::cs) res1 bv =
    ((?c s2 env v' res2 v.
        (res1 = Rval v) ∧
        (f = (c,env)) ∧
        evaluate_ctxt ck env s1 c v (s2, res2) ∧
        evaluate_ctxts ck s2 cs res2 bv) ∨
     (?c env err.
        (res1 = Rerr err) ∧
        (f = (c,env)) ∧
        ((∀pes. c ≠ Chandle () pes) ∨ (∀v. err ≠ Rraise v)) ∧
        evaluate_ctxts ck s1 cs res1 bv) ∨
     (?pes s2 env v' res2 v.
        (res1 = Rerr (Rraise v)) ∧
        (f = (Chandle () pes,env)) ∧
        can_pmatch_all env.c s1.refs (MAP FST pes) v ∧
        evaluate_match ck env s1 v pes v (s2, res2) ∧
        evaluate_ctxts ck s2 cs res2 bv) ∨
     (?pes env v' res2 v.
        (res1 = Rerr (Rraise v)) ∧
        (f = (Chandle () pes,env)) ∧
        ~can_pmatch_all env.c s1.refs (MAP FST pes) v ∧
        evaluate_ctxts ck s1 cs (Rerr (Rabort Rtype_error)) bv)) -/
theorem evaluate_ctxts_cons {φ α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
    ∀ ck s1 f cs res1 bv, evaluate_ctxts (φ := φ) ck s1 (f :: cs) res1 bv ↔ (∃ c, ∃ s2, ∃ env, ∃ v' : α, ∃ res2,
      ∃ v, res1 = Rval v ∧ f = (c, env) ∧ evaluate_ctxt (φ := φ) ck env s1 c v (s2, res2) ∧
      evaluate_ctxts (φ := φ) ck s2 cs res2 bv) ∨ (∃ c env err, res1 = Rerr err ∧
      f = (c, env) ∧ ((∀ pes, c ≠ Chandle () pes) ∨ (∀ v, err ≠ Rraise v)) ∧
      evaluate_ctxts (φ := φ) ck s1 cs res1 bv) ∨ (∃ pes, ∃ s2, ∃ env, ∃ v' : β, ∃ res2, ∃ v, res1 = Rerr (Rraise
      v) ∧ f = (Chandle () pes, env) ∧ can_pmatch_all env.c s1.refs (MAP Prod.fst pes) v ∧
      bigStep.evaluate_match (φ := φ) ck env s1 v pes v (s2, res2) ∧ evaluate_ctxts (φ := φ) ck s2 cs res2
      bv) ∨ (∃ pes, ∃ env, ∃ v' : γ, ∃ res2 : δ, ∃ v, res1 = Rerr (Rraise v) ∧
      f = (Chandle () pes, env) ∧ ¬ can_pmatch_all env.c s1.refs (MAP Prod.fst pes) v ∧
      evaluate_ctxts (φ := φ) ck s1 cs (Rerr (Rabort Rtype_error)) bv) := by
  intro ck s f cs res out
  constructor
  · intro h
    cases h with
    | value h k => exact .inl ⟨_,_,_,Classical.choice inferInstance,_,_,rfl,rfl,h,k⟩
    | propagate h k => exact .inr (.inl ⟨_,_,_,rfl,rfl,k,h⟩)
    | handlerBad h k => exact .inr (.inr (.inr ⟨_,_,Classical.choice inferInstance,Classical.choice inferInstance,_,rfl,rfl,h,k⟩))
    | handler h k j => exact .inr (.inr (.inl ⟨_,_,_,Classical.choice inferInstance,_,_,rfl,rfl,k,h,j⟩))
  · rintro (⟨_,_,_,_,_,_,rfl,rfl,h,k⟩ | ⟨_,_,_,rfl,rfl,k,h⟩ | ⟨_,_,_,_,_,_,rfl,rfl,k,h,j⟩ | ⟨_,_,_,_,_,rfl,rfl,h,k⟩)
    · exact .value h k
    · exact .propagate h k
    · exact .handler h k j
    · exact .handlerBad h k

/- HOL4: evaluate_state ck (env,s,Exp e,(Capp op [] () es,env)::c) bv
  ⇒ evaluate_state ck (env,s,Exp (App op (REVERSE es++[e])),c) bv -/
theorem evaluate_state_app_cons {φ : Type} :
    ∀ ck env s e op es c bv, evaluate_state (φ := φ) ck (env, s, smallStep.Exp e, (Capp op [] () es, env) :: c)
      bv → evaluate_state (φ := φ) ck (env, s, smallStep.Exp (App op (REVERSE es ++ [e])), c) bv := by
  intro ck env s e op es cs bv h
  cases h with
  | @expression _ _ clk _ _ r _ st he hc =>
    cases hc with
    | propagate rest _ =>
      apply evaluate_state.expression (clk := clk) _ rest
      apply bigStep.evaluate.appArgErr
      simpa only [REVERSE,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.reverse_reverse,List.singleton_append] using bigStep.evaluate_list.headError (es := es) he
    | value frame rest =>
      rename_i headVal
      apply evaluate_state.expression (clk := clk) _ rest
      have add {sf vals} (hr : bigStep.evaluate_list ck env st es (sf,Rval vals)) :
          bigStep.evaluate_list ck env {s with clock := clk} (REVERSE (REVERSE es ++ [e])) (sf,Rval (headVal::vals)) := by
        simpa [REVERSE] using bigStep.evaluate_list.cons he hr
      cases frame
      case' forceBad => rename_i bad; rcases bad with bad | bad | ⟨bad,k⟩
      case' appPrimitive => rename_i guard hl hop; rcases guard with ⟨_,_,_,_⟩
      case' appFailure => rename_i guard hl hop; rcases guard with ⟨_,_,_⟩
      all_goals simp only [List.append_nil,REVERSE,LENGTH,List.length_append,List.length_reverse,List.length_cons,List.length_nil,Nat.zero_add] at *
      all_goals first
        | (apply bigStep.evaluate.appArgErr; simpa [REVERSE] using bigStep.evaluate_list.tailError he (by assumption))
        | (apply bigStep.evaluate.appCall <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.appTimeout <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.appBadCall <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.appPrimitive <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.forceBadRef <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.forceNotThunk <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.forceBadFunction <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.forceEvaluated <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.forceTimeout <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.forceErr <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.forceBadUpdate <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.forceValue <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.ptrEq <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.ptrEqBad <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.ptrEqArity <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))
        | (apply bigStep.evaluate.appFailure <;> first | (apply add; assumption) | assumption | trivial | (simp only [REVERSE,List.reverse_cons,List.append_nil,LENGTH,List.length_cons] <;> assumption))

/- HOL4: ∀env (s:α state) e c env' e' c' ck (bv:α state # (v,v) result)
   refs ffi po refs' ffi' po'.
    e_step (env,(refs,ffi,po),e,c) = Estep (env',(refs',ffi',po'),e',c') ∧
    evaluate_state ck (env',s with <| refs := refs'; ffi := ffi'; ptr_eq_oracle := po'; |>,e',c') bv
  ⇒ evaluate_state ck (env,s with <| refs := refs; ffi := ffi; ptr_eq_oracle := po; |>,e,c) bv -/
theorem one_step_backward {φ : Type} :
    ∀ env (s : state φ) e c env' e' c' ck bv refs ffi po refs' ffi' po', e_step (φ := φ) (env, (refs, ffi, po),
      e, c) = Estep (env', (refs', ffi', po'), e', c') ∧ evaluate_state (φ := φ) ck (env', { s with refs := refs', ffi := ffi', ptr_eq_oracle := po' },
      e', c') bv → evaluate_state (φ := φ) ck (env, { s with refs := refs, ffi := ffi, ptr_eq_oracle := po },
      e, c) bv := by
  intro en s ev cs ef ev' cs' ck bv rs ff po rs' ff' po' h
  obtain ⟨step,rest⟩ := h
  have backward (en : sem_env v) (st : state φ) (ev : exp_val_exn) (cs : List ctxt) :
      Aux.M3PartC.step_predecessor st ck bv (evaluate_state ck (en,st,ev,cs) bv)
        (e_step (en,(st.refs,st.ffi,st.ptr_eq_oracle),ev,cs)) := by
    cases ev with
    | Exn x => exact Aux.M3PartC.exception_predecessor en st x cs ck bv
    | Val x =>
      apply Aux.M3PartC.value_predecessor
      intro op vs es base tail
      cases es with
      | nil => exact Aux.M3PartC.ready_application_predecessor en base st x tail ck bv op vs
      | cons e es => exact Aux.M3PartC.cons_application_predecessor en base st x tail ck bv op vs e es
    | Exp e =>
      apply Aux.M3PartC.expression_predecessor
      intro op es
      simp only [e_step]
      cases hr : es.reverse with
      | nil =>
        have eq := List.reverse_eq_nil_iff.mp hr
        subst es
        exact Aux.M3PartC.empty_application_predecessor en st cs ck bv op
      | cons hd tail =>
        have eq := congrArg List.reverse hr
        simp only [List.reverse_reverse,List.reverse_cons] at eq
        intro h
        rw [eq]
        exact evaluate_state_app_cons ck en st hd op tail cs bv h
  let start := {s with refs := rs, ffi := ff, ptr_eq_oracle := po}
  have h := backward en start ev cs
  change Aux.M3PartC.step_predecessor start ck bv _ (e_step (en,(rs,ff,po),ev,cs)) at h
  rw [step] at h
  exact h rest

/- HOL4: !a s c ck. evaluate_ctxts ck s c (Rerr (Rabort a)) (s,Rerr (Rabort a)) -/
theorem evaluate_ctxts_type_error {φ : Type} :
    ∀ a s c ck, evaluate_ctxts (φ := φ) ck s c (Rerr (Rabort a)) (s, Rerr (Rabort a)) := by
  intro a s cs ck
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    cases c
    exact .propagate ih (.inr (by simp))

/- HOL4: !a s1 s2 c ck.
    s1 = s2 ⇒ evaluate_ctxts ck s1 c (Rerr (Rabort a)) (s2,Rerr (Rabort a)) -/
theorem evaluate_ctxts_type_error_matchable {φ : Type} :
    ∀ a s1 s2 c ck, s1 = s2 → evaluate_ctxts (φ := φ) ck s1 c (Rerr (Rabort a)) (s2, Rerr (Rabort a)) := by
  rintro a s _ c ck rfl
  exact evaluate_ctxts_type_error a s c ck

/- HOL4: evaluate_list ck env s1 [] r ⇔ r = (s1,Rval []) -/
theorem evaluate_list_NIL {φ : Type} :
    ∀ ck env s1 r, bigStep.evaluate_list (φ := φ) ck env s1 [] r ↔ r = (s1, Rval []) := by
  intro ck env s r
  constructor
  · intro h; cases h; rfl
  · rintro rfl; constructor

/- HOL4: !env s e c.
    e_step (env,to_small_st s,e,c) = Eabort a
    ⇒
    evaluate_state ck (env,s,e,c) (s, Rerr (Rabort a)) -/
theorem one_step_backward_type_error {φ : Type} :
    ∀ a ck, ∀ env s e c, e_step (φ := φ) (env, to_small_st (φ := φ) s, e, c) = Eabort a →
      evaluate_state (φ := φ) ck (env, s, e, c) (s, Rerr (Rabort a)) := by
  intro a ck en s ev cs he
  have conv {cenv cn n vs} (hc : do_con_check cenv cn n) (hn : build_conv cenv cn vs = none) : False := by
    obtain ⟨_,h⟩ := semanticPrimitivesProps.do_con_check_build_conv _ _ vs _ hc
    rw [hn] at h; contradiction
  cases ev with
  | Exn x =>
    cases cs with
    | nil => cases he
    | cons f cs => rcases f with ⟨f,b⟩; cases f <;> cases he
  | Exp e =>
    apply evaluate_state.expression (clk := s.clock) _ (evaluate_ctxts_type_error a s cs ck)
    cases e <;> simp only [e_step] at he
    all_goals try (cases he; done)
    case App op es =>
      split at he <;> try contradiction
      have nilEs : es = [] := List.reverse_eq_nil_iff.mp ‹_›
      subst es
      apply Aux.M3PartC.application_abort op en s [] cs a he (fun a => bigStep.evaluate ck en s (App op []) (s,Rerr (Rabort a)))
      · intro opEq fail; exact .appBadCall .nil fail opEq
      · intro opEq bad; exact .forceNotThunk .nil opEq rfl
      · intro opEq bad; exact .ptrEqArity .nil opEq (by decide)
      · intro h1 h2 h3 fail; exact .appFailure .nil fail h1 h2 h3
      · intro h1 h2 h3 h4 prim; exact .appPrimitive .nil prim h1 h2 h3 h4
    all_goals repeat' split at he
    all_goals cases he
    all_goals first
      | exact .conBad ‹_›
      | exact .varMissing ‹_›
      | exact .letrecBad ‹_›
      | exact .openBad ‹_›
      | exact False.elim (conv ‹_› ‹_›)
  | Val x =>
    cases cs with
    | nil => cases he
    | cons f cs =>
      rcases f with ⟨frame,b⟩
      apply evaluate_state.value (clk := s.clock)
      apply evaluate_ctxts.value _ (evaluate_ctxts_type_error a s cs ck)
      cases frame <;> simp only [e_step,smallStep.«continue»] at he
      all_goals try (cases he; done)
      case Capp op vs u es =>
        cases es with
        | cons => cases he
        | nil =>
          apply Aux.M3PartC.application_abort op b s (x::vs) cs a he (fun a => evaluate_ctxt ck b s (Capp op vs () []) x (s,Rerr (Rabort a)))
          · intro eq k; exact .appBadCall .nil k eq
          · rintro eq (h | h)
            · exact .forceBad (f := x) eq .nil (.inl h)
            · exact .forceBad (f := x) eq .nil (.inr (.inl h))
          · rintro eq (len | ⟨x,y,k,h⟩)
            · exact .ptrEqArity eq .nil len
            · exact .ptrEqBad eq .nil k h
          · intro h1 h2 h3 hn; exact .appFailure ⟨h1,h2,h3⟩ .nil hn
          · intro h1 h2 h3 h4 hp; exact .appPrimitive ⟨h1,h2,h3,h4⟩ .nil hp
      case Cmat u ps err =>
        cases ps with
        | nil => cases he
        | cons p ps =>
          rcases p with ⟨p,e⟩
          simp only at he
          split at he
          · split at he <;> try contradiction
            cases he; exact .mat (.matchError ‹_›)
          · cases he; exact .mat (.duplicate ‹_›)
      case Cforce loc =>
        cases ht : dest_thunk [x] s.refs with
        | BadRef =>
          simp [to_small_st,ht] at he
          subst a; exact .forceStoreBad (a := Evaluated) (b := x) (.inl ht)
        | IsThunk mode y =>
          simp [to_small_st,ht] at he
          subst a; exact .forceStoreBad (.inr (.inl ht))
        | NotThunk =>
          cases hu : store_assign loc (Thunk Evaluated x) s.refs <;> simp [to_small_st,ht,hu,smallStep.«return»] at he
          subst a; exact .forceStoreBad (a := Evaluated) (b := x) (.inr (.inr ⟨ht,hu⟩))
      all_goals repeat' split at he
      all_goals try contradiction
      all_goals cases he
      all_goals first
        | exact .logBad ‹_›
        | exact .ifBad ‹_›
        | exact .matBad ‹_›
        | exact .mat (.duplicate ‹_›)
        | exact .mat (.matchError ‹_›)
        | exact .assertBad ‹_›
        | exact .forceStoreBad (a := Evaluated) (b := x) (.inl ‹_›)
        | exact .forceStoreBad (.inr (.inl ‹_›))
        | exact .forceStoreBad (a := Evaluated) (b := x) (.inr (.inr ⟨‹_›,‹_›⟩))
        | exact False.elim (conv ‹_› ‹_›)
        | (apply evaluate_ctxt.conBad; simp_all [LENGTH,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])

/- HOL4: ∀ck env refs (ffi:α ffi_state) po e c env' refs' ffi' po' e' c'.
    RTC e_step_reln (env,(refs,ffi,po),e,c) (env',(refs',ffi',po'),e',c') ⇒
    ∀(s:α state) r.
      evaluate_state ck (env',s with <| refs := refs'; ffi := ffi'; ptr_eq_oracle := po'; |>,e',c') r
    ⇒ evaluate_state ck (env,s with <| refs := refs; ffi := ffi; ptr_eq_oracle := po; |>,e,c) r -/
theorem small_exp_to_big_exp {φ : Type} :
    ∀ ck env refs ffi po e c env' refs' ffi' po' e' c', RTC (e_step_reln (φ := φ)) (env, (refs, ffi, po), e, c)
      (env', (refs', ffi', po'), e', c') → (∀ (s : state φ) r, evaluate_state (φ := φ) ck (env', { s with refs := refs', ffi := ffi', ptr_eq_oracle := po' },
      e', c') r → evaluate_state (φ := φ) ck (env, { s with refs := refs, ffi := ffi, ptr_eq_oracle := po },
      e, c) r) := by
  intro ck env refs ffi po e c env' refs' ffi' po' e' c' path
  have aux {a b : small_state φ} (p : RTC e_step_reln a b) :
      ∀ (st : state φ) r, evaluate_state ck (b.1,{st with refs := b.2.1.1, ffi := b.2.1.2.1, ptr_eq_oracle := b.2.1.2.2}, b.2.2) r →
      evaluate_state ck (a.1,{st with refs := a.2.1.1, ffi := a.2.1.2.1, ptr_eq_oracle := a.2.1.2.2}, a.2.2) r := by
    induction p with
    | refl => exact fun _ _ h => h
    | step a b z hs _ ih =>
      rcases a with ⟨en,⟨rs,ff,oracle⟩,ev,cs⟩
      rcases b with ⟨en',⟨rs',ff',oracle'⟩,ev',cs'⟩
      intro st r h
      exact one_step_backward en st ev cs en' ev' cs' ck r rs ff oracle rs' ff' oracle' ⟨hs,ih st r h⟩
  exact aux path

/- HOL4: !env (s:'a state) e r ck.
    evaluate_state F (env,s,Exp e,[]) r ⇔
    evaluate F env (s with clock := (FST r).clock) e r -/
theorem evaluate_state_no_ctxt {φ α : Type} :
    ∀ env s e r (ck : α), evaluate_state (φ := φ) False (env, s, smallStep.Exp e, []) r ↔
      bigStep.evaluate (φ := φ) False env { s with clock := (Prod.fst r).clock } e r := by
  rintro env s e ⟨st,r⟩ _
  constructor
  · intro h
    cases h with
    | expression he hc =>
      cases hc
      have hk := (bigClock.big_unclocked_unchanged.1 _ _ _ _ _ he rfl).2
      dsimp at hk
      rwa [← hk]
  · intro h; exact .expression h .nil

/- HOL4: !env (s:'a state) e.
    evaluate_state F (env,s,Val e,[]) r ⇔
    ∃clk. r = (s with clock := clk, Rval e) -/
theorem evaluate_state_val_no_ctxt {φ : Type} :
    ∀ r, ∀ env s e, evaluate_state (φ := φ) False (env, s, smallStep.Val e, []) r ↔
      (∃ clk, r = ({ s with clock := clk }, Rval e)) := by
  intro r env s v
  constructor
  · intro h
    cases h with
    | value hc => cases hc; exact ⟨_,rfl⟩
  · rintro ⟨clk,rfl⟩
    exact .value .nil

/- HOL4: !env (s:'a state) v env'.
    evaluate_state F (env,s,Val v,[(Craise (), env')]) r ⇔
    ∃clk. r = (s with clock := clk, Rerr (Rraise v)) -/
theorem evaluate_state_val_raise_ctxt {φ : Type} :
    ∀ r, ∀ env s v env', evaluate_state (φ := φ) False (env, s, smallStep.Val v, [(Craise (), env')]) r ↔
      (∃ clk, r = ({ s with clock := clk }, Rerr (Rraise v))) := by
  intro r env s v env'
  constructor
  · intro h
    cases h with
    | value k =>
      cases k with
      | value he hc => generalize False = flag at he; cases he; cases hc; exact ⟨_,rfl⟩
  · rintro ⟨clk,rfl⟩
    exact .value (.value .raise .nil)

/- HOL4: evaluate a b c d (e,f) ∧ c = c' ∧ e = e' ⇒
   evaluate a b c' d (e',f) -/
theorem evaluate_change_state {φ : Type} :
    ∀ a b c d e f c' e', bigStep.evaluate (φ := φ) a b c d (e, f) ∧ c = c' ∧ e = e' →
      bigStep.evaluate (φ := φ) a b c' d (e', f) := by
  rintro a b c d e f _ _ ⟨h,rfl,rfl⟩
  exact h

/- HOL4: !env s e s' r.
   small_eval env (to_small_st s) e [] (to_small_st s',  r) ∧
   s.clock = s'.clock ∧ s.next_type_stamp = s'.next_type_stamp ∧
   s.next_exn_stamp = s'.next_exn_stamp ∧ s.eval_state = s'.eval_state ∧
   s.eval_oracle = s'.eval_oracle
   ⇔
   evaluate F env s e (s',r) -/
theorem small_big_exp_equiv {φ : Type} :
    ∀ env s e s' r, small_eval (φ := φ) env (to_small_st (φ := φ) s) e [] (to_small_st (φ := φ) s', r) ∧
      s.clock = s'.clock ∧ s.next_type_stamp = s'.next_type_stamp ∧ s.next_exn_stamp = s'.next_exn_stamp ∧
      s.eval_state = s'.eval_state ∧ s.eval_oracle = s'.eval_oracle ↔ bigStep.evaluate (φ := φ) False env s
      e (s', r) := by
  intro env s e st r
  constructor
  · rintro ⟨h,hk,ht,hx,hs,ho⟩
    have hs' : {s with refs := st.refs, ffi := st.ffi, ptr_eq_oracle := st.ptr_eq_oracle} = st := by
      cases s; cases st; simp only at hk ht hx hs ho; subst_vars; rfl
    have hk' : {s with clock := st.clock} = s := by rw [← hk]
    rw [← hk']
    apply (evaluate_state_no_ctxt env s e (st,r) ()).1
    rcases r with v | (v | a)
    · obtain ⟨en,path⟩ := h
      apply small_exp_to_big_exp False env s.refs s.ffi s.ptr_eq_oracle _ _ en st.refs st.ffi st.ptr_eq_oracle _ _ path s
      rw [hs']
      exact .value .nil
    · obtain ⟨en,path⟩ := h
      apply small_exp_to_big_exp False env s.refs s.ffi s.ptr_eq_oracle _ _ en st.refs st.ffi st.ptr_eq_oracle _ _ path s
      rw [hs']
      exact .exception .nil
    · obtain ⟨en,ev,cs,path,stop⟩ := h
      apply small_exp_to_big_exp False env s.refs s.ffi s.ptr_eq_oracle _ _ en st.refs st.ffi st.ptr_eq_oracle _ _ path s
      rw [hs']
      exact one_step_backward_type_error _ _ _ _ _ _ stop
  · intro h
    exact ⟨big_exp_to_small_exp.1 _ _ _ _ _ h Iff.rfl,
      (bigClock.big_unclocked_unchanged.1 _ _ _ _ _ h rfl).2,
      bigStepProps.evaluate_no_new_types_exns.1 _ _ _ _ _ h⟩

/- HOL4: e_diverges env (to_small_st s) e ⇔
  ∀ck. ∃s'.
         evaluate T env (s with clock := ck) e (s', Rerr (Rabort Rtimeout_error)) -/
theorem e_diverges_big_clocked {φ : Type} :
    ∀ env s e, e_diverges (φ := φ) env (to_small_st (φ := φ) s) e ↔ (∀ ck, ∃ s', bigStep.evaluate (φ := φ) True
      env { s with clock := ck } e (s', Rerr (Rabort Rtimeout_error))) := by
  intro env s e
  have equiv : e_diverges env (to_small_st s) e ↔ ∀ r, ¬ bigStep.evaluate False env s e r := by
    constructor
    · intro div r h
      exact (untyped_safety_exp _ _ _).1 ⟨_,big_exp_to_small_exp.1 _ _ _ _ _ h Iff.rfl⟩ div
    · intro hn
      apply Classical.byContradiction
      intro h
      obtain ⟨⟨⟨refs,ffi,po⟩,r⟩,he⟩ := (untyped_safety_exp _ _ _).2 h
      let st := { s with refs := refs, ffi := ffi, ptr_eq_oracle := po }
      exact hn (st,r) ((small_big_exp_equiv env s e st r).1 ⟨he,rfl,rfl,rfl,rfl,rfl⟩)
  rw [equiv, bigClock.big_clocked_unclocked_equiv_timeout]
  constructor
  · intro h ck; obtain ⟨s',he,_⟩ := h ck; exact ⟨s',he⟩
  · intro h ck
    obtain ⟨s',he⟩ := h ck
    exact ⟨s',he,bigClock.big_clocked_timeout_0.1 _ _ _ _ _ he _ ⟨rfl,Iff.rfl⟩⟩

/- HOL4: (∀d (s:'ffi state) env.
     (∃r. evaluate_dec F env s d r) = ¬dec_diverges env s d) ∧
  (∀ds (s:'ffi state) env.
     (∃r. evaluate_decs F env s ds r) = ¬decs_diverges env s ds) -/
theorem untyped_safety_decs {φ : Type} :
    (∀ d s env, (∃ r, bigStep.evaluate_dec (φ := φ) False env s d r) ↔ ¬ dec_diverges (φ := φ) env s d) ∧
      (∀ ds s env, (∃ r, bigStep.evaluate_decs (φ := φ) False env s ds r) ↔
      ¬ decs_diverges (φ := φ) env s ds) := by
  classical
  have expAlt (env) (s : state φ) (e) :
      e_diverges env (to_small_st s) e ↔ ∀ r, ¬ bigStep.evaluate False env s e r := by
    constructor
    · intro hd r he
      exact (untyped_safety_exp ..).1 ⟨_,big_exp_to_small_exp.1 _ _ _ _ _ he Iff.rfl⟩ hd
    · intro hn
      apply Classical.byContradiction
      intro h
      obtain ⟨⟨⟨refs,ffi,po⟩,r⟩,he⟩ := (untyped_safety_exp ..).2 h
      let st := {s with refs := refs, ffi := ffi, ptr_eq_oracle := po}
      exact hn (st,r) ((small_big_exp_equiv env s e st r).1 ⟨he,rfl,rfl,rfl,rfl,rfl⟩)
  have total : Aux.M3PartC.exp_outcomes φ := by
    intro env s e
    by_cases ex : ∃ r, bigStep.evaluate False env s e r
    · exact .inl ex
    · exact .inr ((expAlt ..).2 (fun r he => ex ⟨r,he⟩))
  have excl :
      (∀ env (s : state φ) d, dec_diverges env s d → ∀ r, ¬ bigStep.evaluate_dec False env s d r) ∧
      (∀ env (s : state φ) ds, decs_diverges env s ds → ∀ r, ¬ bigStep.evaluate_decs False env s ds r) := by
    constructor
    all_goals first
      | apply dec_diverges.rec (motive_1 := fun en s d _ => ∀ r, ¬ bigStep.evaluate_dec False en s d r)
          (motive_2 := fun en s ds _ => ∀ r, ¬ bigStep.evaluate_decs False en s ds r)
      | apply decs_diverges.rec (motive_1 := fun en s d _ => ∀ r, ¬ bigStep.evaluate_dec False en s d r)
          (motive_2 := fun en s ds _ => ∀ r, ¬ bigStep.evaluate_decs False en s ds r)
    all_goals intros; intro he; cases he
    all_goals first
      | solve | apply (expAlt _ _ _).1 ‹_› _ <;> assumption
      | solve | contradiction
      | solve | grind [→ determ.decs_determ.1, → determ.decs_determ.2]
  constructor
  · intro d s env
    exact ⟨fun ⟨r,he⟩ hd => excl.1 _ _ _ hd r he,
      fun hn => (Aux.M3PartC.declaration_cases total d env s).resolve_right hn⟩
  · intro ds s env
    exact ⟨fun ⟨r,he⟩ hd => excl.2 _ _ _ hd r he,
      fun hn => (Aux.M3PartC.declaration_list_cases total ds env s).resolve_right hn⟩

/- HOL4: (∀d (s:'ffi state) env.
    (∀r. ¬evaluate_dec F env s d r) = dec_diverges env s d) ∧
  (∀ds (s:'ffi state) env.
    (∀r. ¬evaluate_decs F env s ds r) = decs_diverges env s ds) -/
theorem untyped_safety_decs_alt {φ : Type} :
    (∀ d s env, (∀ r, ¬ bigStep.evaluate_dec (φ := φ) False env s d r) ↔ dec_diverges (φ := φ) env s d) ∧
      (∀ ds s env, (∀ r, ¬ bigStep.evaluate_decs (φ := φ) False env s ds r) ↔
      decs_diverges (φ := φ) env s ds) := by
  classical
  constructor
  · intro d s env
    simpa using not_congr (untyped_safety_decs.1 d s env)
  · intro ds s env
    simpa using not_congr (untyped_safety_decs.2 ds s env)

/- HOL4: dec_diverges env st d ⇔
  ∀ck. ∃st'.
    evaluate_dec T env (st with clock := ck) d (st', Rerr (Rabort Rtimeout_error)) -/
theorem dec_diverges_big_clocked {φ : Type} :
    ∀ env st d, dec_diverges (φ := φ) env st d ↔ (∀ ck, ∃ st', bigStep.evaluate_dec (φ := φ) True env { st with clock := ck }
      d (st', Rerr (Rabort Rtimeout_error))) := by
  intro env st d
  rw [← untyped_safety_decs_alt.1 d st env]
  constructor
  · intro h ck
    obtain ⟨⟨s,r⟩,hr⟩ := bigClock.big_clocked_dec_total env { st with clock := ck } d
    by_cases he : r = Rerr (Rabort Rtimeout_error)
    · subst r; exact ⟨s,hr⟩
    · have k := bigClock.evaluate_decs_clocked_to_unclocked.1 _ _ _ _ _ ⟨hr,he⟩ st.clock
      exact (h _ k).elim
  · rintro h ⟨s,r⟩ hr
    obtain ⟨c,c',hc⟩ := bigClock.evaluate_decs_unclocked_to_clocked.1 _ _ _ _ _ hr
    obtain ⟨s',ht⟩ := h c
    have eq := determ.decs_determ.1 _ _ _ _ _ hc _ ht
    exact bigClock.big_dec_unclocked_no_timeout.1 _ _ _ _ _ hr (fun x => x) (congrArg Prod.snd eq)

/- HOL4: decs_diverges env st ds ⇔
  ∀ck. ∃st'.
    evaluate_decs T env (st with clock := ck) ds (st', Rerr (Rabort Rtimeout_error)) -/
theorem decs_diverges_big_clocked {φ : Type} :
    ∀ env st ds, decs_diverges (φ := φ) env st ds ↔ (∀ ck, ∃ st', bigStep.evaluate_decs (φ := φ) True env { st with clock := ck }
      ds (st', Rerr (Rabort Rtimeout_error))) := by
  intro env st d
  rw [← untyped_safety_decs_alt.2 d st env]
  constructor
  · intro h ck
    obtain ⟨⟨s,r⟩,hr⟩ := bigClock.big_clocked_decs_total d env { st with clock := ck }
    by_cases he : r = Rerr (Rabort Rtimeout_error)
    · subst r; exact ⟨s,hr⟩
    · have k := bigClock.evaluate_decs_clocked_to_unclocked.2 _ _ _ _ _ ⟨hr,he⟩ st.clock
      exact (h _ k).elim
  · rintro h ⟨s,r⟩ hr
    obtain ⟨c,c',hc⟩ := bigClock.evaluate_decs_unclocked_to_clocked.2 _ _ _ _ _ hr
    obtain ⟨s',ht⟩ := h c
    have eq := determ.decs_determ.2 _ _ _ _ _ hc _ ht
    exact bigClock.big_dec_unclocked_no_timeout.2 _ _ _ _ _ hr (fun x => x) (congrArg Prod.snd eq)

/- HOL4: (∀ck env (st:'ffi state) d r.
    evaluate_dec ck env st d r ⇒ ¬ck
  ⇒ small_eval_dec env (st, Decl d, []) r) ∧

  (∀ck env (st:'ffi state) ds r.
    evaluate_decs ck env st ds r ⇒ ¬ck
  ⇒ small_eval_decs env st ds r) -/
theorem big_dec_to_small_dec {φ : Type} :
    (∀ ck env st d r, bigStep.evaluate_dec (φ := φ) ck env st d r → ¬ ck → small_eval_dec (φ := φ) env (st, Decl
      d, []) r) ∧ (∀ ck env st ds r, bigStep.evaluate_decs (φ := φ) ck env st ds r →
      ¬ ck → small_eval_decs (φ := φ) env st ds r) := by
  have liftLet {en} {s sf : state φ} {p e r} (loc : locs)
      (he : bigStep.evaluate False en s e (sf,r))
      (hp : ALL_DISTINCT (pat_bindings p)) (hc : check_exp_constructors en.c e) :
      match r with
      | Rval v => ∃ en', RTC (decl_step_reln en) (s,Decl (Dlet loc p e),[]) (sf,ExpVal en' (Val v) [] loc p,[])
      | Rerr err => small_eval_dec en (s,Decl (Dlet loc p e),[]) (sf,Rerr err) := by
    obtain ⟨small,hk,ht,hx,hs,ho⟩ := (small_big_exp_equiv ..).2 he
    have restore : {s with refs := sf.refs, ffi := sf.ffi, ptr_eq_oracle := sf.ptr_eq_oracle} = sf := by
      cases s; cases sf; simp only at hk ht hx hs ho; subst_vars; rfl
    have lift {en' ev cs} (path : RTC e_step_reln (en,to_small_st s,smallStep.Exp e,[]) (en',to_small_st sf,ev,cs)) :
        RTC (decl_step_reln en) (s,Decl (Dlet loc p e),[]) (sf,ExpVal en' ev cs loc p,[]) := by
      apply RTC.step _ (s,ExpVal en (smallStep.Exp e) [] loc p,[]) _
        (by simp [decl_step_reln,decl_step,collapse_env,hp,hc])
      have k := e_step_reln_decl_step_reln _ _ _ _ _ _ _ _ en s loc p [] path
      simpa only [to_small_st,restore] using k
    rcases r with v | (v | a)
    · obtain ⟨en',path⟩ := small; exact ⟨_,lift path⟩
    · obtain ⟨en',path⟩ := small; exact ⟨_,_,lift path,rfl⟩
    · obtain ⟨en',ev,cs,path,abort⟩ := small
      refine ⟨_,_,lift path,?_⟩
      cases ev <;> cases cs <;> simp_all [decl_step,to_small_st,e_step,smallStep.«continue»]
  suffices pair :
      (∀ en (s : state φ) d r, bigStep.evaluate_dec False en s d r → small_eval_dec en (s,Decl d,[]) r) ∧
      (∀ en (s : state φ) ds r, bigStep.evaluate_decs False en s ds r → small_eval_decs en s ds r) by
    constructor
    all_goals intro ck en s d r he hn; have eq : ck = False := eq_false hn; subst ck
    · exact pair.1 _ _ _ _ he
    · exact pair.2 _ _ _ _ he
  constructor
  all_goals first
    | apply bigStep.evaluate_dec.rec (motive_1 := fun en s d r _ => small_eval_dec en (s,Decl d,[]) r)
        (motive_2 := fun en s ds r _ => small_eval_decs en s ds r)
    | apply bigStep.evaluate_decs.rec (motive_1 := fun en s d r _ => small_eval_dec en (s,Decl d,[]) r)
        (motive_2 := fun en s ds r _ => small_eval_decs en s ds r)
  all_goals intros
  all_goals first
    | exact small_eval_decs.nil
    | exact small_eval_decs.error ‹_›
    | exact small_eval_decs.cons ‹_› ‹_›
    | exact small_eval_decs_Rval_Dmod _ _ _ () _ _ _ ‹_›
    | exact small_eval_decs_Rerr_Dmod _ _ _ () _ _ _ ‹_›
    | exact small_eval_decs_Rerr_Dlocal _ _ _ _ _ _ (.inl ‹_›)
    | (rename_i r h1 h2 ih1 ih2
       rcases r with ⟨sf,rv | err⟩
       · exact small_eval_decs_Rval_Dlocal _ _ _ _ _ _ _ _ ⟨ih1,ih2⟩
       · exact small_eval_decs_Rerr_Dlocal _ _ _ _ _ _ (.inr ⟨_,_,ih1,ih2⟩))
    | (rename_i loc he hp hc hm
       obtain ⟨en',path⟩ := liftLet loc he hp hc
       first
       | exact Aux.M3PartC.rtc_join path (.step _ _ _ (by simp [decl_step_reln,decl_step,collapse_env,hp,hm]) (.refl _))
       | exact ⟨_,_,path,by simp [decl_step,collapse_env,hp,hm]⟩)
    | (rename_i loc he hp hc; exact liftLet loc he hp hc)
    | exact RTC.step _ _ _ (by simp_all [decl_step_reln,decl_step,collapse_env,empty_dec_env,MAP,LENGTH]) (.refl _)
    | exact ⟨_,_,RTC.refl _,by simp_all [decl_step,collapse_env,MAP,LENGTH]⟩

/- HOL4: (∀env (st:'ffi state) d. dec_diverges env st d ⇒
    ∀env' cs. collapse_env env' cs = env ⇒
      small_decl_diverges env' (st, Decl d, cs)) ∧

  (∀env (st:'ffi state) ds. decs_diverges env st ds ⇒
    (∀env' cs enva envb mn.
      enva +++ envb +++ collapse_env env' cs = env
     ⇒ small_decl_diverges env' (st, Env enva, Cdmod mn envb ds :: cs)) ∧
    (∀env' cs enva envb gds.
      enva +++ envb +++ collapse_env env' cs = env
     ⇒ small_decl_diverges env' (st, Env enva, CdlocalL envb ds gds :: cs)) ∧
    (∀env' cs enva lenv genv.
      enva +++ genv +++ lenv +++ collapse_env env' cs = env
     ⇒ small_decl_diverges env' (st, Env enva, CdlocalG lenv genv ds :: cs))) -/
theorem dec_diverges_imp_small_decl_diverges {φ : Type} :
    (∀ env st d, dec_diverges (φ := φ) env st d → (∀ env' cs, collapse_env env' cs = env →
      small_decl_diverges (φ := φ) env' (st, Decl d, cs))) ∧ (∀ env st ds, decs_diverges (φ := φ) env st ds →
      (∀ env' cs enva envb mn, extend_dec_env (extend_dec_env enva envb) (collapse_env env' cs) = env →
      small_decl_diverges (φ := φ) env' (st, smallStep.Env enva, Cdmod mn envb ds :: cs)) ∧
      (∀ env' cs enva envb gds, extend_dec_env (extend_dec_env enva envb) (collapse_env env' cs) = env →
      small_decl_diverges (φ := φ) env' (st, smallStep.Env enva, CdlocalL envb ds gds :: cs)) ∧
      (∀ env' cs enva lenv genv, extend_dec_env (extend_dec_env (extend_dec_env enva genv) lenv) (collapse_env
      env' cs) = env → small_decl_diverges (φ := φ) env' (st, smallStep.Env enva, CdlocalG lenv genv ds ::
      cs))) := by
  let A := fun en (s : state φ) d => ∀ base cs, collapse_env base cs = en →
    small_decl_diverges base (s,Decl d,cs)
  let B := fun en (s : state φ) (ds : List dec) => ∃ left mid right sf le,
    ds = left ++ mid :: right ∧ small_eval_decs en s left (sf,Rval le) ∧ A (extend_dec_env le en) sf mid
  let C := fun en (s : state φ) (ds : List dec) =>
    (∀ base cs a b mn, extend_dec_env (extend_dec_env a b) (collapse_env base cs) = en →
      small_decl_diverges base (s,smallStep.Env a,Cdmod mn b ds :: cs)) ∧
    (∀ base cs a b gs, extend_dec_env (extend_dec_env a b) (collapse_env base cs) = en →
      small_decl_diverges base (s,smallStep.Env a,CdlocalL b ds gs :: cs)) ∧
    (∀ base cs a l b, extend_dec_env (extend_dec_env (extend_dec_env a b) l) (collapse_env base cs) = en →
      small_decl_diverges base (s,smallStep.Env a,CdlocalG l b ds :: cs))
  have reach {en s ds} (h : B en s ds) : C en s ds := by
    rcases h with ⟨left,d,right,sf,le,rfl,he,hd⟩
    refine ⟨?_,?_,?_⟩
    · intro base cs a b mn eq
      have p := decl_step_to_Dmod left d right _ _ _ _ a b (collapse_env base cs) mn ⟨he,eq.symm⟩
      have q := RTC_decl_step_reln_ctxt_weaken base cs _ _ _ _ _ _ p
      simp only [List.append_assoc,List.cons_append,List.nil_append] at q
      apply small_decl_diverges_prefix _ _ _ ⟨q,hd base _ ?_⟩
      simp only [List.singleton_append,collapse_env,← eq,semanticPrimitivesProps.extend_dec_env_assoc]
    · intro base cs a b gs eq
      have p := decl_step_to_Dlocal_local left d right _ _ _ _ a b (collapse_env base cs) gs ⟨he,eq.symm⟩
      have q := RTC_decl_step_reln_ctxt_weaken base cs _ _ _ _ _ _ p
      simp only [List.append_assoc,List.cons_append,List.nil_append] at q
      apply small_decl_diverges_prefix _ _ _ ⟨q,hd base _ ?_⟩
      simp only [List.singleton_append,collapse_env,← eq,semanticPrimitivesProps.extend_dec_env_assoc]
    · intro base cs a l b eq
      have p := decl_step_to_Dlocal_global left d right _ _ _ _ a b l (collapse_env base cs) ⟨he,eq.symm⟩
      have q := RTC_decl_step_reln_ctxt_weaken base cs _ _ _ _ _ _ p
      simp only [List.append_assoc,List.cons_append,List.nil_append] at q
      apply small_decl_diverges_prefix _ _ _ ⟨q,hd base _ ?_⟩
      simp only [List.singleton_append,collapse_env,← eq,semanticPrimitivesProps.extend_dec_env_assoc]
  suffices out : (∀ en s d, dec_diverges en s d → A en s d) ∧
      (∀ en s ds, decs_diverges en s ds → B en s ds) from
    ⟨out.1,fun en s ds h => reach (out.2 en s ds h)⟩
  constructor
  all_goals first
    | apply dec_diverges.rec (motive_1 := fun en s d _ => A en s d) (motive_2 := fun en s ds _ => B en s ds)
    | apply decs_diverges.rec (motive_1 := fun en s d _ => A en s d) (motive_2 := fun en s ds _ => B en s ds)
  case left.letDecl | right.letDecl =>
      intro en s loc p e hp hc div base cs eq
      exact small_decl_diverges_prefix _ _ _ ⟨.step _ _ _ (by simp [decl_step_reln,decl_step,eq,hp,hc]) (.refl _),
        small_decl_diverges_ExpVal () s () base en e loc p cs div⟩
  case left.modDecl | right.modDecl =>
      intro s en ds mn _ h base cs eq
      apply small_decl_diverges_prefix base (s,Decl (Dmod mn ds),cs) (s,smallStep.Env empty_dec_env,Cdmod mn empty_dec_env ds :: cs)
      refine ⟨.step _ _ _ rfl (.refl _),(reach h).1 base cs _ _ mn ?_⟩
      simpa only [extend_dec_env_empty_dec_env.2] using eq
  case left.localDecls | right.localDecls =>
      intro s en ds gs _ h base cs eq
      apply small_decl_diverges_prefix base (s,Decl (Dlocal ds gs),cs) (s,smallStep.Env empty_dec_env,CdlocalL empty_dec_env ds gs :: cs)
      refine ⟨.step _ _ _ rfl (.refl _),(reach h).2.1 base cs _ _ gs ?_⟩
      simpa only [extend_dec_env_empty_dec_env.2] using eq
  case left.localBody | right.localBody =>
      intro s en ds gs sf le he _ h base cs eq
      have sm := big_dec_to_small_dec.2 _ _ _ _ _ he id
      have p := small_eval_decs_Rval_Dlocal_lemma_1 en s ds sf le empty_dec_env empty_dec_env (collapse_env base cs) gs
        ⟨sm,by simp only [eq,extend_dec_env_empty_dec_env.2]⟩
      have q := RTC_decl_step_reln_ctxt_weaken base cs _ _ _ _ _ _ p
      apply small_decl_diverges_prefix base (s,Decl (Dlocal ds gs),cs) _
      refine ⟨.step _ _ _ (show decl_step_reln base (s,Decl (Dlocal ds gs),cs)
        (s,smallStep.Env empty_dec_env,CdlocalL empty_dec_env ds gs :: cs) from rfl) q,(reach h).2.2 base cs _ _ _ ?_⟩
      simp only [eq,extend_dec_env_empty_dec_env.1,extend_dec_env_empty_dec_env.2]
  case left.head | right.head =>
      intro s en d ds _ h
      exact ⟨[],d,ds,s,empty_dec_env,rfl,.nil,by simpa only [extend_dec_env_empty_dec_env.2] using h⟩
  case left.tail | right.tail =>
      rintro s sf en d ds v he _ ⟨left,mid,right,last,w,rfl,hl,hd⟩
      refine ⟨d::left,mid,right,last,extend_dec_env w v,rfl,
        small_eval_decs.cons (big_dec_to_small_dec.1 _ _ _ _ _ he id) hl,?_⟩
      simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using hd

/- HOL4: ∀env (st:'ffi state) d r.
    evaluate_dec F env st d r = small_eval_dec env (st, Decl d, []) r -/
theorem small_big_dec_equiv {φ : Type} :
    ∀ env st d r, bigStep.evaluate_dec (φ := φ) False env st d r ↔ small_eval_dec (φ := φ) env (st, Decl d, [])
      r := by
  intro env st d r
  have toSmall := fun r (h : bigStep.evaluate_dec False env st d r) =>
    big_dec_to_small_dec.1 _ _ _ _ _ h id
  refine ⟨toSmall r, ?_⟩
  intro h
  by_cases ex : ∃ r', bigStep.evaluate_dec False env st d r'
  · obtain ⟨r',k⟩ := ex
    have eq := determ.small_eval_dec_determ env _ r' r ⟨toSmall r' k,h⟩
    exact eq ▸ k
  · have div := (untyped_safety_decs_alt.1 d st env).1 (fun r k => ex ⟨r,k⟩)
    have sd := dec_diverges_imp_small_decl_diverges.1 env st d div env [] rfl
    exact ((small_decl_total env _).2 sd r h).elim

/- HOL4: ∀env (st:'ffi state) d r.
    evaluate_decs F env st ds r = small_eval_decs env st ds r -/
theorem small_big_decs_equiv {φ α : Type} :
    ∀ ds, ∀ env st (d : α) r, bigStep.evaluate_decs (φ := φ) False env st ds r ↔
      small_eval_decs (φ := φ) env st ds r := by
  intro ds
  induction ds with
  | nil =>
    intro env st _ r
    constructor <;> intro h <;> cases h <;> constructor
  | cons d ds ih =>
    intro env st a r
    constructor
    · intro h
      cases h with
      | headError h => exact .error ((small_big_dec_equiv ..).1 h)
      | cons h k => exact .cons ((small_big_dec_equiv ..).1 h) ((ih _ _ a _).1 k)
    · intro h
      cases h with
      | error h => exact .headError ((small_big_dec_equiv ..).2 h)
      | cons h k => exact .cons ((small_big_dec_equiv ..).2 h) ((ih _ _ a _).2 k)

/- HOL4: ∀env (st:'ffi state) d.
    dec_diverges env st d = small_decl_diverges env (st, Decl d, []) -/
theorem small_big_dec_equiv_diverge {φ : Type} :
    ∀ env st d, dec_diverges (φ := φ) env st d ↔ small_decl_diverges (φ := φ) env (st, Decl d, []) := by
  intro env st d
  rw [← untyped_safety_decs_alt.1 d st env, ← small_decl_total]
  simp only [small_big_dec_equiv]

/- HOL4: ∀env (st:'ffi state) ds.
    decs_diverges env st ds = small_decl_diverges env (st, Decl (Dlocal [] ds), []) -/
theorem small_big_decs_equiv_diverge {φ : Type} :
    ∀ env st ds, decs_diverges (φ := φ) env st ds ↔ small_decl_diverges (φ := φ) env (st, Decl (Dlocal [] ds),
      []) := by
  intro env st ds
  rw [← small_big_dec_equiv_diverge]
  constructor
  · intro h
    exact .localBody .nil (by simpa only [show extend_dec_env ⟨_,_⟩ env = env from extend_dec_env_empty_dec_env.2 env] using h)
  · intro h
    cases h with
    | localBody he hd => cases he; change decs_diverges (extend_dec_env empty_dec_env env) st ds at hd; rwa [extend_dec_env_empty_dec_env.2] at hd
    | localDecls hd => cases hd

/- HOL4: (∀ck env ^s e r.
     evaluate ck env s e r ⇒ ∀s'. r = (s', Rerr (Rabort Rtimeout_error)) ∧ ck ⇒
     ∃env' ev cs.
      RTC e_step_reln (env, to_small_st s,  Exp e, [])
        (env', to_small_st s', ev, cs)) ∧
  (∀ck env ^s es r.
     evaluate_list ck env s es r ⇒ ∀s'. r = (s', Rerr (Rabort Rtimeout_error)) ∧ ck ⇒
     ∃left mid right sl vs env' ev cs.
       es = left ++ [mid] ++ right ∧
       small_eval_list env (to_small_st s) left (sl, Rval vs) ∧
       RTC e_step_reln (env, sl, Exp mid, []) (env', to_small_st s', ev, cs)) ∧
  (∀ck env (s:'ffi state) v pes err_v r.
     evaluate_match ck env s v pes err_v r ⇒
     ∀s'. r = (s', Rerr (Rabort Rtimeout_error)) ∧ ck ⇒
          e_step_to_match env (to_small_st s) v pes (to_small_st s')) -/
open Aux.M3PartC in
set_option maxHeartbeats 2000000 in
theorem big_exp_to_small_exp_timeout_lemma {φ : Type} :
    (∀ ck env s e r, bigStep.evaluate (φ := φ) ck env s e r → (∀ s', r = (s', Rerr (Rabort Rtimeout_error)) ∧
      ck → (∃ env' ev cs, RTC (e_step_reln (φ := φ)) (env, to_small_st (φ := φ) s, smallStep.Exp e, []) (env',
      to_small_st (φ := φ) s', ev, cs)))) ∧ (∀ ck env s es r, bigStep.evaluate_list (φ := φ) ck env s es r →
      (∀ s', r = (s', Rerr (Rabort Rtimeout_error)) ∧ ck → (∃ left mid right sl vs env' ev cs, es = (left ++
      [mid]) ++ right ∧ small_eval_list (φ := φ) env (to_small_st (φ := φ) s) left (sl, Rval vs) ∧
      RTC (e_step_reln (φ := φ)) (env, sl, smallStep.Exp mid, []) (env', to_small_st (φ := φ) s', ev, cs)))) ∧
      (∀ ck env s v pes err_v r, bigStep.evaluate_match (φ := φ) ck env s v pes err_v r →
      (∀ s', r = (s', Rerr (Rabort Rtimeout_error)) ∧ ck → e_step_to_match (φ := φ) env (to_small_st (φ :=
      φ) s) v pes (to_small_st (φ := φ) s'))) := by
  let E := fun en s e (sf : state φ) => reaches_store (en,to_small_st s,smallStep.Exp e,[]) (to_small_st sf)
  let L := fun en s es (sf : state φ) => ∃ left mid right sl vs, es = (left ++ [mid]) ++ right ∧
    small_eval_list en (to_small_st s) left (sl,Rval vs) ∧ reaches_store (en,sl,smallStep.Exp mid,[]) (to_small_st sf)
  let M := fun en s v ps (sf : state φ) => e_step_to_match en (to_small_st s) v ps (to_small_st sf)
  have valRun {en s e sf v} (h : bigStep.evaluate (φ := φ) True en s e (sf,Rval v)) :
      small_eval en (to_small_st s) e [] (to_small_st sf,Rval v) :=
    big_exp_to_small_exp.1 _ _ _ _ _ (bigClock.big_clocked_to_unclocked _ _ _ _ _ ⟨h,by simp⟩) Iff.rfl
  have listRun {en s es sf vs} (h : bigStep.evaluate_list (φ := φ) True en s es (sf,Rval vs)) :
      small_eval_list en (to_small_st s) es (to_small_st sf,Rval vs) :=
    big_exp_to_small_exp.2.1 _ _ _ _ _ (bigClock.big_clocked_to_unclocked_list _ _ _ _ ⟨h,by simp⟩) Iff.rfl
  have underFrame {en s e f inner sf} (push : e_step_reln (en,to_small_st s,smallStep.Exp e,[])
      (en,to_small_st s,smallStep.Exp inner,[f])) (part : E en s inner sf) : E en s e sf :=
    reaches_step push (reaches_context [f] part)
  have afterVal {en s e f inner sm v sf} (push : e_step_reln (en,to_small_st s,smallStep.Exp e,[])
      (en,to_small_st s,smallStep.Exp inner,[f])) (he : bigStep.evaluate True en s inner (sm,Rval v))
      (tail : ∀ en', reaches_store (en',to_small_st sm,smallStep.Val v,[f]) (to_small_st sf)) : E en s e sf := by
    obtain ⟨en',p⟩ := valRun he
    exact reaches_step push (reaches_prefix (e_step_add_ctxt _ _ _ [] _ _ _ [] [f] p) (tail en'))
  suffices pair :
      (∀ en s e r, bigStep.evaluate True en s e r → ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → E en s e sf) ∧
      (∀ en s es r, bigStep.evaluate_list True en s es r → ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → L en s es sf) ∧
      (∀ en s v ps err r, bigStep.evaluate_match True en s v ps err r → ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → M en s v ps sf) by
    refine ⟨?_,?_,?_⟩
    all_goals intros; rename_i eq; obtain ⟨rfl,hc⟩ := eq; have ec := eq_true hc; subst_vars
    · apply pair.1 <;> first | assumption | rfl
    · obtain ⟨l,m,t,sl,vs,eq,run,en',ev,cs,p⟩ := pair.2.1 _ _ _ _ (by assumption) _ rfl
      exact ⟨l,m,t,sl,vs,en',ev,cs,eq,run,p⟩
    · apply pair.2.2 <;> first | assumption | rfl
  refine ⟨?_,?_,?_⟩
  all_goals first
    | apply bigStep.evaluate.rec (motive_1 := fun en s e r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → E en s e sf)
        (motive_2 := fun en s es r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → L en s es sf)
        (motive_3 := fun en s v ps _ r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → M en s v ps sf)
    | apply bigStep.evaluate_list.rec (motive_1 := fun en s e r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → E en s e sf)
        (motive_2 := fun en s es r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → L en s es sf)
        (motive_3 := fun en s v ps _ r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → M en s v ps sf)
    | apply bigStep.evaluate_match.rec (motive_1 := fun en s e r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → E en s e sf)
        (motive_2 := fun en s es r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → L en s es sf)
        (motive_3 := fun en s v ps _ r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → M en s v ps sf)
  all_goals intros; rename_i sf eq; cases eq
  all_goals try (rename_i ih; exact underFrame rfl (ih _ rfl))
  case refine_1.letrec.refl | refine_2.letrec.refl | refine_3.letrec.refl =>
    rename_i hd he ih
    apply reaches_step _ (ih _ rfl)
    simp_all [e_step_reln,e_step,MAP]
  case refine_1.opened.refl | refine_2.opened.refl | refine_3.opened.refl =>
    rename_i hop he ih
    apply reaches_step _ (ih _ rfl)
    simp_all [e_step_reln,e_step]
  case refine_1.headError.refl | refine_2.headError.refl | refine_3.headError.refl =>
    rename_i he ih
    exact ⟨[],_,_,_,[],rfl,.nil,ih _ rfl⟩
  case refine_1.tailError.refl | refine_2.tailError.refl | refine_3.tailError.refl =>
    rename_i he hl _ ih
    obtain ⟨left,mid,right,sl,vs,eq,run,path⟩ := ih _ rfl
    exact ⟨_::left,mid,right,sl,_::vs,by rw [eq]; rfl,.cons (valRun he) run,path⟩
  case refine_1.matched.refl | refine_2.matched.refl | refine_3.matched.refl =>
    rename_i hd hp he ih
    obtain ⟨en',ev,cs,path⟩ := ih _ rfl
    exact .matched hd hp path
  case refine_1.noMatch.refl | refine_2.noMatch.refl | refine_3.noMatch.refl =>
    rename_i hd hp he ih
    exact .noMatch hd hp (ih _ rfl)
  case refine_1.conErr.refl | refine_2.conErr.refl | refine_3.conErr.refl =>
    rename_i hc he ih
    obtain ⟨left,mid,right,sl,vs,eq,run,path⟩ := ih _ rfl
    exact (timeout_operands eq run path).2 _ hc
  case refine_1.appArgErr.refl | refine_2.appArgErr.refl | refine_3.appArgErr.refl =>
    rename_i he ih
    obtain ⟨left,mid,right,sl,vs,eq,run,path⟩ := ih _ rfl
    exact (timeout_operands eq run path).1 _
  case refine_1.appPrimitive.refl | refine_2.appPrimitive.refl | refine_3.appPrimitive.refl =>
    exact False.elim (semanticPrimitivesProps.do_app_not_timeout _ _ _ _ _ ‹_› rfl)
  case refine_1.appTimeout.refl | refine_2.appTimeout.refl | refine_3.appTimeout.refl =>
    rename_i he hop hz eq hc ih
    obtain ⟨ef,ev,cs,p,_⟩ := app_ready _ (listRun he)
    exact ⟨ef,ev,cs,p⟩
  case refine_1.forceTimeout.refl | refine_2.forceTimeout.refl | refine_3.forceTimeout.refl =>
    rename_i he hop th call hc hz ih
    obtain ⟨ef,ev,cs,p,_⟩ := app_ready _ (listRun he)
    exact ⟨ef,ev,cs,p⟩
  case refine_1.appCall.refl | refine_2.appCall.refl | refine_3.appCall.refl =>
    rename_i he hop hz eq hb _ ih
    obtain ⟨ef,ev,cs,p,act⟩ := app_ready _ (listRun he)
    apply reaches_prefix p
    apply reaches_step _ (by simpa only [if_true,to_small_st] using ih _ rfl)
    rw [e_step_reln,act,eq]
    simp only [application,hop,to_small_st]
  case refine_1.forceErr.refl | refine_2.forceErr.refl | refine_3.forceErr.refl =>
    rename_i en op es vs s1 s2 f bodyEnv body sf he eq th call hz hb _ ih
    obtain ⟨ef,ev,cs,p,act⟩ := app_ready _ (listRun he)
    apply reaches_prefix p
    rw [eq] at act
    have shape {xs : List v} {rs f} (ht : dest_thunk xs rs = IsThunk NotEvaluated f) : ∃ b n, xs = [Loc b n] := by
      cases xs with
      | nil => cases ht
      | cons x xs => cases x <;> cases xs <;> first | cases ht | exact ⟨_,_,rfl⟩
    obtain ⟨b,n,hs⟩ := shape th
    simp only [REVERSE] at hs th
    rw [hs] at th act
    simp only [application,to_small_st,th] at act
    apply reaches_step act
    apply reaches_step (q' := (bodyEnv,to_small_st s2,smallStep.Exp body,[(Cforce n,en)]))
    · simp only [e_step_reln,e_step,smallStep.«continue»,application,call,to_small_st]
    apply reaches_context (cs := []) [(Cforce n,en)]
    simpa only [if_true,to_small_st] using ih _ rfl
  case refine_1.logExp.refl | refine_2.logExp.refl | refine_3.logExp.refl =>
    rename_i he step hb _ ih
    refine afterVal (by rfl) he ?_
    intro en'
    apply reaches_step _ (ih _ rfl)
    simp [e_step_reln,e_step,smallStep.«continue»,step]
  case refine_1.ifVal.refl | refine_2.ifVal.refl | refine_3.ifVal.refl =>
    rename_i he step hb _ ih
    refine afterVal (by rfl) he ?_
    intro en'
    apply reaches_step _ (ih _ rfl)
    simp [e_step_reln,e_step,smallStep.«continue»,step]
  case refine_1.letVal.refl | refine_2.letVal.refl | refine_3.letVal.refl =>
    rename_i he hb _ ih
    refine afterVal (by rfl) he ?_
    intro en'
    exact reaches_step (by rfl) (ih _ rfl)
  case refine_1.matVal.refl | refine_2.matVal.refl | refine_3.matVal.refl =>
    rename_i en e ps x s1 s2 he hm hc _ ih
    refine afterVal (by rfl) he ?_
    intro en'
    apply reaches_step _ (match_reaches (ih _ rfl) bind_exn_v en)
    simp only [MAP] at hm
    simp only [e_step_reln,e_step,smallStep.«continue»,to_small_st,hm,if_true]
  case refine_1.handleRaise.refl | refine_2.handleRaise.refl | refine_3.handleRaise.refl =>
    rename_i s1 s2 en e ps x he hm hc _ ih
    obtain ⟨ef,p⟩ := (show small_eval _ _ _ [] (_,Rerr (Rraise _)) from
      big_exp_to_small_exp.1 _ _ _ _ _ (bigClock.big_clocked_to_unclocked _ _ _ _ _ ⟨he,by simp⟩) Iff.rfl)
    apply reaches_step (q' := (en,to_small_st s1,smallStep.Exp e,[(Chandle () ps,en)])) (by rfl)
    apply reaches_prefix (e_step_add_ctxt _ _ _ [] _ _ _ [] [(Chandle () ps,en)] p)
    apply reaches_step (q' := (ef,to_small_st s2,smallStep.Val x,[(Cmat_check () ps x,en)])) (by rfl)
    apply reaches_step _ (match_reaches (ih _ rfl) x en)
    simp only [MAP] at hm
    simp only [e_step_reln,e_step,smallStep.«continue»,to_small_st,hm,if_true]

/- HOL4: ∀env ^s e s'.
    evaluate T env s e (s', Rerr (Rabort Rtimeout_error)) ⇒
    ∃env' ev cs.
      RTC e_step_reln
          (env, to_small_st s,  Exp e, [])
          (env', to_small_st s', ev, cs) -/
theorem big_exp_to_small_exp_timeout {φ : Type} :
    ∀ env s e s', bigStep.evaluate (φ := φ) True env s e (s', Rerr (Rabort Rtimeout_error)) →
      (∃ env' ev cs, RTC (e_step_reln (φ := φ)) (env, to_small_st (φ := φ) s, smallStep.Exp e, []) (env', to_small_st
      (φ := φ) s', ev, cs)) := by
  intro env s e s' h
  exact big_exp_to_small_exp_timeout_lemma.1 _ _ _ _ _ h _ ⟨rfl, trivial⟩

/- HOL4: (∀ck env ^s d r.
     evaluate_dec ck env s d r ⇒ ∀s'. r = (s', Rerr (Rabort Rtimeout_error)) ∧ ck ⇒
     ∃dev dcs.
      RTC (decl_step_reln env)
        (s with clock := s'.clock, Decl d, []) (s', dev, dcs)) ∧
  (∀ck env ^s ds r.
     evaluate_decs ck env s ds r ⇒ ∀s'. r = (s', Rerr (Rabort Rtimeout_error)) ∧ ck ⇒
     ∃left mid right sl envl dev dcs.
       ds = left ++ [mid] ++ right ∧
       small_eval_decs
         env
         (s with clock := s'.clock) left
         (sl with <| clock := s'.clock; |>, Rval envl) ∧
       RTC (decl_step_reln (envl +++ env))
           (sl with <| clock := s'.clock; |>, Decl mid, []) (s', dev, dcs)) -/
theorem big_dec_to_small_dec_timeout_lemma {φ : Type} :
    (∀ ck env s d r, bigStep.evaluate_dec (φ := φ) ck env s d r → (∀ s', r = (s', Rerr (Rabort Rtimeout_error)) ∧
      ck → (∃ dev dcs, RTC (decl_step_reln (φ := φ) env) ({ s with clock := s'.clock }, Decl d, []) (s', dev,
      dcs)))) ∧ (∀ ck env s ds r, bigStep.evaluate_decs (φ := φ) ck env s ds r →
      (∀ s', r = (s', Rerr (Rabort Rtimeout_error)) ∧ ck → (∃ left, ∃ mid, ∃ right, ∃ sl : state φ, ∃ envl,
      ∃ dev, ∃ dcs, ds = (left ++ [mid]) ++ right ∧ small_eval_decs (φ := φ) env { s with clock := s'.clock }
      left ({ sl with clock := s'.clock }, Rval envl) ∧ RTC (decl_step_reln (φ := φ) (extend_dec_env envl env))
      ({ sl with clock := s'.clock }, Decl mid, []) (s', dev, dcs)))) := by
  let A := fun env (s : state φ) d (sf : state φ) => ∃ dev cs,
    RTC (decl_step_reln env) ({s with clock := sf.clock},Decl d,[]) (sf,dev,cs)
  let B := fun env (s : state φ) ds (sf : state φ) => ∃ left mid right, ∃ sl : state φ, ∃ le,
    ds = (left ++ [mid]) ++ right ∧ small_eval_decs env {s with clock := sf.clock} left ({sl with clock := sf.clock},Rval le) ∧
    A (extend_dec_env le env) sl mid sf
  have smList {en s ds sf v} (h : bigStep.evaluate_decs (φ := φ) True en s ds (sf,Rval v)) (clk) :=
    big_dec_to_small_dec.2 _ _ _ _ _ (bigClock.evaluate_decs_clocked_to_unclocked.2 _ _ _ _ _ ⟨h,by simp⟩ clk) id
  have smDec {en s d sf v} (h : bigStep.evaluate_dec (φ := φ) True en s d (sf,Rval v)) (clk) :=
    big_dec_to_small_dec.1 _ _ _ _ _ (bigClock.evaluate_decs_clocked_to_unclocked.1 _ _ _ _ _ ⟨h,by simp⟩ clk) id
  have lift {base en s d sf} (cs : List decl_ctxt_frame) (h : A en s d sf) (eq : collapse_env base cs = en) :
      ∃ dev ds, RTC (decl_step_reln base) ({s with clock := sf.clock},Decl d,cs) (sf,dev,ds) := by
    rcases h with ⟨dev,ds,path⟩
    subst en
    exact ⟨_,_,RTC_decl_step_reln_ctxt_weaken base cs _ _ _ _ _ _ path⟩
  suffices pair :
      (∀ en (s : state φ) d r, bigStep.evaluate_dec True en s d r → ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → A en s d sf) ∧
      (∀ en (s : state φ) ds r, bigStep.evaluate_decs True en s ds r → ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → B en s ds sf) by
    constructor
    all_goals rintro ck en s obj r he sf ⟨hr,hc⟩; have ec := eq_true hc; subst ck
    · exact pair.1 _ _ _ _ he _ hr
    · obtain ⟨l,m,t,sl,envl,eq,run,dev,cs,path⟩ := pair.2 _ _ _ _ he _ hr
      exact ⟨l,m,t,sl,envl,dev,cs,eq,run,path⟩
  constructor
  all_goals first
    | apply bigStep.evaluate_dec.rec (motive_1 := fun en s d r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → A en s d sf)
        (motive_2 := fun en s ds r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → B en s ds sf)
    | apply bigStep.evaluate_decs.rec (motive_1 := fun en s d r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → A en s d sf)
        (motive_2 := fun en s ds r _ => ∀ sf, r = (sf,Rerr (Rabort Rtimeout_error)) → B en s ds sf)
  all_goals try (intros; rename_i eq; cases eq; done)
  case left.letErr | right.letErr =>
    rintro en p e err s sf loc he hp hc _ eq
    cases eq
    obtain ⟨en',ev,cs,path⟩ := big_exp_to_small_exp_timeout _ _ _ _ he
    have q := e_step_reln_decl_step_reln _ _ _ _ _ _ _ _ en {s with clock := sf.clock} loc p [] path
    obtain ⟨ht,hx,hs,ho⟩ := bigStepProps.evaluate_no_new_types_exns.1 _ _ _ _ _ he
    have restore : {s with clock := sf.clock,refs := sf.refs,ffi := sf.ffi,ptr_eq_oracle := sf.ptr_eq_oracle} = sf := by
      cases s; cases sf; simp only at ht hx hs ho; subst_vars; rfl
    refine ⟨ExpVal en' ev cs loc p,[],.step _ ({s with clock := sf.clock},ExpVal en (smallStep.Exp e) [] loc p,[]) _ ?_ ?_⟩
    · simp [decl_step_reln,decl_step,collapse_env,hp,hc]
    · simpa only [to_small_st,restore] using q
  case left.headError | right.headError =>
    rintro s sf en d ds err _ ih _ eq
    cases eq
    exact ⟨[],d,ds,s,empty_dec_env,rfl,.nil,by simpa only [extend_dec_env_empty_dec_env.2] using ih sf rfl⟩
  case left.cons | right.cons =>
    intro s sl sf en d ds le r he ht ih ib final eq
    rcases r with v | err <;> simp only [combine_dec_result,Prod.mk.injEq,reduceCtorEq,and_false] at eq
    rcases eq with ⟨rfl,k⟩
    obtain ⟨left,mid,right,sm,v,eq,run,path⟩ := ib sf (by rw [k])
    refine ⟨d::left,mid,right,sm,extend_dec_env v le,by rw [eq]; rfl,
      small_eval_decs.cons (smDec he _) run,?_⟩
    simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using path
  case left.modErr | right.modErr =>
    rintro s sf en ds mn err _ ih _ eq
    cases eq
    obtain ⟨left,d,right,sl,le,rfl,run,path⟩ := ih sf rfl
    have p := decl_step_to_Dmod left d right _ _ _ _ empty_dec_env empty_dec_env en mn
      ⟨run,by simp only [extend_dec_env_empty_dec_env.2]⟩
    simp only [extend_dec_env_empty_dec_env.1] at p
    obtain ⟨dev,cs,q⟩ := lift [Cdmod mn le right] path (base := en) rfl
    exact ⟨_,_,.step _ _ _ rfl (Aux.M3PartC.rtc_join p q)⟩
  case left.localErr | right.localErr =>
    rintro s sf en ds gs err _ ih _ eq
    cases eq
    obtain ⟨left,d,right,sl,le,rfl,run,path⟩ := ih sf rfl
    have p := decl_step_to_Dlocal_local left d right _ _ _ _ empty_dec_env empty_dec_env en gs
      ⟨run,by simp only [extend_dec_env_empty_dec_env.2]⟩
    simp only [extend_dec_env_empty_dec_env.1] at p
    obtain ⟨dev,cs,q⟩ := lift [CdlocalL le right gs] path (base := en) rfl
    exact ⟨_,_,.step _ _ _ rfl (Aux.M3PartC.rtc_join p q)⟩
  case left.localVal | right.localVal =>
    rintro s sl en ds gs le r he _ _ ih sf eq
    obtain ⟨left,d,right,sm,v,rfl,run,path⟩ := ih sf eq
    have p := small_eval_decs_Rval_Dlocal_lemma_1 en _ _ _ _ empty_dec_env empty_dec_env en ((left ++ [d]) ++ right)
      ⟨smList he sf.clock,by simp only [extend_dec_env_empty_dec_env.2]⟩
    have q := decl_step_to_Dlocal_global left d right _ _ _ _ empty_dec_env empty_dec_env le en
      ⟨run,by simp only [extend_dec_env_empty_dec_env.2]⟩
    simp only [extend_dec_env_empty_dec_env.1] at p q
    obtain ⟨dev,cs,k⟩ := lift [CdlocalG le v right] path (base := en) (by simp [collapse_env,semanticPrimitivesProps.extend_dec_env_assoc])
    exact ⟨_,_,.step _ _ _ rfl (Aux.M3PartC.rtc_join p (Aux.M3PartC.rtc_join q k))⟩

/- HOL4: ∀env ^s d s'.
    evaluate_dec T env s d (s', Rerr (Rabort Rtimeout_error)) ⇒
    ∃dev dcs.
      RTC (decl_step_reln env)
        (s with clock := s'.clock, Decl d, []) (s', dev, dcs) -/
theorem big_dec_to_small_dec_timeout {φ : Type} :
    ∀ env s d s', bigStep.evaluate_dec (φ := φ) True env s d (s', Rerr (Rabort Rtimeout_error)) →
      (∃ dev dcs, RTC (decl_step_reln (φ := φ) env) ({ s with clock := s'.clock }, Decl d, []) (s', dev, dcs)) := by
  intro env s d s' h
  exact big_dec_to_small_dec_timeout_lemma.1 _ _ _ _ _ h _ ⟨rfl, trivial⟩

/- HOL4: ∀env ^s ds s'.
    evaluate_decs T env s ds (s', Rerr (Rabort Rtimeout_error)) ⇒
    ∃dev dcs.
      RTC (decl_step_reln env)
        (s with clock := s'.clock, Decl (Dlocal [] ds), []) (s', dev, dcs) -/
theorem big_decs_to_small_decs_timeout {φ : Type} :
    ∀ env s ds s', bigStep.evaluate_decs (φ := φ) True env s ds (s', Rerr (Rabort Rtimeout_error)) →
      (∃ dev dcs, RTC (decl_step_reln (φ := φ) env) ({ s with clock := s'.clock }, Decl (Dlocal [] ds), [])
      (s', dev, dcs)) := by
  intro env s ds sf h
  apply big_dec_to_small_dec_timeout
  apply bigStep.evaluate_dec.localVal .nil
  change bigStep.evaluate_decs True (extend_dec_env empty_dec_env env) s ds _
  rwa [extend_dec_env_empty_dec_env.2]

/- HOL4: combine_dec_result env (Rval env') = Rval (env' +++ env) ∧
  combine_dec_result env (Rerr e) = Rerr e -/
theorem combine_dec_result_alt {β α : Type} :
    ∀ env env' (e : error_result β), (combine_dec_result (α := α)) env (Rval env') = Rval (extend_dec_env env'
      env) ∧ combine_dec_result env (Rerr e) = Rerr e := by
  intros; exact ⟨rfl,rfl⟩

/- HOL4: evaluate_state ck (env,s,Exp e,[]) r ⇔
  ∃clk. evaluate ck env (s with clock := clk) e r -/
theorem evaluate_state_no_ctxt_alt {φ : Type} :
    ∀ ck env s e r, evaluate_state (φ := φ) ck (env, s, smallStep.Exp e, []) r ↔
      (∃ clk, bigStep.evaluate (φ := φ) ck env { s with clock := clk } e r) := by
  rintro ck env s e ⟨st,res⟩
  constructor
  · intro h
    cases h with
    | expression he hc => cases hc; exact ⟨_,he⟩
  · rintro ⟨clk,h⟩; exact .expression h .nil

/- HOL4: evaluate_state ck (env,s,Val e,[]) r ⇔
  ∃clk. r = (s with clock := clk, Rval e) -/
theorem evaluate_state_val_no_ctxt_alt {φ : Type} :
    ∀ ck env s e r, evaluate_state (φ := φ) ck (env, s, smallStep.Val e, []) r ↔
      (∃ clk, r = ({ s with clock := clk }, Rval e)) := by
  intro ck env s e r
  constructor
  · intro h
    cases h with
    | value hc => cases hc; exact ⟨_,rfl⟩
  · rintro ⟨clk,rfl⟩
    exact .value .nil

/- HOL4: evaluate_dec_ctxts ck benv s dcs (Rerr err) r ⇔ r = (s, Rerr err) -/
theorem evaluate_dec_ctxts_Rerr {φ : Type} :
    ∀ ck benv s dcs err r, evaluate_dec_ctxts (φ := φ) ck benv s dcs (Rerr err) r ↔
      r = (s, Rerr err) := by
  intro ck env s cs err r
  constructor
  · intro h; cases h <;> rfl
  · rintro rfl; exact .error

/- HOL4: combine_dec_result empty_dec_env r = r ∧
  (combine_dec_result env r = Rerr err ⇔ r = Rerr err) ∧
  (Rerr err = combine_dec_result env r ⇔ r = Rerr err) ∧
  (combine_dec_result env (Rerr err) = Rerr err) -/
theorem combine_dec_result_simps {α : Type} :
    ∀ r env (err : error_result α), combine_dec_result empty_dec_env r = r ∧ (combine_dec_result env r = Rerr err ↔
      r = Rerr err) ∧ (Rerr err = combine_dec_result env r ↔ r = Rerr err) ∧
      combine_dec_result env (Rerr err) = Rerr err := by
  intro r env err
  cases r with
  | Rval v =>
    simp [combine_dec_result]
    exact extend_dec_env_empty_dec_env.1 v
  | Rerr e => simp [combine_dec_result, eq_comm]

/- HOL4: decl_step benv (st, dev, dcs) = Dstep (st', dev', dcs') ∧
  evaluate_dec_state ck benv (st', dev', dcs') res
  ⇒ evaluate_dec_state ck benv (st, dev, dcs) res -/
theorem one_step_backward_dec {φ : Type} :
    ∀ benv st dev dcs st' dev' dcs' ck res, decl_step (φ := φ) benv (st, dev, dcs) = Dstep (st', dev', dcs') ∧
      evaluate_dec_state (φ := φ) ck benv (st', dev', dcs') res → evaluate_dec_state (φ := φ) ck benv (st,
      dev, dcs) res := by
  rintro base st dev cs sf dv ds ck res ⟨step,after⟩
  have empty (r : result (sem_env v) v) : combine_dec_result empty_dec_env r = r :=
    (combine_dec_result_simps r empty_dec_env (Rabort Rtype_error)).1
  have combine (a b : sem_env v) (r : result (sem_env v) v) :
      combine_dec_result a (combine_dec_result b r) = combine_dec_result (extend_dec_env b a) r := by
    cases r with
    | Rerr => rfl
    | Rval c =>
      change Rval (extend_dec_env (extend_dec_env c b) a) = Rval (extend_dec_env c (extend_dec_env b a))
      rw [semanticPrimitivesProps.extend_dec_env_assoc]
  have idLeft (a : sem_env v) : extend_dec_env ⟨«namespace».nsEmpty,«namespace».nsEmpty⟩ a = a :=
    extend_dec_env_empty_dec_env.2 a
  have nilResult (a : sem_env v) : combine_dec_result a (Rval (β := v) ⟨«namespace».nsEmpty,«namespace».nsEmpty⟩) = Rval a :=
    congrArg Rval (idLeft a)
  cases dev with
  | ExpVal en ev ec loc p =>
    simp only [decl_step] at step
    split at step
    · split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      cases after with
      | env hc => exact .matchVal (.value .nil) ‹_› ‹_› hc
    · contradiction
    · split at step <;> try contradiction
      rename_i en' rs ff po ev' ec' he
      cases step
      have back {r} (h : evaluate_state ck (en',{st with refs := rs,ffi := ff,ptr_eq_oracle := po},ev',ec') r) :
          evaluate_state ck (en,st,ev,ec) r :=
        one_step_backward en st ev ec en' ev' ec' ck r _ _ _ _ _ _ ⟨he,h⟩
      cases after with
      | expError he => exact .expError (back he)
      | matchBad he hm => exact .matchBad (back he) hm
      | matchFail he hp hm => exact .matchFail (back he) hp hm
      | matchVal he hp hm hc => exact .matchVal (back he) hp hm hc
  | Decl d =>
    cases d <;> simp only [decl_step] at step
    all_goals repeat' split at step
    all_goals try contradiction
    all_goals cases step
    case Dlet.isTrue.refl =>
      rename_i good
      cases after with
      | expError he =>
        obtain ⟨clk,he⟩ := (evaluate_state_no_ctxt_alt ..).1 he
        exact .decl (.letErr he good.1 good.2) .error
      | matchBad he hm =>
        obtain ⟨clk,he⟩ := (evaluate_state_no_ctxt_alt ..).1 he
        exact .decl (.letTypeError he good.1 good.2 (hm good.1)) .error
      | matchFail he hp hm =>
        obtain ⟨clk,he⟩ := (evaluate_state_no_ctxt_alt ..).1 he
        exact .decl (.letNoMatch he hp good.2 hm) .error
      | matchVal he hp hm hc =>
        obtain ⟨clk,he⟩ := (evaluate_state_no_ctxt_alt ..).1 he
        exact .decl (.letVal he hp good.2 hm) hc
    all_goals cases after <;> rename_i hc
    all_goals first
      | exact .decl (.letrec (by exact And.left ‹_ ∧ _›) (by exact And.right ‹_ ∧ _›)) hc
      | exact .decl (.typeDecl ‹_›) hc
      | exact .decl .typeAbbrev hc
      | exact .decl .exn hc
      | exact .decl (.envDecl ‹_›) hc
      | exact .decl (.opened ‹_›) hc
      | skip
    all_goals cases hc <;> rename_i hf ht
    all_goals cases hf
    all_goals simp only [extend_dec_env_empty_dec_env.2,extend_dec_env_empty_dec_env.1,empty] at *
    all_goals first
      | exact .decl (.localErr ‹_›) ht
      | exact .decl (.localVal ‹_› ‹_›) ht
      | (rename_i r he; cases r <;> first | exact .decl (.modVal he) ht | exact .decl (.modErr he) ht)
  | Env en =>
    cases cs with
    | nil => cases step
    | cons frame cs =>
      cases frame with
      | Cdmod mn b todo =>
        cases todo with
        | nil =>
          cases step
          cases after with
          | env hc =>
            apply evaluate_dec_state.env
            apply evaluate_dec_ctxts.cons (.moduleFrame .nil)
            simpa only [nilResult,lift_dec_result] using hc
        | cons d todo =>
          cases step
          cases after with
          | decl hd hc =>
            apply evaluate_dec_state.env
            cases hc with
            | error => exact .cons (.moduleFrame (.headError hd)) .error
            | cons hf ht =>
              cases hf with
              | moduleFrame he =>
                apply evaluate_dec_ctxts.cons (.moduleFrame (.cons hd (by simpa only [collapse_env,semanticPrimitivesProps.extend_dec_env_assoc] using he)))
                simpa only [combine] using ht
      | CdlocalG l b todo =>
        cases todo with
        | nil =>
          cases step
          cases after with
          | env hc =>
            apply evaluate_dec_state.env
            apply evaluate_dec_ctxts.cons (.localRight .nil)
            simpa only [nilResult] using hc
        | cons d todo =>
          cases step
          cases after with
          | decl hd hc =>
            apply evaluate_dec_state.env
            cases hc with
            | error => exact .cons (.localRight (.headError hd)) .error
            | cons hf ht =>
              cases hf with
              | localRight he =>
                apply evaluate_dec_ctxts.cons (.localRight (.cons hd (by simpa only [collapse_env,semanticPrimitivesProps.extend_dec_env_assoc] using he)))
                simpa only [combine] using ht
      | CdlocalL b todo gs =>
        cases todo with
        | nil =>
          cases step
          cases after with
          | env hc =>
            cases hc with
            | cons hf ht =>
              cases hf with
              | localRight he =>
                simp only [extend_dec_env_empty_dec_env.2,empty] at he ht
                exact .env (.cons (.localLeft .nil (by simpa only [idLeft] using he)) ht)
        | cons d todo =>
          cases step
          cases after with
          | decl hd hc =>
            apply evaluate_dec_state.env
            cases hc with
            | error => exact .cons (.localError (.headError hd)) .error
            | cons hf ht =>
              cases hf with
              | localError he => exact .cons (.localError (.cons (r := Rerr _) hd (by simpa only [collapse_env,semanticPrimitivesProps.extend_dec_env_assoc] using he))) ht
              | localLeft hl hg =>
                apply evaluate_dec_ctxts.cons _ ht
                apply evaluate_dec_ctxt.localLeft (.cons (r := Rval _) hd (by simpa only [collapse_env,semanticPrimitivesProps.extend_dec_env_assoc] using hl))
                simpa only [semanticPrimitivesProps.extend_dec_env_assoc] using hg

/- HOL4: ∀env st dev dcs st' dev' dcs' ck.
    RTC (decl_step_reln env) (st,dev,dcs) (st',dev',dcs') ⇒
    evaluate_dec_state ck env (st',dev',dcs') r
    ⇒ evaluate_dec_state ck env (st,dev,dcs) r -/
theorem small_dec_to_big_dec {φ : Type} :
    ∀ r, ∀ env st dev dcs st' dev' dcs' ck, RTC (decl_step_reln (φ := φ) env) (st, dev, dcs) (st', dev', dcs') →
      evaluate_dec_state (φ := φ) ck env (st', dev', dcs') r → evaluate_dec_state (φ := φ) ck env (st, dev,
      dcs) r := by
  intro r env
  have aux (ck : Prop) {a b : small_decl_state φ} (path : RTC (decl_step_reln env) a b)
      (h : evaluate_dec_state ck env b r) : evaluate_dec_state ck env a r := by
    induction path with
    | refl => exact h
    | step a b c hab tail ih =>
      rcases a with ⟨s,d,cs⟩
      rcases b with ⟨s',d',cs'⟩
      exact one_step_backward_dec _ _ _ _ _ _ _ _ _ ⟨hab,ih h⟩
  intros; apply aux <;> assumption

/- HOL4: evaluate_dec_state ck env (st, Decl d, []) r ⇔
  ∃clk. evaluate_dec ck env (st with clock := clk) d r -/
theorem evaluate_dec_state_no_ctxt {φ : Type} :
    ∀ ck env st d r, evaluate_dec_state (φ := φ) ck env (st, Decl d, []) r ↔ (∃ clk, bigStep.evaluate_dec (φ :=
      φ) ck env { st with clock := clk } d r) := by
  rintro ck env st d ⟨s,r⟩
  constructor
  · intro h
    cases h with
    | decl hd hc => cases hc <;> exact ⟨_,hd⟩
  · rintro ⟨clk,h⟩
    exact .decl h .nil

/- HOL4: ∀pes env s v err. ∃r. evaluate_match T env s v pes err r -/
theorem evaluate_match_T_total {φ : Type} :
    ∀ pes env s v err, ∃ r, bigStep.evaluate_match (φ := φ) True env s v pes err r := by
  intro pes env s v err
  exact ⟨_,interp.run_eval_spec.2.2 env v pes err s⟩

/- HOL4: ∀env s c v. ∃r. evaluate_ctxt T env s c v r -/
theorem evaluate_ctxt_T_total {φ : Type} :
    ∀ env s c v, ∃ r, evaluate_ctxt (φ := φ) True env s c v r := by
  set_option maxHeartbeats 1500000 in
  intro env st frame v
  cases frame with
  | Craise => exact ⟨_,.raise⟩
  | Chandle => exact ⟨_,.handle⟩
  | Ctannot => exact ⟨_,.tannot⟩
  | Clannot => exact ⟨_,.lannot⟩
  | Cassert _ sa =>
    by_cases hc : check_shape env.c sa v
    · exact ⟨_,.assertVal hc⟩
    · exact ⟨_,.assertBad hc⟩
  | Clet n _ e =>
    obtain ⟨_,_,h⟩ := bigClock.big_clocked_total st {env with v := «namespace».nsOptBind n v env.v} e
    exact ⟨_,.letValue h⟩
  | Cmat _ ps err =>
    obtain ⟨_,h⟩ := evaluate_match_T_total ps env st v err
    exact ⟨_,.mat h⟩
  | Cmat_check _ ps err =>
    by_cases hc : can_pmatch_all env.c st.refs (MAP Prod.fst ps) v
    · obtain ⟨_,h⟩ := evaluate_match_T_total ps env st v err
      exact ⟨_,.matChecked h hc⟩
    · exact ⟨_,.matBad hc⟩
  | Clog op _ e =>
    cases h : do_log op v e with
    | none => exact ⟨_,.logBad h⟩
    | some r =>
      cases r with
      | Val _ => exact ⟨_,.logVal h⟩
      | Exp e => obtain ⟨_,_,he⟩ := bigClock.big_clocked_total st env e; exact ⟨_,.logExp h he⟩
  | Cif _ a b =>
    cases h : do_if v a b with
    | none => exact ⟨_,.ifBad h⟩
    | some e => obtain ⟨_,_,he⟩ := bigClock.big_clocked_total st env e; exact ⟨_,.ifVal h he⟩
  | Cforce loc =>
    cases h : dest_thunk [v] st.refs with
    | BadRef => exact ⟨_,.forceStoreBad (a := Evaluated) (b := v) (.inl h)⟩
    | IsThunk a b => exact ⟨_,.forceStoreBad (.inr (.inl h))⟩
    | NotThunk =>
      cases k : store_assign loc (Thunk Evaluated v) st.refs with
      | none => exact ⟨_,.forceStoreBad (a := Evaluated) (b := v) (.inr (.inr ⟨h,k⟩))⟩
      | some _ => exact ⟨_,.forceStoreValue h k⟩
  | Ccon cn vs _ es =>
    by_cases hc : do_con_check env.c cn (LENGTH vs + LENGTH es + 1)
    · obtain ⟨⟨_,vals | err⟩,he⟩ := bigClock.big_clocked_list_total es env st
      · obtain ⟨_,hb⟩ := semanticPrimitivesProps.do_con_check_build_conv _ _ (REVERSE vals ++ [v] ++ vs) _ hc
        exact ⟨_,.conVal hc hb he⟩
      · exact ⟨_,.conErr hc he⟩
    · exact ⟨_,.conBad hc⟩
  | Capp op vs _ es =>
    obtain ⟨⟨sf,vals | err⟩,he⟩ := bigClock.big_clocked_list_total es env st
    · let args := REVERSE vals ++ [v] ++ vs
      by_cases ho : op = Opapp
      · cases h : do_opapp args with
        | none => exact ⟨_,.appBadCall he h ho⟩
        | some pair =>
          rcases pair with ⟨en,e⟩
          by_cases hz : sf.clock = 0
          · exact ⟨_,.appTimeout he h hz ho⟩
          · obtain ⟨_,_,hr⟩ := bigClock.big_clocked_total {sf with clock := sf.clock-1} en e
            exact ⟨_,.appCall he h (fun _ => hz) ho (by simpa using hr)⟩
      by_cases hf : op = ThunkOp ForceThunk
      · cases h : dest_thunk args sf.refs with
        | BadRef => exact ⟨_,.forceBad (f := v) hf he (.inl h)⟩
        | NotThunk => exact ⟨_,.forceBad (f := v) hf he (.inr (.inl h))⟩
        | IsThunk a f =>
          cases a with
          | Evaluated => exact ⟨_,.forceEvaluated hf he h⟩
          | NotEvaluated =>
            cases k : do_opapp [f,Conv none []] with
            | none => exact ⟨_,.forceBad hf he (.inr (.inr ⟨h,k⟩))⟩
            | some pair =>
              rcases pair with ⟨en,e⟩
              by_cases hz : sf.clock = 0
              · exact ⟨_,.forceTimeout hf he h k hz⟩
              · obtain ⟨sf',val | err,hr⟩ := bigClock.big_clocked_total (if True then {sf with clock := sf.clock-1} else sf) en e
                · cases hu : update_thunk args sf'.refs [val] with
                  | none => exact ⟨_,.forceBadUpdate hf he h k (fun _ => hz) (by simpa using hr) hu⟩
                  | some _ => exact ⟨_,.forceValue hf he h k (fun _ => hz) (by simpa using hr) hu⟩
                · exact ⟨_,.forceErr hf he h k (fun _ => hz) (by simpa using hr)⟩
      by_cases hp : op = PtrEq
      · by_cases h : LENGTH args = 2
        · obtain ⟨a,b,hab⟩ : ∃ a b, args = [a,b] := by
            generalize eq : args = xs at h ⊢
            cases xs with | nil => cases h | cons a xs =>
              cases xs with | nil => cases h | cons b xs => cases xs <;> simp_all [LENGTH]
          cases k : do_eq a b with
          | Eq_val _ => exact ⟨_,.ptrEq hp he hab k⟩
          | Eq_type_error => exact ⟨_,.ptrEqBad hp he hab k⟩
        · exact ⟨_,.ptrEqArity hp he h⟩
      cases h : do_app (sf.refs,sf.ffi) op args with
      | none => exact ⟨_,.appFailure ⟨ho,hf,hp⟩ he h⟩
      | some pair =>
        obtain ⟨⟨rs,ff⟩,r⟩ := pair
        have hEval : op ≠ Eval := by rintro rfl; change none = some _ at h; cases h
        exact ⟨_,.appPrimitive ⟨ho,hf,hp,hEval⟩ he h⟩
    · exact ⟨_,.appArgErr he⟩

/- HOL4: ∀cs s res. ∃r.  evaluate_ctxts T s cs res r -/
theorem evaluate_ctxts_T_total {φ : Type} :
    ∀ cs s res, ∃ r, evaluate_ctxts (φ := φ) True s cs res r := by
  intro cs
  induction cs with
  | nil => intro s res; exact ⟨_,.nil⟩
  | cons f cs ih =>
    rintro s (v | err)
    · rcases f with ⟨c,env⟩
      obtain ⟨⟨st,r⟩,h⟩ := evaluate_ctxt_T_total env s c v
      obtain ⟨out,k⟩ := ih st r
      exact ⟨out,.value h k⟩
    · rcases f with ⟨c,env⟩
      by_cases hp : (∀ pes, c ≠ Chandle () pes) ∨ ∀ v, err ≠ Rraise v
      · obtain ⟨out,h⟩ := ih s (Rerr err)
        exact ⟨out,.propagate h hp⟩
      · simp only [not_or, Classical.not_forall, Classical.not_not] at hp
        obtain ⟨⟨pes,rfl⟩,⟨v,rfl⟩⟩ := hp
        by_cases hm : can_pmatch_all env.c s.refs (MAP Prod.fst pes) v
        · obtain ⟨⟨st,r⟩,h⟩ := evaluate_match_T_total pes env s v v
          obtain ⟨out,k⟩ := ih st r
          exact ⟨out,.handler h hm k⟩
        · obtain ⟨out,k⟩ := ih s (Rerr (Rabort Rtype_error))
          exact ⟨out,.handlerBad hm k⟩

/- HOL4: ∀env s ev cs. ∃r. evaluate_state T (env,s,ev,cs) r -/
theorem evaluate_state_T_total {φ : Type} :
    ∀ env s ev cs, ∃ r, evaluate_state (φ := φ) True (env, s, ev, cs) r := by
  intro env s ev cs
  cases ev with
  | Exp e =>
    obtain ⟨st,r,h⟩ := bigClock.big_clocked_total s env e
    obtain ⟨out,k⟩ := evaluate_ctxts_T_total cs st r
    exact ⟨out,.expression (clk := s.clock) h k⟩
  | Val v =>
    obtain ⟨out,k⟩ := evaluate_ctxts_T_total cs s (Rval v)
    exact ⟨out,.value (clk := s.clock) k⟩
  | Exn v =>
    obtain ⟨out,k⟩ := evaluate_ctxts_T_total cs s (Rerr (Rraise v))
    exact ⟨out,.exception (clk := s.clock) k⟩

/- HOL4: ∀env st dc env'. ∃r. evaluate_dec_ctxt T env st dc env' r -/
theorem evaluate_dec_ctxt_T_total {φ : Type} :
    ∀ env st dc env', ∃ r, evaluate_dec_ctxt (φ := φ) True env st dc env' r := by
  intro env s dc v
  cases dc with
  | Cdmod mn base ds =>
    obtain ⟨⟨st,r⟩,h⟩ := bigClock.big_clocked_decs_total ds (v +++ base +++ env) s
    exact ⟨_,.moduleFrame h⟩
  | CdlocalL base ls gs =>
    obtain ⟨⟨st,r⟩,h⟩ := bigClock.big_clocked_decs_total ls (v +++ base +++ env) s
    cases r with
    | Rerr e => exact ⟨_,.localError h⟩
    | Rval localEnv =>
      obtain ⟨⟨st',r⟩,k⟩ := bigClock.big_clocked_decs_total gs (localEnv +++ v +++ base +++ env) st
      exact ⟨_,.localLeft h k⟩
  | CdlocalG base g ds =>
    obtain ⟨⟨st,r⟩,h⟩ := bigClock.big_clocked_decs_total ds (v +++ g +++ base +++ env) s
    exact ⟨_,.localRight h⟩

/- HOL4: ∀dcs env st res. ∃r. evaluate_dec_ctxts T env st dcs res r -/
theorem evaluate_dec_ctxts_T_total {φ : Type} :
    ∀ dcs env st res, ∃ r, evaluate_dec_ctxts (φ := φ) True env st dcs res r := by
  intro cs
  induction cs with
  | nil => intro env s r; exact ⟨_,.nil⟩
  | cons c cs ih =>
    intro env st res
    cases res with
    | Rerr e => exact ⟨_,.error⟩
    | Rval v =>
      obtain ⟨⟨s,r⟩,h⟩ := evaluate_dec_ctxt_T_total (collapse_env env cs) st c v
      obtain ⟨out,k⟩ := ih env s r
      exact ⟨out,.cons h k⟩

/- HOL4: ∀env s. ∃r. evaluate_dec_state T env s r -/
theorem evaluate_dec_state_T_total {φ : Type} :
    ∀ env s, ∃ r, evaluate_dec_state (φ := φ) True env s r := by
  rintro env ⟨st,dev,cs⟩
  cases dev with
  | Env v =>
    obtain ⟨r,h⟩ := evaluate_dec_ctxts_T_total cs env st (Rval v)
    exact ⟨r,.env (clk := st.clock) h⟩
  | Decl d =>
    obtain ⟨⟨s,r⟩,h⟩ := bigClock.big_clocked_dec_total (collapse_env env cs) st d
    obtain ⟨out,k⟩ := evaluate_dec_ctxts_T_total cs env s r
    exact ⟨out,.decl (clk := st.clock) h k⟩
  | ExpVal en ev ctx loc pat =>
    obtain ⟨⟨s,r⟩,h⟩ := evaluate_state_T_total en st ev ctx
    cases r with
    | Rerr e => exact ⟨_,.expError h⟩
    | Rval v =>
      by_cases hd : ALL_DISTINCT (pat_bindings pat)
      · cases he : pmatch (collapse_env env cs).c s.refs pat v [] with
        | Match_type_error => exact ⟨_,.matchBad h (fun _ => he)⟩
        | No_match => exact ⟨_,.matchFail h hd he⟩
        | Match bs =>
          obtain ⟨out,k⟩ := evaluate_dec_ctxts_T_total cs env s (Rval ⟨«namespace».alist_to_ns bs,«namespace».nsEmpty⟩)
          exact ⟨out,.matchVal h hd he k⟩
      · exact ⟨_,.matchBad h (fun hc => (hd hc).elim)⟩

/- HOL4: ∀ck env ^s c v r.
    evaluate_ctxt ck env s c v r ⇒
    io_events_mono s.ffi (FST r).ffi -/
theorem evaluate_ctxt_io_events_mono {φ : Type} :
    ∀ ck env s c v r, evaluate_ctxt (φ := φ) ck env s c v r → evaluateProps.io_events_mono s.ffi (Prod.fst r).ffi := by
  intro ck env s c v r h
  have clockFF (ck : Prop) (z : state φ) : (if ck then {z with clock := z.clock - 1} else z).ffi = z.ffi := by split <;> rfl
  cases h
  all_goals try exact evaluateProps.io_events_mono_refl _
  all_goals try (rename_i he; exact bigStepProps.big_evaluate_io_events_mono.1 _ _ _ _ _ he)
  all_goals try (rename_i he; exact bigStepProps.big_evaluate_io_events_mono.2.2 _ _ _ _ _ _ _ he)
  all_goals try (have hl := bigStepProps.big_evaluate_io_events_mono.2.1 _ _ _ _ _ (by assumption); exact hl)
  all_goals have hl := bigStepProps.big_evaluate_io_events_mono.2.1 _ _ _ _ _ (by assumption)
  all_goals apply evaluateProps.io_events_mono_trans _ _ _ ⟨hl,?_⟩
  all_goals first
    | (have he := bigStepProps.big_evaluate_io_events_mono.1 _ _ _ _ _ (by assumption); simpa only [clockFF] using he)
    | exact evaluateProps.do_app_io_events_mono _ _ _ _ _ _ _ (by assumption)

/- HOL4: ∀ck ^s cs v r.
    evaluate_ctxts ck s cs v r ⇒
    io_events_mono (s.ffi) (FST r).ffi -/
theorem evaluate_ctxts_io_events_mono {φ : Type} :
    ∀ ck s cs v r, evaluate_ctxts (φ := φ) ck s cs v r → evaluateProps.io_events_mono s.ffi (Prod.fst r).ffi := by
  intro ck s cs v r h
  induction h with
  | nil => exact evaluateProps.io_events_mono_refl _
  | value he _ ih => exact evaluateProps.io_events_mono_trans _ _ _ ⟨evaluate_ctxt_io_events_mono _ _ _ _ _ _ he,ih⟩
  | propagate _ _ ih => exact ih
  | handlerBad _ _ ih => exact ih
  | handler he _ _ ih => exact evaluateProps.io_events_mono_trans _ _ _ ⟨bigStepProps.big_evaluate_io_events_mono.2.2 _ _ _ _ _ _ _ he,ih⟩

/- HOL4: ∀ck env st ev cs r.
    evaluate_state ck (env, st, ev, cs) r ⇒
    io_events_mono (st.ffi) (FST r).ffi -/
theorem evaluate_state_io_events_mono {φ : Type} :
    ∀ ck env st ev cs r, evaluate_state (φ := φ) ck (env, st, ev, cs) r → evaluateProps.io_events_mono st.ffi (Prod.fst
      r).ffi := by
  intro ck env s ev cs r h
  cases h with
  | expression he hc =>
    have x := bigStepProps.big_evaluate_io_events_mono.1 _ _ _ _ _ he
    have y := evaluate_ctxts_io_events_mono _ _ _ _ _ hc
    exact evaluateProps.io_events_mono_trans _ _ _ ⟨x,y⟩
  | value hc => have x := evaluate_ctxts_io_events_mono _ _ _ _ _ hc; exact x
  | _ hc => have x := evaluate_ctxts_io_events_mono _ _ _ _ _ hc; exact x

/- HOL4: ∀ck env ^s c v r.
    evaluate_dec_ctxt ck env s c v r ⇒
    io_events_mono s.ffi (FST r).ffi -/
theorem evaluate_dec_ctxt_io_events_mono {φ : Type} :
    ∀ ck env s c v r, evaluate_dec_ctxt (φ := φ) ck env s c v r → evaluateProps.io_events_mono s.ffi (Prod.fst
      r).ffi := by
  intro ck env s c v r h
  cases h with
  | moduleFrame k => have h := bigStepProps.evaluate_dec_io_events_mono.2 _ _ _ _ _ k; exact h
  | localError k => have h := bigStepProps.evaluate_dec_io_events_mono.2 _ _ _ _ _ k; exact h
  | localRight k => have h := bigStepProps.evaluate_dec_io_events_mono.2 _ _ _ _ _ k; exact h
  | localLeft k j =>
    have h := bigStepProps.evaluate_dec_io_events_mono.2 _ _ _ _ _ k
    have g := bigStepProps.evaluate_dec_io_events_mono.2 _ _ _ _ _ j
    exact evaluateProps.io_events_mono_trans _ _ _ ⟨h,g⟩

/- HOL4: ∀ck env ^s cs v r.
    evaluate_dec_ctxts ck env s cs v r ⇒
    io_events_mono s.ffi (FST r).ffi -/
theorem evaluate_dec_ctxts_io_events_mono {φ : Type} :
    ∀ ck env s cs v r, evaluate_dec_ctxts (φ := φ) ck env s cs v r → evaluateProps.io_events_mono s.ffi (Prod.fst
      r).ffi := by
  intro ck env s cs res r h
  induction h with
  | nil => exact evaluateProps.io_events_mono_refl _
  | error => exact evaluateProps.io_events_mono_refl _
  | cons h k ih => exact evaluateProps.io_events_mono_trans _ _ _ ⟨evaluate_dec_ctxt_io_events_mono _ _ _ _ _ _ h,ih⟩

/- HOL4: ∀ck env s r.
    evaluate_dec_state ck env s r ⇒
    io_events_mono (FST s).ffi (FST r).ffi -/
theorem evaluate_dec_state_io_events_mono {φ : Type} :
    ∀ ck env s r, evaluate_dec_state (φ := φ) ck env s r → evaluateProps.io_events_mono (Prod.fst s).ffi (Prod.fst
      r).ffi := by
  intro ck env s r h
  cases h with
  | env hc => have x := evaluate_dec_ctxts_io_events_mono _ _ _ _ _ _ hc; exact x
  | decl hd hc =>
    have x := bigStepProps.evaluate_dec_io_events_mono.1 _ _ _ _ _ hd
    have y := evaluate_dec_ctxts_io_events_mono _ _ _ _ _ _ hc
    exact evaluateProps.io_events_mono_trans _ _ _ ⟨x,y⟩
  | expError he => exact evaluate_state_io_events_mono _ _ _ _ _ _ he
  | matchBad he _ => exact evaluate_state_io_events_mono _ _ _ _ _ _ he
  | matchFail he _ _ => exact evaluate_state_io_events_mono _ _ _ _ _ _ he
  | matchVal he _ _ hc => exact evaluateProps.io_events_mono_trans _ _ _ ⟨evaluate_state_io_events_mono _ _ _ _ _ _ he, evaluate_dec_ctxts_io_events_mono _ _ _ _ _ _ hc⟩

/- HOL4: st.eval_state = NONE ⇒
  lprefix_chain
    { fromList s.ffi.io_events |
        ∃k r. evaluate_decs T env (st with clock := k) prog (^s,r) } -/
theorem lprefix_chain_evaluate_decs {φ : Type} :
    ∀ (st : state φ) env prog, st.eval_state = none → lprefix_chain (fun trace => ∃ s, trace = HOL.llist.fromList
      s.ffi.io_events ∧ (∃ k r, bigStep.evaluate_decs (φ := φ) True env { st with clock := k } prog (s, r))) := by
  rintro st env ds hn _ _ ⟨s,rfl,k,r,he⟩ ⟨s',rfl,k',r',he'⟩
  have h := (funBigStepEquiv.functional_evaluate_decs {st with clock := k} _ _ _ _ hn).2 he
  have h' := (funBigStepEquiv.functional_evaluate_decs {st with clock := k'} _ _ _ _ hn).2 he'
  rcases Nat.le_total k k' with le | le
  · have mono := evaluateProps.evaluate_decs_ffi_mono_clock k k' st env ds le
    rw [h,h'] at mono
    exact .inl (Aux.M3PartC.list_prefix_lazy mono.1)
  · have mono := evaluateProps.evaluate_decs_ffi_mono_clock k' k st env ds le
    rw [h',h] at mono
    exact .inr (Aux.M3PartC.list_prefix_lazy mono.1)

/- HOL4: st.eval_state = NONE ∧ decs_diverges env st prog ⇒
  lprefix_lub
    { fromList s.ffi.io_events |
        ∃k r. evaluate_decs T env (st with clock := k) prog (s,r) } =
  lprefix_lub
    { fromList (FST s).ffi.io_events |
        (decl_step_reln env)꙳ (st, Decl (Dlocal [] prog), []) s } -/
theorem lprefix_lub_big_small {φ : Type} :
    ∀ (st : state φ) env prog, st.eval_state = none ∧ decs_diverges (φ := φ) env st prog →
      lprefix_lub (fun trace => ∃ s, trace = HOL.llist.fromList s.ffi.io_events ∧
      (∃ k r, bigStep.evaluate_decs (φ := φ) True env { st with clock := k } prog (s, r))) = lprefix_lub (fun
      trace => ∃ s, trace = HOL.llist.fromList (Prod.fst s).ffi.io_events ∧
      RTC (decl_step_reln (φ := φ) env) (st, Decl (Dlocal [] prog), []) s) := by
  rintro st env prog ⟨_,div⟩
  let big := fun t => ∃ s : state φ, t = llist.fromList s.ffi.io_events ∧
    ∃ k r, bigStep.evaluate_decs True env {st with clock := k} prog (s,r)
  let small := fun t => ∃ q : small_decl_state φ, t = llist.fromList q.1.ffi.io_events ∧
    RTC (decl_step_reln env) (st,Decl (Dlocal [] prog),[]) q
  have bounds (u) : (∀ t, big t → LPREFIX t u) ↔ (∀ t, small t → LPREFIX t u) := by
    constructor
    · rintro hb _ ⟨⟨s,d,cs⟩,rfl,path⟩
      obtain ⟨⟨sf,r⟩,he⟩ := evaluate_dec_state_T_total env (s,d,cs)
      have initial := small_dec_to_big_dec _ _ _ _ _ _ _ _ _ path he
      obtain ⟨k,hk⟩ := (evaluate_dec_state_no_ctxt ..).1 initial
      have progEval : bigStep.evaluate_decs True env {st with clock := k} prog (sf,r) := by
        cases hk with
        | localVal hl hr =>
          cases hl
          change bigStep.evaluate_decs True (extend_dec_env empty_dec_env env) _ _ _ at hr
          rwa [extend_dec_env_empty_dec_env.2] at hr
        | localErr hl => cases hl
      exact Aux.M3PartC.finite_prefix_bound (evaluate_dec_state_io_events_mono _ _ _ _ he).1
        (hb _ ⟨sf,rfl,k,r,progEval⟩)
    · rintro hs _ ⟨s,rfl,k,r,he⟩
      obtain ⟨sf,ht⟩ := (decs_diverges_big_clocked env st prog).1 div k
      have eq := determ.decs_determ.2 _ _ _ _ _ he _ ht
      cases eq
      obtain ⟨d,cs,path⟩ := big_decs_to_small_decs_timeout _ _ _ _ ht
      have path' := RTC_decl_step_reln_ignore_clock _ st.clock _ _ _ _ _ _ path
      exact hs _ ⟨({s with clock := st.clock},d,cs),rfl,path'⟩
  change lprefix_lub big = lprefix_lub small
  funext u
  apply propext
  exact ⟨fun h => ⟨(bounds u).1 h.1, fun v hv => h.2 v ((bounds v).2 hv)⟩,
    fun h => ⟨(bounds u).2 h.1, fun v hv => h.2 v ((bounds v).1 hv)⟩⟩

end bigSmallEquiv
