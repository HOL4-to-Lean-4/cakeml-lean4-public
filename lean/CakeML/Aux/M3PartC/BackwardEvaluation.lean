import CakeML.Semantics.AltSemantics.Proofs.BigSmallInvariants
import CakeML.Semantics.AltSemantics.Proofs.SmallStepProps
import CakeML.Semantics.AltSemantics.Proofs.BigStepProps

namespace Aux.M3PartC
open HOL ast semanticPrimitives smallStep smallStepProps bigStep bigSmallInvariants Classical

def step_predecessor {φ : Type} (s : state φ) (ck : Prop) (bv : state φ × result v v) (p : Prop) :
    e_step_result φ → Prop
  | Estep (en,st,ev,cs) => evaluate_state ck (en,{s with refs := st.1,ffi := st.2.1,ptr_eq_oracle := st.2.2},ev,cs) bv → p
  | _ => True

theorem expression_predecessor {φ : Type} (en : sem_env v) (s : state φ) (cs : List ctxt) (ck : Prop) (bv)
    (app : ∀ op es, step_predecessor s ck bv (evaluate_state ck (en,s,smallStep.Exp (App op es),cs) bv)
      (e_step (en,(s.refs,s.ffi,s.ptr_eq_oracle),smallStep.Exp (App op es),cs))) (e : exp) :
    step_predecessor s ck bv (evaluate_state ck (en,s,smallStep.Exp e,cs) bv)
      (e_step (en,(s.refs,s.ffi,s.ptr_eq_oracle),smallStep.Exp e,cs)) := by
  have handled {st sm : state φ} {e ps er} (he : evaluate ck en st e (sm,Rerr er))
      (guard : (∀ ps', Chandle () ps ≠ Chandle () ps') ∨ ∀ x, er ≠ Rraise x) :
      evaluate ck en st (Handle e ps) (sm,Rerr er) := by
    cases er with
    | Rabort a => exact .handleAbort he
    | Rraise x => rcases guard with k | k; exact (k ps rfl).elim; exact (k x rfl).elim
  cases e
  case App => apply app
  all_goals simp only [e_step]
  case Con cn es =>
    split <;> try trivial
    rename_i check
    split
    · rename_i hr
      have eq := List.reverse_eq_nil_iff.mp hr
      subst es
      split <;> try trivial
      rename_i hbuild
      intro h
      cases h with
      | value rest => exact .expression (.conVal (vs := []) check hbuild .nil) rest
    · rename_i hd tail hr
      intro h
      cases h with
      | @expression _ _ clk _ _ res _ sm he hc =>
        cases hc with
        | value hf rest =>
          cases hf with
          | conVal guard build hl =>
            apply evaluate_state.expression (clk := clk) _ rest
            apply evaluate.conVal check _ (by simpa only [REVERSE,hr] using evaluate_list.cons he hl)
            simpa [REVERSE] using build
          | conBad bad =>
            have len := congrArg List.length hr
            simp [LENGTH] at bad len
            exact (bad (by simpa [len] using check)).elim
          | conErr _ ht =>
            apply evaluate_state.expression (clk := clk) _ rest
            apply evaluate.conErr check
            simpa only [REVERSE,hr] using evaluate_list.tailError he ht
        | propagate rest guard =>
          apply evaluate_state.expression (clk := clk) _ rest
          apply evaluate.conErr check
          simpa only [REVERSE,hr] using evaluate_list.headError (es := tail) he
  case Lit => intro h; cases h with | value k => exact .expression .lit k
  case Fun => intro h; cases h with | value k => exact .expression .fn k
  case Ident =>
    split <;> try trivial
    rename_i hlook
    intro h; cases h with | value k => exact .expression (.varFound hlook) k
  case Letrec =>
    split <;> try trivial
    rename_i hd
    intro h; cases h with | expression he k => exact .expression (.letrec hd he) k
  case Open =>
    split <;> try trivial
    rename_i ho
    intro h; cases h with | expression he k => exact .expression (.opened ho he) k
  all_goals
    intro h
    cases h with
    | @expression _ _ clk _ _ res _ sm he hc =>
      cases hc
      case' value hf rest =>
        cases hf <;> apply evaluate_state.expression (clk := clk) _ rest
      all_goals try (apply evaluate_state.expression (clk := clk) _ (by assumption))
      all_goals first
        | (apply evaluate.raiseVal <;> assumption)
        | (apply evaluate.raiseErr <;> assumption)
        | (apply evaluate.handleVal <;> assumption)
        | (apply evaluate.handleRaise <;> assumption)
        | (apply evaluate.handleBadMatch <;> assumption)
        | (apply evaluate.logExp <;> assumption)
        | (apply evaluate.logVal <;> assumption)
        | (apply evaluate.logBad <;> assumption)
        | (apply evaluate.logErr <;> assumption)
        | (apply evaluate.ifVal <;> assumption)
        | (apply evaluate.ifBad <;> assumption)
        | (apply evaluate.ifErr <;> assumption)
        | (apply evaluate.matVal <;> assumption)
        | (apply evaluate.matBad <;> assumption)
        | (apply evaluate.matErr <;> assumption)
        | (apply evaluate.letVal <;> assumption)
        | (apply evaluate.letErr <;> assumption)
        | (apply evaluate.tannot <;> assumption)
        | (apply evaluate.lannot <;> assumption)
        | (apply evaluate.assertVal <;> assumption)
        | (apply evaluate.assertBad <;> assumption)
        | (apply evaluate.assertErr <;> assumption)
        | (apply handled <;> assumption)

theorem exception_predecessor {φ : Type} (en : sem_env v) (s : state φ) (x : v) (cs : List ctxt) (ck : Prop) (bv) :
    step_predecessor s ck bv (evaluate_state ck (en,s,Exn x,cs) bv)
      (e_step (en,(s.refs,s.ffi,s.ptr_eq_oracle),Exn x,cs)) := by
  cases cs with
  | nil => trivial
  | cons frame cs =>
    rcases frame with ⟨f,base⟩
    cases f
    case Chandle =>
      intro h
      cases h with
      | value stack =>
        cases stack with
        | value m rest =>
          cases m with
          | matBad bad => exact .exception (.handlerBad bad rest)
          | matChecked hm guard => exact .exception (.handler hm guard rest)
    all_goals intro h; cases h with | exception rest => exact .exception (.propagate rest (.inl (by intros; simp)))

theorem value_predecessor {φ : Type} (en : sem_env v) (s : state φ) (x : v) (cs : List ctxt) (ck : Prop) (bv)
    (app : ∀ op vs tail base rest, step_predecessor s ck bv (evaluate_state ck (en,s,smallStep.Val x,(Capp op vs () tail,base)::rest) bv)
      (smallStep.«continue» (s.refs,s.ffi,s.ptr_eq_oracle) x ((Capp op vs () tail,base)::rest))) :
    step_predecessor s ck bv (evaluate_state ck (en,s,smallStep.Val x,cs) bv)
      (e_step (en,(s.refs,s.ffi,s.ptr_eq_oracle),smallStep.Val x,cs)) := by
  cases cs with
  | nil => trivial
  | cons frame rest =>
    rcases frame with ⟨f,base⟩
    cases f
    case Capp => apply app
    all_goals simp only [e_step,smallStep.«continue»]
    case Ccon cn vs hole es =>
      cases es with
      | nil =>
        simp only [smallStep.«continue»]
        split <;> try trivial
        rename_i hc
        split <;> try trivial
        rename_i hb
        intro h; cases h with | value k => exact .value (.value (.conVal (vs' := []) hc hb .nil) k)
      | cons e es =>
        simp only [smallStep.«continue»]
        split <;> try trivial
        rename_i hc
        have count : do_con_check base.c cn (LENGTH vs + LENGTH (e::es) + 1) := by
          simpa only [LENGTH,List.length_cons,show vs.length + (es.length + 1) + 1 = vs.length + 1 + 1 + es.length by omega] using hc
        intro h
        cases h with
        | @expression _ _ clk _ _ res _ sm he k =>
          cases k with
          | propagate hr _ => exact .value (.value (.conErr count (.headError he)) hr)
          | value hf hr =>
            cases hf with
            | conVal guard hb hl =>
              apply evaluate_state.value (clk := clk) (.value (.conVal count _ (.cons he hl)) hr)
              simpa [REVERSE,List.append_assoc] using hb
            | conBad bad =>
              apply False.elim (bad _)
              simpa [LENGTH,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc
            | conErr _ hl => exact .value (.value (.conErr count (.tailError he hl)) hr)
    case Cmat hole ps err =>
      cases ps with
      | nil =>
        intro h; cases h with | exception k => exact .value (.value (.mat .nil) k)
      | cons pe ps =>
        rcases pe with ⟨p,e⟩
        simp only [smallStep.«continue»]
        split <;> try trivial
        rename_i hd
        split <;> try trivial
        · rename_i hm
          intro h
          cases h with
          | @value _ _ clk _ _ _ k =>
            cases k with
            | value hf hr => cases hf with | mat ht => exact .value (clk := clk) (.value (.mat (.noMatch hd hm ht)) hr)
        · rename_i hm
          intro h
          cases h with | @expression _ _ clk _ _ _ _ _ he k => exact .value (clk := clk) (.value (.mat (.matched hd hm he)) k)
    case Cmat_check =>
      split <;> try trivial
      rename_i hpos
      intro h
      cases h with
      | value k =>
        cases k with
        | value hf hr => cases hf with | mat hm => exact .value (.value (.matChecked hm hpos) hr)
    all_goals repeat' split
    all_goals try trivial
    all_goals intro h; cases h
    all_goals first
      | (rename_i clk res st he k; apply evaluate_state.value (clk := clk) (.value _ k))
      | (rename_i clk k; apply evaluate_state.value (clk := clk) (.value _ k))
    all_goals first
      | (apply evaluate_ctxt.raise <;> assumption)
      | (apply evaluate_ctxt.handle <;> assumption)
      | (apply evaluate_ctxt.tannot <;> assumption)
      | (apply evaluate_ctxt.lannot <;> assumption)
      | (apply evaluate_ctxt.assertVal <;> assumption)
      | (apply evaluate_ctxt.letValue <;> assumption)
      | (apply evaluate_ctxt.ifVal <;> assumption)
      | (apply evaluate_ctxt.logVal <;> assumption)
      | (apply evaluate_ctxt.logExp <;> assumption)
      | (apply evaluate_ctxt.forceStoreValue <;> assumption)

theorem cons_application_predecessor {φ : Type} (en base : sem_env v) (s : state φ) (x : v) (cs : List ctxt) (ck : Prop) (bv)
    (op : ast.op) (vs : List v) (e : exp) (es : List exp) :
    step_predecessor s ck bv (evaluate_state ck (en,s,smallStep.Val x,(Capp op vs () (e::es),base)::cs) bv)
      (smallStep.«continue» (s.refs,s.ffi,s.ptr_eq_oracle) x ((Capp op vs () (e::es),base)::cs)) := by
  intro h
  cases h with
  | @expression _ _ clk _ _ res _ sm he hc =>
    cases hc with
    | propagate hr _ => exact .value (.value (.appArgErr (.headError he)) hr)
    | value hf hr =>
      apply evaluate_state.value (clk := clk) (.value _ hr)
      cases hf
      all_goals first
        | (apply evaluate_ctxt.appArgErr <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.appCall <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.appTimeout <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.appBadCall <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.appPrimitive <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.forceBad <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.forceEvaluated <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.forceTimeout <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.forceErr <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.forceBadUpdate <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.forceValue <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.ptrEq <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.ptrEqBad <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.ptrEqArity <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))
        | (apply evaluate_ctxt.appFailure <;> first | assumption | exact evaluate_list.cons he ‹_› | exact evaluate_list.tailError he ‹_› | (simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at *; assumption))

theorem empty_application_predecessor {φ : Type} (en : sem_env v) (s : state φ) (cs : List ctxt) (ck : Prop) (bv) (op : ast.op) :
    step_predecessor s ck bv (evaluate_state ck (en,s,smallStep.Exp (App op []),cs) bv)
      (application op en (s.refs,s.ffi,s.ptr_eq_oracle) [] cs) := by
  rw [application_thm]
  by_cases h1 : op = Opapp
  · rw [if_pos h1]; trivial
  rw [if_neg h1]
  by_cases h2 : op = ThunkOp ForceThunk
  · rw [if_pos h2]; trivial
  rw [if_neg h2]
  by_cases h3 : op = PtrEq
  · rw [if_pos h3]; trivial
  rw [if_neg h3]
  cases ha : do_app (s.refs,s.ffi) op [] with
  | none => trivial
  | some r =>
    have h4 : op ≠ Eval := by intro eq; subst op; cases ha
    rcases r with ⟨⟨rs,ff⟩,x | (x | a)⟩
    · intro h; cases h with | value k => rename_i clk; exact .expression (clk := clk) (.appPrimitive .nil ha h1 h2 h3 h4) k
    · intro h; cases h with | exception k => rename_i clk; exact .expression (clk := clk) (.appPrimitive .nil ha h1 h2 h3 h4) k
    · trivial


theorem restore_force_call {φ : Type} {ck : Prop} {en : sem_env v} {st : state φ} {n f cs bv}
    (th : dest_thunk [Loc False n] st.refs = IsThunk NotEvaluated f)
    (k : evaluate_ctxts ck st ((Capp Opapp [Conv none []] () [],en)::(Cforce n,en)::cs) (Rval f) bv) :
    evaluate_ctxts ck st ((Capp (ThunkOp ForceThunk) [] () [],en)::cs) (Rval (Loc False n)) bv := by
  cases k with
  | value hf hr =>
    cases hf <;> cases ‹evaluate_list _ _ _ [] _›
    all_goals simp only [REVERSE,List.reverse_nil,List.nil_append,List.singleton_append] at *
    all_goals try contradiction
    all_goals try (rename_i guard; exact (guard.1 rfl).elim)
    case appCall.nil =>
      rename_i clk body call _
      cases hr with
      | propagate rest _ =>
        exact .value (.forceErr rfl .nil th call clk body) rest
      | value update rest =>
        cases update with
        | forceStoreValue hd put =>
          exact .value (.forceValue rfl .nil th call clk body (by simp [update_thunk,hd,put])) rest
        | forceStoreBad bad =>
          apply evaluate_ctxts.value (.forceBadUpdate rfl .nil th call clk body _) rest
          rcases bad with hd | hd | ⟨hd,put⟩ <;> simp [update_thunk,hd, *]
    case appTimeout.nil =>
      rename_i clk call _
      cases hr with
      | propagate rest _ => exact .value (.forceTimeout rfl .nil th call clk) rest
    case appBadCall.nil =>
      rename_i call _
      cases hr with
      | propagate rest _ => exact .value (.forceBad rfl .nil (.inr (.inr ⟨th,call⟩))) rest
    all_goals simp_all

theorem ready_application_predecessor {φ : Type} (en base : sem_env v) (s : state φ) (x : v) (cs : List ctxt) (ck : Prop)
    (bv) (op : ast.op) (vs : List v) :
    step_predecessor s ck bv (evaluate_state ck (en,s,smallStep.Val x,(Capp op vs () [],base)::cs) bv)
      (application op base (s.refs,s.ffi,s.ptr_eq_oracle) (x::vs) cs) := by
  rw [application_thm]
  by_cases h1 : op = Opapp
  · rw [if_pos h1]
    split <;> try trivial
    rename_i hcall
    intro h
    cases h with
    | @expression _ _ clk _ _ _ _ _ he k =>
      apply evaluate_state.value (clk := if ck then clk+1 else clk) (.value (.appCall .nil hcall _ h1 _) k)
      · intro hc; simp [hc]
      · by_cases hc : ck <;> simpa [hc] using he
  rw [if_neg h1]
  by_cases h2 : op = ThunkOp ForceThunk
  · subst op
    rw [if_pos rfl]
    cases x <;> try trivial
    rename_i b n
    cases vs <;> try trivial
    dsimp only
    cases ht : dest_thunk [Loc b n] s.refs with
    | BadRef => trivial
    | NotThunk => trivial
    | IsThunk mode f =>
      cases mode with
      | Evaluated =>
        intro h
        cases h with | @value _ _ clk _ _ _ k => exact .value (clk := clk) (.value (.forceEvaluated rfl .nil ht) k)
      | NotEvaluated =>
        have hn : ¬ b := by
          intro hb
          simp only [dest_thunk] at ht
          split at ht <;> simp_all
        rw [propext (iff_false_intro hn)] at ht ⊢
        intro h
        cases h with
        | @value _ _ clk _ _ _ k => exact .value (clk := clk) (restore_force_call ht k)
  rw [if_neg h2]
  by_cases h3 : op = PtrEq
  · rw [if_pos h3]
    cases vs with
    | nil => trivial
    | cons y ys =>
      cases ys <;> try trivial
      dsimp only
      cases hd : do_eq x y <;> try trivial
      intro h
      cases h with | @value _ _ clk _ _ _ k => exact .value (clk := clk) (.value (.ptrEq h3 .nil rfl hd) k)
  rw [if_neg h3]
  cases ha : do_app (s.refs,s.ffi) op (x::vs) with
  | none => trivial
  | some r =>
    have h4 : op ≠ Eval := by intro eq; subst op; cases ha
    rcases r with ⟨⟨rs,ff⟩,v | (v | a)⟩
    · intro h; cases h with | @value _ _ clk _ _ _ k => exact .value (clk := clk) (.value (.appPrimitive ⟨h1,h2,h3,h4⟩ .nil ha) k)
    · intro h; cases h with | @exception _ _ clk _ _ _ k => exact .value (clk := clk) (.value (.appPrimitive ⟨h1,h2,h3,h4⟩ .nil ha) k)
    · trivial


end Aux.M3PartC
