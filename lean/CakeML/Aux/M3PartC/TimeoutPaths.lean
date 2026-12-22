import CakeML.Semantics.AltSemantics.Proofs.SmallStepProps

namespace Aux.M3PartC
open HOL ast semanticPrimitives smallStep smallStepProps Classical

def reaches_store {φ : Type} (q : small_state φ) (s : small_store φ) : Prop :=
  ∃ en ev cs, RTC e_step_reln q (en,s,ev,cs)

theorem reaches_prefix {φ : Type} {q q' : small_state φ} {s} (p : RTC e_step_reln q q') (h : reaches_store q' s) :
    reaches_store q s := by
  obtain ⟨en,ev,cs,tail⟩ := h
  exact ⟨_,_,_,rtc_join p tail⟩

theorem reaches_step {φ : Type} {q q' : small_state φ} {s} (step : e_step_reln q q') (h : reaches_store q' s) :
    reaches_store q s := reaches_prefix (.step _ _ _ step (.refl _)) h

theorem reaches_context {φ : Type} {en s ev cs} {sf : small_store φ} (tail : List ctxt)
    (h : reaches_store (en,s,ev,cs) sf) : reaches_store (en,s,ev,cs ++ tail) sf := by
  obtain ⟨en',ev',cs',path⟩ := h
  exact ⟨_,_,_,e_step_add_ctxt _ _ _ _ _ _ _ _ tail path⟩

theorem app_ready {φ : Type} (op : ast.op) {en es} {s sf : small_store φ} {vs}
    (run : small_eval_list en s es.reverse (sf,Rval vs)) :
    ∃ en' ev cs, RTC e_step_reln (en,s,smallStep.Exp (App op es),[]) (en',sf,ev,cs) ∧
      e_step (en',sf,ev,cs) = application op en sf vs.reverse [] := by
  generalize hk : es.reverse = ls at run
  cases run with
  | nil =>
    exact ⟨_,_,_,.refl _,by simp [e_step,hk]⟩
  | @cons si e sm x rest final vals head tail =>
    obtain ⟨en',path⟩ := head
    let f := fun vs es => Capp op vs () es
    have start := e_step_add_ctxt _ _ _ [] _ _ _ [] [(f [] rest,en)] path
    obtain ⟨env'',y,ys,hy,finish⟩ := eval_operands en f _ (by intros; rfl) (by intros; simp [f]) tail en' x [] rfl
    refine ⟨_,_,_,.step _ _ _ (by simp [e_step_reln,e_step,hk,push,f]) (rtc_join start finish),?_⟩
    simp [e_step,smallStep.«continue»,f,hy]

theorem timeout_operands {φ : Type} {en es left mid right} {s sm sf : small_store φ} {vals}
    (eq : es.reverse = (left ++ [mid]) ++ right)
    (run : small_eval_list en s left (sm,Rval vals)) (part : reaches_store (en,sm,smallStep.Exp mid,[]) sf) :
    (∀ op, reaches_store (en,s,smallStep.Exp (App op es),[]) sf) ∧
    (∀ cn, do_con_check en.c cn es.length → reaches_store (en,s,smallStep.Exp (Con cn es),[]) sf) := by
  cases left with
  | nil =>
    cases run
    simp only [List.nil_append,List.singleton_append] at eq
    constructor
    · intro op
      exact reaches_step (by simp [e_step_reln,e_step,eq,push]) (reaches_context [(Capp op [] () right,en)] part)
    · intro cn hc
      exact reaches_step (by simp [e_step_reln,e_step,eq,push,hc]) (reaches_context [(Ccon cn [] () right,en)] part)
  | cons e left =>
    simp only [List.cons_append] at eq
    constructor
    · intro op
      have p := e_step_to_App_mid left mid right en s e sm vals op [] run
      apply reaches_step (q' := (en,s,smallStep.Exp e,[(Capp op [] () ((left ++ [mid]) ++ right),en)])) (by simp [e_step_reln,e_step,eq,push])
      exact reaches_prefix p (reaches_context _ part)
    · intro cn hc
      have len := congrArg List.length eq
      simp only [List.length_reverse,List.length_cons,List.length_append,List.length_nil] at len
      have p := e_step_to_Con left mid right en s e sm vals cn [] ⟨run,by
        change do_con_check _ _ (left.length + right.length + 0 + 2)
        rwa [show left.length + right.length + 0 + 2 = es.length by omega]⟩
      apply reaches_step (q' := (en,s,smallStep.Exp e,[(Ccon cn [] () ((left ++ [mid]) ++ right),en)])) (by simp [e_step_reln,e_step,eq,push,hc])
      exact reaches_prefix p (reaches_context _ part)

theorem match_reaches {φ : Type} {en s v ps} {sf : small_store φ} (h : e_step_to_match en s v ps sf) (err en') :
    reaches_store (en',s,smallStep.Val v,[(Cmat () ps err,en)]) sf := by
  induction h generalizing en' with
  | matched hd hp he =>
    exact ⟨_,_,_,.step _ _ _ (by simp [e_step_reln,e_step,smallStep.«continue»,hd,hp]) he⟩
  | noMatch hd hp _ ih =>
    exact reaches_step (by simp [e_step_reln,e_step,smallStep.«continue»,hd,hp]) (ih en)

end Aux.M3PartC
