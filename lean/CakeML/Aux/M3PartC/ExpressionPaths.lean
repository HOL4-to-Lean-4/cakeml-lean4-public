import CakeML.Aux.M3PartC.TimeoutPaths

namespace Aux.M3PartC
open HOL ast semanticPrimitives smallStep smallStepProps Classical

def finishes {φ : Type} (q : small_state φ) (r : small_store φ × result v v) :=
  alt_small_eval q.1 q.2.1 q.2.2.1 q.2.2.2 r

theorem finishes_exp {φ : Type} {en e cs} {s : small_store φ} {r} :
    finishes (en,s,smallStep.Exp e,cs) r ↔ small_eval en s e cs r := by
  rcases r with ⟨s',v | (x | a)⟩ <;> rfl

theorem finishes_prefix {φ : Type} {q q' : small_state φ} {r} (p : RTC e_step_reln q q')
    (h : finishes q' r) : finishes q r := by
  rcases r with ⟨sf,v | (x | a)⟩
  · obtain ⟨en,k⟩ := h; exact ⟨en,rtc_join p k⟩
  · obtain ⟨en,k⟩ := h; exact ⟨en,rtc_join p k⟩
  · obtain ⟨en,ev,cs,k,ha⟩ := h; exact ⟨en,ev,cs,rtc_join p k,ha⟩

theorem finishes_step {φ : Type} {q q' : small_state φ} {r} (h : e_step_reln q q') (k : finishes q' r) :
    finishes q r := finishes_prefix (.step _ _ _ h (.refl _)) k

theorem finishes_abort {φ : Type} {q : small_state φ} {a} (h : e_step q = Eabort a) :
    finishes q (q.2.1,Rerr (Rabort a)) := ⟨_,_,_,.refl _,h⟩

theorem completed_operands_error {φ : Type} {s sf : small_store φ} {en es err}
    (h : small_eval_list en s es.reverse (sf,Rerr err)) :
    (∀ op, finishes (en,s,smallStep.Exp (App op es),[]) (sf,Rerr err)) ∧
    (∀ cn, do_con_check en.c cn es.length → finishes (en,s,smallStep.Exp (Con cn es),[]) (sf,Rerr err)) := by
  have run {ls} (eq : es.reverse = ls) (f : List v → List exp → ctxt_frame) (outer : exp)
      (first : ∀ e tail, ls = e::tail → e_step_reln (en,s,smallStep.Exp outer,[]) (en,s,smallStep.Exp e,[(f [] tail,en)]))
      (next : ∀ (st : small_store φ) en' v vs e tail, vs.length + 2 + tail.length = es.length →
        e_step_reln (en',st,smallStep.Val v,[(f vs (e::tail),en)]) (en,st,smallStep.Exp e,[(f (v::vs) tail,en)]))
      (skip : ∀ vs tail ps, f vs tail ≠ Chandle () ps) : finishes (en,s,smallStep.Exp outer,[]) (sf,Rerr err) := by
    rw [eq] at h
    cases h with
    | @headError e sm er si tail he =>
      apply finishes_step (first _ _ rfl)
      apply finishes_exp.2
      apply small_eval_err_add_ctxt_226 _ _ _ [] _ [(f [] tail,en)] _ _ he
      simp [EVERY,skip]
    | @tailError si e sm x tail sf er he ht =>
      obtain ⟨ef,p⟩ := he
      have len := congrArg List.length eq
      simp only [List.length_reverse,List.length_cons] at len
      have k := eval_operands en f es.length next skip ht ef x [] (by simp; omega)
      exact finishes_step (first _ _ rfl) (finishes_prefix (e_step_add_ctxt _ _ _ [] _ _ _ [] [(f [] tail,en)] p) k)
  constructor
  · intro op
    exact run rfl (fun vs es => Capp op vs () es) _ (by rintro e tail he; simp [e_step_reln,e_step,he,push]) (by intros; rfl) (by intros; simp)
  · intro cn hc
    refine run rfl (fun vs es => Ccon cn vs () es) (Con cn es) ?_ ?_ ?_
    · rintro e tail he; simp [e_step_reln,e_step,he,hc,push]
    · intro st en' v vs e es' len
      have check : do_con_check en.c cn (vs.length + 1 + 1 + es'.length) := by rwa [show vs.length + 1 + 1 + es'.length = es.length by omega]
      simp [e_step_reln,e_step,smallStep.«continue»,check,push]
    · intros; simp

theorem constructor_operands {φ : Type} {s sf : small_store φ} {en es vs cn x}
    (hc : do_con_check en.c cn es.length) (build : build_conv en.c cn vs.reverse = some x)
    (run : small_eval_list en s es.reverse (sf,Rval vs)) : finishes (en,s,smallStep.Exp (Con cn es),[]) (sf,Rval x) := by
  generalize hk : es.reverse = ls at run
  cases run with
  | nil =>
    change build_conv en.c cn [] = some x at build
    exact ⟨en,.step _ _ _ (by simp [e_step_reln,e_step,hc,hk,build,smallStep.«return»]) (.refl _)⟩
  | @cons si e sm y tail sf ys he ht =>
    obtain ⟨en',p⟩ := he
    have len := small_eval_list_length _ _ _ _ ht _ _ rfl
    have k := small_eval_list_step _ _ _ _ ht e y ys cn [] en' s sf x
      ⟨by have z := congrArg List.length hk; simp [LENGTH] at z len ⊢; rwa [show 1 + ys.length = es.length by omega],
       by simpa [REVERSE] using build,rfl,p⟩
    exact ⟨_,.step _ _ _ (by simp [e_step_reln,e_step,hk,hc,push]) k⟩

end Aux.M3PartC
