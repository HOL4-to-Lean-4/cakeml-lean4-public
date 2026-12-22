import CakeML.Translator.MlTranslator
import CakeML.Basis.ListProg
import CakeML.Aux.M6PartC.Calls

noncomputable section
open Classical
namespace Aux.M6PartC
open HOL mlstring ast «namespace» semanticPrimitives evaluate set_sep cfHeapsBase cfApp cf cfNormalise
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem appNil {φ : Type} {p : ffi_proj φ} {H : hprop} {e : sem_env v}
    {f x : v} {u a b : mlstring} {t : exp}
    (op : do_opapp [f,x] = some (e, Mat (Var (Short u))
      [(Pcon (some (Short (mlit "[]"))) [],Con none []),
       (Pcon (some (Short (mlit "::"))) [Pvar a,Pvar b],t)]))
    (hv : lookup e.v (Short u) = some (Conv (some (TypeStamp (mlit "[]") 1 0)) []))
    (hn : lookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : lookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1)) :
    app p f [x] H (POSTv fun y => STAR (set_sep.cond (ml_translator.UNIT_TYPE () y)) H) := by
  rw [app,app_basic_iff_htriple_valid _ _ _ _ _ _ _ op]
  intro s i k sp hi
  refine ⟨.Val (Conv none []),i,EMPTY,_,Aux.M5PartD.splitEmpty sp,
    ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hi⟩,0,{s with clock := 0},?_,rfl,rfl,rfl⟩
  have hvar := exp2v_evaluate (Var (Short u)) e {s with clock := 0} _ ((lookup_eq _ _).trans hv)
  unfold evaluate_ck
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1,hvar]
  simp [can_pmatch_all,MAP,HD,pmatch,pmatch_list,lookup_eq,hn,hc,same_type,same_ctor,
    LENGTH,evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT,
    evaluate_def.2.2.2.2.2.1,do_con_check,REVERSE,evaluate_def.1,build_conv]
end Aux.M6PartC

namespace ListProof
open Aux.M6PartC
open HOL 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}




open semanticPrimitives cfHeapsBase cfApp set_sep ml_translator

/- HOL4: ∀eff fv l lv A.
    LIST_TYPE A l lv ∧
    (∀n xv. n < LENGTH l ∧ A l❲n❳ xv ⇒ app p fv [xv] (eff n) (POSTv v. &UNIT_TYPE () v * eff (n + 1))) ⇒
    app p List_app_v [fv; lv] (eff 0) (POSTv v. &UNIT_TYPE () v * eff (LENGTH l)) -/
theorem app_spec [Nonempty α] (p : ffi_proj φ) :
    ∀ (eff : Nat → hprop) (fv : v) (l : List α) (lv : v) (A : α → v → Prop),
      LIST_TYPE A l lv ∧
      (∀ n xv, n < l.length ∧ A (EL n l) xv →
        app p fv [xv] (eff n) (POSTv fun v => STAR (set_sep.cond (UNIT_TYPE () v)) (eff (n + 1)))) →
      app p ListProg.List_app_v [fv, lv] (eff 0)
        (POSTv fun v => STAR (set_sep.cond (UNIT_TYPE () v)) (eff l.length)) := by
  intro eff fv l
  induction l generalizing eff with
  | nil =>
    rintro lv A ⟨hl,_⟩
    rw [LIST_TYPE] at hl
    subst lv
    apply recMore
    apply appNil
    · rfl
    · rfl
    · rfl
    · rfl
  | cons x xs ih =>
    rintro lv A ⟨hl,hf⟩
    obtain ⟨y,z,rfl,hy,hz⟩ := hl
    have h := ih (fun n => eff (n+1)) z A ⟨hz,fun n u hn =>
      hf (n+1) u ⟨Nat.succ_lt_succ hn.1,hn.2⟩⟩
    apply recMore
    refine appCons (y := y) (z := z) rfl rfl rfl rfl (by intro e; cases e) ?_
    refine bindApp (useApp (hf 0 y ⟨Nat.zero_lt_succ _,hy⟩) rfl rfl
      (by simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
    intro _ _
    exact useApp h rfl rfl (by
      simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]
      rfl)

end ListProof
