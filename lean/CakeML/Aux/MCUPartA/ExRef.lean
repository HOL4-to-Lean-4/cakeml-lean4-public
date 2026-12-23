/-
  Auxiliary (certificates of the translated programs, part A): the monadic example with one reference.
-/
import CakeML.Aux.MCUPartA.Monad
import CakeML.Translator.Monadic.Examples.RefStateProg

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_prog ref_stateProg
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM EvalM_read_heap EvalM_write_heap)
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ φ : Type} {ro : Prop} {p : ffi_proj φ} {env : sem_env v} {st : state_refs}

theorem condTrue : (set_sep.cond True : hprop) = emp := by
  funext s
  exact propext (and_iff_left trivial)

theorem rs_get (h : getName env.v (Short (mlit "the_num_ref")) = some the_num_ref) :
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num_ref"))])
      (MONAD NUM UNIT_TYPE get_the_num_ref) (ref_stateProg.STATE_REFS, p) :=
  swapH (G := fun s : state_refs => STAR (REF_REL NUM the_num_ref s.the_num_ref) emp) (fun _ => starEmp _)
    (EvalM_read_heap ro env st p (mlit "the_num_ref") the_num_ref NUM UNIT_TYPE (fun _ => emp)
      (fun s => s.the_num_ref) (valL h))

theorem rs_set {x : Nat} {e : exp} (h : getName env.v (Short (mlit "the_num_ref")) = some the_num_ref)
    (hx : Eval env e (NUM x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "the_num_ref")), e])
      (MONAD UNIT_TYPE UNIT_TYPE (set_the_num_ref x)) (ref_stateProg.STATE_REFS, p) :=
  swapH (G := fun s : state_refs => STAR (STAR (REF_REL NUM the_num_ref s.the_num_ref) emp) (set_sep.cond True))
    (fun _ => by dsimp only; rw [condTrue, starEmp, starEmp]; rfl)
    (EvalM_write_heap ro st p (mlit "the_num_ref") the_num_ref NUM (fun _ => True) UNIT_TYPE (fun _ => emp)
      (fun s => s.the_num_ref) (fun x s => {s with the_num_ref := x}) x e env (fun _ _ => rfl) (fun _ _ => rfl)
      (valL h) (fun h => h) hx)

theorem rs_store (p : ffi_proj φ) :
    ArrowP ro (ref_stateProg.STATE_REFS, p) (PURE NUM) (MONAD UNIT_TYPE UNIT_TYPE) store_fun store_fun_v :=
  arrP fun _ _ => clMA fun _ hw => bindW (rs_get rfl) fun _ _ _ _ hz => rs_set rfl (numAdd (varE rfl hw) (varE rfl hz))

theorem rs_simple (b : β → v → Prop) (p : ffi_proj φ) :
    ArrowP ro (ref_stateProg.STATE_REFS, p) (PURE b) (MONAD b UNIT_TYPE) simple_fun simple_fun_v :=
  arrP fun _ _ => clMA fun _ hw => retM (varE rfl hw)

theorem rs_rec (c : γ → v → Prop) (p : ffi_proj φ) (xs : List γ) : ∀ st,
    MAp ro (ref_stateProg.STATE_REFS, p) st (LIST_TYPE c xs) (MONAD NUM UNIT_TYPE (rec_fun xs)) rec_fun_v := by
  induction xs with
  | nil =>
    intro st
    refine recMA rfl rfl fun u h => ?_
    obtain rfl : u = _ := h
    exact matMV rfl rfl (retM (litNum 0 (by decide)))
  | cons x xs ih =>
    intro st
    refine recMA rfl rfl fun u h => ?_
    obtain ⟨y, z, rfl, _, hz⟩ := h
    exact matMV rfl rfl (bindW (apMA (varE (w := rec_fun_v) rfl (ih _)) (varE rfl hz)) fun _ _ _ _ hn =>
      retM (numAdd (litNum 1 (by decide)) (varE rfl hn)))

theorem rs_if (p : ffi_proj φ) :
    ArrowP ro (ref_stateProg.STATE_REFS, p) (PURE NUM)
      (ArrowM ro (ref_stateProg.STATE_REFS, p) (PURE NUM) (MONAD BOOL UNIT_TYPE)) if_fun if_fun_v :=
  arrP2 fun x _ y => clE fun _ h1 => funMA fun _ h2 => retM (x := x > y)
    (ifE (numGt (varE rfl h1) (varE rfl h2)) (fun h => congrE trueE (eq_true h).symm)
      (fun h => congrE falseE (eq_false h).symm))

theorem rs_calling (c : γ → v → Prop) (p : ffi_proj φ) :
    ArrowP ro (ref_stateProg.STATE_REFS, p) (PURE (LIST_TYPE c)) (MONAD NUM UNIT_TYPE) calling_fun calling_fun_v :=
  arrP fun xs _ => clMA fun _ hw =>
    bindW (apMA (varE (w := rec_fun_v) rfl (rs_rec c p xs _)) (varE rfl hw)) fun _ _ _ _ hz =>
      apMA (varE (w := simple_fun_v) rfl (arrMA (rs_simple NUM p))) (varE rfl hz)

end Aux.MCUPartA
