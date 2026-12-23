import CakeML.Translator.Monadic.Examples.MonadicDoubleArgProg
import CakeML.Aux.MCUPartC.Saved
import CakeML.Aux.MCUPartC.MonDoubleCerts

noncomputable section
open Classical

namespace monadic_doubleArgProg
open HOL semanticPrimitives
open ml_translator hiding Eq And
open mlstring ast «namespace» ml_prog cfHeapsBase ml_monadBase ml_monad_translator

variable {φ : Type}

/- HOL4: ∀x exp env.
  nsLookup env.v (Short «the_num_ref») = SOME the_num_ref ⇒
  CONTAINER T ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_num_ref»); exp]) (MONAD UNIT_TYPE UNIT_TYPE (set_the_num_ref x))
    (STATE_NUM_REFS,p) -/
theorem set_the_num_ref_thm (ro : Prop) (st : state_num_refs) (p : ffi_proj φ) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "the_num_ref")) = some the_num_ref →
      CONTAINER True →
      Eval env exp (NUM x) →
      EvalM ro env st (App Opassign [Var (Short (mlit "the_num_ref")), exp])
        (MONAD UNIT_TYPE UNIT_TYPE (set_the_num_ref x)) (STATE_NUM_REFS, p) := by
  intro x exp env h _ he
  exact _root_.Aux.MCUPartC.setRef ro st p state_num_refs.the_num_ref (fun x s => {s with the_num_ref := x})
    (fun _ _ => rfl) h he

/- HOL4: NUM ref_init_the_num_ref ref_init_the_num_ref_v -/
theorem ref_init_the_num_ref_v_thm :
    NUM ref_init_the_num_ref ref_init_the_num_ref_v := by rfl

/- HOL4: nsLookup env.v (Short «the_num_ref») = SOME the_num_ref ⇒
EvalM ro env st (App Opderef [Var (Short «the_num_ref»)]) (MONAD NUM UNIT_TYPE get_the_num_ref) (STATE_NUM_REFS,p) -/
theorem get_the_num_ref_thm (ro : Prop) (env : sem_env v)
    (st : state_num_refs) (p : ffi_proj φ) :
    nsLookup env.v (Short (mlit "the_num_ref")) = some the_num_ref →
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num_ref"))])
      (MONAD NUM UNIT_TYPE get_the_num_ref) (STATE_NUM_REFS, p) := by
  exact _root_.Aux.MCUPartC.getRef ro st p state_num_refs.the_num_ref

/- HOL4: (NUM --> NUM) double double_v -/
theorem double_v_thm :
    Arrow NUM NUM double double_v := by mc_saved

/- HOL4: (NUM --> NUM) double_tail_rec double_tail_rec_v -/
theorem double_tail_rec_v_thm :
    Arrow NUM NUM double_tail_rec double_tail_rec_v := by mc_saved

/- HOL4: (NUM --> NUM --> NUM) double_tail_rec_aux double_tail_rec_aux_v -/
theorem double_tail_rec_aux_v_thm :
    Arrow NUM (Arrow NUM NUM) double_tail_rec_aux double_tail_rec_aux_v := by mc_saved

/- HOL4: ArrowP F (STATE_NUM_REFS,p) (PURE NUM) (MONAD NUM UNIT_TYPE) double_ref double_ref_v -/
theorem double_ref_v_thm (p : ffi_proj φ) :
    ArrowP False (STATE_NUM_REFS, p) (PURE NUM) (MONAD NUM UNIT_TYPE) double_ref double_ref_v := by
  exact _root_.Aux.MCUPartC.doubleRef p

end monadic_doubleArgProg
