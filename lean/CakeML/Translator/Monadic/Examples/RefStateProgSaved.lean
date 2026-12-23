import CakeML.Translator.Monadic.Examples.RefStateProg
import CakeML.Aux.MCUPartA.ExRef

namespace ref_stateProg
open HOL mlstring semanticPrimitives
open ml_translator hiding Eq And
open ast «namespace» ml_prog cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM)

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE NUM) (MONAD UNIT_TYPE UNIT_TYPE) store_fun store_fun_v -/
theorem store_fun_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE NUM)
      (MONAD UNIT_TYPE UNIT_TYPE)
      store_fun store_fun_v := Aux.MCUPartA.rs_store p

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE b) (MONAD b UNIT_TYPE) simple_fun simple_fun_v -/
theorem simple_fun_v_thm {β φ : Type} [Nonempty β] [Nonempty φ] (b : β → v → Prop) (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE b)
      (MONAD b UNIT_TYPE)
      simple_fun simple_fun_v := Aux.MCUPartA.rs_simple b p

/- HOL4: ⊢ ∀x exp env.
  nsLookup env.v (Short «the_num_ref») = SOME the_num_ref ⇒
  CONTAINER T ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_num_ref»); exp]) (MONAD UNIT_TYPE UNIT_TYPE (set_the_num_ref x))
    (STATE_REFS,p) -/
theorem set_the_num_ref_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
    nsLookup env.v (Short (mlit "the_num_ref")) = some the_num_ref →
    CONTAINER True →
    Eval env exp (NUM x) →
    EvalM ro env st (App Opassign [Var (Short (mlit "the_num_ref")), exp])
      (MONAD UNIT_TYPE UNIT_TYPE (set_the_num_ref x)) (STATE_REFS, p) :=
  fun _ _ _ h _ hx => Aux.MCUPartA.rs_set ((Aux.M7PartE.getName_eq _ _).trans h) hx

/- HOL4: ⊢ NUM ref_init_the_num_ref ref_init_the_num_ref_v -/
theorem ref_init_the_num_ref_v_thm :
    NUM ref_init_the_num_ref ref_init_the_num_ref_v := rfl

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE (LIST_TYPE c)) (MONAD NUM UNIT_TYPE) rec_fun rec_fun_v -/
theorem rec_fun_v_thm {γ φ : Type} [Nonempty γ] [Nonempty φ] (c : γ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE (LIST_TYPE c))
      (MONAD NUM UNIT_TYPE)
      rec_fun rec_fun_v := Aux.MCUPartA.arrP fun xs st => Aux.MCUPartA.rs_rec c p xs st

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE NUM) (ArrowM F (STATE_REFS,p) (PURE NUM) (MONAD BOOL UNIT_TYPE)) if_fun if_fun_v -/
theorem if_fun_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE NUM)
      (ArrowM False (STATE_REFS, p) (PURE NUM)
      (MONAD BOOL UNIT_TYPE))
      if_fun if_fun_v := Aux.MCUPartA.rs_if p

/- HOL4: ⊢ nsLookup env.v (Short «the_num_ref») = SOME the_num_ref ⇒
EvalM ro env st (App Opderef [Var (Short «the_num_ref»)]) (MONAD NUM UNIT_TYPE get_the_num_ref) (STATE_REFS,p) -/
theorem get_the_num_ref_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (env : sem_env v) :
    nsLookup env.v (Short (mlit "the_num_ref")) = some the_num_ref →
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num_ref"))])
      (MONAD NUM UNIT_TYPE get_the_num_ref) (STATE_REFS, p) :=
  fun h => Aux.MCUPartA.rs_get ((Aux.M7PartE.getName_eq _ _).trans h)

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE (LIST_TYPE c)) (MONAD NUM UNIT_TYPE) calling_fun calling_fun_v -/
theorem calling_fun_v_thm {γ φ : Type} [Nonempty γ] [Nonempty φ] (c : γ → v → Prop)
    (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE (LIST_TYPE c))
      (MONAD NUM UNIT_TYPE)
      calling_fun calling_fun_v := Aux.MCUPartA.rs_calling c p

end ref_stateProg
