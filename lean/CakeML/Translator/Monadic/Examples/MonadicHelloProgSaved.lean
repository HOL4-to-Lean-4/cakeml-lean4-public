import CakeML.Translator.Monadic.Examples.MonadicHelloProg
import CakeML.Aux.MCUPartC.MonHello

noncomputable section
open Classical

namespace monadic_helloProg
open HOL semanticPrimitives
open ml_translator hiding Eq And
open mlstring ast «namespace» ml_prog cfHeapsBase ml_monadBase ml_monad_translator
open fsFFI (IO_fs)
open TextIOProof (MONAD_IO)

variable {α β φ : Type}

/- HOL4: (∀st. EvalM ro env st exp (MONAD ret_ty exc_ty f) (MONAD_IO,p)) ⇒
∀st. EvalM ro env st exp (MONAD ret_ty exc_ty (stdio f)) (STATE_REFS,p) -/
theorem stdio_INTRO (ro : Prop) (env : sem_env v) (exp : ast.exp)
    (ret_ty : α → v → Prop) (exc_ty : β → v → Prop) (f : M IO_fs α β) (p : ffi_proj φ) :
    (∀ st : IO_fs, EvalM ro env st exp (MONAD ret_ty exc_ty f) (MONAD_IO, p)) →
    ∀ st : state_refs, EvalM ro env st exp (MONAD ret_ty exc_ty (stdio f)) (STATE_REFS, p) := by
  exact _root_.Aux.MCUPartC.stdioIntro ro env exp ret_ty exc_ty f p

end monadic_helloProg
