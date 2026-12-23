import CakeML.Translator.Monadic.Examples.FibProg
import CakeML.Aux.MCUPartB.FibCerts

open Classical
noncomputable section

namespace fibProg

open mlstring semanticPrimitives cfHeapsBase ml_monadBase
open ml_monad_translator (EvalM MONAD)
open TextIOProof (MONAD_IO)
open CommandLineProof (COMMANDLINE)

/- HOL4: ⊢ (∀st. EvalM ro env st exp (MONAD ret_ty exc_ty f) (MONAD_IO,p)) ⇒
∀st. EvalM ro env st exp (MONAD ret_ty exc_ty (stdio f)) (STATE_REFERENCES,p) -/
theorem stdio_INTRO
    {α β φ : Type} [Nonempty α] [Nonempty β] [Nonempty φ]
    (ro : Prop) (env : sem_env v) (exp : ast.exp) (ret_ty : α → v → Prop)
    (exc_ty : β → v → Prop) (f : M fsFFI.IO_fs α β) (p : ffi_proj φ) :
    (∀ st, EvalM ro env st exp (MONAD ret_ty exc_ty f) (MONAD_IO, p)) →
    ∀ st, EvalM ro env st exp (MONAD ret_ty exc_ty (stdio f)) (STATE_REFERENCES, p) := by
  intro h st
  exact _root_.Aux.MCUPartB.liftRo (read := state_references.stdio) (wr := state_references.stdio_fupd)
    (H1 := MONAD_IO) (K := fun s => COMMANDLINE s.commandline) (H := STATE_REFERENCES)
    (fun _ => rfl) (fun _ _ => rfl) (h st.stdio)

/- HOL4: ⊢ (∀st. EvalM ro env st exp (MONAD ret_ty exc_ty f) (COMMANDLINE,p)) ⇒
∀st. EvalM ro env st exp (MONAD ret_ty exc_ty (commandline f)) (STATE_REFERENCES,p) -/
theorem commandline_INTRO
    {α β φ : Type} [Nonempty α] [Nonempty β] [Nonempty φ]
    (ro : Prop) (env : sem_env v) (exp : ast.exp) (ret_ty : α → v → Prop)
    (exc_ty : β → v → Prop) (f : M (List mlstring) α β) (p : ffi_proj φ) :
    (∀ st, EvalM ro env st exp (MONAD ret_ty exc_ty f) (COMMANDLINE, p)) →
    ∀ st, EvalM ro env st exp (MONAD ret_ty exc_ty (commandline f)) (STATE_REFERENCES, p) := by
  intro h st
  exact _root_.Aux.MCUPartB.liftRo (read := state_references.commandline)
    (wr := state_references.commandline_fupd) (H1 := COMMANDLINE) (K := fun s => MONAD_IO s.stdio)
    (H := STATE_REFERENCES) (fun _ => _root_.Aux.M6PartA.comm _ _) (fun _ _ => _root_.Aux.M6PartA.comm _ _)
    (h st.commandline)

end fibProg
