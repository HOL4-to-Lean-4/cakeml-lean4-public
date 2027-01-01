import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Repl.ReplCheckAndTweakDefs
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Compiler
import CakeML.Compiler.Repl.ReplDecsAllowed
import CakeML.Compiler.Printing.PrintTweaks
import CakeML.Compiler.Printing.AddPrintVals
import CakeML.Semantics.Ast
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_check_and_tweak
open HOL
open addPrintVals (type_names)
open ast (dec locs)
open infer (inf_env infertype_prog_inc)
open ml_monadBase (M_success exc)
open mlstring (mlstring)
open repl_decs_allowed (decs_allowed)

/- HOL4: check_and_tweak (decs,types,input_str) = INR (safe_decs,new_types) ⇒
  infertype_prog_inc (SND types) safe_decs = M_success (SND new_types) ∧ decs_allowed safe_decs -/
theorem check_and_tweak_thm (decs : List dec) (types : type_names × inf_env × Nat) (input_str : mlstring) (safe_decs : List dec) (new_types : type_names × inf_env × Nat) :
    check_and_tweak (decs, types, input_str) = Sum.inr (safe_decs, new_types) →
      infertype_prog_inc (Prod.snd types) safe_decs = M_success (Prod.snd new_types) ∧ decs_allowed safe_decs := by
  intro h
  simp only [check_and_tweak] at h
  split at h
  · next r e =>
    split at h
    · next ok =>
      cases h
      obtain ⟨tn, ienv, next_id, tn2, ienv2, inf_st2, rfl, hst, hi⟩ := printTweaks.add_print_then_read_succ _ _ _ _ e
      exact ⟨by simp only [infer.init_infer_state] at hi; simp [infertype_prog_inc, hi, hst], ok⟩
    · cases h
  · cases h

end repl_check_and_tweak
