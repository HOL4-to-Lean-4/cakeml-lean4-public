import CakeML.Prelude.M21LibraryB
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
open compiler (ast_locs_to_string)
open infer (inf_env)
open ml_monadBase (exc)
open mlstring (concat implode mlstring)
open printTweaks (add_print_then_read)
open repl_decs_allowed (decs_allowed)

/- HOL4: ∀decs types input_str.
    check_and_tweak (decs,types,input_str) =
    case add_print_then_read types decs of
      M_success (new_decs,new_types) =>
        if decs_allowed new_decs then INR (new_decs,new_types)
        else INL «ERROR: input contains reserved constructor/FFI names»
    | M_failure (loc,msg) => INL (concat [«ERROR: »; msg; « at »; ast_locs_to_string input_str loc]) -/
def check_and_tweak : List dec × (type_names × inf_env × Nat) × mlstring → mlstring ⊕ List dec × type_names × inf_env × Nat
  | (decs, types, input_str) =>
    match add_print_then_read types decs with
    | .M_success v =>
      (match v with
      | (new_decs, new_types) =>
        if decs_allowed new_decs then Sum.inr (new_decs, new_types)
        else Sum.inl (implode (lit "ERROR: input contains reserved constructor/FFI names")))
    | .M_failure v1 =>
      match v1 with
      | (loc, msg) =>
        Sum.inl (concat [implode (lit "ERROR: "), msg, implode (lit " at "), ast_locs_to_string input_str loc])

/- HOL4: ∀old_tn old_ienv old_next_id new_tn new_ienv new_next_id.
    roll_back ((old_tn,old_ienv,old_next_id),new_tn,new_ienv,new_next_id) = (old_tn,old_ienv,new_next_id) -/
def roll_back : (type_names × inf_env × Nat) × type_names × inf_env × Nat → type_names × inf_env × Nat
  | ((old_tn, old_ienv, old_next_id), new_tn, new_ienv, new_next_id) => (old_tn, old_ienv, new_next_id)

end repl_check_and_tweak
