import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.AstCanonicalDefs
import CakeML.Translator.TypeRepCanonicalDefs
import CakeML.Translator.TypeRepPreludeCanonicalDefs
import CakeML.Compiler.Repl.ReplInputInitDefs
import CakeML.Compiler.Repl.ReplInputInvariantDefs
import CakeML.Compiler.Repl.ReplInputMetadataDefs
import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Compiler.Repl.ReplTypesDefs
import CakeML.Compiler.Repl.EvaluateSkipDefs
import CakeML.Translator.MlProg
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Semantics.Ast
import CakeML.Compiler.Inference.Infer
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_inputRepresentation
open HOL
open ast (StrLit)
open envRel (ienv_to_tenv)
open infer (inf_env)
open mlstring (implode mlstring)
open repl_init_types (repl_prog_types)
open repl_inputMetadata (repl_ast_type_ids)
open repl_types (simple_type)
open semanticPrimitives (Conv Litv TypeStamp stamp v)
open typeSystem (t type_env)

/- HOL4: ∀registered_name. repl_ast_canonical_id registered_name = THE (ALOOKUP repl_ast_type_ids registered_name) -/
def repl_ast_canonical_id (registered_name : mlstring) : Nat :=
  THE (ALOOKUP repl_ast_type_ids registered_name)

/- HOL4: repl_ast_canonical_base = (ienv_to_tenv (FST repl_prog_types)).t -/
def repl_ast_canonical_base : «namespace».namespace mlstring mlstring (List mlstring × t) :=
  type_env.t (ienv_to_tenv (Prod.fst repl_prog_types))

/- HOL4: ∀text. repl_source_value text = Conv (SOME (TypeStamp «Inl» 4 0)) [Litv (StrLit text)] -/
def repl_source_value (text : mlstring) : v :=
  Conv (some (TypeStamp (implode (lit "Inl")) 4 0)) [Litv (StrLit text)]

/- HOL4: repl_rs =
  [(Long «Repl» (Short «isEOF»),Bool,10); (Long «Repl» (Short «errorMessage»),Str,12);
   (Long «Repl» (Short «exn»),Exn,9)] -/
def repl_rs : List («namespace».id mlstring mlstring × simple_type × Nat) :=
  [(«namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "isEOF"))), simple_type.Bool, 10),
    («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "errorMessage"))), simple_type.Str, 12),
    («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "exn"))), simple_type.Exn, 9)]

/- HOL4: repl_input_location = 11 -/
def repl_input_location : Nat := 11

end repl_inputRepresentation
