import CakeML.CvTranslator.Native.Programs2
import CakeML.Compiler.Inference.InferCv
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.Compiler.Repl.ReplInitTypesDefs

/-! The arguments and the expected result of the two kinds of run, as values for the evaluator, each with a kernel proof that it is HOL4's term.
`cv_quote` gives the value of a shared constant one global name. `Programs1` and `Programs2` have 73 of these values already, so this file imports them and uses them again.
Without the import it would declare the same names, and no file could import both. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CvNative.ReplRun
open HOL basis_cv source_cv infer_cv infer
open ast (App Con Dlet Ident Lit NoLocs Opapp Pany StrLit dec)
open mlstring (implode)

cv_quote cfgV := from_pair from_infer_infer_inf_env cv.Num (init_config, start_type_id)
cv_quote progV := from_list from_ast_ast_dec repl_moduleProg.repl_prog
cv_quote tyV := from_pair from_infer_infer_inf_env cv.Num repl_init_types.repl_prog_types

def argsDec : List dec :=
  [Dlet NoLocs Pany (App Opapp [Ident («namespace».Long (implode (lit "CommandLine")) («namespace».Short (implode (lit "arguments")))), Con none []])]
def charsDec : List dec :=
  [Dlet NoLocs Pany (App Opapp [Ident («namespace».Long (implode (lit "Repl")) («namespace».Short (implode (lit "charsFrom")))),
    Lit (StrLit (implode (lit "config_enc_str.txt")))])]
cv_quote argsV := from_list from_ast_ast_dec argsDec
cv_quote charsV := from_list from_ast_ast_dec charsDec

end CvNative.ReplRun
