import CakeML.Prelude.M23Library
import CakeML.Basis.Pure.AstSexp
import CakeML.Basis.Pure.Mlsexp
import CakeML.Compiler.Dafny.ResultMonadDefs
import CakeML.Compiler.Dafny.SexpToDafny
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Semantics.Ast
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_compiler
open HOL
open ast (Dlet Lit NoLocs Pany StrLit dec exp locs pat)
open ast_sexp (from_dec_list)
open dafny_ast (program)
open dafny_freshen (freshen_program)
open dafny_remove_assert (remove_assert)
open dafny_to_cakeml (cml_fapp from_program)
open mlsexp (sexp sexp_to_string)
open mlstring (implode mlstring)
open result_monad (bind)
open sexp_to_dafny (to_program)

/- HOL4: ∀dfy. compile dfy = from_program (freshen_program (remove_assert dfy)) -/
def compile (dfy : program) : mlstring ⊕ List dec := from_program (freshen_program (remove_assert dfy))

/- HOL4: ∀dfy_sexp. dfy_to_cml dfy_sexp = do dfy <- to_program dfy_sexp; compile dfy od -/
def dfy_to_cml (dfy_sexp : sexp) : mlstring ⊕ List dec :=
  result_monad.bind (to_program dfy_sexp) fun dfy => compile dfy

/- HOL4: ∀m. unpack m = case m of INL s => [Dlet NoLocs Pany (cml_fapp [] «print» [Lit (StrLit s)])] | INR d => d -/
def unpack (m : mlstring ⊕ List dec) : List dec :=
  match m with
  | .inl s => [Dlet NoLocs Pany (cml_fapp [] (implode (lit "print")) [Lit (StrLit s)])]
  | .inr d => d

/- HOL4: ∀cmlm. cmlm_to_str cmlm = (let cml = unpack cmlm; cml_sexp = from_dec_list cml in sexp_to_string cml_sexp) -/
def cmlm_to_str (cmlm : mlstring ⊕ List dec) : mlstring :=
  let cml := unpack cmlm;
  let cml_sexp := from_dec_list cml;
  sexp_to_string cml_sexp

/- HOL4: ∀sexp. main_function sexp = cmlm_to_str (dfy_to_cml sexp) -/
def main_function (sexp : mlsexp.sexp) : mlstring := cmlm_to_str (dfy_to_cml sexp)

end dafny_compiler
