import CakeML.Prelude.M23Library
import CakeML.Basis.Pure.Mlsexp
import CakeML.Basis.Pure.AstSexp
import CakeML.Compiler.Scheme.SchemeAstDefs
import CakeML.Compiler.Scheme.SchemeParsingDefs
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_compiler
open HOL
open ast (Lit StrLit dec)
open ast_sexp (from_dec_list)
open mlsexp (sexp sexp_to_string)
open mlstring (concat explode implode mlstring)
open scheme_parsing (parse_to_ast)
open scheme_to_cake (cake_print codegen static_scope_check)

/- HOL4: ∀ast. cake_prog_to_string ast = sexp_to_string (from_dec_list ast) -/
def cake_prog_to_string (ast : List dec) : mlstring := sexp_to_string (from_dec_list ast)

/- HOL4: ∀err_msg.
    cake_for_err err_msg = (let err_str_ast = Lit (StrLit err_msg) in cake_prog_to_string (cake_print err_str_ast)) -/
def cake_for_err (err_msg : mlstring) : mlstring :=
  let err_str_ast := Lit (StrLit err_msg);
  cake_prog_to_string (cake_print err_str_ast)

/- HOL4: ∀s. compile s =
      case parse_to_ast s of
        INL err_str => cake_for_err (concat [«PARSE ERROR: »; implode err_str; «\n»])
      | INR ast =>
        case static_scope_check ast of
          INL err_str => cake_for_err (concat [«TYPE ERROR: »; err_str; «\n»])
        | INR ast' =>
          case codegen ast of
            INL err_str => cake_for_err (concat [«CODEGEN ERROR: »; err_str; «\n»])
          | INR cake_prog => cake_prog_to_string cake_prog -/
def compile (s : List char) : mlstring :=
  match parse_to_ast s with
  | .inl err_str => cake_for_err (concat [implode (lit "PARSE ERROR: "), implode err_str, implode (lit "\n")])
  | .inr ast =>
    match static_scope_check ast with
    | .inl err_str => cake_for_err (concat [implode (lit "TYPE ERROR: "), err_str, implode (lit "\n")])
    | .inr _ =>
      match codegen ast with
      | .inl err_str => cake_for_err (concat [implode (lit "CODEGEN ERROR: "), err_str, implode (lit "\n")])
      | .inr cake_prog => cake_prog_to_string cake_prog

/- HOL4: ∀s. main_function s = compile (explode s) -/
def main_function (s : mlstring) : mlstring := compile (explode s)

end scheme_compiler
