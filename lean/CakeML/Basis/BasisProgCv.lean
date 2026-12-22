-- Translation of CakeML `basis/basisProg_cvScript.sml` (milestone 7).
import CakeML.Basis.BasisProg
import CakeML.Semantics.Proofs.SourceCv

noncomputable section
open Classical
namespace basisProg_cv
open HOL source_cv basisProg

/- HOL4: ∀x. basis_cv x = from_list from_ast_ast_dec basis -/
def basis_cv (x : cv) : cv :=
  from_list from_ast_ast_dec basis

end basisProg_cv

