import CakeML.Basis.BasisProgCv

noncomputable section
open Classical

namespace basisProg_cv
open HOL source_cv basisProg

/- HOL4: from_list from_ast_ast_dec basis = basis_cv (cv$Num 0) -/
theorem basis_cv_thm :
    from_list from_ast_ast_dec basis = basis_cv (cv.Num 0) := by rw [basis_cv]

end basisProg_cv
