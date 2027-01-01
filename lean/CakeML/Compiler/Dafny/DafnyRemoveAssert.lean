import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_remove_assert
open HOL
open dafny_ast (exp lhs_exp member_decl program rhs_exp statement type)
open mlstring (mlstring)

/- HOL4: (∀v0. remove_assert_stmt (Assert v0) = Skip) ∧
  (∀stmt₂ stmt₁. remove_assert_stmt (Then stmt₁ stmt₂) = Then (remove_assert_stmt stmt₁) (remove_assert_stmt stmt₂)) ∧
  (∀thn els cnd. remove_assert_stmt (If cnd thn els) = If cnd (remove_assert_stmt thn) (remove_assert_stmt els)) ∧
  (∀stmt lcl. remove_assert_stmt (Dec lcl stmt) = Dec lcl (remove_assert_stmt stmt)) ∧
  (∀mod invs grd decrs body.
     remove_assert_stmt (While grd invs decrs mod body) = While grd invs decrs mod (remove_assert_stmt body)) ∧
  remove_assert_stmt Skip = Skip ∧ (∀v8. remove_assert_stmt (Assign v8) = Assign v8) ∧
  (∀v15 v14. remove_assert_stmt (Print v14 v15) = Print v14 v15) ∧
  (∀v18 v17 v16. remove_assert_stmt (MetCall v16 v17 v18) = MetCall v16 v17 v18) ∧ remove_assert_stmt Return = Return -/
def remove_assert_stmt : statement → statement
  | statement.Assert v0 => statement.Skip
  | statement.Then stmt₁ stmt₂ => statement.Then (remove_assert_stmt stmt₁) (remove_assert_stmt stmt₂)
  | statement.If cnd thn els => statement.If cnd (remove_assert_stmt thn) (remove_assert_stmt els)
  | statement.Dec lcl stmt => statement.Dec lcl (remove_assert_stmt stmt)
  | statement.While grd invs decrs mod body => statement.While grd invs decrs mod (remove_assert_stmt body)
  | statement.Skip => statement.Skip
  | statement.Assign v8 => statement.Assign v8
  | statement.Print v14 v15 => statement.Print v14 v15
  | statement.MetCall v16 v17 v18 => statement.MetCall v16 v17 v18
  | statement.Return => statement.Return

/- HOL4: remove_assert_member (Method name ins req ens reads decreases outs mod body) =
  Method name ins req ens reads decreases outs mod (remove_assert_stmt body) ∧
  remove_assert_member (Function v9 v10 v11 v12 v13 v14 v15) = Function v9 v10 v11 v12 v13 v14 v15 -/
def remove_assert_member : member_decl → member_decl
  | member_decl.Method name ins req ens reads decreases outs mod body =>
    member_decl.Method name ins req ens reads decreases outs mod (remove_assert_stmt body)
  | member_decl.Function v9 v10 v11 v12 v13 v14 v15 => member_decl.Function v9 v10 v11 v12 v13 v14 v15

/- HOL4: ∀members. remove_assert (Program members) = Program (MAP remove_assert_member members) -/
def remove_assert : program → program
  | program.Program members => program.Program (MAP remove_assert_member members)

end dafny_remove_assert
