import CakeML.Compiler.Dafny.Translation.Proofs.DafnyFreshenProgThms
import CakeML.Compiler.Dafny.SexpToDafny
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.DafnyCompiler
import CakeML.Compiler.Dafny.Translation.Generated.DafnyRemoveAssertProg
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] HOL.lit
open Classical
open Aux.CodeProof (unEq unEq')
namespace dafny_remove_assertProg
open HOL
open dafny_ast (member_decl program statement)
open dafny_astProg (DAFNY_AST_MEMBER_DECL_TYPE DAFNY_AST_PROGRAM_TYPE DAFNY_AST_STATEMENT_TYPE)
open dafny_remove_assert (remove_assert remove_assert_member remove_assert_stmt)
open ml_translator (Arrow)
open semanticPrimitives (v)

theorem remove_assert_stmt_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq DAFNY_AST_STATEMENT_TYPE x1) DAFNY_AST_STATEMENT_TYPE remove_assert_stmt remove_assert_stmt_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (DAFNY_AST_STATEMENT_TYPE --> DAFNY_AST_STATEMENT_TYPE) remove_assert_stmt remove_assert_stmt_v -/
theorem remove_assert_stmt_v_thm :
    Arrow DAFNY_AST_STATEMENT_TYPE DAFNY_AST_STATEMENT_TYPE remove_assert_stmt remove_assert_stmt_v := by
  exact unEq (fun x1 => ((remove_assert_stmt_v.recur _) x1 (Nat.lt_succ_self _)))

/- HOL4: (DAFNY_AST_MEMBER_DECL_TYPE --> DAFNY_AST_MEMBER_DECL_TYPE) remove_assert_member remove_assert_member_v -/
theorem remove_assert_member_v_thm :
    Arrow DAFNY_AST_MEMBER_DECL_TYPE DAFNY_AST_MEMBER_DECL_TYPE remove_assert_member remove_assert_member_v := by
  code_proof; front_side

/- HOL4: (DAFNY_AST_PROGRAM_TYPE --> DAFNY_AST_PROGRAM_TYPE) remove_assert remove_assert_v -/
theorem remove_assert_v_thm :
    Arrow DAFNY_AST_PROGRAM_TYPE DAFNY_AST_PROGRAM_TYPE remove_assert remove_assert_v := by
  code_proof; front_side

end dafny_remove_assertProg
