import CakeML.Prelude.M23Library
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Compiler.Dafny.Proofs.DafnyToCakemlProofDefs
import CakeML.Semantics.Namespace
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateDefs
import CakeML.Compiler.Dafny.Semantics.DafnyEvalRelDefs
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.Vcg.DafnyWpCalcDefs
import CakeML.Compiler.Dafny.Vcg.DafnyVcg
import CakeML.Compiler.Dafny.ResultMonadDefs
import CakeML.Compiler.Dafny.Proofs.DafnyCompilerProofDefs
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.DafnyToCakeml

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_vcg_example
open HOL
open dafny_ast (bin_op lhs_exp member_decl program rhs_exp statement type)
open dafny_remove_assert (remove_assert_member remove_assert_stmt)
open dafny_to_cakeml (from_member_decl from_stmt)
open dafny_to_cakemlProof (cml_int_to_string_clos has_cons int_to_string_env)
open mlstring (implode mlstring)
open semanticPrimitives (stamp v)

/- HOL4: (list_to_conj [] ⇔ T) ∧ ∀x xs. list_to_conj (x::xs) ⇔ x ∧ list_to_conj xs -/
def list_to_conj : List Prop → Prop
  | [] => True
  | x :: xs => x ∧ list_to_conj xs

/- HOL4: mccarthy =
  Method «M» [(«v0»,IntT)] []
    [dfy_eq (Var «v1») (If (int_le (Var «v0») (int_lit 100)) (int_lit 91) (BinOp Sub (Var «v0») (int_lit 10)))] []
    [BinOp Sub (int_lit 111) (Var «v0»)] [(«v1»,IntT)] []
    (Then
       (If (int_le (Var «v0») (int_lit 100))
          (Dec («v2»,IntT)
             (Then (MetCall [VarLhs «v2»] «M» [BinOp Add (Var «v0») (int_lit 11)])
                (MetCall [VarLhs «v1»] «M» [Var «v2»])))
          (Assign [(VarLhs «v1»,ExpRhs (BinOp Sub (Var «v0») (int_lit 10)))])) Return) -/
def mccarthy : member_decl :=
  member_decl.Method (implode (lit "M")) [(implode (lit "v0"), type.IntT)] []
    [dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
        (dafny_ast.exp.Exp_If
          (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
            (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
          (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 91)))
          (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
            (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))]
    []
    [dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
        (dafny_ast.exp.Var (implode (lit "v0")))]
    [(implode (lit "v1"), type.IntT)] []
    (statement.Then
      (statement.If
        (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
          (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
        (statement.Dec (implode (lit "v2"), type.IntT)
          (statement.Then
            (statement.MetCall [lhs_exp.VarLhs (implode (lit "v2"))] (implode (lit "M"))
              [dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11)))])
            (statement.MetCall [lhs_exp.VarLhs (implode (lit "v1"))] (implode (lit "M"))
              [dafny_ast.exp.Var (implode (lit "v2"))])))
        (statement.Assign
          [(lhs_exp.VarLhs (implode (lit "v1")),
              rhs_exp.ExpRhs
                (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))]))
      statement.Return)

/- HOL4: mccarthy_body =
  Then
    (If (int_le (Var «v0») (int_lit 100))
       (Dec («v2»,IntT)
          (Then (MetCall [VarLhs «v2»] «M» [BinOp Add (Var «v0») (int_lit 11)]) (MetCall [VarLhs «v1»] «M» [Var «v2»])))
       (Assign [(VarLhs «v1»,ExpRhs (BinOp Sub (Var «v0») (int_lit 10)))])) Return -/
def mccarthy_body : statement :=
  statement.Then
    (statement.If
      (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
        (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
      (statement.Dec (implode (lit "v2"), type.IntT)
        (statement.Then
          (statement.MetCall [lhs_exp.VarLhs (implode (lit "v2"))] (implode (lit "M"))
            [dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11)))])
          (statement.MetCall [lhs_exp.VarLhs (implode (lit "v1"))] (implode (lit "M"))
            [dafny_ast.exp.Var (implode (lit "v2"))])))
      (statement.Assign
        [(lhs_exp.VarLhs (implode (lit "v1")),
            rhs_exp.ExpRhs
              (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))]))
    statement.Return

/- HOL4: mccarthy_env =
  <|prog :=
      Program
        [Method «M» [(«v0»,IntT)] []
           [dfy_eq (Var «v1») (If (int_le (Var «v0») (int_lit 100)) (int_lit 91) (BinOp Sub (Var «v0») (int_lit 10)))]
           [] [BinOp Sub (int_lit 111) (Var «v0»)] [(«v1»,IntT)] []
           (Then
              (If (int_le (Var «v0») (int_lit 100))
                 (Dec («v2»,IntT)
                    (Then (MetCall [VarLhs «v2»] «M» [BinOp Add (Var «v0») (int_lit 11)])
                       (MetCall [VarLhs «v1»] «M» [Var «v2»])))
                 (Assign [(VarLhs «v1»,ExpRhs (BinOp Sub (Var «v0») (int_lit 10)))])) Return)]|> -/
def mccarthy_env : dafny_semanticPrimitives.sem_env :=
  { prog :=
      program.Program
        [member_decl.Method (implode (lit "M")) [(implode (lit "v0"), type.IntT)] []
            [dafny_ast.exp.BinOp bin_op.Eq (dafny_ast.exp.Var (implode (lit "v1")))
                (dafny_ast.exp.Exp_If
                  (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 91)))
                  (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                    (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))]
            []
            [dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 111)))
                (dafny_ast.exp.Var (implode (lit "v0")))]
            [(implode (lit "v1"), type.IntT)] []
            (statement.Then
              (statement.If
                (dafny_ast.exp.BinOp bin_op.Le (dafny_ast.exp.Var (implode (lit "v0")))
                  (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 100))))
                (statement.Dec (implode (lit "v2"), type.IntT)
                  (statement.Then
                    (statement.MetCall [lhs_exp.VarLhs (implode (lit "v2"))] (implode (lit "M"))
                      [dafny_ast.exp.BinOp bin_op.Add (dafny_ast.exp.Var (implode (lit "v0")))
                          (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 11)))])
                    (statement.MetCall [lhs_exp.VarLhs (implode (lit "v1"))] (implode (lit "M"))
                      [dafny_ast.exp.Var (implode (lit "v2"))])))
                (statement.Assign
                  [(lhs_exp.VarLhs (implode (lit "v1")),
                      rhs_exp.ExpRhs
                        (dafny_ast.exp.BinOp bin_op.Sub (dafny_ast.exp.Var (implode (lit "v0")))
                          (dafny_ast.exp.Lit (dafny_ast.lit.IntL (int_of_num 10)))))]))
              statement.Return)] :
    dafny_semanticPrimitives.sem_env }

/- HOL4: ∀stmt. compile_stmt stmt = from_stmt (remove_assert_stmt stmt) 0 -/
def compile_stmt (stmt : statement) : mlstring ⊕ ast.exp := from_stmt (remove_assert_stmt stmt) 0

/- HOL4: ∀member. compile_member member = from_member_decl (remove_assert_member member) -/
def compile_member (member : member_decl) : mlstring ⊕ mlstring × mlstring × ast.exp :=
  from_member_decl (remove_assert_member member)

/- HOL4: ∀clos_env.
    clos_env_ok clos_env ⇔
    has_cons clos_env.c ∧
    ∃clos_env'.
      nsLookup clos_env.v (Short «int_to_string») = SOME (cml_int_to_string_clos clos_env') ∧
      int_to_string_env clos_env' -/
def clos_env_ok (clos_env : semanticPrimitives.sem_env v) : Prop :=
  has_cons (semanticPrimitives.sem_env.c clos_env) ∧
    ∃ clos_env',
      «namespace».nsLookup (semanticPrimitives.sem_env.v clos_env) («namespace».Short (implode (lit "int_to_string"))) =
          some (cml_int_to_string_clos clos_env') ∧
        int_to_string_env clos_env'

end dafny_vcg_example
