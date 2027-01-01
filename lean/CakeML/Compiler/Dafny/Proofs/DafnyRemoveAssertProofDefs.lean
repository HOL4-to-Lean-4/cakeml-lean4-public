import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateDefs
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.DafnyAst

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_remove_assertProof
open HOL
open dafny_ast (program)
open dafny_remove_assert (remove_assert)
open dafny_semanticPrimitives (sem_env)

/- HOL4: ∀env env'. env_rel env env' ⇔ env'.prog = remove_assert env.prog -/
def env_rel (env : sem_env) (env' : sem_env) : Prop := sem_env.prog env' = remove_assert (sem_env.prog env)

end dafny_remove_assertProof
