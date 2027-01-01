import CakeML.Compiler.Bootstrap.Translation.Generated.CompilerCommonProg3

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_commonProg
open HOL
open ml_prog (write)
open mlstring (implode mlstring)
open semanticPrimitives (sem_env v)

/- HOL4: compiler_commonProg_env_48 =
  write «compiler_commonprog_nonzero_exit_code_for_error_msg» compiler_commonprog_nonzero_exit_code_for_error_msg_v
    compiler_commonProg_env_47 -/
def compiler_commonProg_env_48 : sem_env v :=
  write (implode (lit "compiler_commonprog_nonzero_exit_code_for_error_msg"))
    compiler_commonprog_nonzero_exit_code_for_error_msg_v compiler_commonProg_env_47

end compiler_commonProg
