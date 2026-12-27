import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_init_envProg
open HOL
open ffi (ffi_state)
open ml_prog (declare_env_rel init_env merge_env)
open semanticPrimitives (Env sem_env source_eval_state state v)

end repl_init_envProg
