import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Decls.Uniq
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
theorem M22S.compiler_mainProg.repl_init_types_repl_init_types_v {φ : Type} : ∀ s : state φ, Decls (merge_env compiler_mainProg.compiler_mainProg_env_16 init_env) s [Aux.M22Programs.dec_9987] (write (mlstring.implode (lit "init_types")) compiler_mainProg.repl_init_types_repl_init_types_v empty_env) s := by value_decl2
