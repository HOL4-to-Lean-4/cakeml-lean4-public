import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Decls.Prove
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
theorem M22S.compiler_mainProg.compiler_mainprog_report_exn_dec_v {φ : Type} : ∀ s : state φ, Decls (merge_env compiler_mainProg.compiler_mainProg_env_9 init_env) s [Aux.M22Programs.dec_9607] (write (mlstring.implode (lit "report_exn_dec")) compiler_mainProg.compiler_mainprog_report_exn_dec_v empty_env) s := by value_decl
theorem M22S.compiler_mainProg.compiler_mainprog_report_error_dec_v {φ : Type} : ∀ s : state φ, Decls (merge_env compiler_mainProg.compiler_mainProg_env_11 init_env) s [Aux.M22Programs.dec_9609] (write (mlstring.implode (lit "report_error_dec")) compiler_mainProg.compiler_mainprog_report_error_dec_v empty_env) s := by value_decl
