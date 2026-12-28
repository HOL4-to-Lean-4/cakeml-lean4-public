import CakeML.Compiler.Repl.ReplModuleProg

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_init_envProg
open HOL
open ffi (ffi_state)
open ml_prog (declare_env_rel init_env merge_env)
open repl_moduleProg (repl_moduleProg_env_24 repl_moduleProg_st_7)
open semanticPrimitives (Env sem_env source_eval_state state v)

/- HOL4: declare_env_rel (repl_moduleProg_st_7 (ffi,po) with eval_state := SOME (eval_state_var with env_id_counter := (0,0,1)))
    (merge_env repl_moduleProg_env_24 init_env)
    (repl_moduleProg_st_7 (ffi,po) with
     <|eval_state := SOME (eval_state_var with env_id_counter := (0,1,1)); eval_state := SOME (eval_state_var with env_id_counter := (0,0,1))|>)
    (Env (merge_env repl_moduleProg_env_24 init_env) (0,0)) -/
theorem declare_env_thm {α : Type} [Nonempty α] (eval_state_var : source_eval_state) (ffi : ffi_state α) (po : Nat → Nat → Prop) :
    declare_env_rel
      { repl_moduleProg_st_7 (ffi, po) with eval_state := some { eval_state_var with env_id_counter := (0, 0, 1) } }
      (merge_env repl_moduleProg_env_24 init_env)
      { repl_moduleProg_st_7 (ffi, po) with eval_state := some { eval_state_var with env_id_counter := (0, 1, 1) } }
      (Env (merge_env repl_moduleProg_env_24 init_env) (0, 0)) := ⟨_, rfl, rfl⟩

end repl_init_envProg
