import CakeML.Compiler.Bootstrap.Translation.CompilerAg32ProgDefs
import CakeML.Compiler.Bootstrap.Translation.Decls.Final
import CakeML.Compiler.Bootstrap.Translation.Proofs.MainSpecs
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Basis.BasisFfi

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_ag32Prog
set_option autoImplicit false
open HOL
open CommandLineProof (COMMANDLINE wfcl)
open TextIOProof (STDIO get_stdin stdin_content)
open ast (dec)
open basis_ffi (basis_ffi extract_fs whole_prog_spec)
open cfApp (app)
open cfFFIType (ffi)
open cfHeapsBase (POSTv ffi_result heap_part res)
open compiler (full_compile)
open evaluate_dec (semantics_dec_list)
open ffi (Success Terminate behaviour ffi_state ffiname io_event oracle_result outcome)
open fsFFI (IO_fs)
open fsFFIProps (STD_streams wfFS)
open ml_prog (init_env init_state)
open ml_translator (UNIT_TYPE)
open mlstring (mlstring)
open semanticPrimitives (Conv sem_env source_eval_state stamp state v)
open semanticsProps (sem_satisfies)
open set_sep (STAR)

/- HOL4: IS_SOME (stdin_content fs) ⇒
  app p main_v [Conv NONE []] (STDIO fs * COMMANDLINE cl)
    (POSTv uv. &UNIT_TYPE () uv * STDIO (full_compile (TL cl) (get_stdin fs) fs) * COMMANDLINE cl) -/
theorem main_spec {ffi : Type} [Nonempty ffi] (fs : IO_fs) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (cl : List mlstring) :
    IS_SOME (stdin_content fs) →
      app p main_v [Conv none []] (STAR (STDIO fs) (COMMANDLINE cl))
        (POSTv fun uv =>
          STAR (STAR (set_sep.cond (UNIT_TYPE () uv)) (STDIO (full_compile (TL cl) (get_stdin fs) fs)))
            (COMMANDLINE cl)) :=
  MainFacts.compiler_ag32Prog.main_spec fs p cl

/- HOL4: IS_SOME (stdin_content fs) ⇒ whole_prog_spec main_v cl fs NONE ($= (full_compile (TL cl) (get_stdin fs) fs)) -/
theorem main_whole_prog_spec (fs : IO_fs) (cl : List mlstring) :
    IS_SOME (stdin_content fs) → whole_prog_spec main_v cl fs none (Eq (full_compile (TL cl) (get_stdin fs) fs)) :=
  MainFacts.compiler_ag32Prog.main_whole_prog_spec fs cl

/- HOL4: IS_SOME (stdin_content fs) ∧ wfcl cl ∧ wfFS fs ∧ STD_streams fs ⇒
  sem_satisfies
    (semantics_dec_list
       (init_state (basis_ffi ext cl fs) with eval_state := SOME (eval_state_var with env_id_counter := (0,0,1)))
       init_env compiler_ag32_prog)
    (λbehaviour.
       ∃io_events.
         behaviour = Terminate Success io_events ∧
         extract_fs ext (cl,fs) io_events = SOME (full_compile (TL cl) (get_stdin fs) fs)) -/
theorem semantics_compiler_ag32_prog (fs : IO_fs) (cl : List mlstring) (eval_state_var : source_eval_state) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) :
    IS_SOME (stdin_content fs) ∧ wfcl cl ∧ wfFS fs ∧ STD_streams fs →
      sem_satisfies
        (semantics_dec_list
          { init_state (basis_ffi ext cl fs) with eval_state := some { eval_state_var with env_id_counter := (0, 0, 1) } }
          init_env compiler_ag32_prog)
        fun behaviour =>
        ∃ io_events,
          behaviour = Terminate Success io_events ∧
            extract_fs ext (cl, fs) io_events = some (full_compile (TL cl) (get_stdin fs) fs) :=
  M22F_ag32.semantics_compiler_ag32_prog fs cl eval_state_var ext

end compiler_ag32Prog
