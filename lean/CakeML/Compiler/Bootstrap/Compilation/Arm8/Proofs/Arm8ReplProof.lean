import CakeML.Prelude.M25Library
import CakeML.Compiler.Bootstrap.Compilation.Arm8.Proofs.Arm8ReplProofDefs
import CakeML.Compiler.Bootstrap.Compilation.Arm8.Proofs.Arm8ReplProofBase
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Proofs.BackendProof
import CakeML.Compiler.Backend.Arm8.Proofs.Arm8ConfigProofDefs
import CakeML.Compiler.Bootstrap.Translation.CompilerArm8ProgDefs
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerReplProof
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Repl.ReplTypes
import CakeML.Compiler.Repl.ReplCheckAndTweak
import CakeML.Compiler.Repl.ReplInit
import CakeML.Candle.Prover.CandleProverInv
import CakeML.Basis.AstProg
import CakeML.Basis.CommandLineProof
import CakeML.Semantics.Ast
import CakeML.Candle.Prover.AstExtras
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.Serialiser.BackendEncDec
import CakeML.Basis.BasisFfi
import CakeML.Candle.Overloading.MlKernel.CandleKernelProg
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Basis.FsFFI
import CakeML.Basis.FsFFIProps
import CakeML.Translator.MlProg
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Repl.ReplDecsAllowed
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.Semantics.Semantics
import CakeML.Compiler.Backend.Proofs.SourceEvalOracleProof
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm8ReplProof
set_option autoImplicit false
open HOL
open AstProg (DEC_v)
open CommandLineProof (wfcl)
open ast (dec exp)
open ast_extras (every_dec every_exp)
open backend (config)
open backend_enc_dec (encode_backend_config)
open basis_ffi (basis_ffi)
open candle_kernelProg (candle_code)
open candle_prover_inv (safe_dec safe_exp)
open compiler_arm8Prog (compiler_arm8_prog)
open compiler_mainProg (COMPILER_MAINPROG_COMPILER_HOST_v compiler_host has_repl_flag)
open compiler_replProof (compiler_fun_cl)
open evaluate (evaluate_decs)
open ffi (Fail behaviour ffi_state ffiname oracle_result)
open from_labProg (BACKEND_CONFIG_v)
open fsFFI (IO_fs file_content inode mode)
open fsFFIProps (STD_streams wfFS)
open ml_prog (init_env init_state prog_syntax_ok)
open ml_translator (LIST_v)
open mlstring (implode mlstring)
open repl_decs_allowed (decs_allowed)
open repl_moduleProg (repl_prog)
open semanticPrimitives (Rabort Rerr Rtype_error abort error_result result sem_env source_eval_state state store_v v)
open semantics (semantics_prog)
open source_eval_oracleProof (v_fun_abs)

/- HOL4: repl_prog ≼ FRONT compiler_arm8_prog -/
theorem repl_prog_isPREFIX : isPREFIX repl_prog (FRONT compiler_arm8_prog) := by
  replayed

/- HOL4: ¬s.initialised ∧ s.init_ok (BACKEND_CONFIG_v conf) (compiler_fun_cl (COMPILER_MAINPROG_COMPILER_HOST_v HostArm8)) ∧
  s.decode_decs = v_fun_abs decs_allowed (LIST_v DEC_v) ∧ s.env_id_counter = (0,0,1) ∧
  prog_syntax_ok compiler_arm8_prog ∧ has_repl_flag (TL cl) ∧ wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ hasFreeFD fs ∧
  file_content fs «config_enc_str.txt» = SOME (encode_backend_config conf) ∧
  evaluate_decs
    (init_state (basis_ffi ext cl fs) with <|clock := ck; eval_state := SOME s; ptr_eq_oracle := po; eval_oracle := eo|>)
    init_env compiler_arm8_prog = (s1,res) ⇒
  res ≠ Rerr (Rabort Rtype_error) -/
theorem evaluate_decs_compiler_arm8_prog (s : source_eval_state) (conf : config) (cl : List mlstring) (fs : IO_fs) (ck : Nat) (po : Nat → Nat → Prop) (eo : Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v → Prop × (v → List (store_v v) → (Nat → Nat → Prop) → Nat)) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (s1 : state (List mlstring × IO_fs)) (res : result (sem_env v) v) :
    ¬source_eval_state.initialised s ∧
        source_eval_state.init_ok s (BACKEND_CONFIG_v conf)
            (compiler_fun_cl (COMPILER_MAINPROG_COMPILER_HOST_v compiler_host.HostArm8)) ∧
          source_eval_state.decode_decs s = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
            source_eval_state.env_id_counter s = (0, 0, 1) ∧
              prog_syntax_ok compiler_arm8_prog ∧
                has_repl_flag (TL cl) ∧
                  wfcl cl ∧
                    wfFS fs ∧
                      STD_streams fs ∧
                        CARD (LIST_TO_SET (MAP Prod.fst (IO_fs.infds fs))) < MIN (IO_fs.maxFD fs) (256 ^ 8) ∧
                          file_content fs (implode (lit "config_enc_str.txt")) = some (encode_backend_config conf) ∧
                            evaluate_decs
                                { init_state (basis_ffi ext cl fs) with
                                  clock := ck, eval_state := some s,
                                  ptr_eq_oracle := po, eval_oracle := eo }
                                init_env compiler_arm8_prog =
                              (s1, res) →
      ¬res = Rerr (Rabort Rtype_error) := by
  replayed_by_kernel

/- HOL4: ¬s.initialised ∧ s.init_ok (BACKEND_CONFIG_v conf) (compiler_fun_cl (COMPILER_MAINPROG_COMPILER_HOST_v HostArm8)) ∧
  s.decode_decs = v_fun_abs decs_allowed (LIST_v DEC_v) ∧ s.env_id_counter = (0,0,1) ∧ has_repl_flag (TL cl) ∧ wfcl cl ∧
  wfFS fs ∧ STD_streams fs ∧ hasFreeFD fs ∧ prog_syntax_ok compiler_arm8_prog ∧
  file_content fs «config_enc_str.txt» = SOME (encode_backend_config conf) ⇒
  Fail ∉ semantics_prog (init_state (basis_ffi ext cl fs) with eval_state := SOME s) init_env compiler_arm8_prog -/
theorem semantics_prog_compiler_arm8_prog (s : source_eval_state) (conf : config) (cl : List mlstring) (fs : IO_fs) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) :
    ¬source_eval_state.initialised s ∧
        source_eval_state.init_ok s (BACKEND_CONFIG_v conf)
            (compiler_fun_cl (COMPILER_MAINPROG_COMPILER_HOST_v compiler_host.HostArm8)) ∧
          source_eval_state.decode_decs s = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
            source_eval_state.env_id_counter s = (0, 0, 1) ∧
              has_repl_flag (TL cl) ∧
                wfcl cl ∧
                  wfFS fs ∧
                    STD_streams fs ∧
                      CARD (LIST_TO_SET (MAP Prod.fst (IO_fs.infds fs))) < MIN (IO_fs.maxFD fs) (256 ^ 8) ∧
                        prog_syntax_ok compiler_arm8_prog ∧
                          file_content fs (implode (lit "config_enc_str.txt")) = some (encode_backend_config conf) →
      ¬IN Fail (semantics_prog { init_state (basis_ffi ext cl fs) with eval_state := some s } init_env compiler_arm8_prog) := by
  replayed_by_kernel

/- HOL4: safe_dec = every_dec safe_dec' -/
theorem safe_dec_thm : safe_dec = every_dec safe_dec' := by
  replayed

/- HOL4: safe_exp = every_exp safe_exp' -/
theorem safe_exp_thm : safe_exp = every_exp safe_exp' := by
  replayed

/- HOL4: MAP SND [] = [] ∧ MAP SND ((x1,x2)::xs) = x2::MAP SND xs -/
theorem MAP_SND {δ γ β α : Type} [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (x1 : δ) (x2 : γ) (xs : List (δ × γ)) :
    (MAP (Prod.snd : β × α → α) [] : List α) = [] ∧ MAP Prod.snd ((x1, x2) :: xs) = x2 :: MAP Prod.snd xs := by
  replayed

/- HOL4: MAP (SND ∘ SND) [] = [] ∧ MAP (SND ∘ SND) ((x1,x2,x3)::xs) = x3::MAP (SND ∘ SND) xs -/
theorem MAP_SND_SND {φ ε δ γ β α : Type} [Nonempty φ] [Nonempty ε] [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (x1 : ε) (x2 : φ) (x3 : δ) (xs : List (ε × φ × δ)) :
    (MAP ((Prod.snd : γ × α → α) ∘ Prod.snd : β × γ × α → α) [] : List α) = [] ∧
      MAP ((Prod.snd : φ × δ → δ) ∘ Prod.snd) ((x1, x2, x3) :: xs) = x3 :: MAP ((Prod.snd : φ × δ → δ) ∘ Prod.snd) xs := by
  replayed




end arm8ReplProof
