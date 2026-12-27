import CakeML.Compiler.Backend.BackendPasses
import CakeML.Compiler.CompilerCommon

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_commonProg
open HOL
open compiler_common (is_error_msg)
open ml_translator (force_out_of_memory_error)
open mlstring (empty_ffi implode mlstring)

/- HOL4: ∀e. nonzero_exit_code_for_error_msg e =
      if is_error_msg e then (let a = empty_ffi «nonzero_exit» in force_out_of_memory_error ()) else () -/
def nonzero_exit_code_for_error_msg (e : mlstring) : Unit :=
  if is_error_msg e then
    let a := empty_ffi (implode (lit "nonzero_exit"));
    force_out_of_memory_error PUnit.unit
  else PUnit.unit

end compiler_commonProg

namespace compiler_commonProg
open HOL
open ast (dec)
open backend_common (metadata)
open backend_passes (any_prog to_bvl_all)
open bvl (exp)
open bvl_inline (remove_ticks tick_compile_prog)
open mlstring (mlstring)

/- HOL4: ∀v76 v77.
    backend_passes_to_bvi_all_side v76 v77 ⇔
    ∀v74 v73.
      to_bvl_all v76 v77 = (v74,v73) ⇒
      ∀v72 v71.
        v73 = (v72,v71) ⇒
        ∀v64 v63.
          tick_compile_prog v72.bvl_conf.inline_size_limit LN v71 = (v64,v63) ⇒
          ∀v62.
            MEM v62 v63 ⇒
            ∀v61 v60. v62 = (v61,v60) ⇒ ∀v59 v58. v60 = (v59,v58) ⇒ ∀v57 v56. v58 = (v57,v56) ⇒ remove_ticks [v57] ≠ [] -/
def backend_passes_to_bvi_all_side (v76 : backend.config) (v77 : List dec) : Prop :=
  ∀ (v74 : List (mlstring × any_prog)) (v73 : backend.config × List (Nat × Nat × exp × metadata)),
    to_bvl_all v76 v77 = (v74, v73) →
      ∀ (v72 : backend.config) (v71 : List (Nat × Nat × exp × metadata)),
        v73 = (v72, v71) →
          ∀ (v64 : spt (Nat × exp)) (v63 : List (Nat × Nat × exp × metadata)),
            tick_compile_prog (bvl_to_bvi.recordtype.config.seldef.inline_size_limit (backend.config.bvl_conf v72)) LN
                  v71 =
                (v64, v63) →
              ∀ (v62 : Nat × Nat × exp × metadata),
                MEM v62 v63 →
                  ∀ (v61 : Nat) (v60 : Nat × exp × metadata),
                    v62 = (v61, v60) →
                      ∀ (v59 : Nat) (v58 : exp × metadata),
                        v60 = (v59, v58) → ∀ (v57 : exp) (v56 : metadata), v58 = (v57, v56) → ¬remove_ticks [v57] = []

end compiler_commonProg

namespace compiler_commonProg
open HOL
open ast (dec)
open backend (config)

/- HOL4: backend_passes_to_bvi_all_side c p -/
theorem backend_passes_to_bvi_all_side_thm (c : config) (p : List dec) : backend_passes_to_bvi_all_side c p := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e _ _ h
  have hl := bvl_inline.LENGTH_remove_ticks [e]
  rw [h] at hl
  contradiction

end compiler_commonProg
