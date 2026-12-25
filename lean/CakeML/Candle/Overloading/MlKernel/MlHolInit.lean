import CakeML.Candle.Overloading.MlKernel.MlHolKernelProg

noncomputable section
open Classical
namespace overloading_ml_hol_init
open HOL mlstring overloading_holKernelProof overloading_holSyntax
open overloading_ml_hol_kernelProg overloading_ml_hol_kernel_funsProg ml_monad_translatorBase

/- HOL4: ∃refs. !p.
      (HOL_STORE refs * GC) (st2heap (p : 'ffi ffi_proj) (candle_init_state (ffi,po))) ∧
      STATE init_ctxt refs -/
theorem kernel_init_thm {φ : Type} [Nonempty φ] (ffi : ffi.ffi_state φ) (po : Nat → Nat → Prop) :
    ∃ refs, ∀ p : cfHeapsBase.ffi_proj φ,
      set_sep.STAR (HOL_STORE refs) cfHeapsBase.GC (cfStore.st2heap p (candle_init_state (ffi,po))) ∧
      STATE init_ctxt refs := by
  let s : overloading_holKernel.hol_refs := ⟨init_type_constants, init_term_constants, init_axioms, init_context⟩
  refine ⟨s, fun p => ⟨?_, rfl, RTC.refl _, rfl, rfl, rfl⟩⟩
  exact INIT_HOL_STORE ffi po s p ⟨rfl,rfl,rfl,rfl⟩

end overloading_ml_hol_init
