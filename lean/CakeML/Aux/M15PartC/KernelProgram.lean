/-
  Auxiliary (part M15C): evaluation of the program of the kernel (overloading version), in both forms
  (`overloading_ml_hol_kernelProg` and `overloading_candle_kernelProg`), by the rules of `CakeML.Aux.M15PartC.Programs`.
-/
import CakeML.Candle.Overloading.MlKernel.MlHolKernelFunsProg
import CakeML.Aux.M15PartC.Programs

noncomputable section
open Classical
namespace Aux.M15PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open overloading_ml_hol_kernel_funsProg
open basisProg (basisProg_env_9)

theorem merge_write_mod (n : mlstring) (a b : sem_env v) : merge_env (write_mod n a empty_env) b = write_mod n a b := by
  cases a with | mk c v => cases b with | mk c' v' => cases c; cases v; cases c'; cases v'; rfl

/-- the module `Kernel` after the basis -/
theorem run_kernel {α : Type} {ffi : ffi_state α} {po : Nat → Nat → Prop} {ds : List dec} {R : sem_env v}
    {t : semanticPrimitives.state α}
    (h : Run (merge_env basisProg_env_9 init_env) (basisProg.basisProg_st_0 (ffi,po)) empty_env ds R t) :
    Decls init_env { init_state ffi with ptr_eq_oracle := po } (basisProg.basis ++ [Dmod (mlit "Kernel") ds])
      (write_mod (mlit "Kernel") R basisProg_env_9) t := by
  obtain ⟨e,h,rfl⟩ := h
  rw [(merge_env_empty_env _).2] at h
  rw [(merge_env_empty_env _).1]
  exact (Decls_APPEND ..).mpr ⟨_,_,_,basisProg.basis_Decls_thm ffi po,(Decls_Dmod ..).mpr ⟨_,_,h,rfl,rfl⟩,
    (merge_write_mod ..).symm⟩

/-- the value of a constant -/
macro "run_const" : tactic => `(tactic|
  repeat first
    | exact val_lit | exact val_con0 rfl | (apply val_con1 rfl) | (apply val_con2 rfl) | (apply val_pair))

/-- the initial constants and references of the kernel -/
macro "run_store" ffi:term:max po:term:max : tactic => `(tactic| (
  apply run_val (w := init_type_constants_v) (h' := (rfl : ml_hol_kernel_funsProg_env_6 = _))
  · run_const
  · rfl
  refine run_ref rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env_7 = _)
  apply run_val (w := init_term_constants_v) (h' := (rfl : ml_hol_kernel_funsProg_env_8 = _))
  · run_const
  · simp [init_term_constants_v, init_term_constants, overloading_holKernel.aty, ml_translator.LIST_v, ml_translator.PAIR_v,
      TYPE_v, ml_translator.STRING_v]
  refine run_ref rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env_9 = _)
  refine run_val (w := init_axioms_v) (val_con0 rfl) rfl ?_ (rfl : ml_hol_kernel_funsProg_env_10 = _)
  refine run_ref rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env_11 = _)
  apply run_val (w := init_context_v) (h' := (rfl : ml_hol_kernel_funsProg_env_12 = _))
  · run_const
  · simp [init_context_v, init_context, overloading_holSyntax.init_ctxt, ml_translator.LIST_v, ml_translator.PAIR_v, TYPE_v,
      UPDATE_v, ml_translator.STRING_v, ml_translator.NUM_v, ml_translator.INT_v]
  refine run_ref (s' := ml_hol_kernel_funsProg_st_13 ($ffi,$po)) rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env_13 = _)
  run_decls <;> rfl))

/-- the declarations of the kernel; `M` is the environment of the declarations after the local ones -/
macro "run_program" ffi:term:max po:term:max M:term:max : tactic => `(tactic| (
  refine run_type rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env = _)
  refine run_type rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env_0 = _)
  refine run_exn ?_ rfl (rfl : ml_hol_kernel_funsProg_env_1 = _)
  refine run_exn ?_ rfl (rfl : ml_hol_kernel_funsProg_env_2 = _)
  refine run_type rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env_3 = _)
  refine run_type rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env_4 = _)
  refine run_type rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env_5 = _)
  refine run_local (s' := ml_hol_kernel_funsProg_st_13 ($ffi,$po)) (M := $M) (L := ml_hol_kernel_funsProg_env_21) rfl ?_ ?_
  · run_decls
    all_goals first
      | rfl
      | (refine run_type (s' := ml_hol_kernel_funsProg_st_14 ($ffi,$po)) rfl ?_ rfl (rfl : ml_hol_kernel_funsProg_env_127 = _)
         run_decls <;> rfl)
  · run_store $ffi $po))
end Aux.M15PartC
