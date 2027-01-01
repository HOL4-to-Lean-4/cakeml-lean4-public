import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32ConfigProofDefs
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Compiler.Backend.Ag32.Ag32Config
import CakeML.Compiler.Encoders.Ag32.Proofs.Ag32TargetProof
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Backend
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Semantics
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Replay.EncoderProofsD2
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_configProof
set_option autoImplicit false
open HOL
open ag32 (ag32_state)
open ag32_config (ag32_backend_config)
open ag32_target (ag32_config)
open asm (asm_config)
open ast (dec)
open backend (compile ffinames_to_string_list)
open backendProof (backend_config_ok mc_init_ok)
open ffi (ExtCall Fail behaviour ffi_state ffiname)
open labLang (sec)
open lab_to_target (find_ffi_names get_shmem_info list_add_if_fresh shmem_info_num)
open lab_to_targetProof (mc_conf_ok)
open misc (the)
open mlstring (mlstring)
open primTypes (prim_sem_env)
open semanticPrimitives (sem_env state v)
open semantics (semantics_prog)
open semanticsProps (extend_with_resource_limit)
open targetSem (installed machine_config machine_sem)

/- HOL4: backend_config_ok ag32_config ag32_backend_config -/
theorem ag32_backend_config_ok : backend_config_ok ag32_config ag32_backend_config := by replayed

/- HOL4: is_ag32_machine_config mc ⇒ mc_conf_ok mc -/
theorem ag32_machine_config_ok (mc : machine_config (Fin 32) ag32_state
  (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop)) :
    is_ag32_machine_config mc → mc_conf_ok mc := by replayed

/- HOL4: is_ag32_machine_config mc ⇒ mc_init_ok ag32_config ag32_backend_config mc -/
theorem ag32_init_ok (mc : machine_config (Fin 32) ag32_state
  (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop)) :
    is_ag32_machine_config mc → mc_init_ok ag32_config ag32_backend_config mc := by replayed

/- HOL4: is_ag32_machine_config mc ⇒
  compile ag32_config ag32_backend_config prog = SOME (bytes,bitmaps,c') ⇒
  (let
     (s,env) = THE (prim_sem_env ffi)
   in
     ¬semantics_prog s env prog Fail ∧
     installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (2,4) mc c'.lab_conf.shmem_extra ms ⇒
     machine_sem mc ffi ms ⊆ extend_with_resource_limit (semantics_prog s env prog)) -/
theorem ag32_compile_correct {ffiT : Type} [Nonempty ffiT] (mc : machine_config (Fin 32) ag32_state
  (word (Fin 32) × (word (Fin 6) → word (Fin 32)) × (word (Fin 32) × word (Fin 8) → Prop) × Prop × Prop)) (prog : List dec) (bytes : List (word (Fin 8))) (bitmaps : List Nat) (c' : backend.config) (cbspace : Nat) (data_sp : Nat) (ms : ag32_state) (ffi : ffi_state ffiT) :
    is_ag32_machine_config mc →
      compile ag32_config ag32_backend_config prog = some (bytes, bitmaps, c') →
        let (s, env) := THE (prim_sem_env ffi);
        ¬semantics_prog s env prog Fail ∧
            installed bytes cbspace bitmaps data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c')) (2, 4)
              mc (lab_to_target.config.shmem_extra (backend.config.lab_conf c')) ms →
          SUBSET (machine_sem mc ffi ms) (extend_with_resource_limit (semantics_prog s env prog)) := by replayed

/- HOL4: ∀xs c l1 l2. get_shmem_info xs c l1 l2 = (t1,t2) ∧ LENGTH l1 = LENGTH l2 ⇒ LENGTH t1 = LENGTH t2 -/
theorem get_shmem_info_LENGTH (t1 : List ffiname) (t2 : List shmem_info_num) (xs : List sec) (c : Nat) (l1 : List ffiname) (l2 : List shmem_info_num) :
    get_shmem_info xs c l1 l2 = (t1, t2) ∧ LENGTH l1 = LENGTH l2 → LENGTH t1 = LENGTH t2 := by replayed

/- HOL4: ∀xs x p. p x ∧ EVERY p xs ⇒ EVERY p (list_add_if_fresh x xs) -/
theorem IMP_EVERY_list_add_if_fresh {α : Type} [Nonempty α] (xs : List α) (x : α) (p : α → Prop) :
    p x ∧ EVERY p xs → EVERY p (list_add_if_fresh x xs) := by replayed

/- HOL4: ∀xs. EVERY (λx. ∃i. ExtCall i = x) (find_ffi_names xs) -/
theorem find_ffi_names_ExtCall (xs : List sec) : EVERY (fun x => ∃ i, ExtCall i = x) (find_ffi_names xs) := by replayed

/- HOL4: ∀xs. EVERY (λx. ∃i. ExtCall i = x) xs ⇒ xs = MAP ExtCall (ffinames_to_string_list xs) -/
theorem MAP_ExtCall_ffinames (xs : List ffiname) :
    EVERY (fun x => ∃ i, ExtCall i = x) xs → xs = MAP ExtCall (ffinames_to_string_list xs) := by replayed

/- HOL4: compile asm_conf c p = SOME (b,d,c1) ∧ c1.lab_conf.shmem_extra = [] ∧ f ≠ [] ∧ c.lab_conf.ffi_names = NONE ∧
  ffinames_to_string_list (the [] c1.lab_conf.ffi_names) = f ⇒
  c1.lab_conf.ffi_names = SOME (MAP ExtCall f) -/
theorem compile_imp_ffi_names (asm_conf : asm_config) (c : backend.config) (p : List dec) (b : List (word (Fin 8))) (d : List Nat) (c1 : backend.config) (f : List mlstring) :
    compile asm_conf c p = some (b, d, c1) ∧
        lab_to_target.config.shmem_extra (backend.config.lab_conf c1) = [] ∧
          ¬f = [] ∧
            lab_to_target.config.ffi_names (backend.config.lab_conf c) = none ∧
              ffinames_to_string_list (the [] (lab_to_target.config.ffi_names (backend.config.lab_conf c1))) = f →
      lab_to_target.config.ffi_names (backend.config.lab_conf c1) = some (MAP ExtCall f) := by replayed

end ag32_configProof
