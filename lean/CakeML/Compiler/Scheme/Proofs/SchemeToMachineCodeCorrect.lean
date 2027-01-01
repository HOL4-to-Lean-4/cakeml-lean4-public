import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Scheme.SchemeAst
import CakeML.Compiler.Scheme.SchemeSemantics
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Compiler.Scheme.Proofs.SchemeToCakeProof
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Semantics.PrimTypes
import CakeML.Compiler.Scheme.Proofs.SchemeCompileCorrect
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.Semantics
import CakeML.Semantics.Evaluate
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Translator.MlProg
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.Semantics.TargetSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_to_machine_code_correct
open HOL
open asm (asm_config)
open ast (dec)
open backend (compile)
open backendProof (backend_config_ok heap_regs mc_init_ok)
open ffi (Diverge ExtCall Fail IO_event Success Terminate behaviour ffi_state ffiname io_event outcome)
open lab_to_target (shmem_info_num)
open lab_to_targetProof (mc_conf_ok)
open ml_prog (init_env init_state)
open mlstring (explode implode mlstring)
open primTypes (prim_sem_env)
open scheme_ast (exp val)
open scheme_compileCorrect (scheme_out_oracle v_to_string)
open scheme_semantics (scheme_res scheme_semantics_prog)
open scheme_to_cake (codegen static_scope_check)
open semanticPrimitives (result sem_env source_eval_state state store_v v)
open semantics (evaluate_prog_with_clock semantics_determ semantics_prog)
open semanticsProps (extend_with_resource_limit)
open targetSem (installed machine_config machine_sem)

/- HOL4: prim_sem_env scheme_out_oracle = SOME (init_state scheme_out_oracle,init_env) -/
theorem prim_sem_env_eq : prim_sem_env scheme_out_oracle = some (init_state scheme_out_oracle, init_env) := by
  exact primSemEnv.prim_sem_env_eq scheme_out_oracle

/- HOL4: s.eval_state = NONE ⇒ evaluate_prog_with_clock (s with eval_oracle := eo) env k p = evaluate_prog_with_clock s env k p -/
theorem evaluate_prog_with_clock_eval_oracle {α : Type} [Nonempty α] (s : state α) (eo : Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v → Prop × (v → List (store_v v) → (Nat → Nat → Prop) → Nat)) (env : sem_env v) (k : Nat) (p : List dec) :
    state.eval_state s = none →
      evaluate_prog_with_clock { s with eval_oracle := eo } env k p = evaluate_prog_with_clock s env k p := by
  intro h
  have := (evaluateProps.eval_no_eval_oracle eo).2.2 { s with clock := k } env p _ _ ⟨rfl, h⟩
  simp only [evaluate_prog_with_clock]
  erw [this.2]

/- HOL4: s.eval_state = NONE ⇒ semantics_determ (s with eval_oracle := eo) env p = semantics_determ s env p -/
theorem semantics_determ_eval_oracle {α : Type} [Nonempty α] (s : state α) (eo : Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v → Prop × (v → List (store_v v) → (Nat → Nat → Prop) → Nat)) (env : sem_env v) (p : List dec) :
    state.eval_state s = none → semantics_determ { s with eval_oracle := eo } env p = semantics_determ s env p := by
  intro h
  funext x
  cases x <;> simp only [semantics_determ, evaluate_prog_with_clock_eval_oracle s eo env _ p h]

/- HOL4: (∀po. semantics_determ (s with ptr_eq_oracle := po) env p b) ∧ s.eval_state = NONE ⇒ (semantics_prog s env p Fail ⇔ b = Fail) ∧ semantics_prog s env p = {b} -/
theorem semantics_prog_sing {α : Type} [Nonempty α] (s : state α) (env : sem_env v) (p : List dec) (b : behaviour) :
    (∀ (po : Nat → Nat → Prop), semantics_determ { s with ptr_eq_oracle := po } env p b) ∧ state.eval_state s = none →
      semantics_prog s env p Fail = (b = Fail) ∧ semantics_prog s env p = INSERT b EMPTY := by
  rintro ⟨h, hs⟩
  have key : ∀ x, semantics_prog s env p x ↔ x = b := by
    intro x
    constructor
    · rintro ⟨po, eo, hx⟩
      have hx : semantics_determ { s with ptr_eq_oracle := po } env p x := by
        rwa [← semantics_determ_eval_oracle { s with ptr_eq_oracle := po } eo env p hs]
      exact semanticsProps.semantics_determ_deterministic _ _ _ _ _ ⟨hx, h po⟩
    · rintro rfl
      exact ⟨s.ptr_eq_oracle, s.eval_oracle, h _⟩
  refine ⟨propext ((key Fail).trans eq_comm), funext fun x => propext ((key x).trans ?_)⟩
  exact ⟨Or.inl, fun h => h.elim id False.elim⟩

/- HOL4: compile asm_conf c cml_prog = SOME (bytes,bitmaps,c') ⇒
  ¬semantics_prog (init_state scheme_out_oracle) init_env cml_prog Fail ∧ backend_config_ok asm_conf c ∧ mc_conf_ok mc ∧ mc_init_ok asm_conf c mc ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs c.stack_conf.reg_names) mc c'.lab_conf.shmem_extra ms ⇒
  machine_sem mc scheme_out_oracle ms ⊆ extend_with_resource_limit (semantics_prog (init_state scheme_out_oracle) init_env cml_prog) -/
theorem compile_correct_inst {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (asm_conf : asm_config) (c : backend.config) (cml_prog : List dec) (bytes : List (word (Fin 8))) (bitmaps : List Nat) (c' : backend.config) (mc : machine_config α β γ) (cbspace : Nat) (data_sp : Nat) (ms : β) :
    compile asm_conf c cml_prog = some (bytes, bitmaps, c') →
      ¬semantics_prog (init_state scheme_out_oracle) init_env cml_prog Fail ∧
          backend_config_ok asm_conf c ∧
            mc_conf_ok mc ∧
              mc_init_ok asm_conf c mc ∧
                installed bytes cbspace bitmaps data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c'))
                  (heap_regs (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c))) mc
                  (lab_to_target.config.shmem_extra (backend.config.lab_conf c')) ms →
        SUBSET (machine_sem mc scheme_out_oracle ms)
          (extend_with_resource_limit (semantics_prog (init_state scheme_out_oracle) init_env cml_prog)) := by
  have h := backendProof.compile_correct (ffi := scheme_out_oracle) asm_conf c cml_prog bytes bitmaps c' mc cbspace data_sp ms
  rw [prim_sem_env_eq] at h
  exact h

/- HOL4: scheme_semantics_prog prog (STerminate v) ∧ static_scope_check prog = INR prog ∧ codegen prog = INR cml_prog ⇒
  compile asm_conf c cml_prog = SOME (bytes,bitmaps,c') ∧ backend_config_ok asm_conf c ∧ mc_conf_ok mc ∧
  mc_init_ok asm_conf c mc ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs c.stack_conf.reg_names) mc
    c'.lab_conf.shmem_extra ms ⇒
  machine_sem mc scheme_out_oracle ms ⊆ extend_with_resource_limit {Terminate Success [v_to_string v]} -/
theorem scheme_to_machine_code_value_terminates {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (prog : exp) (v : val) (cml_prog : List dec) (asm_conf : asm_config) (c : backend.config) (bytes : List (word (Fin 8))) (bitmaps : List Nat) (c' : backend.config) (mc : machine_config β γ δ) (cbspace : Nat) (data_sp : Nat) (ms : γ) :
    scheme_semantics_prog prog (scheme_res.STerminate v) ∧
        static_scope_check prog = Sum.inr prog ∧ (codegen prog : α ⊕ List dec) = Sum.inr cml_prog →
      compile asm_conf c cml_prog = some (bytes, bitmaps, c') ∧
          backend_config_ok asm_conf c ∧
            mc_conf_ok mc ∧
              mc_init_ok asm_conf c mc ∧
                installed bytes cbspace bitmaps data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c'))
                  (heap_regs (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c))) mc
                  (lab_to_target.config.shmem_extra (backend.config.lab_conf c')) ms →
        SUBSET (machine_sem mc scheme_out_oracle ms)
          (extend_with_resource_limit (INSERT (Terminate Success [v_to_string v]) EMPTY)) := by
  intro h hc
  have hd := fun po => scheme_compileCorrect.scheme_semantics_preservation_value_terminates prog cml_prog v () () po h
  obtain ⟨hf, hp⟩ := semantics_prog_sing (init_state scheme_out_oracle) init_env cml_prog _ ⟨hd, rfl⟩
  have := compile_correct_inst asm_conf c cml_prog bytes bitmaps c' mc cbspace data_sp ms hc.1 ⟨by simp [hf], hc.2⟩
  rwa [hp] at this

/- HOL4: scheme_semantics_prog prog (SError s) ∧ static_scope_check prog = INR prog ∧ codegen prog = INR cml_prog ⇒
  compile asm_conf c cml_prog = SOME (bytes,bitmaps,c') ∧ backend_config_ok asm_conf c ∧ mc_conf_ok mc ∧
  mc_init_ok asm_conf c mc ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs c.stack_conf.reg_names) mc
    c'.lab_conf.shmem_extra ms ⇒
  machine_sem mc scheme_out_oracle ms ⊆
  extend_with_resource_limit {Terminate Success [IO_event (ExtCall «scheme_out») (MAP (n2w ∘ ORD) (explode s)) []]} -/
theorem scheme_to_machine_code_exception_terminates {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (prog : exp) (s : mlstring) (cml_prog : List dec) (asm_conf : asm_config) (c : backend.config) (bytes : List (word (Fin 8))) (bitmaps : List Nat) (c' : backend.config) (mc : machine_config β γ δ) (cbspace : Nat) (data_sp : Nat) (ms : γ) :
    scheme_semantics_prog prog (scheme_res.SError s) ∧
        static_scope_check prog = Sum.inr prog ∧ (codegen prog : α ⊕ List dec) = Sum.inr cml_prog →
      compile asm_conf c cml_prog = some (bytes, bitmaps, c') ∧
          backend_config_ok asm_conf c ∧
            mc_conf_ok mc ∧
              mc_init_ok asm_conf c mc ∧
                installed bytes cbspace bitmaps data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c'))
                  (heap_regs (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c))) mc
                  (lab_to_target.config.shmem_extra (backend.config.lab_conf c')) ms →
        SUBSET (machine_sem mc scheme_out_oracle ms)
          (extend_with_resource_limit
            (INSERT (Terminate Success [IO_event (ExtCall (implode (lit "scheme_out"))) (MAP (n2w ∘ ORD) (explode s)) []])
              EMPTY)) := by
  intro h hc
  have hd := fun po => scheme_compileCorrect.scheme_semantics_preservation_exception_terminates prog cml_prog s () () po h
  obtain ⟨hf, hp⟩ := semantics_prog_sing (init_state scheme_out_oracle) init_env cml_prog _ ⟨hd, rfl⟩
  have := compile_correct_inst asm_conf c cml_prog bytes bitmaps c' mc cbspace data_sp ms hc.1 ⟨by simp [hf], hc.2⟩
  rwa [hp] at this

/- HOL4: scheme_semantics_prog prog SDiverge ∧ static_scope_check prog = INR prog ∧ codegen prog = INR cml_prog ⇒
  compile asm_conf c cml_prog = SOME (bytes,bitmaps,c') ∧ backend_config_ok asm_conf c ∧ mc_conf_ok mc ∧
  mc_init_ok asm_conf c mc ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs c.stack_conf.reg_names) mc
    c'.lab_conf.shmem_extra ms ⇒
  machine_sem mc scheme_out_oracle ms ⊆ extend_with_resource_limit {Diverge [||]} -/
theorem scheme_to_machine_code_diverges {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (prog : exp) (cml_prog : List dec) (asm_conf : asm_config) (c : backend.config) (bytes : List (word (Fin 8))) (bitmaps : List Nat) (c' : backend.config) (mc : machine_config β γ δ) (cbspace : Nat) (data_sp : Nat) (ms : γ) :
    scheme_semantics_prog prog scheme_res.SDiverge ∧
        static_scope_check prog = Sum.inr prog ∧ (codegen prog : α ⊕ List dec) = Sum.inr cml_prog →
      compile asm_conf c cml_prog = some (bytes, bitmaps, c') ∧
          backend_config_ok asm_conf c ∧
            mc_conf_ok mc ∧
              mc_init_ok asm_conf c mc ∧
                installed bytes cbspace bitmaps data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c'))
                  (heap_regs (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c))) mc
                  (lab_to_target.config.shmem_extra (backend.config.lab_conf c')) ms →
        SUBSET (machine_sem mc scheme_out_oracle ms) (extend_with_resource_limit (INSERT (Diverge LNIL) EMPTY)) := by
  intro h hc
  have hd := fun po => scheme_compileCorrect.scheme_semantics_preservation_diverges prog cml_prog () () () po h
  obtain ⟨hf, hp⟩ := semantics_prog_sing (init_state scheme_out_oracle) init_env cml_prog _ ⟨hd, rfl⟩
  have := compile_correct_inst asm_conf c cml_prog bytes bitmaps c' mc cbspace data_sp ms hc.1 ⟨by simp [hf], hc.2⟩
  rwa [hp] at this

end scheme_to_machine_code_correct
