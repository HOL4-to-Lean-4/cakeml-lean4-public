import CakeML.Prelude.M22Library
import CakeML.CvTranslator.BackendRiscvCvDefs
import CakeML.CvTranslator.BackendCv
import CakeML.CvTranslator.BackendWordCv
import CakeML.Compiler.Backend.CvCompute.BackendRiscv
import CakeML.L3MachineCode.Riscv.Model.Riscv
import CakeML.Compiler.Encoders.Riscv.RiscvTarget
import CakeML.CvTranslator.ToDataCv
import CakeML.Compiler.Backend.Riscv.ExportRiscv
import CakeML.Compiler.Backend.Riscv.RiscvConfig
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.DataToWord
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabLang
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.WordLang
import CakeML.Replay.EncoderProofsC0
import CakeML.Replay.ReplayedByKernel
import CakeML.Replay.EncoderProofsD2
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_riscv_cv
set_option autoImplicit false
open HOL
open asm (asm)
open backend_common (Metadata Stub annotation metadata)
open backend_riscv (fp_reg_ok_riscv)
open data_to_word (config stub_names stubs stubs_md)
open export_riscv (export_func)
open ffi (ffiname)
open labLang (line sec)
open misc (app_list)
open mlstring (implode mlstring)
open wordLang (exp prog)

/- HOL4: ∀x y s. x ∈ y INSERT s ⇔ x = y ∨ x ∈ s -/
theorem IN_INSERT {α : Type} [Nonempty α] (x : α) (y : α) (s : α → Prop) :
    IN x (INSERT y s) = (x = y ∨ IN x s) := by replayed

/- HOL4: ∀x. x ∉ ∅ -/
theorem NOT_IN_EMPTY {α : Type} [Nonempty α] (x : α) : ¬IN x EMPTY := by replayed

/- HOL4: v2w [b] = if b then 1w else 0w -/
theorem v2w_sing {α : Type} [Nonempty α] (b : Prop) : (v2w [b] : word α) = if b then n2w 1 else n2w 0 := by replayed

/- HOL4: ∀v. riscv_ast_pre v -/
theorem riscv_ast_pre_thm (v : asm) : riscv_ast_pre v := by replayed

/- HOL4: ∀perf v bs kf. comp_riscv_pre perf v bs kf -/
theorem comp_riscv_pre_thm (perf : Prop) (v : prog) (bs : app_list Nat × Nat) (kf : Nat × Nat × Nat) :
    comp_riscv_pre perf v bs kf := by
  apply comp_riscv_pre.rule1
  all_goals
    intros
    subst_vars
    exact comp_riscv_pre_thm _ _ _ _
termination_by sizeOf v
decreasing_by
  all_goals
    subst_vars
    simp
    try omega

/- HOL4: ∀perf k v bitmaps. compile_word_to_stack_riscv_pre perf k v bitmaps -/
theorem compile_word_to_stack_riscv_pre_thm (perf : Prop) (k : Nat) (v : List (Nat × Nat × prog × metadata)) (bitmaps : app_list Nat × Nat) :
    compile_word_to_stack_riscv_pre perf k v bitmaps := by replayed

/- HOL4: ¬fp_reg_ok_riscv d -/
theorem fp_reg_ok_riscv_def (d : Nat) : ¬fp_reg_ok_riscv d := by replayed

/- HOL4: ∀labs ffis pos v0 v. enc_lines_again_riscv_pre labs ffis pos v0 v -/
theorem enc_lines_again_riscv_pre_thm (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (v0 : List line) (v : List line × Prop) :
    enc_lines_again_riscv_pre labs ffis pos v0 v := by replayed

/- HOL4: ∀pos labs ffis v. enc_secs_again_riscv_pre pos labs ffis v -/
theorem enc_secs_again_riscv_pre_thm (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (v : List sec) :
    enc_secs_again_riscv_pre pos labs ffis v := by replayed

/- HOL4: ∀clock pos init_labs ffis sec_list. remove_labels_loop_riscv_pre clock pos init_labs ffis sec_list -/
theorem remove_labels_loop_riscv_pre_thm (clock : Nat) (pos : Nat) (init_labs : spt (spt Nat)) (ffis : List ffiname) (sec_list : List sec) :
    remove_labels_loop_riscv_pre clock pos init_labs ffis sec_list := by replayed

/- HOL4: ∀v acc. get_forced_riscv_pre v acc -/
theorem get_forced_riscv_pre_thm (v : prog) (acc : List (Nat × Nat)) : get_forced_riscv_pre v acc := by replayed

/- HOL4: ∀bits v tar temp. inst_select_exp_riscv_pre bits tar temp v -/
theorem inst_select_exp_riscv_pre_thm (bits : Nat) (v : exp) (tar : Nat) (temp : Nat) :
    inst_select_exp_riscv_pre bits tar temp v := by replayed

/- HOL4: ∀bits v temp. inst_select_riscv_pre bits temp v -/
theorem inst_select_riscv_pre_thm (bits : Nat) (v : prog) (temp : Nat) : inst_select_riscv_pre bits temp v := by replayed

/- HOL4: ∀v. each_inlogic_riscv_pre v -/
theorem each_inlogic_riscv_pre_thm {β α : Type} [Nonempty β] [Nonempty α] (v : List ((α × Nat × prog × β) × Option (spt Nat))) :
    each_inlogic_riscv_pre v := by replayed

/- HOL4: ∀data_conf.
    stubs_md data_conf = MAP (λ(n,arg_count,p). (n,arg_count,p,Metadata (case ALOOKUP (stub_names ()) n of NONE => «» | SOME s => s) [Stub])) (stubs data_conf) -/
theorem stubs_md_def (data_conf : config) :
    stubs_md data_conf =
      MAP
        (fun (n, (arg_count, p)) =>
          (n, arg_count, p,
            Metadata
              (match ALOOKUP (stub_names ()) n with
              | none => implode []
              | some s => s)
              [Stub]))
        (stubs data_conf) := by replayed_by_kernel

/- HOL4: ∀xs e. export_funcs_alt xs e = FOLDL export_func e xs -/
theorem export_funcs_alt_thm {α β : Type} [Nonempty α] [Nonempty β] (xs : List (mlstring × mlstring × α × β)) (e : app_list mlstring) :
    export_funcs_alt xs e = FOLDL export_func e xs := by replayed

end backend_riscv_cv
