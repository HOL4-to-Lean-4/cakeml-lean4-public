import CakeML.Aux.PartA.Concat
import CakeML.Prelude.M22Library
import CakeML.CvTranslator.BackendArm8CvDefs
import CakeML.CvTranslator.BackendCv
import CakeML.CvTranslator.BackendWordCv
import CakeML.Compiler.Backend.CvCompute.BackendArm8
import CakeML.L3MachineCode.Arm8.Model.Arm8
import CakeML.Compiler.Encoders.Arm8.Arm8Target
import CakeML.CvTranslator.ToDataCv
import CakeML.Compiler.Backend.Arm8.ExportArm8
import CakeML.Compiler.Backend.Arm8.Arm8Config
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.DataToWord
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabLang
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.WordLang
import CakeML.Replay.EncoderProofsE0
import CakeML.Replay.ReplayedByKernel
import CakeML.Replay.EncoderProofsH24
import CakeML.Replay.EncoderProofsH25
import CakeML.Replay.EncoderProofsH26
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_arm8_cv
set_option autoImplicit false
open HOL
open arm8 (CountTrailing LoadStore Ones e_sf)
open asm (asm)
open backend_arm8 (fp_reg_ok_arm8)
open backend_common (Metadata Stub annotation metadata)
open data_to_word (config stub_names stubs stubs_md)
open export_arm8 (export_func)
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

/- HOL4: ∀w. word_len w = dimindex (:α) -/
theorem word_len {α : Type} [Nonempty α] (w : word α) : word_len w = dimindex α := by replayed

/- HOL4: v2w [b] = if b then 1w else 0w -/
theorem v2w_sing {α : Type} [Nonempty α] (b : Prop) : (v2w [b] : word α) = if b then n2w 1 else n2w 0 := by replayed

/- HOL4: ∀i. e_load_store_pre i -/
theorem e_load_store_pre_thm (i : LoadStore) : e_load_store_pre i := by
  refine e_load_store_pre.rule1 i ?_
  intros
  rename_i h
  intro hn
  have h1 := h.1
  rw [hn] at h1
  exact h1

/- HOL4: ∀sf. e_sf sf = 0w -/
theorem e_sf_word32_F (sf : word (Fin 32)) : e_sf sf = n2w 0 := by
  have h : ¬ (HOL.word_len (n2w 0 : word (Fin 32)) = 64) := by
    simp [HOL.word_len, Aux.dimindex_fin 32 (by decide)]
  unfold arm8.e_sf
  simp [h, v2w]

/- HOL4: ∀sf. e_sf sf = 1w -/
theorem e_sf_word64_T (sf : word (Fin 64)) : e_sf sf = n2w 1 := by
  have h : HOL.word_len (n2w 0 : word (Fin 64)) = 64 := by
    simp [HOL.word_len, Aux.dimindex_fin 64 (by decide)]
  unfold arm8.e_sf
  simp [h, v2w]

/- HOL4: ∀w. HighestSetBit_pre w -/
theorem HighestSetBit_pre_thm (w : word (Fin 7)) : HighestSetBit_pre w := by replayed

/- HOL4: v2w (Ones n) = n2w (2 ** n − 1) -/
theorem cv_inline_v2w_Ones (n : Nat) : (v2w (Ones n) : word (Fin 6)) = n2w ((2 : Nat) ^ n - (1 : Nat)) := by replayed

/- HOL4: ∀w. CountTrailing (T,w) = CountTrailing_T w -/
theorem cv_inline_CountTrailing_T {α : Type} [Nonempty α] (w : word α) :
    CountTrailing (True, w) = CountTrailing_T w := by replayed

/- HOL4: ∀w. CountTrailing (F,w) = if w = -1w then 0 else CountTrailing_F w -/
theorem cv_inline_CountTrailing_F {α : Type} [Nonempty α] (w : word α) :
    CountTrailing (False, w) = if w = word_2comp (n2w 1) then 0 else CountTrailing_F w := by replayed

/- HOL4: ∀v. arm8_ast_pre v -/
theorem arm8_ast_pre_thm (v : asm) : arm8_ast_pre v := by replayed

/- HOL4: ∀perf v bs kf. comp_arm8_pre perf v bs kf -/
theorem comp_arm8_pre_thm (perf : Prop) (v : prog) (bs : app_list Nat × Nat) (kf : Nat × Nat × Nat) :
    comp_arm8_pre perf v bs kf := by
  apply comp_arm8_pre.rule1
  all_goals
    intros
    subst_vars
    exact comp_arm8_pre_thm _ _ _ _
termination_by sizeOf v
decreasing_by
  all_goals
    subst_vars
    simp
    try omega

/- HOL4: ∀perf k v bitmaps. compile_word_to_stack_arm8_pre perf k v bitmaps -/
theorem compile_word_to_stack_arm8_pre_thm (perf : Prop) (k : Nat) (v : List (Nat × Nat × prog × metadata)) (bitmaps : app_list Nat × Nat) :
    compile_word_to_stack_arm8_pre perf k v bitmaps := by replayed

/- HOL4: fp_reg_ok_arm8 d ⇔ d < 32 -/
theorem fp_reg_ok_arm8_def (d : Nat) : fp_reg_ok_arm8 d = (d < 32) := by replayed

/- HOL4: ∀labs ffis pos v0 v. enc_lines_again_arm8_pre labs ffis pos v0 v -/
theorem enc_lines_again_arm8_pre_thm (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (v0 : List line) (v : List line × Prop) :
    enc_lines_again_arm8_pre labs ffis pos v0 v := by replayed

/- HOL4: ∀pos labs ffis v. enc_secs_again_arm8_pre pos labs ffis v -/
theorem enc_secs_again_arm8_pre_thm (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (v : List sec) :
    enc_secs_again_arm8_pre pos labs ffis v := by replayed

/- HOL4: ∀clock pos init_labs ffis sec_list. remove_labels_loop_arm8_pre clock pos init_labs ffis sec_list -/
theorem remove_labels_loop_arm8_pre_thm (clock : Nat) (pos : Nat) (init_labs : spt (spt Nat)) (ffis : List ffiname) (sec_list : List sec) :
    remove_labels_loop_arm8_pre clock pos init_labs ffis sec_list := by replayed

/- HOL4: ∀v acc. get_forced_arm8_pre v acc -/
theorem get_forced_arm8_pre_thm (v : prog) (acc : List (Nat × Nat)) : get_forced_arm8_pre v acc := by replayed

/- HOL4: ∀bits v tar temp. inst_select_exp_arm8_pre bits tar temp v -/
theorem inst_select_exp_arm8_pre_thm (bits : Nat) (v : exp) (tar : Nat) (temp : Nat) :
    inst_select_exp_arm8_pre bits tar temp v := by replayed

/- HOL4: ∀bits v temp. inst_select_arm8_pre bits temp v -/
theorem inst_select_arm8_pre_thm (bits : Nat) (v : prog) (temp : Nat) : inst_select_arm8_pre bits temp v := by replayed

/- HOL4: ∀v. each_inlogic_arm8_pre v -/
theorem each_inlogic_arm8_pre_thm {β α : Type} [Nonempty β] [Nonempty α] (v : List ((α × Nat × prog × β) × Option (spt Nat))) :
    each_inlogic_arm8_pre v := by replayed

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

end backend_arm8_cv
