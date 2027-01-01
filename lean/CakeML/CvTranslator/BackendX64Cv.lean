import CakeML.Prelude.M22Library
import CakeML.CvTranslator.BackendX64CvDefs
import CakeML.CvTranslator.BackendCv
import CakeML.CvTranslator.BackendWordCv
import CakeML.Compiler.Backend.CvCompute.BackendX64
import CakeML.L3MachineCode.X64.Model.X64
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.CvTranslator.ToDataCv
import CakeML.Compiler.Backend.X64.ExportX64
import CakeML.Compiler.Backend.X64.X64Config
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.DataToWord
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabLang
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.WordLang
import CakeML.Replay.EncoderProofsC0
import CakeML.Replay.LoadProofs
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_x64_cv
set_option autoImplicit false
open HOL
open backend_common (Metadata Stub annotation metadata)
open backend_x64 (fp_reg_ok_x64)
open data_to_word (config stub_names stubs stubs_md)
open export_x64 (export_func)
open ffi (ffiname)
open labLang (line sec)
open misc (app_list)
open mlstring (implode mlstring)
open wordLang (exp prog)
open x64 (Zreg num2Zreg)
open x64_target (total_num2Zreg)

/- HOL4: ∀x y s. x ∈ y INSERT s ⇔ x = y ∨ x ∈ s -/
theorem IN_INSERT {α : Type} [Nonempty α] (x : α) (y : α) (s : α → Prop) :
    IN x (INSERT y s) = (x = y ∨ IN x s) := by replayed

/- HOL4: ∀x. x ∉ ∅ -/
theorem NOT_IN_EMPTY {α : Type} [Nonempty α] (x : α) : ¬IN x EMPTY := by replayed

/- HOL4: total_num2Zreg n =
  if n = 1 then RCX
  else if n = 2 then RDX
  else if n = 3 then RBX
  else if n = 4 then RSP
  else if n = 5 then RBP
  else if n = 6 then RSI
  else if n = 7 then RDI
  else if n = 8 then zR8
  else if n = 9 then zR9
  else if n = 10 then zR10
  else if n = 11 then zR11
  else if n = 12 then zR12
  else if n = 13 then zR13
  else if n = 14 then zR14
  else if n = 15 then zR15
  else RAX -/
theorem total_num2Zreg (n : Nat) :
    x64_target.total_num2Zreg n =
      if n = 1 then Zreg.RCX
      else
        if n = 2 then Zreg.RDX
        else
          if n = 3 then Zreg.RBX
          else
            if n = 4 then Zreg.RSP
            else
              if n = 5 then Zreg.RBP
              else
                if n = 6 then Zreg.RSI
                else
                  if n = 7 then Zreg.RDI
                  else
                    if n = 8 then Zreg.zR8
                    else
                      if n = 9 then Zreg.zR9
                      else
                        if n = 10 then Zreg.zR10
                        else
                          if n = 11 then Zreg.zR11
                          else
                            if n = 12 then Zreg.zR12
                            else
                              if n = 13 then Zreg.zR13
                              else if n = 14 then Zreg.zR14 else if n = 15 then Zreg.zR15 else Zreg.RAX := by replayed

/- HOL4: num2Zreg (w2n r) = total_num2Zreg (w2n r) -/
theorem num2Zreg_w2n (r : word (Fin 4)) : num2Zreg (w2n r) = x64_target.total_num2Zreg (w2n r) := by replayed

/- HOL4: num2Zreg (w2n r) = total_num2Zreg (w2n r) -/
theorem num2Zreg_w2n_w3 (r : word (Fin 3)) : num2Zreg (w2n r) = x64_target.total_num2Zreg (w2n r) := by replayed

/- HOL4: (case n of 0 => x | 1 => y | v => z) = if n = 0 then x else if n = 1 then y else z -/
theorem fix_num_case {α : Type} [Nonempty α] (x : α) (y : α) (z : α) (n : Nat) :
    (if n = 0 then x else if n = 1 then y else z) = if n = 0 then x else if n = 1 then y else z := by replayed

/- HOL4: (case n of
     1 => [144w]
   | 2 => [102w; 144w]
   | 3 => [15w; 31w; 0w]
   | 4 => [15w; 31w; 64w; 0w]
   | 5 => [15w; 31w; 68w; 0w; 0w]
   | 6 => [102w; 15w; 31w; 68w; 0w; 0w]
   | 7 => [15w; 31w; 128w; 0w; 0w; 0w; 0w]
   | 8 => [15w; 31w; 132w; 0w; 0w; 0w; 0w; 0w]
   | 9 => [102w; 15w; 31w; 132w; 0w; 0w; 0w; 0w; 0w]
   | v => []) = znop n -/
theorem to_znop (n : Nat) :
    (if n = 1 then [n2w 144]
      else
        if n = 2 then [n2w 102, n2w 144]
        else
          if n = 3 then [n2w 15, n2w 31, n2w 0]
          else
            if n = 4 then [n2w 15, n2w 31, n2w 64, n2w 0]
            else
              if n = 5 then [n2w 15, n2w 31, n2w 68, n2w 0, n2w 0]
              else
                if n = 6 then [n2w 102, n2w 15, n2w 31, n2w 68, n2w 0, n2w 0]
                else
                  if n = 7 then [n2w 15, n2w 31, n2w 128, n2w 0, n2w 0, n2w 0, n2w 0]
                  else
                    if n = 8 then [n2w 15, n2w 31, n2w 132, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0]
                    else if n = 9 then [n2w 102, n2w 15, n2w 31, n2w 132, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0] else []) =
      znop n := by replayed

/- HOL4: ∀perf v bs kf. comp_x64_pre perf v bs kf -/
theorem comp_x64_pre_thm (perf : Prop) (v : prog) (bs : app_list Nat × Nat) (kf : Nat × Nat × Nat) :
    comp_x64_pre perf v bs kf := by
  apply comp_x64_pre.rule1
  all_goals
    intros
    subst_vars
    exact comp_x64_pre_thm _ _ _ _
termination_by sizeOf v
decreasing_by
  all_goals
    subst_vars
    simp
    try omega

/- HOL4: ∀perf k v bitmaps. compile_word_to_stack_x64_pre perf k v bitmaps -/
theorem compile_word_to_stack_x64_pre_thm (perf : Prop) (k : Nat) (v : List (Nat × Nat × prog × metadata)) (bitmaps : app_list Nat × Nat) :
    compile_word_to_stack_x64_pre perf k v bitmaps := by replayed

/- HOL4: fp_reg_ok_x64 d ⇔ d < 8 -/
theorem fp_reg_ok_x64_def (d : Nat) : fp_reg_ok_x64 d = (d < 8) := by replayed

/- HOL4: ∀labs ffis pos v0 v. enc_lines_again_x64_pre labs ffis pos v0 v -/
theorem enc_lines_again_x64_pre_thm (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (v0 : List line) (v : List line × Prop) :
    enc_lines_again_x64_pre labs ffis pos v0 v := by replayed

/- HOL4: ∀pos labs ffis v. enc_secs_again_x64_pre pos labs ffis v -/
theorem enc_secs_again_x64_pre_thm (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (v : List sec) :
    enc_secs_again_x64_pre pos labs ffis v := by replayed

/- HOL4: ∀clock pos init_labs ffis sec_list. remove_labels_loop_x64_pre clock pos init_labs ffis sec_list -/
theorem remove_labels_loop_x64_pre_thm (clock : Nat) (pos : Nat) (init_labs : spt (spt Nat)) (ffis : List ffiname) (sec_list : List sec) :
    remove_labels_loop_x64_pre clock pos init_labs ffis sec_list := by replayed

/- HOL4: ∀v acc. get_forced_x64_pre v acc -/
theorem get_forced_x64_pre_thm (v : prog) (acc : List (Nat × Nat)) : get_forced_x64_pre v acc := by replayed

/- HOL4: ∀bits v tar temp. inst_select_exp_x64_pre bits tar temp v -/
theorem inst_select_exp_x64_pre_thm (bits : Nat) (v : exp) (tar : Nat) (temp : Nat) :
    inst_select_exp_x64_pre bits tar temp v := by replayed

/- HOL4: ∀bits v temp. inst_select_x64_pre bits temp v -/
theorem inst_select_x64_pre_thm (bits : Nat) (v : prog) (temp : Nat) : inst_select_x64_pre bits temp v := by replayed

/- HOL4: ∀v. each_inlogic_x64_pre v -/
theorem each_inlogic_x64_pre_thm {β α : Type} [Nonempty β] [Nonempty α] (v : List ((α × Nat × prog × β) × Option (spt Nat))) :
    each_inlogic_x64_pre v := by replayed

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

end backend_x64_cv
