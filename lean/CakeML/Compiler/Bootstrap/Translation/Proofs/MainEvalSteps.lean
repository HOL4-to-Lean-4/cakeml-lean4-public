import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Backend.Backend
/-!
# `compiler_for_eval` for each host, in the steps of its code

HOL4 computes everything that depends only on the host before it translates (register counts, address range, floating point), so the code holds numbers there.
`forEval` is the function in this form, and `forEval_eq` says that it is `compiler_for_eval`.
-/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
open Classical
open HOL ast AstProg compiler_mainProg from_labProg inferProg ml_translator printingProg std_prelude
namespace compiler_mainProg
noncomputable def perfB (s : stack_to_lab.config) : Bool := decide (stack_to_lab.recordtype.config.seldef.perf_calls s)
theorem perfB_eq (s : stack_to_lab.config) (i : Decidable s.perf_calls) : @decide s.perf_calls i = perfB s := by
  unfold perfB; exact decide_eq_decide.mpr Iff.rfl
theorem upper64 (cfg : asm.asm_config) (h : asm.arch_wordsize cfg.ISA = asm.Arch64) :
    backend_common.upper_n2w (asm.arch_wordsize cfg.ISA) = bitmap_to_word64 := by
  funext n
  rw [h]
  simp [backend_common.upper_n2w, bitmap_to_word64]

theorem fp_host (cfg : asm.asm_config) (h1 : (1 < cfg.fp_reg_count) = True) (h2 : (cfg.ISA = asm.ARMv7 ∧ 2 < cfg.fp_reg_count) = False) :
    backend.ensure_fp_conf_ok cfg = fun dc => data_to_word.recordtype.config.seldef.has_fp_ops_fupd (HOL.K True)
      (data_to_word.recordtype.config.seldef.has_fp_tern_fupd (HOL.K False) dc) := by
  funext dc; unfold backend.ensure_fp_conf_ok; rw [h1, h2]; rfl
/-- `compiler_for_eval` for the host X64, written in the steps of its code: what depends only on the host is computed -/
noncomputable def forEvalX64 (x : (Nat × Nat) × backend.config × List dec) : Option (backend.config × mlstring.mlstring × List (word (Fin 64))) :=
  let (env_id, x1) := x
  let (c, p) := x1
  let p := source_eval_init.inc_compile_decs p
  let p := source_to_source.inc_compile p
  let (c', p) := source_to_flat.inc_compile env_id c.source_conf p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: source_to_flat"))
  let c := { c with source_conf := HOL.K c' c.source_conf }
  let p : closLang.clos_prog := flat_to_clos.inc_compile_decs p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: flat_to_clos"))
  let (c', p) := clos_to_bvl.clos_to_bvl_compile_inc c.clos_conf p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: clos_to_bvl"))
  let c := { c with clos_conf := HOL.K c' c.clos_conf }
  let (c', p) := bvl_to_bvi.bvl_to_bvi_compile_inc_all c.bvl_conf p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: bvl_to_bvi"))
  let c := { c with bvl_conf := HOL.K c' c.bvl_conf }
  let p := bvi_to_data.compile_prog p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: bvi_to_data"))
  let dc := data_to_word.recordtype.config.seldef.has_fp_ops_fupd (HOL.K True)
        (data_to_word.recordtype.config.seldef.has_fp_tern_fupd (HOL.K False) c.data_conf)
  let p := HOL.MAP (data_to_word.compile_part dc) p
  let k : Nat := 9
  let p := HOL.MAP (fun part => word_to_word.full_compile_single_for_eval (asm.arch_width_bits asm.Arch64) True k
      c.word_to_word_conf.reg_alg x64_target.x64_config (part, none)) p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: data_to_word"))
  let bm0 := c.word_conf.bitmaps_length
  let r := word_to_stack.compile_word_to_stack x64_target.x64_config (perfB c.stack_conf) k p (misc.app_list.Nil, bm0)
  let (p, y) := r
  let (_fs, bm) := y
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: word_to_stack"))
  let cur_bm := misc.append bm.1
  let c := { c with word_conf := HOL.K ({ c.word_conf with bitmaps_length := HOL.K bm.2 c.word_conf.bitmaps_length }) c.word_conf }
  let k2 : Nat := 11
  let p := stack_to_lab.compile_no_stubs asm.Arch64 c.stack_conf.reg_names c.stack_conf.jump (-int_of_num 2147483648, int_of_num 2147483647) k2 p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: stack_to_lab"))
  let target := lab_to_target.compile x64_target.x64_config c.lab_conf p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: lab_to_target"))
  let c := { c with lab_conf := (match target with | none => id | some r => (match r with | (_, c') => HOL.K c')) c.lab_conf }
  HOL.OPTION_MAP (fun y : List word8 × lab_to_target.config =>
    (c, mlstring.implode (semanticPrimitives.ws_to_chars y.1), HOL.MAP bitmap_to_word64 cur_bm)) target

theorem forEvalX64_eq (x) : compiler_for_eval compiler_host.HostX64 x = forEvalX64 x := by
  obtain ⟨env_id, c, p⟩ := x
  unfold compiler_for_eval forEvalX64
  dsimp only [host_config]
  rw [backend.compile_inc_progs_for_eval_eq, fp_host x64_target.x64_config (by simp [x64_target.x64_config]) (by simp [x64_target.x64_config]), upper64 x64_target.x64_config rfl]
  have t1 : asm.isa_bits x64_target.x64_config = asm.arch_width_bits asm.Arch64 := rfl
  have t2 : x64_target.x64_config.two_reg_arith = True := rfl
  have t3 : x64_target.x64_config.reg_count - (5 + x64_target.x64_config.avoid_regs.length) = 9 := rfl
  have t4 : x64_target.x64_config.reg_count - (3 + x64_target.x64_config.avoid_regs.length) = 11 := rfl
  have t5 : x64_target.x64_config.addr_offset = (-int_of_num 2147483648, int_of_num 2147483647) := rfl
  have t6 : asm.arch_wordsize x64_target.x64_config.ISA = asm.Arch64 := rfl
  simp only [t1, t2, t3, t4, t5, t6, HOL.K, backend.config.lab_conf_fupd, perfB_eq]
  generalize lab_to_target.compile x64_target.x64_config _ _ = t
  rcases t with _ | ⟨_, _⟩ <;> rfl
/-- `compiler_for_eval` for the host Arm8, written in the steps of its code: what depends only on the host is computed -/
noncomputable def forEvalArm8 (x : (Nat × Nat) × backend.config × List dec) : Option (backend.config × mlstring.mlstring × List (word (Fin 64))) :=
  let (env_id, x1) := x
  let (c, p) := x1
  let p := source_eval_init.inc_compile_decs p
  let p := source_to_source.inc_compile p
  let (c', p) := source_to_flat.inc_compile env_id c.source_conf p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: source_to_flat"))
  let c := { c with source_conf := HOL.K c' c.source_conf }
  let p : closLang.clos_prog := flat_to_clos.inc_compile_decs p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: flat_to_clos"))
  let (c', p) := clos_to_bvl.clos_to_bvl_compile_inc c.clos_conf p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: clos_to_bvl"))
  let c := { c with clos_conf := HOL.K c' c.clos_conf }
  let (c', p) := bvl_to_bvi.bvl_to_bvi_compile_inc_all c.bvl_conf p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: bvl_to_bvi"))
  let c := { c with bvl_conf := HOL.K c' c.bvl_conf }
  let p := bvi_to_data.compile_prog p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: bvi_to_data"))
  let dc := data_to_word.recordtype.config.seldef.has_fp_ops_fupd (HOL.K True)
        (data_to_word.recordtype.config.seldef.has_fp_tern_fupd (HOL.K False) c.data_conf)
  let p := HOL.MAP (data_to_word.compile_part dc) p
  let k : Nat := 24
  let p := HOL.MAP (fun part => word_to_word.full_compile_single_for_eval (asm.arch_width_bits asm.Arch64) False k
      c.word_to_word_conf.reg_alg arm8_target.arm8_config (part, none)) p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: data_to_word"))
  let bm0 := c.word_conf.bitmaps_length
  let r := word_to_stack.compile_word_to_stack arm8_target.arm8_config (perfB c.stack_conf) k p (misc.app_list.Nil, bm0)
  let (p, y) := r
  let (_fs, bm) := y
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: word_to_stack"))
  let cur_bm := misc.append bm.1
  let c := { c with word_conf := HOL.K ({ c.word_conf with bitmaps_length := HOL.K bm.2 c.word_conf.bitmaps_length }) c.word_conf }
  let k2 : Nat := 26
  let p := stack_to_lab.compile_no_stubs asm.Arch64 c.stack_conf.reg_names c.stack_conf.jump (-int_of_num 4351, int_of_num 4350) k2 p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: stack_to_lab"))
  let target := lab_to_target.compile arm8_target.arm8_config c.lab_conf p
  let _u := mlstring.empty_ffi (mlstring.implode (lit "finished: lab_to_target"))
  let c := { c with lab_conf := (match target with | none => id | some r => (match r with | (_, c') => HOL.K c')) c.lab_conf }
  HOL.OPTION_MAP (fun y : List word8 × lab_to_target.config =>
    (c, mlstring.implode (semanticPrimitives.ws_to_chars y.1), HOL.MAP bitmap_to_word64 cur_bm)) target

theorem forEvalArm8_eq (x) : compiler_for_eval compiler_host.HostArm8 x = forEvalArm8 x := by
  obtain ⟨env_id, c, p⟩ := x
  unfold compiler_for_eval forEvalArm8
  dsimp only [host_config]
  rw [backend.compile_inc_progs_for_eval_eq, fp_host arm8_target.arm8_config (by simp [arm8_target.arm8_config]) (by simp [arm8_target.arm8_config]), upper64 arm8_target.arm8_config rfl]
  have t1 : asm.isa_bits arm8_target.arm8_config = asm.arch_width_bits asm.Arch64 := rfl
  have t2 : arm8_target.arm8_config.two_reg_arith = False := rfl
  have t3 : arm8_target.arm8_config.reg_count - (5 + arm8_target.arm8_config.avoid_regs.length) = 24 := rfl
  have t4 : arm8_target.arm8_config.reg_count - (3 + arm8_target.arm8_config.avoid_regs.length) = 26 := rfl
  have t5 : arm8_target.arm8_config.addr_offset = (-int_of_num 4351, int_of_num 4350) := rfl
  have t6 : asm.arch_wordsize arm8_target.arm8_config.ISA = asm.Arch64 := rfl
  simp only [t1, t2, t3, t4, t5, t6, HOL.K, backend.config.lab_conf_fupd, perfB_eq]
  generalize lab_to_target.compile arm8_target.arm8_config _ _ = t
  rcases t with _ | ⟨_, _⟩ <;> rfl

noncomputable def forEval : compiler_host → (Nat × Nat) × backend.config × List dec → Option (backend.config × mlstring.mlstring × List (word (Fin 64)))
  | compiler_host.HostX64 => fun x => forEvalX64 x
  | compiler_host.HostArm8 => fun x => forEvalArm8 x
theorem forEval_eq : compiler_for_eval = forEval := by
  funext h x; cases h
  · exact forEvalX64_eq x
  · exact forEvalArm8_eq x
end compiler_mainProg
