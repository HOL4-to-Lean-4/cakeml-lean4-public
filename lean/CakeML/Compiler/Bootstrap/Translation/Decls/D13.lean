import CakeML.Compiler.Bootstrap.Translation.Decls.Lib
import CakeML.Compiler.Bootstrap.Translation.Decls.Values
import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Compiler.Bootstrap.Translation.CompilerCommonProgLast
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog2
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog3
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog4
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog5
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog6
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog7
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog8
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog2
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog3
import CakeML.Compiler.Bootstrap.Translation.Generated.BasisDefProg
import CakeML.Compiler.Bootstrap.Translation.Generated.CompilerCommonProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.CompilerCommonProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.DecProg
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBviProg
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg10
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg10
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg11
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg9
import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg9
import CakeML.Compiler.Bootstrap.Translation.Generated.LexerProg
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg15
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg16
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg17
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg18
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg20
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.PrintingProg
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog1
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog2

open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog evaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem M22D.chunk32 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 133) (he : s.next_exn_stamp = 15)
    (h : Decls (merge_env from_labProg.from_labProg_env_280 init_env) s0 p empty_env s) :
    Decls (merge_env from_labProg.from_labProg_env_280 init_env) s0 (p ++ [Aux.M22Programs.dec_3425, Aux.M22Programs.dec_3426, Aux.M22Programs.dec_3427, Aux.M22Programs.dec_3428, Aux.M22Programs.dec_3429, Aux.M22Programs.dec_3430, Aux.M22Programs.dec_3431, Aux.M22Programs.dec_3432, Aux.M22Programs.dec_3433, Aux.M22Programs.dec_3434, Aux.M22Programs.dec_3435, Aux.M22Programs.dec_3438, Aux.M22Programs.dec_3440, Aux.M22Programs.dec_3443, Aux.M22Programs.dec_3445, Aux.M22Programs.dec_3448, Aux.M22Programs.dec_3449, Aux.M22Programs.dec_3472, Aux.M22Programs.dec_3478, Aux.M22Programs.dec_3480, Aux.M22Programs.dec_3484, Aux.M22Programs.dec_3488, Aux.M22Programs.dec_3492, Aux.M22Programs.dec_3496, Aux.M22Programs.dec_3498, Aux.M22Programs.dec_3499, Aux.M22Programs.dec_3500, Aux.M22Programs.dec_3501, Aux.M22Programs.dec_3503, Aux.M22Programs.dec_3504, Aux.M22Programs.dec_3507, Aux.M22Programs.dec_3508, Aux.M22Programs.dec_3510, Aux.M22Programs.dec_3511, Aux.M22Programs.dec_3512, Aux.M22Programs.dec_3513, Aux.M22Programs.dec_3515, Aux.M22Programs.dec_3516, Aux.M22Programs.dec_3518, Aux.M22Programs.dec_3545, Aux.M22Programs.dec_3546, Aux.M22Programs.dec_3547, Aux.M22Programs.dec_3549, Aux.M22Programs.dec_3554, Aux.M22Programs.dec_3555, Aux.M22Programs.dec_3556, Aux.M22Programs.dec_3558, Aux.M22Programs.dec_3560, Aux.M22Programs.dec_3563, Aux.M22Programs.dec_3564]) from_stackProg.from_stackProg_env_48
      {s with next_type_stamp := 135, next_exn_stamp := 15} := by
  have h : Decls (merge_env from_labProg.from_labProg_env_280 init_env) s0 p empty_env {s with next_type_stamp := 133, next_exn_stamp := 15} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepFunW (x := from_stackProg.stack_to_lab_is_gen_gc_v) (d := Aux.M22Programs.dec_3425) (E' := from_stackProg.from_stackProg_env) h (by unf_dec; rfl) (by unfold from_stackProg.stack_to_lab_is_gen_gc_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env; rfl)
  have h := M22D.stepType (k := 133) (d := Aux.M22Programs.dec_3426) (E' := from_stackProg.from_stackProg_env_0) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepType (k := 134) (d := Aux.M22Programs.dec_3427) (E' := from_stackProg.from_stackProg_env_1) h rfl
    (M22D.dupOk _ (by decide +kernel)) rfl (by kernel_rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_rawcall_dest_case_v) (d := Aux.M22Programs.dec_3428) (E' := from_stackProg.from_stackProg_env_2) h (by unf_dec; rfl) (by unfold from_stackProg.stack_rawcall_dest_case_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_2; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_rawcall_comp_seq_v) (d := Aux.M22Programs.dec_3429) (E' := from_stackProg.from_stackProg_env_3) h (by unf_dec; rfl) (by unfold from_stackProg.stack_rawcall_comp_seq_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_3; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_rawcall_seq_stack_alloc_v) (d := Aux.M22Programs.dec_3430) (E' := from_stackProg.from_stackProg_env_4) h (by unf_dec; rfl) (by unfold from_stackProg.stack_rawcall_seq_stack_alloc_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_4; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3431) (E' := from_stackProg.from_stackProg_env_5) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_5; unfold from_stackProg.stack_rawcall_collect_info_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3432) (E' := from_stackProg.from_stackProg_env_6) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_6; unfold from_stackProg.stack_rawcall_comp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_rawcall_comp_top_v) (d := Aux.M22Programs.dec_3433) (E' := from_stackProg.from_stackProg_env_7) h (by unf_dec; rfl) (by unfold from_stackProg.stack_rawcall_comp_top_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_7; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_rawcall_compile_v) (d := Aux.M22Programs.dec_3434) (E' := from_stackProg.from_stackProg_env_8) h (by unf_dec; rfl) (by unfold from_stackProg.stack_rawcall_compile_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_8; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3435) (E' := from_stackProg.from_stackProg_env_9) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_9; unfold from_stackProg.stacklang_list_seq_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.data_to_word_get_gen_size_v) (d := Aux.M22Programs.dec_3438) (E' := from_stackProg.from_stackProg_env_10) h (by unf_dec; rfl) (by unfold from_stackProg.data_to_word_get_gen_size_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_10; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_setnewtrigger_v) (d := Aux.M22Programs.dec_3440) (E' := from_stackProg.from_stackProg_env_11) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_setnewtrigger_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_11; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_clear_top_inst_v) (d := Aux.M22Programs.dec_3443) (E' := from_stackProg.from_stackProg_env_12) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_clear_top_inst_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_12; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_memcpy_code_v) (d := Aux.M22Programs.dec_3445) (E' := from_stackProg.from_stackProg_env_13) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_memcpy_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_13; rfl)
  have h := M22D.stepFunW (x := from_stackProg.data_to_word_shift_length_v) (d := Aux.M22Programs.dec_3448) (E' := from_stackProg.from_stackProg_env_14) h (by unf_dec; rfl) (by unfold from_stackProg.data_to_word_shift_length_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_14; rfl)
  have h := M22D.stepFunW (x := from_stackProg.data_to_word_small_shift_length_v) (d := Aux.M22Programs.dec_3449) (E' := from_stackProg.from_stackProg_env_15) h (by unf_dec; rfl) (by unfold from_stackProg.data_to_word_small_shift_length_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_15; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gc_move_code_v) (d := Aux.M22Programs.dec_3472) (E' := from_stackProg.from_stackProg_env_16) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gc_move_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_16; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gc_move_bitmap_code_v) (d := Aux.M22Programs.dec_3478) (E' := from_stackProg.from_stackProg_env_17) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gc_move_bitmap_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_17; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gc_move_bitmaps_code_v) (d := Aux.M22Programs.dec_3480) (E' := from_stackProg.from_stackProg_env_18) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gc_move_bitmaps_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_18; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gc_move_roots_bitmaps_code_v) (d := Aux.M22Programs.dec_3484) (E' := from_stackProg.from_stackProg_env_19) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gc_move_roots_bitmaps_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_19; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gc_move_list_code_v) (d := Aux.M22Programs.dec_3488) (E' := from_stackProg.from_stackProg_env_20) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gc_move_list_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_20; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gc_move_loop_code_v) (d := Aux.M22Programs.dec_3492) (E' := from_stackProg.from_stackProg_env_21) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gc_move_loop_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_21; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_move_code_v) (d := Aux.M22Programs.dec_3496) (E' := from_stackProg.from_stackProg_env_22) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_move_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_22; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_move_bitmap_code_v) (d := Aux.M22Programs.dec_3498) (E' := from_stackProg.from_stackProg_env_23) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_move_bitmap_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_23; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_move_bitmaps_code_v) (d := Aux.M22Programs.dec_3499) (E' := from_stackProg.from_stackProg_env_24) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_move_bitmaps_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_24; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_move_roots_bitmaps_code_v) (d := Aux.M22Programs.dec_3500) (E' := from_stackProg.from_stackProg_env_25) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_move_roots_bitmaps_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_25; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_move_list_code_v) (d := Aux.M22Programs.dec_3501) (E' := from_stackProg.from_stackProg_env_26) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_move_list_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_26; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_move_data_code_v) (d := Aux.M22Programs.dec_3503) (E' := from_stackProg.from_stackProg_env_27) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_move_data_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_27; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_move_refs_code_v) (d := Aux.M22Programs.dec_3504) (E' := from_stackProg.from_stackProg_env_28) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_move_refs_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_28; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_move_loop_code_v) (d := Aux.M22Programs.dec_3507) (E' := from_stackProg.from_stackProg_env_29) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_move_loop_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_29; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_partial_move_code_v) (d := Aux.M22Programs.dec_3508) (E' := from_stackProg.from_stackProg_env_30) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_partial_move_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_30; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_partial_move_bitmap_code_v) (d := Aux.M22Programs.dec_3510) (E' := from_stackProg.from_stackProg_env_31) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_partial_move_bitmap_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_31; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_partial_move_bitmaps_code_v) (d := Aux.M22Programs.dec_3511) (E' := from_stackProg.from_stackProg_env_32) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_partial_move_bitmaps_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_32; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_v) (d := Aux.M22Programs.dec_3512) (E' := from_stackProg.from_stackProg_env_33) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_33; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_partial_move_list_code_v) (d := Aux.M22Programs.dec_3513) (E' := from_stackProg.from_stackProg_env_34) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_partial_move_list_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_34; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_partial_move_ref_list_code_v) (d := Aux.M22Programs.dec_3515) (E' := from_stackProg.from_stackProg_env_35) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_partial_move_ref_list_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_35; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gen_gc_partial_move_data_code_v) (d := Aux.M22Programs.dec_3516) (E' := from_stackProg.from_stackProg_env_36) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gen_gc_partial_move_data_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_36; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gc_partial_or_full_v) (d := Aux.M22Programs.dec_3518) (E' := from_stackProg.from_stackProg_env_37) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gc_partial_or_full_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_37; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_word_gc_code_v) (d := Aux.M22Programs.dec_3545) (E' := from_stackProg.from_stackProg_env_38) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_word_gc_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_38; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3546) (E' := from_stackProg.from_stackProg_env_39) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_stackProg.backend_common_stack_num_stubs_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_stackProg.backend_common_stack_num_stubs_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_stackProg.from_stackProg_env_39; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3547) (E' := from_stackProg.from_stackProg_env_40) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_stackProg.stacklang_gc_stub_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_stackProg.stacklang_gc_stub_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_stackProg.from_stackProg_env_40; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_stubs_v) (d := Aux.M22Programs.dec_3549) (E' := from_stackProg.from_stackProg_env_41) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_stubs_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_41; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3554) (E' := from_stackProg.from_stackProg_env_42) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_42; unfold from_stackProg.stack_alloc_comp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3555) (E' := from_stackProg.from_stackProg_env_43) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_43; unfold from_stackProg.stack_alloc_next_lab_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_prog_comp_v) (d := Aux.M22Programs.dec_3556) (E' := from_stackProg.from_stackProg_env_44) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_prog_comp_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_44; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_alloc_compile_v) (d := Aux.M22Programs.dec_3558) (E' := from_stackProg.from_stackProg_env_45) h (by unf_dec; rfl) (by unfold from_stackProg.stack_alloc_compile_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_45; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_copy_each_v) (d := Aux.M22Programs.dec_3560) (E' := from_stackProg.from_stackProg_env_46) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_copy_each_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_46; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_copy_loop_v) (d := Aux.M22Programs.dec_3563) (E' := from_stackProg.from_stackProg_env_47) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_copy_loop_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_47; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_word_offset_v) (d := Aux.M22Programs.dec_3564) (E' := from_stackProg.from_stackProg_env_48) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_word_offset_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_48; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk33 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 135) (he : s.next_exn_stamp = 15)
    (h : Decls (merge_env from_labProg.from_labProg_env_280 init_env) s0 p from_stackProg.from_stackProg_env_48 s) :
    Decls (merge_env from_labProg.from_labProg_env_280 init_env) s0 (p ++ [Aux.M22Programs.dec_3566, Aux.M22Programs.dec_3568, Aux.M22Programs.dec_3569, Aux.M22Programs.dec_3570, Aux.M22Programs.dec_3571, Aux.M22Programs.dec_3572, Aux.M22Programs.dec_3573, Aux.M22Programs.dec_3575, Aux.M22Programs.dec_3577, Aux.M22Programs.dec_3578, Aux.M22Programs.dec_3580, Aux.M22Programs.dec_3586, Aux.M22Programs.dec_3587, Aux.M22Programs.dec_3588, Aux.M22Programs.dec_3589, Aux.M22Programs.dec_3598, Aux.M22Programs.dec_3599, Aux.M22Programs.dec_3602, Aux.M22Programs.dec_3603, Aux.M22Programs.dec_3604, Aux.M22Programs.dec_3605, Aux.M22Programs.dec_3607, Aux.M22Programs.dec_3615, Aux.M22Programs.dec_3616, Aux.M22Programs.dec_3618, Aux.M22Programs.dec_3619, Aux.M22Programs.dec_3620, Aux.M22Programs.dec_3623, Aux.M22Programs.dec_3624, Aux.M22Programs.dec_3626, Aux.M22Programs.dec_3627, Aux.M22Programs.dec_3628, Aux.M22Programs.dec_3629, Aux.M22Programs.dec_3630, Aux.M22Programs.dec_3631, Aux.M22Programs.dec_3632, Aux.M22Programs.dec_3646, Aux.M22Programs.dec_3648, Aux.M22Programs.dec_3649, Aux.M22Programs.dec_3650, Aux.M22Programs.dec_3651, Aux.M22Programs.dec_3652, Aux.M22Programs.dec_3653, Aux.M22Programs.dec_3655, Aux.M22Programs.dec_3656, Aux.M22Programs.dec_3660, Aux.M22Programs.dec_3661, Aux.M22Programs.dec_3663, Aux.M22Programs.dec_3675, Aux.M22Programs.dec_3676]) from_stackProg.from_stackProg_env_98
      {s with next_type_stamp := 135, next_exn_stamp := 15} := by
  have h : Decls (merge_env from_labProg.from_labProg_env_280 init_env) s0 p from_stackProg.from_stackProg_env_48 {s with next_type_stamp := 135, next_exn_stamp := 15} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3566) (E' := from_stackProg.from_stackProg_env_49) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_49; unfold from_stackProg.list_index_find_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3568) (E' := from_stackProg.from_stackProg_env_50) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_stackProg.stack_remove_store_list_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_stackProg.stack_remove_store_list_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_stackProg.from_stackProg_env_50; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_store_pos_v) (d := Aux.M22Programs.dec_3569) (E' := from_stackProg.from_stackProg_env_51) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_store_pos_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_51; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_store_offset_v) (d := Aux.M22Programs.dec_3570) (E' := from_stackProg.from_stackProg_env_52) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_store_offset_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_52; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3571) (E' := from_stackProg.from_stackProg_env_53) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_stackProg.stack_remove_max_stack_alloc_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_stackProg.stack_remove_max_stack_alloc_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_stackProg.from_stackProg_env_53; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3572) (E' := from_stackProg.from_stackProg_env_54) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_stackProg.stack_remove_stack_err_lab_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_stackProg.stack_remove_stack_err_lab_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_stackProg.from_stackProg_env_54; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_halt_inst_v) (d := Aux.M22Programs.dec_3573) (E' := from_stackProg.from_stackProg_env_55) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_halt_inst_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_55; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_single_stack_alloc_v) (d := Aux.M22Programs.dec_3575) (E' := from_stackProg.from_stackProg_env_56) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_single_stack_alloc_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_56; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3577) (E' := from_stackProg.from_stackProg_env_57) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_57; unfold from_stackProg.stack_remove_stack_alloc_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_single_stack_free_v) (d := Aux.M22Programs.dec_3578) (E' := from_stackProg.from_stackProg_env_58) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_single_stack_free_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_58; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3580) (E' := from_stackProg.from_stackProg_env_59) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_59; unfold from_stackProg.stack_remove_stack_free_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3586) (E' := from_stackProg.from_stackProg_env_60) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_60; unfold from_stackProg.stack_remove_upshift_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3587) (E' := from_stackProg.from_stackProg_env_61) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_61; unfold from_stackProg.stack_remove_downshift_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_stack_store_v) (d := Aux.M22Programs.dec_3588) (E' := from_stackProg.from_stackProg_env_62) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_stack_store_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_62; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_stack_load_v) (d := Aux.M22Programs.dec_3589) (E' := from_stackProg.from_stackProg_env_63) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_stack_load_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_63; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3598) (E' := from_stackProg.from_stackProg_env_64) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_64; unfold from_stackProg.stack_remove_comp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_prog_comp_v) (d := Aux.M22Programs.dec_3599) (E' := from_stackProg.from_stackProg_env_65) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_prog_comp_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_65; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3602) (E' := from_stackProg.from_stackProg_env_66) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_66; unfold from_stackProg.stack_remove_store_list_code_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_init_memory_v) (d := Aux.M22Programs.dec_3603) (E' := from_stackProg.from_stackProg_env_67) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_init_memory_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_67; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3604) (E' := from_stackProg.from_stackProg_env_68) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_68; unfold from_stackProg.list_foldl_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.misc_update_list_v) (d := Aux.M22Programs.dec_3605) (E' := from_stackProg.from_stackProg_env_69) h (by unf_dec; rfl) (by unfold from_stackProg.misc_update_list_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_69; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_store_init_v) (d := Aux.M22Programs.dec_3607) (E' := from_stackProg.from_stackProg_env_70) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_store_init_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_70; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_init_code_v) (d := Aux.M22Programs.dec_3615) (E' := from_stackProg.from_stackProg_env_71) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_init_code_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_71; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_init_stubs_v) (d := Aux.M22Programs.dec_3616) (E' := from_stackProg.from_stackProg_env_72) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_init_stubs_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_72; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_remove_compile_v) (d := Aux.M22Programs.dec_3618) (E' := from_stackProg.from_stackProg_env_73) h (by unf_dec; rfl) (by unfold from_stackProg.stack_remove_compile_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_73; rfl)
  have h := M22D.stepFunW (x := from_stackProg.misc_tlookup_v) (d := Aux.M22Programs.dec_3619) (E' := from_stackProg.from_stackProg_env_74) h (by unf_dec; rfl) (by unfold from_stackProg.misc_tlookup_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_74; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_names_ri_find_name_v) (d := Aux.M22Programs.dec_3620) (E' := from_stackProg.from_stackProg_env_75) h (by unf_dec; rfl) (by unfold from_stackProg.stack_names_ri_find_name_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_75; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_names_inst_find_name_v) (d := Aux.M22Programs.dec_3623) (E' := from_stackProg.from_stackProg_env_76) h (by unf_dec; rfl) (by unfold from_stackProg.stack_names_inst_find_name_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_76; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_names_dest_find_name_v) (d := Aux.M22Programs.dec_3624) (E' := from_stackProg.from_stackProg_env_77) h (by unf_dec; rfl) (by unfold from_stackProg.stack_names_dest_find_name_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_77; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3626) (E' := from_stackProg.from_stackProg_env_78) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_78; unfold from_stackProg.stack_names_comp_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_names_prog_comp_v) (d := Aux.M22Programs.dec_3627) (E' := from_stackProg.from_stackProg_env_79) h (by unf_dec; rfl) (by unfold from_stackProg.stack_names_prog_comp_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_79; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_names_compile_v) (d := Aux.M22Programs.dec_3628) (E' := from_stackProg.from_stackProg_env_80) h (by unf_dec; rfl) (by unfold from_stackProg.stack_names_compile_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_80; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_to_lab_compile_jump_v) (d := Aux.M22Programs.dec_3629) (E' := from_stackProg.from_stackProg_env_81) h (by unf_dec; rfl) (by unfold from_stackProg.stack_to_lab_compile_jump_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_81; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_to_lab_negate_v) (d := Aux.M22Programs.dec_3630) (E' := from_stackProg.from_stackProg_env_82) h (by unf_dec; rfl) (by unfold from_stackProg.stack_to_lab_negate_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_82; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3631) (E' := from_stackProg.from_stackProg_env_83) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_83; unfold from_stackProg.list_oel_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_to_lab_find_lab_v) (d := Aux.M22Programs.dec_3632) (E' := from_stackProg.from_stackProg_env_84) h (by unf_dec; rfl) (by unfold from_stackProg.stack_to_lab_find_lab_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_84; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3646) (E' := from_stackProg.from_stackProg_env_85) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_85; unfold from_stackProg.stack_to_lab_flatten_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_to_lab_is_seq_v) (d := Aux.M22Programs.dec_3648) (E' := from_stackProg.from_stackProg_env_86) h (by unf_dec; rfl) (by unfold from_stackProg.stack_to_lab_is_seq_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_86; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3649) (E' := from_stackProg.from_stackProg_env_87) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_stackProg.backend_common_word_num_stubs_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_stackProg.backend_common_word_num_stubs_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_stackProg.from_stackProg_env_87; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3650) (E' := from_stackProg.from_stackProg_env_88) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_stackProg.backend_common_data_num_stubs_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_stackProg.backend_common_data_num_stubs_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_stackProg.from_stackProg_env_88; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3651) (E' := from_stackProg.from_stackProg_env_89) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_stackProg.bvl_to_bvi_allocglobal_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_stackProg.bvl_to_bvi_allocglobal_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_stackProg.from_stackProg_env_89; rfl)
  have h := M22D.stepValW (d := Aux.M22Programs.dec_3652) (E' := from_stackProg.from_stackProg_env_90) h (by unf_dec; rfl)
    (M22V.valStep' (ψ := Unit) (by decide +kernel) (by first
      | (obtain ⟨refs',po',hh,_⟩ := M22S.from_stackProg.bvl_to_bvi_initglobals_location_v.2 [] (fun _ _ => True)
         exact ⟨ml_translator.build_state [] (fun _ _ => True), ml_translator.build_state (APPEND [] refs') po', hh⟩)
      | (obtain ⟨_,_,hh,_⟩ := M22S.from_stackProg.bvl_to_bvi_initglobals_location_v.2 (fun _ _ => True)
         exact ⟨_,_,hh⟩))) (by unfold from_stackProg.from_stackProg_env_90; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_to_lab_prog_to_section_v) (d := Aux.M22Programs.dec_3653) (E' := from_stackProg.from_stackProg_env_91) h (by unf_dec; rfl) (by unfold from_stackProg.stack_to_lab_prog_to_section_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_91; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_to_lab_compile_v) (d := Aux.M22Programs.dec_3655) (E' := from_stackProg.from_stackProg_env_92) h (by unf_dec; rfl) (by unfold from_stackProg.stack_to_lab_compile_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_92; rfl)
  have h := M22D.stepFunW (x := from_stackProg.stack_to_lab_compile_no_stubs_v) (d := Aux.M22Programs.dec_3656) (E' := from_stackProg.from_stackProg_env_93) h (by unf_dec; rfl) (by unfold from_stackProg.stack_to_lab_compile_no_stubs_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_93; rfl)
  have h := M22D.stepFunW (x := from_stackProg.backend_from_stack_v) (d := Aux.M22Programs.dec_3660) (E' := from_stackProg.from_stackProg_env_94) h (by unf_dec; rfl) (by unfold from_stackProg.backend_from_stack_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_94; rfl)
  have h := M22D.stepFunW (x := from_stackProg.preslang_store_name_to_display_v) (d := Aux.M22Programs.dec_3661) (E' := from_stackProg.from_stackProg_env_95) h (by unf_dec; rfl) (by unfold from_stackProg.preslang_store_name_to_display_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_95; rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3663) (E' := from_stackProg.from_stackProg_env_96) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_96; unfold from_stackProg.preslang_stack_seqs_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepRecW (d := Aux.M22Programs.dec_3675) (E' := from_stackProg.from_stackProg_env_97) h (by unf_dec; rfl) (M22D.adOf (by decide +kernel))
    (by unfold from_stackProg.from_stackProg_env_97; unfold from_stackProg.preslang_stack_prog_to_display_v from_stackProg.preslang_stack_prog_to_display_list_v; simp only [write_rec, List.foldr_cons, List.foldr_nil]; try rfl)
  have h := M22D.stepFunW (x := from_stackProg.preslang_stack_fun_to_display_v) (d := Aux.M22Programs.dec_3676) (E' := from_stackProg.from_stackProg_env_98) h (by unf_dec; rfl) (by unfold from_stackProg.preslang_stack_fun_to_display_v; unf_dec; kernel_rfl) (by unfold from_stackProg.from_stackProg_env_98; rfl)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.seq32 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 133) (he : s.next_exn_stamp = 15)
    (h : Decls (merge_env from_labProg.from_labProg_env_280 init_env) s0 p empty_env s) :
    Decls (merge_env from_labProg.from_labProg_env_280 init_env) s0 (p ++ [Aux.M22Programs.dec_3425, Aux.M22Programs.dec_3426, Aux.M22Programs.dec_3427, Aux.M22Programs.dec_3428, Aux.M22Programs.dec_3429, Aux.M22Programs.dec_3430, Aux.M22Programs.dec_3431, Aux.M22Programs.dec_3432, Aux.M22Programs.dec_3433, Aux.M22Programs.dec_3434, Aux.M22Programs.dec_3435, Aux.M22Programs.dec_3438, Aux.M22Programs.dec_3440, Aux.M22Programs.dec_3443, Aux.M22Programs.dec_3445, Aux.M22Programs.dec_3448, Aux.M22Programs.dec_3449, Aux.M22Programs.dec_3472, Aux.M22Programs.dec_3478, Aux.M22Programs.dec_3480, Aux.M22Programs.dec_3484, Aux.M22Programs.dec_3488, Aux.M22Programs.dec_3492, Aux.M22Programs.dec_3496, Aux.M22Programs.dec_3498, Aux.M22Programs.dec_3499, Aux.M22Programs.dec_3500, Aux.M22Programs.dec_3501, Aux.M22Programs.dec_3503, Aux.M22Programs.dec_3504, Aux.M22Programs.dec_3507, Aux.M22Programs.dec_3508, Aux.M22Programs.dec_3510, Aux.M22Programs.dec_3511, Aux.M22Programs.dec_3512, Aux.M22Programs.dec_3513, Aux.M22Programs.dec_3515, Aux.M22Programs.dec_3516, Aux.M22Programs.dec_3518, Aux.M22Programs.dec_3545, Aux.M22Programs.dec_3546, Aux.M22Programs.dec_3547, Aux.M22Programs.dec_3549, Aux.M22Programs.dec_3554, Aux.M22Programs.dec_3555, Aux.M22Programs.dec_3556, Aux.M22Programs.dec_3558, Aux.M22Programs.dec_3560, Aux.M22Programs.dec_3563, Aux.M22Programs.dec_3564, Aux.M22Programs.dec_3566, Aux.M22Programs.dec_3568, Aux.M22Programs.dec_3569, Aux.M22Programs.dec_3570, Aux.M22Programs.dec_3571, Aux.M22Programs.dec_3572, Aux.M22Programs.dec_3573, Aux.M22Programs.dec_3575, Aux.M22Programs.dec_3577, Aux.M22Programs.dec_3578, Aux.M22Programs.dec_3580, Aux.M22Programs.dec_3586, Aux.M22Programs.dec_3587, Aux.M22Programs.dec_3588, Aux.M22Programs.dec_3589, Aux.M22Programs.dec_3598, Aux.M22Programs.dec_3599, Aux.M22Programs.dec_3602, Aux.M22Programs.dec_3603, Aux.M22Programs.dec_3604, Aux.M22Programs.dec_3605, Aux.M22Programs.dec_3607, Aux.M22Programs.dec_3615, Aux.M22Programs.dec_3616, Aux.M22Programs.dec_3618, Aux.M22Programs.dec_3619, Aux.M22Programs.dec_3620, Aux.M22Programs.dec_3623, Aux.M22Programs.dec_3624, Aux.M22Programs.dec_3626, Aux.M22Programs.dec_3627, Aux.M22Programs.dec_3628, Aux.M22Programs.dec_3629, Aux.M22Programs.dec_3630, Aux.M22Programs.dec_3631, Aux.M22Programs.dec_3632, Aux.M22Programs.dec_3646, Aux.M22Programs.dec_3648, Aux.M22Programs.dec_3649, Aux.M22Programs.dec_3650, Aux.M22Programs.dec_3651, Aux.M22Programs.dec_3652, Aux.M22Programs.dec_3653, Aux.M22Programs.dec_3655, Aux.M22Programs.dec_3656, Aux.M22Programs.dec_3660, Aux.M22Programs.dec_3661, Aux.M22Programs.dec_3663, Aux.M22Programs.dec_3675, Aux.M22Programs.dec_3676]) from_stackProg.from_stackProg_env_98
      {s with next_type_stamp := 135, next_exn_stamp := 15} := by
  have h : Decls (merge_env from_labProg.from_labProg_env_280 init_env) s0 p empty_env {s with next_type_stamp := 133, next_exn_stamp := 15} := by
    rw [← ht, ← he]; exact h
  have h := M22D.chunk32 (φ := φ) rfl rfl h
  have h := M22D.chunk33 (φ := φ) rfl rfl h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

theorem M22D.chunk34 {φ : Type} {s0 s : state φ} {p : List dec}
    (ht : s.next_type_stamp = 133) (he : s.next_exn_stamp = 15)
    (h : Decls init_env s0 p from_labProg.from_labProg_env_280 s) :
    Decls init_env s0 (p ++ [Aux.M22Programs.dec_3677]) from_stackProg.from_stackProg_env_99
      {s with next_type_stamp := 135, next_exn_stamp := 15} := by
  have h : Decls init_env s0 p from_labProg.from_labProg_env_280 {s with next_type_stamp := 133, next_exn_stamp := 15} := by
    rw [← ht, ← he]; exact h
  have h := M22D.stepMod (d := Aux.M22Programs.dec_3677) (E' := from_stackProg.from_stackProg_env_99) h (M22D.seq32 (φ := φ)  (s0 := _) rfl rfl (M22D.nil (merge_env from_labProg.from_labProg_env_280 init_env) _)) rfl rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

