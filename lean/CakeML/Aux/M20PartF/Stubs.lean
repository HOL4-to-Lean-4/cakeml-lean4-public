import CakeML.Aux.M20PartF.Basic

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem gc_checks (sp : Nat) (aw : asm.arch_width) (conf : data_to_word.config)
    (h : 10 ≤ sp) :
    reg_bound (word_gc_code aw conf) sp ∧ call_args (word_gc_code aw conf) 1 2 3 4 0 := by
  have h0 : 0 < sp := by omega
  have h1 : 1 < sp := by omega
  have h2 : 2 < sp := by omega
  have h3 : 3 < sp := by omega
  have h4 : 4 < sp := by omega
  have h5 : 5 < sp := by omega
  have h6 : 6 < sp := by omega
  have h7 : 7 < sp := by omega
  have h8 : 8 < sp := by omega
  have h9 : 9 < sp := by omega
  unfold word_gc_code
  cases conf.gc_kind
  case' Generational gs => cases gs
  all_goals
    simp [memcpy_code, clear_top_inst, word_gc_move_code, word_gc_move_list_code, 
      word_gc_move_loop_code, word_gc_move_bitmap_code, word_gc_move_bitmaps_code, word_gc_move_roots_bitmaps_code, 
      word_gen_gc_move_code, word_gen_gc_partial_move_code, word_gen_gc_move_bitmap_code, word_gen_gc_partial_move_bitmap_code, 
      word_gen_gc_move_bitmaps_code, word_gen_gc_partial_move_bitmaps_code, word_gen_gc_move_roots_bitmaps_code, word_gen_gc_partial_move_roots_bitmaps_code, 
      word_gen_gc_move_list_code, word_gen_gc_partial_move_list_code, word_gen_gc_move_data_code, word_gen_gc_partial_move_ref_list_code, 
      word_gen_gc_partial_move_data_code, word_gen_gc_move_refs_code, word_gen_gc_move_loop_code, word_gc_partial_or_full, 
      SetNewTrigger, While, move, sub_1_inst, 
      sub_inst, add_inst, and_inst, xor_inst, 
      add_1_inst, or_inst, add_bytes_in_word_inst, div2_inst, 
      left_shift_inst, right_shift_inst, const_inst, load_inst, 
      store_inst, list_Seq,
      reg_bound, reg_bound_inst, call_args, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]


theorem gc_asm (aw : asm.arch_width) (conf : data_to_word.config) (c : asm.asm_config)
    (hc : data_to_word.conf_ok (asm.arch_width_bits aw) conf)
    (haddr : asm.addr_offset_ok c 0)
    (hr : reg_name 10 c)
    (hw : asm.isa_bits c = asm.arch_width_bits aw)
    (h8a : c.valid_imm (.inl .Add) 8)
    (h4a : c.valid_imm (.inl .Add) 4)
    (h1a : c.valid_imm (.inl .Add) 1)
    (h1s : c.valid_imm (.inl .Sub) 1) :
    stack_asm_name c (word_gc_code aw conf) ∧ stack_asm_remove c (word_gc_code aw conf) := by
  have h0 : reg_name 0 c := by unfold reg_name at *; omega
  have h1 : reg_name 1 c := by unfold reg_name at *; omega
  have h2 : reg_name 2 c := by unfold reg_name at *; omega
  have h3 : reg_name 3 c := by unfold reg_name at *; omega
  have h4 : reg_name 4 c := by unfold reg_name at *; omega
  have h5 : reg_name 5 c := by unfold reg_name at *; omega
  have h6 : reg_name 6 c := by unfold reg_name at *; omega
  have h7 : reg_name 7 c := by unfold reg_name at *; omega
  have h8 : reg_name 8 c := by unfold reg_name at *; omega
  have h9 : reg_name 9 c := by unfold reg_name at *; omega
  have hb : c.valid_imm (.inl .Add) (↑(asm.arch_bytes aw)) := by
    cases aw <;> first | exact h4a | exact h8a
  have ha (i : Nat) : addr_name .Load (.Addr i 0) c ↔ reg_name i c := by
    rw [addr_name, if_pos (by first | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl))]
    simp [haddr]
  have hs (i : Nat) : addr_name .Store (.Addr i 0) c ↔ reg_name i c := by
    rw [addr_name, if_pos (by first | rfl | exact Or.inl rfl | exact Or.inr (Or.inl rfl))]
    simp [haddr]
  have hw' : 32 ≤ asm.arch_width_bits aw := by cases aw <;> decide
  have hsh : 0 < asm.arch_shift aw ∧ asm.arch_shift aw ≤ 3 := by cases aw <;> decide
  simp only [data_to_word.conf_ok, data_to_word.shift_length] at hc
  unfold word_gc_code
  cases conf.gc_kind
  case' Generational gs => cases gs
  all_goals
    simp [memcpy_code, clear_top_inst, word_gc_move_code, word_gc_move_list_code, 
      word_gc_move_loop_code, word_gc_move_bitmap_code, word_gc_move_bitmaps_code, word_gc_move_roots_bitmaps_code, 
      word_gen_gc_move_code, word_gen_gc_partial_move_code, word_gen_gc_move_bitmap_code, word_gen_gc_partial_move_bitmap_code, 
      word_gen_gc_move_bitmaps_code, word_gen_gc_partial_move_bitmaps_code, word_gen_gc_move_roots_bitmaps_code, word_gen_gc_partial_move_roots_bitmaps_code, 
      word_gen_gc_move_list_code, word_gen_gc_partial_move_list_code, word_gen_gc_move_data_code, word_gen_gc_partial_move_ref_list_code, 
      word_gen_gc_partial_move_data_code, word_gen_gc_move_refs_code, word_gen_gc_move_loop_code, word_gc_partial_or_full, 
      SetNewTrigger, While, move, sub_1_inst, 
      sub_inst, add_inst, and_inst, xor_inst, 
      add_1_inst, or_inst, add_bytes_in_word_inst, div2_inst, 
      left_shift_inst, right_shift_inst, const_inst, load_inst, 
      store_inst, list_Seq,
      stack_asm_name, stack_asm_remove, inst_name, arith_name, reg_imm_name, ha, hs,
      hw, hb, h1a, h1s, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      data_to_word.shift_length, data_to_word.small_shift_length, Int.ofNat_eq_natCast]
    all_goals omega

end Aux.M20PartF
