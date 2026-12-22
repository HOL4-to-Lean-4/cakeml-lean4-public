import CakeML.Translator.MlTranslatorTest

noncomputable section
namespace ml_translator_test

-- ml_translatorLib.abbrev_code names the expression argument of Eval.
-- The exported theory omits these equations. Each field can vary independently.
private structure TemporaryCode where
  temp_zip4_code : ast.exp
  temp_word_msb_code : ast.exp
  temp_uses_hidden2_code : ast.exp
  temp_uses_hidden1_code : ast.exp
  temp_the_code : ast.exp
  temp_test_code : ast.exp
  temp_test2_code : ast.exp
  temp_test1_code : ast.exp
  temp_strcat_code : ast.exp
  temp_str_ex6_code : ast.exp
  temp_str_ex5_code : ast.exp
  temp_str_ex4_code : ast.exp
  temp_str_ex3_code : ast.exp
  temp_str_ex2_code : ast.exp
  temp_str_ex1_code : ast.exp
  temp_smallnum_sub_str_pre_test_code : ast.exp
  temp_smallnum_sub_pre_test_code : ast.exp
  temp_smallnum_mod_str_pre_test_code : ast.exp
  temp_smallnum_mod_pre_test_code : ast.exp
  temp_smallnum_div_test_code : ast.exp
  temp_smallnum_div_str_pre_test_code : ast.exp
  temp_smallnum_div_pre_test_code : ast.exp
  temp_smallnum_add_vec_test_code : ast.exp
  temp_smallint_mod_str_pre_test_code : ast.exp
  temp_smallint_mod_pre_test_code : ast.exp
  temp_smallint_lt_vec_test_code : ast.exp
  temp_smallint_lt_str_pre_test_code : ast.exp
  temp_smallint_div_test_code : ast.exp
  temp_smallint_div_str_pre_test_code : ast.exp
  temp_smallint_div_pre_test_code : ast.exp
  temp_shift_test_code : ast.exp
  temp_recordtypeidrecseldefv_fupd_code : ast.exp
  temp_recordtypeidrecseldefv_code : ast.exp
  temp_recordtypeidrecseldeff_fupd_code : ast.exp
  temp_recordtypeidrecseldeff_code : ast.exp
  temp_recordtypefooseldefstart_fupd_code : ast.exp
  temp_recordtypefooseldefstart_code : ast.exp
  temp_recordtypefooseldefnext_loc_fupd_code : ast.exp
  temp_recordtypefooseldefnext_loc_code : ast.exp
  temp_recordtypefooseldefdo_mti_fupd_code : ast.exp
  temp_recordtypefooseldefdo_mti_code : ast.exp
  temp_recordtypefooseldefdo_known_fupd_code : ast.exp
  temp_recordtypefooseldefdo_known_code : ast.exp
  temp_recordtypefooseldefdo_call_fupd_code : ast.exp
  temp_recordtypefooseldefdo_call_code : ast.exp
  temp_ptr_eq_pre_test_code : ast.exp
  temp_ptr_eq_pair_fast_code : ast.exp
  temp_ptr_eq_many_guard_fast_code : ast.exp
  temp_ptr_eq_guard_fast_code : ast.exp
  temp_ptr_eq_grouped_guard_fast_code : ast.exp
  temp_ptr_eq_fast_eq_code : ast.exp
  temp_ptr_eq_conj_pre_test_code : ast.exp
  temp_or_pre_code : ast.exp
  temp_my_fun_code : ast.exp
  temp_module_f5_code : ast.exp
  temp_module_f4_code : ast.exp
  temp_m4_m5_f_code : ast.exp
  temp_m4_f_code : ast.exp
  temp_m1_m3_f_code : ast.exp
  temp_m1_m2_f_code : ast.exp
  temp_m1_f_code : ast.exp
  temp_inc_list_code : ast.exp
  temp_hidden_f3_code : ast.exp
  temp_hidden_f1_code : ast.exp
  temp_hidden_code : ast.exp
  temp_global_f6_code : ast.exp
  temp_global_f2_code : ast.exp
  temp_foo_sub_code : ast.exp
  temp_foo_sub_1_code : ast.exp
  temp_foo2_code : ast.exp
  temp_foo1_code : ast.exp
  temp_dest_var_code : ast.exp
  temp_dest_a2_code : ast.exp
  temp_char_to_byte_code : ast.exp
  temp_char_at_unsafe_code : ast.exp
  temp_char_at_code : ast.exp
  temp_bar_code : ast.exp
  temp_assert_shape_test_code : ast.exp
  temp_assert_cons_test_code : ast.exp
  temp_assert_cons_list_test_code : ast.exp
  temp_and_pre_code : ast.exp
  deriving Nonempty

private def temporaryCode : TemporaryCode := Classical.choice inferInstance

/- HOL4: ml_translator_test$@temp____zip4_code____ : exp -/
def temp_zip4_code : ast.exp := temporaryCode.temp_zip4_code

/- HOL4: ml_translator_test$@temp____word_msb_code____ : exp -/
def temp_word_msb_code : ast.exp := temporaryCode.temp_word_msb_code

/- HOL4: ml_translator_test$@temp____uses_hidden2_code____ : exp -/
def temp_uses_hidden2_code : ast.exp := temporaryCode.temp_uses_hidden2_code

/- HOL4: ml_translator_test$@temp____uses_hidden1_code____ : exp -/
def temp_uses_hidden1_code : ast.exp := temporaryCode.temp_uses_hidden1_code

/- HOL4: ml_translator_test$@temp____the_code____ : exp -/
def temp_the_code : ast.exp := temporaryCode.temp_the_code

/- HOL4: ml_translator_test$@temp____test_code____ : exp -/
def temp_test_code : ast.exp := temporaryCode.temp_test_code

/- HOL4: ml_translator_test$@temp____test2_code____ : exp -/
def temp_test2_code : ast.exp := temporaryCode.temp_test2_code

/- HOL4: ml_translator_test$@temp____test1_code____ : exp -/
def temp_test1_code : ast.exp := temporaryCode.temp_test1_code

/- HOL4: ml_translator_test$@temp____strcat_code____ : exp -/
def temp_strcat_code : ast.exp := temporaryCode.temp_strcat_code

/- HOL4: ml_translator_test$@temp____str_ex6_code____ : exp -/
def temp_str_ex6_code : ast.exp := temporaryCode.temp_str_ex6_code

/- HOL4: ml_translator_test$@temp____str_ex5_code____ : exp -/
def temp_str_ex5_code : ast.exp := temporaryCode.temp_str_ex5_code

/- HOL4: ml_translator_test$@temp____str_ex4_code____ : exp -/
def temp_str_ex4_code : ast.exp := temporaryCode.temp_str_ex4_code

/- HOL4: ml_translator_test$@temp____str_ex3_code____ : exp -/
def temp_str_ex3_code : ast.exp := temporaryCode.temp_str_ex3_code

/- HOL4: ml_translator_test$@temp____str_ex2_code____ : exp -/
def temp_str_ex2_code : ast.exp := temporaryCode.temp_str_ex2_code

/- HOL4: ml_translator_test$@temp____str_ex1_code____ : exp -/
def temp_str_ex1_code : ast.exp := temporaryCode.temp_str_ex1_code

/- HOL4: ml_translator_test$@temp____smallnum_sub_str_pre_test_code____ : exp -/
def temp_smallnum_sub_str_pre_test_code : ast.exp := temporaryCode.temp_smallnum_sub_str_pre_test_code

/- HOL4: ml_translator_test$@temp____smallnum_sub_pre_test_code____ : exp -/
def temp_smallnum_sub_pre_test_code : ast.exp := temporaryCode.temp_smallnum_sub_pre_test_code

/- HOL4: ml_translator_test$@temp____smallnum_mod_str_pre_test_code____ : exp -/
def temp_smallnum_mod_str_pre_test_code : ast.exp := temporaryCode.temp_smallnum_mod_str_pre_test_code

/- HOL4: ml_translator_test$@temp____smallnum_mod_pre_test_code____ : exp -/
def temp_smallnum_mod_pre_test_code : ast.exp := temporaryCode.temp_smallnum_mod_pre_test_code

/- HOL4: ml_translator_test$@temp____smallnum_div_test_code____ : exp -/
def temp_smallnum_div_test_code : ast.exp := temporaryCode.temp_smallnum_div_test_code

/- HOL4: ml_translator_test$@temp____smallnum_div_str_pre_test_code____ : exp -/
def temp_smallnum_div_str_pre_test_code : ast.exp := temporaryCode.temp_smallnum_div_str_pre_test_code

/- HOL4: ml_translator_test$@temp____smallnum_div_pre_test_code____ : exp -/
def temp_smallnum_div_pre_test_code : ast.exp := temporaryCode.temp_smallnum_div_pre_test_code

/- HOL4: ml_translator_test$@temp____smallnum_add_vec_test_code____ : exp -/
def temp_smallnum_add_vec_test_code : ast.exp := temporaryCode.temp_smallnum_add_vec_test_code

/- HOL4: ml_translator_test$@temp____smallint_mod_str_pre_test_code____ : exp -/
def temp_smallint_mod_str_pre_test_code : ast.exp := temporaryCode.temp_smallint_mod_str_pre_test_code

/- HOL4: ml_translator_test$@temp____smallint_mod_pre_test_code____ : exp -/
def temp_smallint_mod_pre_test_code : ast.exp := temporaryCode.temp_smallint_mod_pre_test_code

/- HOL4: ml_translator_test$@temp____smallint_lt_vec_test_code____ : exp -/
def temp_smallint_lt_vec_test_code : ast.exp := temporaryCode.temp_smallint_lt_vec_test_code

/- HOL4: ml_translator_test$@temp____smallint_lt_str_pre_test_code____ : exp -/
def temp_smallint_lt_str_pre_test_code : ast.exp := temporaryCode.temp_smallint_lt_str_pre_test_code

/- HOL4: ml_translator_test$@temp____smallint_div_test_code____ : exp -/
def temp_smallint_div_test_code : ast.exp := temporaryCode.temp_smallint_div_test_code

/- HOL4: ml_translator_test$@temp____smallint_div_str_pre_test_code____ : exp -/
def temp_smallint_div_str_pre_test_code : ast.exp := temporaryCode.temp_smallint_div_str_pre_test_code

/- HOL4: ml_translator_test$@temp____smallint_div_pre_test_code____ : exp -/
def temp_smallint_div_pre_test_code : ast.exp := temporaryCode.temp_smallint_div_pre_test_code

/- HOL4: ml_translator_test$@temp____shift_test_code____ : exp -/
def temp_shift_test_code : ast.exp := temporaryCode.temp_shift_test_code

/- HOL4: ml_translator_test$@temp____recordtypeidrecseldefv_fupd_code____ : exp -/
def temp_recordtypeidrecseldefv_fupd_code : ast.exp := temporaryCode.temp_recordtypeidrecseldefv_fupd_code

/- HOL4: ml_translator_test$@temp____recordtypeidrecseldefv_code____ : exp -/
def temp_recordtypeidrecseldefv_code : ast.exp := temporaryCode.temp_recordtypeidrecseldefv_code

/- HOL4: ml_translator_test$@temp____recordtypeidrecseldeff_fupd_code____ : exp -/
def temp_recordtypeidrecseldeff_fupd_code : ast.exp := temporaryCode.temp_recordtypeidrecseldeff_fupd_code

/- HOL4: ml_translator_test$@temp____recordtypeidrecseldeff_code____ : exp -/
def temp_recordtypeidrecseldeff_code : ast.exp := temporaryCode.temp_recordtypeidrecseldeff_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefstart_fupd_code____ : exp -/
def temp_recordtypefooseldefstart_fupd_code : ast.exp := temporaryCode.temp_recordtypefooseldefstart_fupd_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefstart_code____ : exp -/
def temp_recordtypefooseldefstart_code : ast.exp := temporaryCode.temp_recordtypefooseldefstart_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefnext_loc_fupd_code____ : exp -/
def temp_recordtypefooseldefnext_loc_fupd_code : ast.exp := temporaryCode.temp_recordtypefooseldefnext_loc_fupd_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefnext_loc_code____ : exp -/
def temp_recordtypefooseldefnext_loc_code : ast.exp := temporaryCode.temp_recordtypefooseldefnext_loc_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefdo_mti_fupd_code____ : exp -/
def temp_recordtypefooseldefdo_mti_fupd_code : ast.exp := temporaryCode.temp_recordtypefooseldefdo_mti_fupd_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefdo_mti_code____ : exp -/
def temp_recordtypefooseldefdo_mti_code : ast.exp := temporaryCode.temp_recordtypefooseldefdo_mti_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefdo_known_fupd_code____ : exp -/
def temp_recordtypefooseldefdo_known_fupd_code : ast.exp := temporaryCode.temp_recordtypefooseldefdo_known_fupd_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefdo_known_code____ : exp -/
def temp_recordtypefooseldefdo_known_code : ast.exp := temporaryCode.temp_recordtypefooseldefdo_known_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefdo_call_fupd_code____ : exp -/
def temp_recordtypefooseldefdo_call_fupd_code : ast.exp := temporaryCode.temp_recordtypefooseldefdo_call_fupd_code

/- HOL4: ml_translator_test$@temp____recordtypefooseldefdo_call_code____ : exp -/
def temp_recordtypefooseldefdo_call_code : ast.exp := temporaryCode.temp_recordtypefooseldefdo_call_code

/- HOL4: ml_translator_test$@temp____ptr_eq_pre_test_code____ : exp -/
def temp_ptr_eq_pre_test_code : ast.exp := temporaryCode.temp_ptr_eq_pre_test_code

/- HOL4: ml_translator_test$@temp____ptr_eq_pair_fast_code____ : exp -/
def temp_ptr_eq_pair_fast_code : ast.exp := temporaryCode.temp_ptr_eq_pair_fast_code

/- HOL4: ml_translator_test$@temp____ptr_eq_many_guard_fast_code____ : exp -/
def temp_ptr_eq_many_guard_fast_code : ast.exp := temporaryCode.temp_ptr_eq_many_guard_fast_code

/- HOL4: ml_translator_test$@temp____ptr_eq_guard_fast_code____ : exp -/
def temp_ptr_eq_guard_fast_code : ast.exp := temporaryCode.temp_ptr_eq_guard_fast_code

/- HOL4: ml_translator_test$@temp____ptr_eq_grouped_guard_fast_code____ : exp -/
def temp_ptr_eq_grouped_guard_fast_code : ast.exp := temporaryCode.temp_ptr_eq_grouped_guard_fast_code

/- HOL4: ml_translator_test$@temp____ptr_eq_fast_eq_code____ : exp -/
def temp_ptr_eq_fast_eq_code : ast.exp := temporaryCode.temp_ptr_eq_fast_eq_code

/- HOL4: ml_translator_test$@temp____ptr_eq_conj_pre_test_code____ : exp -/
def temp_ptr_eq_conj_pre_test_code : ast.exp := temporaryCode.temp_ptr_eq_conj_pre_test_code

/- HOL4: ml_translator_test$@temp____or_pre_code____ : exp -/
def temp_or_pre_code : ast.exp := temporaryCode.temp_or_pre_code

/- HOL4: ml_translator_test$@temp____my_fun_code____ : exp -/
def temp_my_fun_code : ast.exp := temporaryCode.temp_my_fun_code

/- HOL4: ml_translator_test$@temp____module_f5_code____ : exp -/
def temp_module_f5_code : ast.exp := temporaryCode.temp_module_f5_code

/- HOL4: ml_translator_test$@temp____module_f4_code____ : exp -/
def temp_module_f4_code : ast.exp := temporaryCode.temp_module_f4_code

/- HOL4: ml_translator_test$@temp____m4_m5_f_code____ : exp -/
def temp_m4_m5_f_code : ast.exp := temporaryCode.temp_m4_m5_f_code

/- HOL4: ml_translator_test$@temp____m4_f_code____ : exp -/
def temp_m4_f_code : ast.exp := temporaryCode.temp_m4_f_code

/- HOL4: ml_translator_test$@temp____m1_m3_f_code____ : exp -/
def temp_m1_m3_f_code : ast.exp := temporaryCode.temp_m1_m3_f_code

/- HOL4: ml_translator_test$@temp____m1_m2_f_code____ : exp -/
def temp_m1_m2_f_code : ast.exp := temporaryCode.temp_m1_m2_f_code

/- HOL4: ml_translator_test$@temp____m1_f_code____ : exp -/
def temp_m1_f_code : ast.exp := temporaryCode.temp_m1_f_code

/- HOL4: ml_translator_test$@temp____inc_list_code____ : exp -/
def temp_inc_list_code : ast.exp := temporaryCode.temp_inc_list_code

/- HOL4: ml_translator_test$@temp____hidden_f3_code____ : exp -/
def temp_hidden_f3_code : ast.exp := temporaryCode.temp_hidden_f3_code

/- HOL4: ml_translator_test$@temp____hidden_f1_code____ : exp -/
def temp_hidden_f1_code : ast.exp := temporaryCode.temp_hidden_f1_code

/- HOL4: ml_translator_test$@temp____hidden_code____ : exp -/
def temp_hidden_code : ast.exp := temporaryCode.temp_hidden_code

/- HOL4: ml_translator_test$@temp____global_f6_code____ : exp -/
def temp_global_f6_code : ast.exp := temporaryCode.temp_global_f6_code

/- HOL4: ml_translator_test$@temp____global_f2_code____ : exp -/
def temp_global_f2_code : ast.exp := temporaryCode.temp_global_f2_code

/- HOL4: ml_translator_test$@temp____foo_sub_code____ : exp -/
def temp_foo_sub_code : ast.exp := temporaryCode.temp_foo_sub_code

/- HOL4: ml_translator_test$@temp____foo_sub_1_code____ : exp -/
def temp_foo_sub_1_code : ast.exp := temporaryCode.temp_foo_sub_1_code

/- HOL4: ml_translator_test$@temp____foo2_code____ : exp -/
def temp_foo2_code : ast.exp := temporaryCode.temp_foo2_code

/- HOL4: ml_translator_test$@temp____foo1_code____ : exp -/
def temp_foo1_code : ast.exp := temporaryCode.temp_foo1_code

/- HOL4: ml_translator_test$@temp____dest_var_code____ : exp -/
def temp_dest_var_code : ast.exp := temporaryCode.temp_dest_var_code

/- HOL4: ml_translator_test$@temp____dest_a2_code____ : exp -/
def temp_dest_a2_code : ast.exp := temporaryCode.temp_dest_a2_code

/- HOL4: ml_translator_test$@temp____char_to_byte_code____ : exp -/
def temp_char_to_byte_code : ast.exp := temporaryCode.temp_char_to_byte_code

/- HOL4: ml_translator_test$@temp____char_at_unsafe_code____ : exp -/
def temp_char_at_unsafe_code : ast.exp := temporaryCode.temp_char_at_unsafe_code

/- HOL4: ml_translator_test$@temp____char_at_code____ : exp -/
def temp_char_at_code : ast.exp := temporaryCode.temp_char_at_code

/- HOL4: ml_translator_test$@temp____bar_code____ : exp -/
def temp_bar_code : ast.exp := temporaryCode.temp_bar_code

/- HOL4: ml_translator_test$@temp____assert_shape_test_code____ : exp -/
def temp_assert_shape_test_code : ast.exp := temporaryCode.temp_assert_shape_test_code

/- HOL4: ml_translator_test$@temp____assert_cons_test_code____ : exp -/
def temp_assert_cons_test_code : ast.exp := temporaryCode.temp_assert_cons_test_code

/- HOL4: ml_translator_test$@temp____assert_cons_list_test_code____ : exp -/
def temp_assert_cons_list_test_code : ast.exp := temporaryCode.temp_assert_cons_list_test_code

/- HOL4: ml_translator_test$@temp____and_pre_code____ : exp -/
def temp_and_pre_code : ast.exp := temporaryCode.temp_and_pre_code

end ml_translator_test
