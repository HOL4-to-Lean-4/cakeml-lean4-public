import CakeML.Translator.MlTranslatorTest
import CakeML.Aux.MCUPartA.TestNums
import CakeML.Aux.MCUPartA.TestSmall
import CakeML.Aux.MCUPartA.TestTrees
import CakeML.Aux.MCUPartA.TestWords
import CakeML.Aux.MCUPartA.TestStrings

namespace ml_translator_test
open HOL mlstring semanticPrimitives
open ml_translator hiding Eq And
open Aux.MCUPartA

/- HOL4: PRECONDITION (zip4_side v1)
⊢ (Eq (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) v1 --> LIST_TYPE (PAIR_TYPE a b)) ZIP4 zip4_v -/
theorem zip4_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop)
    (v1 : List α × List β) :
    PRECONDITION (zip4_side v1) →
    Arrow (ml_translator.Eq (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) v1) (LIST_TYPE (PAIR_TYPE a b))
      ZIP4 zip4_v := fun h => eqArr1 (t_zip4 a b v1.1 v1.2 h)

/- HOL4: PRECONDITION (zip2_side v v9)
⊢ (Eq (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) v --> Eq INT v9 --> LIST_TYPE (PAIR_TYPE a b)) ZIP2 zip2_v -/
theorem zip2_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop)
    (v : List α × List β) (v9 : Int) :
    PRECONDITION (zip2_side v v9) →
    Arrow (ml_translator.Eq (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) v)
      (Arrow (ml_translator.Eq INT v9) (LIST_TYPE (PAIR_TYPE a b)))
      ZIP2 zip2_v := fun h => eqStep (t_zip2 a b v.1 v.2 v9 h) fun _ h => eqArr1 h

/- HOL4: ⊢ (WORD --> BOOL) word_msb word_msb_v -/
theorem word_msb_v_thm :
    Arrow (WORD (α := Fin 64)) BOOL (word_msb (α := Fin 64)) word_msb_v := t_word_msb

/- HOL4: ⊢ (NUM --> NUM) uses_hidden2 uses_hidden2_v -/
theorem uses_hidden2_v_thm :
    Arrow NUM NUM uses_hidden2 uses_hidden2_v := t_uses2

/- HOL4: ⊢ (NUM --> NUM) uses_hidden1 uses_hidden1_v -/
theorem uses_hidden1_v_thm :
    Arrow NUM NUM uses_hidden1 uses_hidden1_v := t_uses1

/- HOL4: ⊢ (PAIR_TYPE NUM NUM --> UNIT_TYPE) tuple_termination tuple_termination_v -/
theorem tuple_termination_v_thm :
    Arrow (PAIR_TYPE NUM NUM) UNIT_TYPE tuple_termination tuple_termination_v := fun p => t_tuple _ p.1 p.2 rfl

/- HOL4: PRECONDITION (the_side v)
⊢ (Eq (OPTION_TYPE a) v --> a) THE the_v -/
theorem the_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v : Option α) :
    PRECONDITION (the_side v) →
    Arrow (ml_translator.Eq (OPTION_TYPE a) v) a THE the_v := fun h => eqArr1 (t_the a v h)

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_IDREC_TYPE a --> ML_TRANSLATOR_TEST_T_TYPE a) test test_v -/
theorem test_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE a) (ML_TRANSLATOR_TEST_T_TYPE a) test test_v := t_test a

/- HOL4: test3_ind
⊢ (ML_TRANSLATOR_TEST_TT_TYPE --> LIST_TYPE UNIT_TYPE) test3 test3_v -/
theorem test3_v_thm :
    test3_ind →
    Arrow ML_TRANSLATOR_TEST_TT_TYPE (LIST_TYPE UNIT_TYPE) test3 test3_v := fun _ => t_test3

/- HOL4: ⊢ (FLOAT64 --> FLOAT64 --> FLOAT64 --> FLOAT64) test2 test2_v -/
theorem test2_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 (Arrow FLOAT64 FLOAT64)) test2 test2_v := t_test2

/- HOL4: ⊢ (FLOAT64 --> FLOAT64) test1 test1_v -/
theorem test1_v_thm :
    Arrow FLOAT64 FLOAT64 test1 test1_v := t_test1

/- HOL4: ⊢ (NUM --> LIST_TYPE a --> LIST_TYPE a) TAKE take_v -/
theorem take_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a)) TAKE take_v := fun n => toArr1 fun xs => t_take a xs n

/- HOL4: ⊢ (NUM --> NUM --> (NUM --> a) --> LIST_TYPE a --> LIST_TYPE a) tabulate_aux tabulate_aux_v -/
theorem tabulate_aux_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow NUM (Arrow (Arrow NUM a) (Arrow (LIST_TYPE a) (LIST_TYPE a))))
      mllist.tabulate_aux tabulate_aux_v := fun n => toArr3 fun m f acc => t_tabulate a f m _ n acc rfl

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> STRING_TYPE) strcat strcat_v -/
theorem strcat_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat strcat_v := t_strcat

/- HOL4: ⊢ (HOL_STRING_TYPE --> BOOL) str_ex6 str_ex6_v -/
theorem str_ex6_v_thm :
    Arrow HOL_STRING_TYPE BOOL str_ex6 str_ex6_v := t_ex6

/- HOL4: ⊢ (HOL_STRING_TYPE --> HOL_STRING_TYPE) str_ex5 str_ex5_v -/
theorem str_ex5_v_thm :
    Arrow HOL_STRING_TYPE HOL_STRING_TYPE str_ex5 str_ex5_v := t_ex5

/- HOL4: ⊢ (HOL_STRING_TYPE --> LIST_TYPE CHAR) str_ex4 str_ex4_v -/
theorem str_ex4_v_thm :
    Arrow HOL_STRING_TYPE (LIST_TYPE CHAR) str_ex4 str_ex4_v := t_ex4

/- HOL4: ⊢ (HOL_STRING_TYPE --> LIST_TYPE NUM) str_ex3 str_ex3_v -/
theorem str_ex3_v_thm :
    Arrow HOL_STRING_TYPE (LIST_TYPE NUM) str_ex3 str_ex3_v := t_ex3

/- HOL4: ⊢ (HOL_STRING_TYPE --> LIST_TYPE NUM) str_ex2 str_ex2_v -/
theorem str_ex2_v_thm :
    Arrow HOL_STRING_TYPE (LIST_TYPE NUM) str_ex2 str_ex2_v := t_ex2

/- HOL4: ⊢ (HOL_STRING_TYPE --> HOL_STRING_TYPE --> HOL_STRING_TYPE) str_ex1 str_ex1_v -/
theorem str_ex1_v_thm :
    Arrow HOL_STRING_TYPE (Arrow HOL_STRING_TYPE HOL_STRING_TYPE) str_ex1 str_ex1_v := t_ex1

/- HOL4: state_fold_ind
⊢ (LIST_TYPE NUM --> NUM --> NUM) state_fold state_fold_v -/
theorem state_fold_v_thm :
    state_fold_ind →
    Arrow (LIST_TYPE NUM) (Arrow NUM NUM) state_fold state_fold_v := fun _ xs => toArr1 fun s => t_fold xs s

/- HOL4: ⊢ (LIST_TYPE NUM --> NUM --> NUM) state_fold state_fold_1_v -/
theorem state_fold_1_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow NUM NUM) state_fold state_fold_1_v := fun xs => toArr1 fun s => t_fold1 xs s

/- HOL4: PRECONDITION (smallnum_sub_str_pre_test_side v1 v2 v3)
⊢ (Eq NUM v1 --> Eq NUM v2 --> Eq STRING_TYPE v3 --> NUM) smallnum_sub_str_pre_test smallnum_sub_str_pre_test_v -/
theorem smallnum_sub_str_pre_test_v_thm (v1 : Nat) (v2 : Nat) (v3 : mlstring) :
    PRECONDITION (smallnum_sub_str_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq STRING_TYPE v3) NUM))
      smallnum_sub_str_pre_test smallnum_sub_str_pre_test_v := fun h =>
  eqStep (t_substr v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallnum_sub_pre_test_side v1 v2 v3)
⊢ (Eq NUM v1 --> Eq NUM v2 --> Eq (VECTOR_TYPE NUM) v3 --> PAIR_TYPE NUM NUM) smallnum_sub_pre_test
  smallnum_sub_pre_test_v -/
theorem smallnum_sub_pre_test_v_thm (v1 : Nat) (v2 : Nat) (v3 : regexp_compiler.vector Nat) :
    PRECONDITION (smallnum_sub_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq (VECTOR_TYPE NUM) v3) (PAIR_TYPE NUM NUM)))
      smallnum_sub_pre_test smallnum_sub_pre_test_v := fun h =>
  eqStep (t_subpre v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallnum_mod_str_pre_test_side v1 v2 v3)
⊢ (Eq NUM v1 --> Eq NUM v2 --> Eq STRING_TYPE v3 --> NUM) smallnum_mod_str_pre_test smallnum_mod_str_pre_test_v -/
theorem smallnum_mod_str_pre_test_v_thm (v1 : Nat) (v2 : Nat) (v3 : mlstring) :
    PRECONDITION (smallnum_mod_str_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq STRING_TYPE v3) NUM))
      smallnum_mod_str_pre_test smallnum_mod_str_pre_test_v := fun h =>
  eqStep (t_modstr v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallnum_mod_pre_test_side v1 v2 v3)
⊢ (Eq NUM v1 --> Eq NUM v2 --> Eq (VECTOR_TYPE NUM) v3 --> PAIR_TYPE NUM NUM) smallnum_mod_pre_test
  smallnum_mod_pre_test_v -/
theorem smallnum_mod_pre_test_v_thm (v1 : Nat) (v2 : Nat) (v3 : regexp_compiler.vector Nat) :
    PRECONDITION (smallnum_mod_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq (VECTOR_TYPE NUM) v3) (PAIR_TYPE NUM NUM)))
      smallnum_mod_pre_test smallnum_mod_pre_test_v := fun h =>
  eqStep (t_modpre v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallnum_div_test_side v1 v2)
⊢ (Eq NUM v1 --> Eq NUM v2 --> NUM) smallnum_div_test smallnum_div_test_v -/
theorem smallnum_div_test_v_thm (v1 : Nat) (v2 : Nat) :
    PRECONDITION (smallnum_div_test_side v1 v2) →
    Arrow (ml_translator.Eq NUM v1) (Arrow (ml_translator.Eq NUM v2) NUM)
      smallnum_div_test smallnum_div_test_v := fun h => eqStep (t_numdiv v1 v2 h) fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallnum_div_str_pre_test_side v1 v2 v3)
⊢ (Eq NUM v1 --> Eq NUM v2 --> Eq STRING_TYPE v3 --> NUM) smallnum_div_str_pre_test smallnum_div_str_pre_test_v -/
theorem smallnum_div_str_pre_test_v_thm (v1 : Nat) (v2 : Nat) (v3 : mlstring) :
    PRECONDITION (smallnum_div_str_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq STRING_TYPE v3) NUM))
      smallnum_div_str_pre_test smallnum_div_str_pre_test_v := fun h =>
  eqStep (t_divstr v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallnum_div_pre_test_side v1 v2 v3)
⊢ (Eq NUM v1 --> Eq NUM v2 --> Eq (VECTOR_TYPE NUM) v3 --> PAIR_TYPE NUM NUM) smallnum_div_pre_test
  smallnum_div_pre_test_v -/
theorem smallnum_div_pre_test_v_thm (v1 : Nat) (v2 : Nat) (v3 : regexp_compiler.vector Nat) :
    PRECONDITION (smallnum_div_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq (VECTOR_TYPE NUM) v3) (PAIR_TYPE NUM NUM)))
      smallnum_div_pre_test smallnum_div_pre_test_v := fun h =>
  eqStep (t_divpre v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallnum_add_vec_test_side v2 v3 v1)
⊢ (Eq NUM v2 --> Eq NUM v3 --> Eq (VECTOR_TYPE a) v1 --> NUM) smallnum_add_vec_test smallnum_add_vec_test_v -/
theorem smallnum_add_vec_test_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v2 : Nat)
    (v3 : Nat) (v1 : regexp_compiler.vector α) :
    PRECONDITION (smallnum_add_vec_test_side v2 v3 v1) →
    Arrow (ml_translator.Eq NUM v2)
      (Arrow (ml_translator.Eq NUM v3) (Arrow (ml_translator.Eq (VECTOR_TYPE a) v1) NUM))
      smallnum_add_vec_test smallnum_add_vec_test_v := fun h =>
  eqStep (t_addvec a v2 v3 v1 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallint_mod_str_pre_test_side v1 v2 v3)
⊢ (Eq INT v1 --> Eq INT v2 --> Eq STRING_TYPE v3 --> INT) smallint_mod_str_pre_test smallint_mod_str_pre_test_v -/
theorem smallint_mod_str_pre_test_v_thm (v1 : Int) (v2 : Int) (v3 : mlstring) :
    PRECONDITION (smallint_mod_str_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq INT v1)
      (Arrow (ml_translator.Eq INT v2) (Arrow (ml_translator.Eq STRING_TYPE v3) INT))
      smallint_mod_str_pre_test smallint_mod_str_pre_test_v := fun h =>
  eqStep (t_imodstr v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallint_mod_pre_test_side v1 v2 v3)
⊢ (Eq INT v1 --> Eq INT v2 --> Eq (VECTOR_TYPE NUM) v3 --> PAIR_TYPE INT INT) smallint_mod_pre_test
  smallint_mod_pre_test_v -/
theorem smallint_mod_pre_test_v_thm (v1 : Int) (v2 : Int) (v3 : regexp_compiler.vector Nat) :
    PRECONDITION (smallint_mod_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq INT v1)
      (Arrow (ml_translator.Eq INT v2) (Arrow (ml_translator.Eq (VECTOR_TYPE NUM) v3) (PAIR_TYPE INT INT)))
      smallint_mod_pre_test smallint_mod_pre_test_v := fun h =>
  eqStep (t_imodpre v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallint_lt_vec_test_side v2 v3 v1)
⊢ (Eq INT v2 --> Eq INT v3 --> Eq (VECTOR_TYPE a) v1 --> BOOL) smallint_lt_vec_test smallint_lt_vec_test_v -/
theorem smallint_lt_vec_test_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v2 : Int) (v3 : Int)
    (v1 : regexp_compiler.vector α) :
    PRECONDITION (smallint_lt_vec_test_side v2 v3 v1) →
    Arrow (ml_translator.Eq INT v2)
      (Arrow (ml_translator.Eq INT v3) (Arrow (ml_translator.Eq (VECTOR_TYPE a) v1) BOOL))
      smallint_lt_vec_test smallint_lt_vec_test_v := fun h =>
  eqStep (t_ltvec a v2 v3 v1 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallint_lt_str_pre_test_side v1 v2 v3)
⊢ (Eq INT v1 --> Eq INT v2 --> Eq STRING_TYPE v3 --> BOOL) smallint_lt_str_pre_test smallint_lt_str_pre_test_v -/
theorem smallint_lt_str_pre_test_v_thm (v1 : Int) (v2 : Int) (v3 : mlstring) :
    PRECONDITION (smallint_lt_str_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq INT v1)
      (Arrow (ml_translator.Eq INT v2) (Arrow (ml_translator.Eq STRING_TYPE v3) BOOL))
      smallint_lt_str_pre_test smallint_lt_str_pre_test_v := fun h =>
  eqStep (t_iltstr v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallint_div_test_side v1 v2)
⊢ (Eq INT v1 --> Eq INT v2 --> INT) smallint_div_test smallint_div_test_v -/
theorem smallint_div_test_v_thm (v1 : Int) (v2 : Int) :
    PRECONDITION (smallint_div_test_side v1 v2) →
    Arrow (ml_translator.Eq INT v1) (Arrow (ml_translator.Eq INT v2) INT)
      smallint_div_test smallint_div_test_v := fun h => eqStep (t_intdiv v1 v2 h) fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallint_div_str_pre_test_side v1 v2 v3)
⊢ (Eq INT v1 --> Eq INT v2 --> Eq STRING_TYPE v3 --> INT) smallint_div_str_pre_test smallint_div_str_pre_test_v -/
theorem smallint_div_str_pre_test_v_thm (v1 : Int) (v2 : Int) (v3 : mlstring) :
    PRECONDITION (smallint_div_str_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq INT v1)
      (Arrow (ml_translator.Eq INT v2) (Arrow (ml_translator.Eq STRING_TYPE v3) INT))
      smallint_div_str_pre_test smallint_div_str_pre_test_v := fun h =>
  eqStep (t_idivstr v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (smallint_div_pre_test_side v1 v2 v3)
⊢ (Eq INT v1 --> Eq INT v2 --> Eq (VECTOR_TYPE NUM) v3 --> PAIR_TYPE INT INT) smallint_div_pre_test
  smallint_div_pre_test_v -/
theorem smallint_div_pre_test_v_thm (v1 : Int) (v2 : Int) (v3 : regexp_compiler.vector Nat) :
    PRECONDITION (smallint_div_pre_test_side v1 v2 v3) →
    Arrow (ml_translator.Eq INT v1)
      (Arrow (ml_translator.Eq INT v2) (Arrow (ml_translator.Eq (VECTOR_TYPE NUM) v3) (PAIR_TYPE INT INT)))
      smallint_div_pre_test smallint_div_pre_test_v := fun h =>
  eqStep (t_idivpre v1 v2 v3 h) fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: ⊢ (WORD --> NUM --> WORD) shift_test shift_test_v -/
theorem shift_test_v_thm :
    Arrow (WORD (α := Fin 64)) (Arrow NUM (WORD (α := Fin 64))) shift_test shift_test_v := t_shift_test

/- HOL4: ⊢ (NUM --> ML_TRANSLATOR_TEST_ROSE_TREE_TYPE --> LIST_TYPE NUM) rose_label rose_label_v -/
theorem rose_label_v_thm :
    Arrow NUM (Arrow ML_TRANSLATOR_TEST_ROSE_TREE_TYPE (LIST_TYPE NUM)) rose_label rose_label_v :=
  haveI : Nonempty rose_tree := ⟨.RoseLeaf 0⟩
  fun k => toArr1 fun t => t_rose_label t k

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_ROSE_TREE_TYPE --> LIST_TYPE NUM) rose_flatten rose_flatten_v -/
theorem rose_flatten_v_thm :
    Arrow ML_TRANSLATOR_TEST_ROSE_TREE_TYPE (LIST_TYPE NUM) rose_flatten rose_flatten_v := t_rose_flatten

/- HOL4: ⊢ (LIST_TYPE a --> LIST_TYPE a) REVERSE reverse_v -/
theorem reverse_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (LIST_TYPE a) REVERSE reverse_v := t_reverse a

/- HOL4: ⊢ (LIST_TYPE a --> LIST_TYPE a) REVERSE reverse_1_v -/
theorem reverse_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (LIST_TYPE a) REVERSE reverse_1_v := t_reverse1 a

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_IDREC_TYPE a --> NUM) idrec_v recordtypeidrecseldefv_v -/
theorem recordtypeidrecseldefv_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE a) NUM idrec.v recordtypeidrecseldefv_v := t_idrec_v a

/- HOL4: ⊢ ((NUM --> NUM) --> ML_TRANSLATOR_TEST_IDREC_TYPE a --> ML_TRANSLATOR_TEST_IDREC_TYPE a) v_fupd
  recordtypeidrecseldefv_fupd_v -/
theorem recordtypeidrecseldefv_fupd_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow NUM NUM) (Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE a) (ML_TRANSLATOR_TEST_IDREC_TYPE a))
      idrec.v_fupd recordtypeidrecseldefv_fupd_v := t_idrec_v_fupd a

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_IDREC_TYPE a --> a) idrec_f recordtypeidrecseldeff_v -/
theorem recordtypeidrecseldeff_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE a) a idrec.f recordtypeidrecseldeff_v := t_idrec_f a

/- HOL4: ⊢ ((a --> b) --> ML_TRANSLATOR_TEST_IDREC_TYPE a --> ML_TRANSLATOR_TEST_IDREC_TYPE b) f_fupd recordtypeidrecseldeff_fupd_v -/
theorem recordtypeidrecseldeff_fupd_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop)
    (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (ML_TRANSLATOR_TEST_IDREC_TYPE a) (ML_TRANSLATOR_TEST_IDREC_TYPE b))
      idrec.f_fupd recordtypeidrecseldeff_fupd_v := t_idrec_f_fupd a b

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_FOO_TYPE --> NUM) foo_start recordtypefooseldefstart_v -/
theorem recordtypefooseldefstart_v_thm :
    Arrow ML_TRANSLATOR_TEST_FOO_TYPE NUM fooRec.start recordtypefooseldefstart_v := t_start

/- HOL4: ⊢ ((NUM --> NUM) --> ML_TRANSLATOR_TEST_FOO_TYPE --> ML_TRANSLATOR_TEST_FOO_TYPE) start_fupd
  recordtypefooseldefstart_fupd_v -/
theorem recordtypefooseldefstart_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
      fooRec.start_fupd recordtypefooseldefstart_fupd_v := t_start_fupd

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_FOO_TYPE --> NUM) foo_next_loc recordtypefooseldefnext_loc_v -/
theorem recordtypefooseldefnext_loc_v_thm :
    Arrow ML_TRANSLATOR_TEST_FOO_TYPE NUM fooRec.next_loc recordtypefooseldefnext_loc_v := t_next_loc

/- HOL4: ⊢ ((NUM --> NUM) --> ML_TRANSLATOR_TEST_FOO_TYPE --> ML_TRANSLATOR_TEST_FOO_TYPE) next_loc_fupd
  recordtypefooseldefnext_loc_fupd_v -/
theorem recordtypefooseldefnext_loc_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
      fooRec.next_loc_fupd recordtypefooseldefnext_loc_fupd_v := t_next_loc_fupd

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_FOO_TYPE --> BOOL) foo_do_mti recordtypefooseldefdo_mti_v -/
theorem recordtypefooseldefdo_mti_v_thm :
    Arrow ML_TRANSLATOR_TEST_FOO_TYPE BOOL fooRec.do_mti recordtypefooseldefdo_mti_v := t_do_mti

/- HOL4: ⊢ ((BOOL --> BOOL) --> ML_TRANSLATOR_TEST_FOO_TYPE --> ML_TRANSLATOR_TEST_FOO_TYPE) do_mti_fupd
  recordtypefooseldefdo_mti_fupd_v -/
theorem recordtypefooseldefdo_mti_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
      fooRec.do_mti_fupd recordtypefooseldefdo_mti_fupd_v := t_do_mti_fupd

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_FOO_TYPE --> BOOL) foo_do_known recordtypefooseldefdo_known_v -/
theorem recordtypefooseldefdo_known_v_thm :
    Arrow ML_TRANSLATOR_TEST_FOO_TYPE BOOL fooRec.do_known recordtypefooseldefdo_known_v := t_do_known

/- HOL4: ⊢ ((BOOL --> BOOL) --> ML_TRANSLATOR_TEST_FOO_TYPE --> ML_TRANSLATOR_TEST_FOO_TYPE) do_known_fupd
  recordtypefooseldefdo_known_fupd_v -/
theorem recordtypefooseldefdo_known_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
      fooRec.do_known_fupd recordtypefooseldefdo_known_fupd_v := t_do_known_fupd

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_FOO_TYPE --> BOOL) foo_do_call recordtypefooseldefdo_call_v -/
theorem recordtypefooseldefdo_call_v_thm :
    Arrow ML_TRANSLATOR_TEST_FOO_TYPE BOOL fooRec.do_call recordtypefooseldefdo_call_v := t_do_call

/- HOL4: ⊢ ((BOOL --> BOOL) --> ML_TRANSLATOR_TEST_FOO_TYPE --> ML_TRANSLATOR_TEST_FOO_TYPE) do_call_fupd
  recordtypefooseldefdo_call_fupd_v -/
theorem recordtypefooseldefdo_call_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow ML_TRANSLATOR_TEST_FOO_TYPE ML_TRANSLATOR_TEST_FOO_TYPE)
      fooRec.do_call_fupd recordtypefooseldefdo_call_fupd_v := t_do_call_fupd

/- HOL4: PRECONDITION (ptr_eq_pre_test_side v1 v2)
⊢ (Eq NUM v1 --> Eq NUM v2 --> NUM) ptr_eq_pre_test ptr_eq_pre_test_v -/
theorem ptr_eq_pre_test_v_thm (v1 : Nat) (v2 : Nat) :
    PRECONDITION (ptr_eq_pre_test_side v1 v2) →
    Arrow (ml_translator.Eq NUM v1) (Arrow (ml_translator.Eq NUM v2) NUM)
      ptr_eq_pre_test ptr_eq_pre_test_v := fun h => eqStep (t_ptr2 v1 v2 h) fun _ h => eqArr1 h

/- HOL4: ⊢ (LIST_TYPE NUM --> LIST_TYPE NUM --> NUM --> NUM --> PAIR_TYPE (LIST_TYPE NUM) NUM) ptr_eq_pair_fast ptr_eq_pair_fast_v -/
theorem ptr_eq_pair_fast_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) (Arrow NUM (Arrow NUM (PAIR_TYPE (LIST_TYPE NUM) NUM))))
      ptr_eq_pair_fast ptr_eq_pair_fast_v := t_ptr3

/- HOL4: ⊢ (LIST_TYPE NUM --> LIST_TYPE NUM --> LIST_TYPE NUM --> LIST_TYPE NUM --> NUM --> NUM --> BOOL -->
 PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE NUM) NUM)) ptr_eq_many_guard_fast ptr_eq_many_guard_fast_v -/
theorem ptr_eq_many_guard_fast_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM)
      (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM)
        (Arrow NUM (Arrow NUM (Arrow BOOL (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE NUM) NUM))))))))
      ptr_eq_many_guard_fast ptr_eq_many_guard_fast_v := t_ptr5

/- HOL4: ⊢ (LIST_TYPE NUM --> LIST_TYPE NUM --> BOOL --> BOOL) ptr_eq_guard_fast ptr_eq_guard_fast_v -/
theorem ptr_eq_guard_fast_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) (Arrow BOOL BOOL))
      ptr_eq_guard_fast ptr_eq_guard_fast_v := t_ptr4

/- HOL4: ⊢ (NUM --> NUM --> NUM --> NUM --> NUM --> NUM --> BOOL) ptr_eq_grouped_guard_fast ptr_eq_grouped_guard_fast_v -/
theorem ptr_eq_grouped_guard_fast_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM BOOL)))))
      ptr_eq_grouped_guard_fast ptr_eq_grouped_guard_fast_v := t_ptr6

/- HOL4: ⊢ (LIST_TYPE NUM --> LIST_TYPE NUM --> BOOL) ptr_eq_fast_eq ptr_eq_fast_eq_v -/
theorem ptr_eq_fast_eq_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) BOOL) ptr_eq_fast_eq ptr_eq_fast_eq_v := t_ptr1

/- HOL4: PRECONDITION (ptr_eq_conj_pre_test_side v3 v4 v5 v2 v1)
⊢ (Eq NUM v3 --> Eq NUM v4 --> Eq NUM v5 --> Eq NUM v2 --> Eq BOOL v1 --> NUM) ptr_eq_conj_pre_test ptr_eq_conj_pre_test_v -/
theorem ptr_eq_conj_pre_test_v_thm (v3 : Nat) (v4 : Nat) (v5 : Nat) (v2 : Nat) (v1 : Prop) :
    PRECONDITION (ptr_eq_conj_pre_test_side v3 v4 v5 v2 v1) →
    Arrow (ml_translator.Eq NUM v3)
      (Arrow (ml_translator.Eq NUM v4) (Arrow (ml_translator.Eq NUM v5)
        (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq BOOL v1) NUM))))
      ptr_eq_conj_pre_test ptr_eq_conj_pre_test_v := fun h =>
  eqStep (t_ptr7 v3 v4 v5 v2 v1 h) fun _ h => eqStep h fun _ h => eqStep h fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: ⊢ (LIST_TYPE ML_TRANSLATOR_TEST_PEXP_TYPE --> NUM) pexp_counts pexp_counts_v -/
theorem pexp_counts_v_thm :
    Arrow (LIST_TYPE ML_TRANSLATOR_TEST_PEXP_TYPE) NUM pexp_counts pexp_counts_v := fun es => t_counts_of es fun e _ => t_count e

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_PEXP_TYPE --> NUM) pexp_count pexp_count_v -/
theorem pexp_count_v_thm :
    Arrow ML_TRANSLATOR_TEST_PEXP_TYPE NUM pexp_count pexp_count_v := t_count

/- HOL4: ⊢ (LIST_TYPE (PAIR_TYPE NUM ML_TRANSLATOR_TEST_PEXP_TYPE) --> NUM) pexp_count_pes pexp_count_pes_v -/
theorem pexp_count_pes_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE NUM ML_TRANSLATOR_TEST_PEXP_TYPE)) NUM
      pexp_count_pes pexp_count_pes_v := fun ps => t_pes_of ps fun p _ => t_count p.2

/- HOL4: ⊢ (INT --> BOOL) or_pre or_pre_v -/
theorem or_pre_v_thm :
    Arrow INT BOOL or_pre or_pre_v := t_or_pre

/- HOL4: ⊢ (PAIR_TYPE NUM (PAIR_TYPE NUM NUM) --> NUM) nested_tuple_termination nested_tuple_termination_v -/
theorem nested_tuple_termination_v_thm :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) NUM
      nested_tuple_termination nested_tuple_termination_v := fun p => t_nested _ p.1 p.2.1 p.2.2 rfl

/- HOL4: native_state_step_ind
⊢ (NUM --> NUM --> NUM) native_state_step native_state_step_v -/
theorem native_state_step_v_thm :
    native_state_step_ind →
    Arrow NUM (Arrow NUM NUM) native_state_step native_state_step_v := fun _ n => toArr1 fun s => t_native n s

/- HOL4: ⊢ (NUM --> BOOL) my_odd my_odd_v -/
theorem my_odd_v_thm :
    Arrow NUM BOOL my_odd my_odd_v := fun n => (t_parity n).2

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_MY_TYPE_TYPE --> NUM) my_fun my_fun_v -/
theorem my_fun_v_thm :
    Arrow ML_TRANSLATOR_TEST_MY_TYPE_TYPE NUM my_fun my_fun_v := t_my_fun

/- HOL4: ⊢ (NUM --> BOOL) my_even my_even_v -/
theorem my_even_v_thm :
    Arrow NUM BOOL my_even my_even_v := fun n => (t_parity n).1

/- HOL4: ⊢ (LIST_TYPE UNIT_TYPE --> LIST_TYPE UNIT_TYPE) module_f5 module_f5_v -/
theorem module_f5_v_thm :
    Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) module_f5 module_f5_v := t_f5

/- HOL4: ⊢ (LIST_TYPE UNIT_TYPE --> LIST_TYPE UNIT_TYPE) module_f4 module_f4_v -/
theorem module_f4_v_thm :
    Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) module_f4 module_f4_v := t_f4

/- HOL4: EqualityType a
⊢ (a --> LIST_TYPE a --> BOOL) MEMBER member_v -/
theorem member_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow a (Arrow (LIST_TYPE a) BOOL) MEMBER member_v := fun h x => toArr1 fun xs => t_member a h x xs

/- HOL4: ⊢ ((a --> b) --> LIST_TYPE a --> LIST_TYPE b) MAP map_v -/
theorem map_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (LIST_TYPE a) (LIST_TYPE b)) MAP map_v :=
  fun f => toArr1 fun xs w hw => t_map a b f xs w fun x _ => hw x

/- HOL4: ⊢ ((b --> a) --> LIST_TYPE b --> LIST_TYPE a) map_again map_again_v -/
theorem map_again_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop)
    (b : β → v → Prop) :
    Arrow (Arrow b a) (Arrow (LIST_TYPE b) (LIST_TYPE a)) map_again map_again_v :=
  fun f => toArr1 fun xs => t_map_again b a f xs

/- HOL4: ⊢ ((a --> b) --> LIST_TYPE a --> LIST_TYPE b) MAP map_1_v -/
theorem map_1_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (LIST_TYPE a) (LIST_TYPE b)) MAP map_1_v :=
  fun f => toArr1 fun xs w hw => t_map1 a b f xs w fun x _ => hw x

/- HOL4: ⊢ (NUM --> NUM) m4_m5_f m4_m5_f_v -/
theorem m4_m5_f_v_thm :
    Arrow NUM NUM m4_m5_f m4_m5_f_v := t_m4_m5

/- HOL4: ⊢ (NUM --> NUM) m4_f m4_f_v -/
theorem m4_f_v_thm :
    Arrow NUM NUM m4_f m4_f_v := t_m4

/- HOL4: ⊢ (NUM --> NUM) m1_m3_f m1_m3_f_v -/
theorem m1_m3_f_v_thm :
    Arrow NUM NUM m1_m3_f m1_m3_f_v := t_m1_m3

/- HOL4: ⊢ (NUM --> NUM) m1_m2_f m1_m2_f_v -/
theorem m1_m2_f_v_thm :
    Arrow NUM NUM m1_m2_f m1_m2_f_v := t_m1_m2

/- HOL4: ⊢ (NUM --> NUM) m1_f m1_f_v -/
theorem m1_f_v_thm :
    Arrow NUM NUM m1_f m1_f_v := t_m1

/- HOL4: ⊢ ((a --> b --> BOOL) --> LIST_TYPE a --> LIST_TYPE b --> BOOL) LIST_REL list_rel_v -/
theorem list_rel_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b BOOL)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE b) BOOL))
      LIST_REL list_rel_v := fun R => toArr2 fun xs ys => t_list_rel a b R xs ys

/- HOL4: ⊢ (LIST_TYPE ML_TRANSLATOR_TEST_LIST_DATA_TYPE --> NUM) list_data_length2 list_data_length2_v -/
theorem list_data_length2_v_thm :
    Arrow (LIST_TYPE ML_TRANSLATOR_TEST_LIST_DATA_TYPE) NUM list_data_length2 list_data_length2_v :=
  fun ds => t_data2_of ds fun d _ => t_data1 d

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_LIST_DATA_TYPE --> NUM) list_data_length1 list_data_length1_v -/
theorem list_data_length1_v_thm :
    Arrow ML_TRANSLATOR_TEST_LIST_DATA_TYPE NUM list_data_length1 list_data_length1_v := t_data1

/- HOL4: ⊢ (LIST_TYPE a --> NUM) LENGTH length_v -/
theorem length_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) NUM LENGTH length_v := t_length a

/- HOL4: EqualityType a,
  PRECONDITION (last_side v)
⊢ (Eq (LIST_TYPE a) v --> a) LAST last_v -/
theorem last_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v : List α) :
    EqualityType a →
    PRECONDITION (last_side v) →
    Arrow (ml_translator.Eq (LIST_TYPE a) v) a LAST last_v := fun ha h => eqArr1 (t_last a ha v h)

/- HOL4: ⊢ (NUM --> ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a --> NUM) induction_fold induction_fold_v -/
theorem induction_fold_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a) NUM)
      induction_fold induction_fold_v :=
  haveI : Nonempty (induction_tree α) := ⟨.IndTip (Classical.choice inferInstance)⟩
  fun n => toArr1 fun t => t_ind_fold a t n

/- HOL4: ⊢ (LIST_TYPE NUM --> LIST_TYPE NUM) inc_list inc_list_v -/
theorem inc_list_v_thm :
    Arrow (LIST_TYPE NUM) (LIST_TYPE NUM) inc_list inc_list_v := t_inc_list

/- HOL4: ⊢ (NAMESPACE_ID_TYPE HOL_STRING_TYPE HOL_STRING_TYPE --> STRING_TYPE) id_to_string id_to_string_v -/
theorem id_to_string_v_thm :
    Arrow (NAMESPACE_ID_TYPE HOL_STRING_TYPE HOL_STRING_TYPE) STRING_TYPE
      id_to_string id_to_string_v := t_id

/- HOL4: ⊢ (NUM --> NUM) hidden hidden_v_0 -/
theorem hidden_v_thm :
    Arrow NUM NUM hidden hidden_v_0 := t_hidden0

/- HOL4: ⊢ (LIST_TYPE UNIT_TYPE --> LIST_TYPE UNIT_TYPE) hidden_f3 hidden_f3_v -/
theorem hidden_f3_v_thm :
    Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) hidden_f3 hidden_f3_v := t_f3

/- HOL4: ⊢ (LIST_TYPE UNIT_TYPE --> LIST_TYPE UNIT_TYPE) hidden_f1 hidden_f1_v -/
theorem hidden_f1_v_thm :
    Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) hidden_f1 hidden_f1_v := t_f1

/- HOL4: ⊢ (LIST_TYPE UNIT_TYPE --> LIST_TYPE UNIT_TYPE) global_f6 global_f6_v -/
theorem global_f6_v_thm :
    Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) global_f6 global_f6_v := t_f6

/- HOL4: ⊢ (LIST_TYPE UNIT_TYPE --> LIST_TYPE UNIT_TYPE) global_f2 global_f2_v -/
theorem global_f2_v_thm :
    Arrow (LIST_TYPE UNIT_TYPE) (LIST_TYPE UNIT_TYPE) global_f2 global_f2_v := t_f2

/- HOL4: ⊢ (NUM --> NUM --> LIST_TYPE NUM) foo foo_v -/
theorem foo_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE NUM)) foo foo_v := fun k => toArr1 fun n => t_foo n k

/- HOL4: PRECONDITION (foo_sub_side v1 v2)
⊢ (Eq NUM v1 --> Eq NUM v2 --> NUM) foo_sub foo_sub_v -/
theorem foo_sub_v_thm (v1 : Nat) (v2 : Nat) :
    PRECONDITION (foo_sub_side v1 v2) →
    Arrow (ml_translator.Eq NUM v1) (Arrow (ml_translator.Eq NUM v2) NUM) foo_sub foo_sub_v :=
  fun h => eqStep (t_foo_sub v1 v2 h) fun _ h => eqArr1 h

/- HOL4: ⊢ (NUM --> NUM --> NUM) foo_sub foo_sub_1_v -/
theorem foo_sub_1_v_thm :
    Arrow NUM (Arrow NUM NUM) foo_sub foo_sub_1_v := t_foo_sub1

/- HOL4: ⊢ NUM foo2 foo2_v -/
theorem foo2_v_thm :
    NUM foo2 foo2_v := rfl

/- HOL4: EqualityType a
⊢ LIST_TYPE a foo1 foo1_v -/
theorem foo1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    LIST_TYPE a foo1 foo1_v := fun _ => rfl

/- HOL4: ⊢ (LIST_TYPE (LIST_TYPE a) --> LIST_TYPE a) FLAT flat_v -/
theorem flat_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (LIST_TYPE a)) (LIST_TYPE a) FLAT flat_v := t_flat a

/- HOL4: ⊢ (NUM --> LIST_TYPE a --> LIST_TYPE a) DROP drop_v -/
theorem drop_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a)) DROP drop_v := fun n => toArr1 fun xs => t_drop a xs n

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_EXPDECAST_TYPE --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) ML_TRANSLATOR_TEST_TYAST_TYPE)) dest_Var
  dest_var_v -/
theorem dest_var_v_thm :
    Arrow ML_TRANSLATOR_TEST_EXPDECAST_TYPE (OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) ML_TRANSLATOR_TEST_TYAST_TYPE))
      dest_Var dest_var_v := t_dest_Var

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_B_TY_TYPE --> OPTION_TYPE ML_TRANSLATOR_TEST_A_TY_TYPE) dest_A2 dest_a2_v -/
theorem dest_a2_v_thm :
    Arrow ML_TRANSLATOR_TEST_B_TY_TYPE (OPTION_TYPE ML_TRANSLATOR_TEST_A_TY_TYPE)
      dest_A2 dest_a2_v := t_dest_A2

/- HOL4: ⊢ (CHAR --> STRING_TYPE --> NUM --> NUM) count_char count_char_v -/
theorem count_char_v_thm :
    Arrow CHAR (Arrow STRING_TYPE (Arrow NUM NUM)) count_char count_char_v :=
  haveI : Nonempty mlstring := ⟨.implode []⟩
  fun c => toArr2 fun s i => t_count_char c s _ i rfl

/- HOL4: ⊢ (LIST_TYPE CHAR --> LIST_TYPE ML_TRANSLATOR_TEST_OLDLIT_TYPE) chop_str chop_str_v -/
theorem chop_str_v_thm :
    Arrow (LIST_TYPE CHAR) (LIST_TYPE ML_TRANSLATOR_TEST_OLDLIT_TYPE) chop_str chop_str_v :=
  fun s => t_chop _ s (Nat.le_refl _)

/- HOL4: ⊢ (CHAR --> WORD) char_to_byte char_to_byte_v -/
theorem char_to_byte_v_thm :
    Arrow CHAR (WORD (α := Fin 8)) char_to_byte char_to_byte_v := t_char_to_byte

/- HOL4: PRECONDITION (char_at_side v2 v1)
⊢ (Eq STRING_TYPE v2 --> Eq NUM v1 --> CHAR) char_at char_at_v -/
theorem char_at_v_thm (v2 : mlstring) (v1 : Nat) :
    PRECONDITION (char_at_side v2 v1) →
    Arrow (ml_translator.Eq STRING_TYPE v2) (Arrow (ml_translator.Eq NUM v1) CHAR)
      char_at char_at_v := fun h => eqStep (t_char_at v2 v1 h) fun _ h => eqArr1 h

/- HOL4: PRECONDITION (char_at_unsafe_side v2 v1)
⊢ (Eq STRING_TYPE v2 --> Eq NUM v1 --> CHAR) char_at_unsafe char_at_unsafe_v -/
theorem char_at_unsafe_v_thm (v2 : mlstring) (v1 : Nat) :
    PRECONDITION (char_at_unsafe_side v2 v1) →
    Arrow (ml_translator.Eq STRING_TYPE v2) (Arrow (ml_translator.Eq NUM v1) CHAR)
      char_at_unsafe char_at_unsafe_v := fun h => eqStep (t_char_at_unsafe v2 v1 h) fun _ h => eqArr1 h

/- HOL4: ⊢ LIST_TYPE a bar bar_v -/
theorem bar_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    LIST_TYPE a bar bar_v := rfl

/- HOL4: ⊢ (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> NUM) assert_shape_test assert_shape_test_v -/
theorem assert_shape_test_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) NUM assert_shape_test assert_shape_test_v := t_shape1

/- HOL4: ⊢ (ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE --> ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE) assert_cons_test assert_cons_test_v -/
theorem assert_cons_test_v_thm :
    Arrow ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE
      assert_cons_test assert_cons_test_v := t_shape2

/- HOL4: ⊢ (LIST_TYPE ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE --> NUM) assert_cons_list_test assert_cons_list_test_v -/
theorem assert_cons_list_test_v_thm :
    Arrow (LIST_TYPE ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE) NUM
      assert_cons_list_test assert_cons_list_test_v := t_shape3

/- HOL4: ⊢ (WORD --> NUM --> WORD) arith_shift_right arith_shift_right_v -/
theorem arith_shift_right_v_thm :
    Arrow (WORD (α := Fin 64)) (Arrow NUM (WORD (α := Fin 64)))
      (misc.arith_shift_right (α := Fin 64)) arith_shift_right_v :=
  fun x => toArr1 fun n => t_asr n x

/- HOL4: ⊢ (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) $++ append_v -/
theorem append_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) HOL.APPEND append_v :=
  fun xs => toArr1 fun ys => t_append a ys xs

/- HOL4: ⊢ (WORD --> NUM --> WORD) any_word64_ror any_word64_ror_v -/
theorem any_word64_ror_v_thm :
    Arrow (WORD (α := Fin 64)) (Arrow NUM (WORD (α := Fin 64)))
      misc.any_word64_ror any_word64_ror_v := fun x => toArr1 fun n => t_ror n x

/- HOL4: ⊢ (INT --> BOOL) and_pre and_pre_v -/
theorem and_pre_v_thm :
    Arrow INT BOOL and_pre and_pre_v := t_and_pre

/- HOL4: EqualityType a
⊢ (LIST_TYPE a --> (PAIR_TYPE a b --> BOOL) --> LIST_TYPE (PAIR_TYPE a b) --> BOOL) AEVERY_AUX aevery_aux_v -/
theorem aevery_aux_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop)
    (b : β → v → Prop) :
    EqualityType a →
    Arrow (LIST_TYPE a) (Arrow (Arrow (PAIR_TYPE a b) BOOL) (Arrow (LIST_TYPE (PAIR_TYPE a b)) BOOL))
      AEVERY_AUX aevery_aux_v := fun h aux => toArr2 fun Q xs => t_aevery a b h Q xs aux

/- HOL4: EqualityType a
⊢ (LIST_TYPE (PAIR_TYPE a b) --> a --> LIST_TYPE (PAIR_TYPE a b)) ADEL adel_v -/
theorem adel_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    EqualityType a →
    Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow a (LIST_TYPE (PAIR_TYPE a b))) ADEL adel_v :=
  fun h xs => toArr1 fun z => t_adel a b h z xs

end ml_translator_test
