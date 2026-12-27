import CakeML.Compiler.Backend.Export
import CakeML.Compiler.Backend.WordCse
import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Parsing.LexerImpl

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace Aux.M16PartV

theorem l2n_side_of_ne_zero (base : Nat) (hbase : base ≠ 0) (ys : List Nat) :
    hol_baseProg.l2n_side base ys := by
  induction ys with
  | nil => rw [hol_baseProg.l2n_side]; simp
  | cons y ys ih =>
    rw [hol_baseProg.l2n_side]
    rintro a as h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨⟨trivial, ih⟩, hbase⟩

end Aux.M16PartV

namespace from_wordProg
open HOL
open hol_baseProg (l2n_side)
open lexer_impl (unhex_alt)

/- HOL4: ∀v1. word_cse_inttonum_side v1 ⇔ ¬(v1 < 0) ⇒ 0 ≤ v1 -/
def word_cse_inttonum_side (v1 : Int) : Prop := ¬v1 < int_of_num 0 → int_of_num 0 ≤ v1

/- HOL4: ∀v1 v2 v3. s2n_side v1 v2 v3 ⇔ l2n_side v1 (MAP v2 (REVERSE v3)) -/
def s2n_side (v1 : Nat) (v2 : char → Nat) (v3 : List char) : Prop := l2n_side v1 (MAP v2 (REVERSE v3))

/- HOL4: ∀v. unhex_side v ⇔
      (((((((((((((((((((((v = #"0" ∨ v = #"1") ∨ v = #"2") ∨ v = #"3") ∨ v = #"4") ∨ v = #"5") ∨ v = #"6") ∨ v = #"7") ∨
                    v = #"8") ∨ v = #"9") ∨ v = #"a") ∨ v = #"b") ∨ v = #"c") ∨ v = #"d") ∨ v = #"e") ∨ v = #"f") ∨
            v = #"A") ∨ v = #"B") ∨ v = #"C") ∨ v = #"D") ∨ v = #"E") ∨ v = #"F") ∧
      (v = #"0" ∨ v = #"1" ∨ v = #"2" ∨ v = #"3" ∨ v = #"4" ∨ v = #"5" ∨ v = #"6" ∨ v = #"7" ∨ v = #"8" ∨ v = #"9" ∨
       v = #"a" ∨ v = #"b" ∨ v = #"c" ∨ v = #"d" ∨ v = #"e" ∨ v = #"f" ∨ v = #"A" ∨ v = #"B" ∨ v = #"C" ∨ v = #"D" ∨
       v = #"E" ∨ v = #"F") -/
def unhex_side (v : char) : Prop :=
  (((((((((((((((((((((v = CHR 48 ∨ v = CHR 49) ∨ v = CHR 50) ∨ v = CHR 51) ∨ v = CHR 52) ∨ v = CHR 53) ∨ v = CHR 54) ∨
                                  v = CHR 55) ∨
                                v = CHR 56) ∨
                              v = CHR 57) ∨
                            v = CHR 97) ∨
                          v = CHR 98) ∨
                        v = CHR 99) ∨
                      v = CHR 100) ∨
                    v = CHR 101) ∨
                  v = CHR 102) ∨
                v = CHR 65) ∨
              v = CHR 66) ∨
            v = CHR 67) ∨
          v = CHR 68) ∨
        v = CHR 69) ∨
      v = CHR 70) ∧
    (v = CHR 48 ∨
      v = CHR 49 ∨
        v = CHR 50 ∨
          v = CHR 51 ∨
            v = CHR 52 ∨
              v = CHR 53 ∨
                v = CHR 54 ∨
                  v = CHR 55 ∨
                    v = CHR 56 ∨
                      v = CHR 57 ∨
                        v = CHR 97 ∨
                          v = CHR 98 ∨
                            v = CHR 99 ∨
                              v = CHR 100 ∨
                                v = CHR 101 ∨
                                  v = CHR 102 ∨
                                    v = CHR 65 ∨ v = CHR 66 ∨ v = CHR 67 ∨ v = CHR 68 ∨ v = CHR 69 ∨ v = CHR 70)

/- HOL4: ∀v1. unhex_alt_side v1 ⇔ isHexDigit v1 ⇒ unhex_side v1 -/
def unhex_alt_side (v1 : char) : Prop := isHexDigit v1 → unhex_side v1

/- HOL4: ∀v1_x_.
    num_from_dec_string_alt_side v1_x_ ⇔
    s2n_side 10 unhex_alt v1_x_ ∧ ∀ $var$(%%genvar%%67416). unhex_alt_side $var$(%%genvar%%67416) -/
def num_from_dec_string_alt_side (v1_x_ : List char) : Prop :=
  s2n_side 10 unhex_alt v1_x_ ∧ ∀ («%%genvar%%67416» : char), unhex_alt_side «%%genvar%%67416»

/- HOL4: ∀v1_x_.
    num_from_hex_string_alt_side v1_x_ ⇔
    s2n_side 16 unhex_alt v1_x_ ∧ ∀ $var$(%%genvar%%67420). unhex_alt_side $var$(%%genvar%%67420) -/
def num_from_hex_string_alt_side (v1_x_ : List char) : Prop :=
  s2n_side 16 unhex_alt v1_x_ ∧ ∀ («%%genvar%%67420» : char), unhex_alt_side «%%genvar%%67420»

end from_wordProg

namespace from_wordProg
open HOL
open asm (asm_config binop cmp int_offset_ok reg_imm)
open ast (shift)
open mlstring (mlstring)
open regexp_compiler (length vector)
open stackLang (store_name)
open wordLang (Const If Load Lookup Loop MustTerminate Op Shift Var exp prog)
open word_cse (empty_data knowledge word_cse)
open word_inst (is_Lookup_CurrHeap)
open word_simp (int_unsigned)

/- HOL4: word_cse_word_cse_ind ⇔
  ∀P. (∀v101 v102.
         (∀x15_v26_ x14_v38_ x13_v37_ x12_v49_ x11_v48_ x10_v47_ x9_v46_ x8_v45_ x7_v55_ x6_v54_ x5_v53_.
            (v102 = MustTerminate x15_v26_ ⇒ P v101 x15_v26_) ∧
            (v102 = Seq x14_v38_ x13_v37_ ⇒
             P v101 x14_v38_ ∧ ∀x2_v35_ x1_v34_. word_cse v101 x14_v38_ = (x2_v35_,x1_v34_) ⇒ P x2_v35_ x13_v37_) ∧
            (v102 = If x12_v49_ x11_v48_ x10_v47_ x9_v46_ x8_v45_ ⇒
             P v101 x9_v46_ ∧ ∀x4_v43_ x3_v42_. word_cse v101 x9_v46_ = (x4_v43_,x3_v42_) ⇒ P v101 x8_v45_) ∧
            (v102 = Loop x7_v55_ x6_v54_ x5_v53_ ⇒ P empty_data x6_v54_)) ⇒
         P v101 v102) ⇒
      ∀v101 v102. P v101 v102 -/
def word_cse_word_cse_ind : Prop :=
  ∀ (P : knowledge → prog → Prop),
    (∀ (v101 : knowledge) (v102 : prog),
        (∀ (x15_v26_ x14_v38_ x13_v37_ : prog) (x12_v49_ : cmp) (x11_v48_ : Nat) (x10_v47_ : reg_imm)
            (x9_v46_ x8_v45_ : prog) (x7_v55_ : spt Unit) (x6_v54_ : prog) (x5_v53_ : spt Unit),
            (v102 = MustTerminate x15_v26_ → P v101 x15_v26_) ∧
              (v102 = wordLang.Seq x14_v38_ x13_v37_ →
                  P v101 x14_v38_ ∧
                    ∀ (x2_v35_ : knowledge) (x1_v34_ : prog),
                      word_cse v101 x14_v38_ = (x2_v35_, x1_v34_) → P x2_v35_ x13_v37_) ∧
                (v102 = If x12_v49_ x11_v48_ x10_v47_ x9_v46_ x8_v45_ →
                    P v101 x9_v46_ ∧
                      ∀ (x4_v43_ : knowledge) (x3_v42_ : prog),
                        word_cse v101 x9_v46_ = (x4_v43_, x3_v42_) → P v101 x8_v45_) ∧
                  (v102 = Loop x7_v55_ x6_v54_ x5_v53_ → P empty_data x6_v54_)) →
          P v101 v102) →
      ∀ (v101 : knowledge) (v102 : prog), P v101 v102

/- HOL4: ∀v4 v7 v5 v6. word_simp_int_sh_side v4 v7 v5 v6 ⇔ 0 ≤ int_unsigned v4 v6 -/
def word_simp_int_sh_side (v4 : Nat) (v7 : shift) (v5 : Int) (v6 : Int) : Prop :=
  int_of_num 0 ≤ int_unsigned v4 v6

/- HOL4: word_inst_inst_select_exp_ind ⇔
  ∀P. (∀v89 v90 v92 v93 v91.
         (∀x2_p_1_ x1_p_2_.
            Load (Op Add [x2_p_1_; Const x1_p_2_]) = v91 ⇒
            (addr_offset_ok v90 x1_p_2_ ⇒ P v89 v90 v93 v93 x2_p_1_) ∧
            (¬addr_offset_ok v90 x1_p_2_ ⇒ P v89 v90 v93 v93 (Op Add [x2_p_1_; Const x1_p_2_]))) ∧
         ((∀x4_p_1_ x3_p_2_. Load (Op Add [x4_p_1_; Const x3_p_2_]) ≠ v91) ⇒
          (∀x5_vars_. Load x5_vars_ = v91 ⇒ P v89 v90 v93 v93 x5_vars_) ∧
          ((∀x6_vars_. Load x6_vars_ ≠ v91) ⇒
           (∀x7_vars_. Const x7_vars_ ≠ v91) ⇒
           (∀x8_vars_. Var x8_vars_ ≠ v91) ⇒
           (∀x9_vars_. Lookup x9_vars_ ≠ v91) ⇒
           (∀x15_p_1_ x14_p_1'_ x13_p_2_.
              Op x15_p_1_ [x14_p_1'_; x13_p_2_] = v91 ⇒
              (is_Lookup_CurrHeap x13_p_2_ ⇒ P v89 v90 v93 v93 x14_p_1'_) ∧
              (¬is_Lookup_CurrHeap x13_p_2_ ⇒
               (is_Lookup_CurrHeap x14_p_1'_ ∧ x15_p_1_ ≠ Sub ⇒ P v89 v90 v93 v93 x13_p_2_) ∧
               (¬(is_Lookup_CurrHeap x14_p_1'_ ∧ x15_p_1_ ≠ Sub) ⇒
                (∀x10_vars_.
                   Const x10_vars_ = x13_p_2_ ⇒
                   (v90.valid_imm (INL x15_p_1_) x10_vars_ ⇒ P v89 v90 v93 v93 x14_p_1'_) ∧
                   (¬v90.valid_imm (INL x15_p_1_) x10_vars_ ⇒
                    (x15_p_1_ = Add ∧ v90.valid_imm (INL Sub) (-x10_vars_) ⇒ P v89 v90 v93 v93 x14_p_1'_) ∧
                    (¬(x15_p_1_ = Add ∧ v90.valid_imm (INL Sub) (-x10_vars_)) ⇒ P v89 v90 v93 v93 x14_p_1'_))) ∧
                ((∀x11_vars_. Const x11_vars_ ≠ x13_p_2_) ⇒
                 ∀x12_vars_. x12_vars_ = x13_p_2_ ⇒ P v89 v90 (v93 + 1) (v93 + 1) x13_p_2_ ∧ P v89 v90 v93 v93 x14_p_1'_)))) ∧
           ((∀x18_p_1_ x17_p_1'_ x16_p_2_. Op x18_p_1_ [x17_p_1'_; x16_p_2_] ≠ v91) ⇒
            ∀x30_p_1_ x29_p_1'_ x28_p_2_.
              Shift x30_p_1_ x29_p_1'_ x28_p_2_ = v91 ⇒
              ∀x27_v62_ x26_v65_ x25_v68_ x24_v71_ x23_v75_ x22_v74_ x21_v80_ x20_v79_ x19_v78_.
                (x28_p_2_ = Const x27_v62_ ⇒
                 (Num (int_unsigned v89 x27_v62_) < v89 ⇒ P v89 v90 v93 v93 x29_p_1'_) ∧ 0 ≤ int_unsigned v89 x27_v62_) ∧
                (x28_p_2_ = Var x26_v65_ ⇒ P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_) ∧
                (x28_p_2_ = Lookup x25_v68_ ⇒ P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_) ∧
                (x28_p_2_ = Load x24_v71_ ⇒ P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_) ∧
                (x28_p_2_ = Op x23_v75_ x22_v74_ ⇒ P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_) ∧
                (x28_p_2_ = Shift x21_v80_ x20_v79_ x19_v78_ ⇒
                 P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_)))) ⇒
         P v89 v90 v92 v93 v91) ⇒
      ∀v89 v90 v92 v93 v91. P v89 v90 v92 v93 v91 -/
def word_inst_inst_select_exp_ind : Prop :=
  ∀ (P : Nat → asm_config → Nat → Nat → exp → Prop),
    (∀ (v89 : Nat) (v90 : asm_config) (v92 v93 : Nat) (v91 : exp),
        (∀ (x2_p_1_ : exp) (x1_p_2_ : Int),
              Load (Op asm.Add [x2_p_1_, Const x1_p_2_]) = v91 →
                (int_offset_ok (asm_config.addr_offset v90) x1_p_2_ → P v89 v90 v93 v93 x2_p_1_) ∧
                  (¬int_offset_ok (asm_config.addr_offset v90) x1_p_2_ →
                    P v89 v90 v93 v93 (Op asm.Add [x2_p_1_, Const x1_p_2_]))) ∧
            ((∀ (x4_p_1_ : exp) (x3_p_2_ : Int), ¬Load (Op asm.Add [x4_p_1_, Const x3_p_2_]) = v91) →
              (∀ (x5_vars_ : exp), Load x5_vars_ = v91 → P v89 v90 v93 v93 x5_vars_) ∧
                ((∀ (x6_vars_ : exp), ¬Load x6_vars_ = v91) →
                  (∀ (x7_vars_ : Int), ¬Const x7_vars_ = v91) →
                    (∀ (x8_vars_ : Nat), ¬Var x8_vars_ = v91) →
                      (∀ (x9_vars_ : store_name), ¬Lookup x9_vars_ = v91) →
                        (∀ (x15_p_1_ : binop) (x14_p_1'_ x13_p_2_ : exp),
                            Op x15_p_1_ [x14_p_1'_, x13_p_2_] = v91 →
                              (is_Lookup_CurrHeap x13_p_2_ → P v89 v90 v93 v93 x14_p_1'_) ∧
                                (¬is_Lookup_CurrHeap x13_p_2_ →
                                  (is_Lookup_CurrHeap x14_p_1'_ ∧ ¬x15_p_1_ = asm.Sub → P v89 v90 v93 v93 x13_p_2_) ∧
                                    (¬(is_Lookup_CurrHeap x14_p_1'_ ∧ ¬x15_p_1_ = asm.Sub) →
                                      (∀ (x10_vars_ : Int),
                                          Const x10_vars_ = x13_p_2_ →
                                            (asm_config.valid_imm v90 (Sum.inl x15_p_1_) x10_vars_ →
                                                P v89 v90 v93 v93 x14_p_1'_) ∧
                                              (¬asm_config.valid_imm v90 (Sum.inl x15_p_1_) x10_vars_ →
                                                (x15_p_1_ = asm.Add ∧
                                                      asm_config.valid_imm v90 (Sum.inl asm.Sub) (-x10_vars_) →
                                                    P v89 v90 v93 v93 x14_p_1'_) ∧
                                                  (¬(x15_p_1_ = asm.Add ∧
                                                        asm_config.valid_imm v90 (Sum.inl asm.Sub) (-x10_vars_)) →
                                                    P v89 v90 v93 v93 x14_p_1'_))) ∧
                                        ((∀ (x11_vars_ : Int), ¬Const x11_vars_ = x13_p_2_) →
                                          ∀ (x12_vars_ : exp),
                                            x12_vars_ = x13_p_2_ →
                                              P v89 v90 (v93 + 1) (v93 + 1) x13_p_2_ ∧ P v89 v90 v93 v93 x14_p_1'_)))) ∧
                          ((∀ (x18_p_1_ : binop) (x17_p_1'_ x16_p_2_ : exp), ¬Op x18_p_1_ [x17_p_1'_, x16_p_2_] = v91) →
                            ∀ (x30_p_1_ : shift) (x29_p_1'_ x28_p_2_ : exp),
                              Shift x30_p_1_ x29_p_1'_ x28_p_2_ = v91 →
                                ∀ (x27_v62_ : Int) (x26_v65_ : Nat) (x25_v68_ : store_name) (x24_v71_ : exp)
                                  (x23_v75_ : binop) (x22_v74_ : List exp) (x21_v80_ : shift) (x20_v79_ x19_v78_ : exp),
                                  (x28_p_2_ = Const x27_v62_ →
                                      (Num (int_unsigned v89 x27_v62_) < v89 → P v89 v90 v93 v93 x29_p_1'_) ∧
                                        int_of_num 0 ≤ int_unsigned v89 x27_v62_) ∧
                                    (x28_p_2_ = Var x26_v65_ →
                                        P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_) ∧
                                      (x28_p_2_ = Lookup x25_v68_ →
                                          P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_) ∧
                                        (x28_p_2_ = Load x24_v71_ →
                                            P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_) ∧
                                          (x28_p_2_ = Op x23_v75_ x22_v74_ →
                                              P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_) ∧
                                            (x28_p_2_ = Shift x21_v80_ x20_v79_ x19_v78_ →
                                              P v89 v90 v93 v93 x29_p_1'_ ∧ P v89 v90 (v93 + 1) (v93 + 1) x28_p_2_)))) →
          P v89 v90 v92 v93 v91) →
      ∀ (v89 : Nat) (v90 : asm_config) (v92 v93 : Nat) (v91 : exp), P v89 v90 v92 v93 v91

/- HOL4: ∀v4 v5. word_to_stack_chunk_to_bitmap_side v4 v5 ⇔ ∀v3. MEM v3 v5 ⇒ ∀v2 v1. v3 = (v2,v1) ⇒ 0 ≤ v1 % &(2 ** v4) -/
def word_to_stack_chunk_to_bitmap_side (v4 : Nat) (v5 : List (Prop × Int)) : Prop :=
  ∀ (v3 : Prop × Int),
    MEM v3 v5 → ∀ (v2 : Prop) (v1 : Int), v3 = (v2, v1) → int_of_num 0 ≤ int_mod v1 (int_of_num (2 ^ v4))

/- HOL4: ∀a0 a1 a2.
    word_to_stack_const_words_to_bitmap_side a0 a1 a2 ⇔
    (a2 < a0 − 1 ∨ a0 ≤ 1 ⇒ word_to_stack_chunk_to_bitmap_side a0 a1) ∧
    (¬(a2 < a0 − 1 ∨ a0 ≤ 1) ⇒
     (T ∧ word_to_stack_const_words_to_bitmap_side a0 (DROP (a0 − 1) a1) (a2 − (a0 − 1))) ∧
     word_to_stack_chunk_to_bitmap_side a0 (TAKE (a0 − 1) a1)) -/
def word_to_stack_const_words_to_bitmap_side (a0 : Nat) (a1 : List (Prop × Int)) (a2 : Nat) : Prop :=
  (a2 < a0 - 1 ∨ a0 ≤ 1 → word_to_stack_chunk_to_bitmap_side a0 a1) ∧
    (¬(a2 < a0 - 1 ∨ a0 ≤ 1) →
      (True ∧ word_to_stack_const_words_to_bitmap_side a0 (DROP (a0 - 1) a1) (a2 - (a0 - 1))) ∧
        word_to_stack_chunk_to_bitmap_side a0 (TAKE (a0 - 1) a1))

/- HOL4: ∀v1. export_byte_to_string_side v1 ⇔ w2n v1 < length all_bytes -/
def export_byte_to_string_side (v1 : word (Fin 8)) : Prop := w2n v1 < length «export».all_bytes

end from_wordProg

namespace from_wordProg
open HOL
open ast (shift)
open word_simp (int_unsigned)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: word_cse_inttonum_side i -/
theorem word_cse_inttonum_side_thm (i : Int) : word_cse_inttonum_side i := by
  exact fun h => Int.le_of_not_gt h

/- HOL4: word_cse_word_cse_ind -/
theorem word_cse_ind : word_cse_word_cse_ind := by
  intro P step k p
  induction p using (_root_.measure (α := wordLang.prog) sizeOf).wf.induction generalizing k with
  | h p ih =>
    apply step
    intro a b c d e f g i j l m
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact ih _ (by simp_wf) _
    · rintro rfl
      exact ⟨ih _ (by simp_wf; omega) _, fun _ _ _ => ih _ (by simp_wf; omega) _⟩
    · rintro rfl
      exact ⟨ih _ (by simp_wf; omega) _, fun _ _ _ => ih _ (by simp_wf; omega) _⟩
    · rintro rfl
      exact ih _ (by simp_wf; omega) _

/- HOL4: ∀bits i. 0 ≤ int_unsigned bits i -/
theorem int_unsigned_nonnegative (bits : Nat) (i : Int) : int_of_num 0 ≤ int_unsigned bits i := by
  exact Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide))))

/- HOL4: ∀bits sh i j. word_simp_int_sh_side bits sh i j -/
theorem word_simp_int_sh_side_thm (bits : Nat) (sh : shift) (i : Int) (j : Int) :
    word_simp_int_sh_side bits sh i j := by
  exact int_unsigned_nonnegative bits j

/- HOL4: word_inst_inst_select_exp_ind -/
theorem inst_select_exp_ind : word_inst_inst_select_exp_ind := by
  intro P step bits cfg dst tmp e
  induction e using (_root_.measure (α := wordLang.exp) sizeOf).wf.induction generalizing dst tmp with
  | h e ih =>
    apply step
    repeat' first | apply And.intro | intro
    all_goals first
      | exact int_unsigned_nonnegative _ _
      | apply ih
        subst e
        simp_wf
        <;> omega

/- HOL4: dimindex (:64) = 64 ∧ dimindex (:32) = 32 -/
theorem lem : dimindex (Fin 64) = 64 ∧ dimindex (Fin 32) = 32 := by
  exact ⟨_root_.Aux.dimindex_fin _ (by decide), _root_.Aux.dimindex_fin _ (by decide)⟩

/- HOL4: ∀bits ws. word_to_stack_chunk_to_bitmap_side bits ws -/
theorem word_to_stack_chunk_to_bitmap_side_total (bits : Nat) (ws : List (Prop × Int)) :
    word_to_stack_chunk_to_bitmap_side bits ws := by
  intro v _ p i _
  have hn : int_of_num (2 ^ bits) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  rw [int_mod, if_neg hn, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
  exact Int.emod_nonneg _ hn

/- HOL4: ∀bits ws ws_len. word_to_stack_const_words_to_bitmap_side bits ws ws_len -/
theorem word_to_stack_const_words_to_bitmap_side_total (bits : Nat) (ws : List (Prop × Int)) (ws_len : Nat) :
    word_to_stack_const_words_to_bitmap_side bits ws ws_len := by
  induction ws_len using Nat.strongRecOn generalizing ws with
  | ind n ih =>
    rw [word_to_stack_const_words_to_bitmap_side]
    refine ⟨fun _ => word_to_stack_chunk_to_bitmap_side_total _ _, fun h =>
      ⟨⟨trivial, ih _ (by omega) _⟩, word_to_stack_chunk_to_bitmap_side_total _ _⟩⟩

/- HOL4: ∀c. unhex_alt_side c -/
theorem unhex_alt_side_total (c : char) : unhex_alt_side c := by
  intro h
  have r : c = CHR (ORD c) := by
    obtain ⟨⟨n, hn⟩⟩ := c
    simp [CHR, ORD, hn]
  unfold isHexDigit at h
  unfold unhex_side
  rw [r]
  generalize ORD c = n at h ⊢
  simp only [CHR, show n < 256 by omega, ↓reduceDIte]
  simp +decide [char.mk.injEq, Fin.ext_iff]
  <;> omega

/- HOL4: ∀x. num_from_dec_string_alt_side x -/
theorem num_from_dec_string_alt_side_thm (x : List char) : num_from_dec_string_alt_side x := by
  exact ⟨_root_.Aux.M16PartV.l2n_side_of_ne_zero 10 (by decide) _, unhex_alt_side_total⟩

/- HOL4: ∀x. num_from_hex_string_alt_side x -/
theorem num_from_hex_string_alt_side_thm (x : List char) : num_from_hex_string_alt_side x := by
  exact ⟨_root_.Aux.M16PartV.l2n_side_of_ne_zero 16 (by decide) _, unhex_alt_side_total⟩

/- HOL4: ∀b. export_byte_to_string_side b -/
theorem export_byte_to_string_side_total (b : word (Fin 8)) : export_byte_to_string_side b := by
  unfold export_byte_to_string_side
  rw [«export».all_bytes, regexp_compiler.length, _root_.Aux.length_GENLIST]
  rw [show 256 = 2 ^ dimindex (Fin 8) by rw [_root_.Aux.dimindex_fin 8 (by decide)]]
  exact b.isLt

end from_wordProg
