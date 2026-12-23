/-
  Auxiliary (part C of the saved certificates): certificates of the functions of `DoubleProg`.
-/
import CakeML.Basis.DoubleProg
import CakeML.Aux.MCUPartC.WordRules

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open DoubleProg
open _root_.Aux.M7PartE (Ap)

local notation "W" => @WORD (Fin 64)
local notation "B" => @WORD (Fin 8)

variable {env : sem_env v} {a b : exp}

theorem lsl8 {x y : word8} (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith (Shift Lsl) (WordT W8)) [a,b]) (WORD (word_lsl x (w2n y))) :=
  Eval_var_shift8 env a b Lsl x y ⟨h,g⟩

theorem w2n64 {n : Nat} (h : n < 2^64) : w2n (n2w n : word64) = n := by
  show (BitVec.ofNat (dimindex (Fin 64)) n).toNat = n
  rw [BitVec.toNat_ofNat, _root_.Aux.dimindex_64, Nat.mod_eq_of_lt h]

theorem w2n8 : w2n (n2w 0 : word8) = 0 := by
  show (BitVec.ofNat (dimindex (Fin 8)) 0).toNat = 0
  simp

theorem lsl0 {α : Type} (x : word α) : word_lsl x 0 = x := by simp [word_lsl]
theorem lsr0 {α : Type} (x : word α) : word_lsr x 0 = x := by simp [word_lsr]

theorem c_DoubleProg_byte_0_v : Arrow W B byte_0 byte_0_v := by
  mcw [lsl8]; rw [w2n8, w2n64 (by decide), lsl0]; rfl
theorem c_DoubleProg_byte_1_v : Arrow W B byte_1 byte_1_v := by
  mcw [lsl8]; rw [w2n8, w2n64 (n := 0) (by decide), w2n64 (by decide), lsl0, lsr0]; rfl
theorem c_DoubleProg_byte_2_v : Arrow W B byte_2 byte_2_v := by
  mcw [lsl8]; rw [w2n8, w2n64 (n := 0) (by decide), w2n64 (by decide), lsl0, lsr0]; rfl
theorem c_DoubleProg_byte_3_v : Arrow W B byte_3 byte_3_v := by
  mcw [lsl8]; rw [w2n8, w2n64 (n := 0) (by decide), w2n64 (by decide), lsl0, lsr0]; rfl
theorem c_DoubleProg_byte_4_v : Arrow W B byte_4 byte_4_v := by
  mcw [lsl8]; rw [w2n8, w2n64 (n := 0) (by decide), w2n64 (by decide), lsl0, lsr0]; rfl
theorem c_DoubleProg_byte_5_v : Arrow W B byte_5 byte_5_v := by
  mcw [lsl8]; rw [w2n8, w2n64 (n := 0) (by decide), w2n64 (by decide), lsl0, lsr0]; rfl
theorem c_DoubleProg_byte_6_v : Arrow W B byte_6 byte_6_v := by
  mcw [lsl8]; rw [w2n8, w2n64 (n := 0) (by decide), w2n64 (by decide), lsl0, lsr0]; rfl
theorem c_DoubleProg_byte_7_v : Arrow W B byte_7 byte_7_v := by
  mcw [lsl8]; rw [w2n8, w2n64 (n := 0) (by decide), w2n64 (by decide), lsl0, lsr0]; rfl

theorem c_DoubleProg_is_0_byte_v : Arrow B BOOL is_0_byte is_0_byte_v := by mcw []

theorem c_StringProg_translate_aux_v (f : char → char) (s : mlstring) (n len : Nat) (h : n + len ≤ strlen s) :
    Ap (Arrow CHAR CHAR f) (Ap (STRING_TYPE s) (Ap (NUM n) (Ap (NUM len) (LIST_TYPE CHAR (translate_aux f s n len)))))
      StringProg.translate_aux_v := by
  revert h
  unfold StringProg.translate_aux_v
  refine recP4 (fun _ _ _ len => len) (fun _ s n len => n + len ≤ strlen s) rfl rfl ?_ f s n len
  mc_core [] <;> first
    | omega
    | (rename_i h; subst h; rfl)
    | (simp only []; omega)
    | (rename_i l _ h
       obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := l) h
       rfl)

theorem c_StringProg_translate_v : Arrow (Arrow CHAR CHAR) (Arrow STRING_TYPE STRING_TYPE) translate
    StringProg.translate_v := by mc []

theorem c_DoubleProg_preparestring_v : Arrow STRING_TYPE STRING_TYPE prepareString preparestring_v := by
  mc_core []
  unfold prepareString
  congr 1
  funext c
  split <;> simp_all

theorem c_DoubleProg_double_plus_v : Arrow FLOAT64 (Arrow FLOAT64 FLOAT64) float64_add double_plus_v := by mcw []
theorem c_DoubleProg_double_minus_v : Arrow FLOAT64 (Arrow FLOAT64 FLOAT64) float64_sub double_minus_v := by mcw []
theorem c_DoubleProg_double_times_v : Arrow FLOAT64 (Arrow FLOAT64 FLOAT64) float64_mul double_times_v := by mcw []
theorem c_DoubleProg_double_div_v : Arrow FLOAT64 (Arrow FLOAT64 FLOAT64) float64_div double_div_v := by mcw []
theorem c_DoubleProg_double_lt_v : Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_less double_lt_v := by mcw []
theorem c_DoubleProg_double_le_v : Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_less_equal double_le_v := by mcw []
theorem c_DoubleProg_double_gt_v : Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_greater double_gt_v := by mcw []
theorem c_DoubleProg_double_ge_v : Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_greater_equal double_ge_v := by mcw []
theorem c_DoubleProg_double_eq_v : Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_equal double_eq_v := by mcw []
theorem c_DoubleProg_double_abs_v : Arrow FLOAT64 FLOAT64 float64_abs double_abs_v := by mcw []
theorem c_DoubleProg_double_sqrt_v : Arrow FLOAT64 FLOAT64 float64_sqrt double_sqrt_v := by mcw []
theorem c_DoubleProg_double_uminus_v : Arrow FLOAT64 FLOAT64 float64_neg double_uminus_v := by mcw []

theorem c_DoubleProg_twicemaxulp_v : FLOAT64 twicemaxulp twicemaxulp_v := rfl
theorem c_DoubleProg_maxulp_v : FLOAT64 maxulp maxulp_v := rfl
theorem c_DoubleProg_flt_max_v : FLOAT64 flt_max flt_max_v := rfl
theorem c_DoubleProg_poszero64_v : FLOAT64 poszero64 poszero64_v := rfl
theorem c_DoubleProg_posmin64_v : FLOAT64 posmin64 posmin64_v := rfl
theorem c_DoubleProg_posinf64_v : FLOAT64 posinf64 posinf64_v := rfl
theorem c_DoubleProg_neginf64_v : FLOAT64 neginf64 neginf64_v := rfl

theorem c_DoubleProg_significand_v : Arrow FLOAT64 W significand significand_v := by mcw []
theorem c_DoubleProg_exponent_v : Arrow FLOAT64 W exponent exponent_v := by
  mcw []; rw [w2n64 (by decide)]; rfl
theorem c_DoubleProg_sign_v : Arrow FLOAT64 W sign sign_v := by
  mcw []; rw [w2n64 (by decide)]; rfl
theorem or3 (x y z : word64) : word_or x (word_or y z) = word_or (word_or x y) z := (BitVec.or_assoc _ _ _).symm
theorem c_DoubleProg_construct_v : Arrow W (Arrow W (Arrow W FLOAT64)) construct construct_v := by
  mc_core [lit64, and64, or64, lsl64, fromWordF]
  unfold construct
  rw [w2n64 (n := 63) (by decide), w2n64 (n := 52) (by decide), or3]
theorem c_DoubleProg_fnext_hi_v : Arrow FLOAT64 FLOAT64 fnext_hi fnext_hi_v := by mcw []
theorem c_DoubleProg_fnext_lo_v : Arrow FLOAT64 FLOAT64 fnext_lo fnext_lo_v := by mcw []

theorem c_DoubleProg_float_is_finite_v : Arrow FLOAT64 BOOL float_is_finite float_is_finite_v := by
  mcw []
  exact (propext (float_is_finite_characterisation _)).symm
theorem c_DoubleProg_float_is_zero_v : Arrow FLOAT64 BOOL float_is_zero float_is_zero_v := by
  mcw []
  exact (propext (float_is_zero_characterisation _)).symm

theorem eqty_FLOAT64 : EqualityType FLOAT64 := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.2.2.2.2.2

theorem c_DoubleProg_ffloat_ulp_v : Arrow FLOAT64 FLOAT64 ffloat_ulp ffloat_ulp_v := by
  mcw [] <;> first
    | exact eqty_FLOAT64
    | (rename_i h1 h2; unfold ffloat_ulp; exact ((if_pos h1).trans (if_pos h2)).symm)
    | (simp only [ffloat_ulp, *, if_true, if_false]; done)

end Aux.MCUPartC
