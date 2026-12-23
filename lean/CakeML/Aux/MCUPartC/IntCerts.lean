/-
  Auxiliary (part C of the saved certificates): certificates of the functions of `IntProg`.
-/
import CakeML.Basis.IntProg
import CakeML.Aux.MCUPartC.OptionCerts
import CakeML.Aux.MCUPartC.ListCerts

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open _root_.Aux.M7PartE (Ap clA funA)

theorem c_IntProg_padlen_dec_v : NUM mlint.padLen_DEC IntProg.padlen_dec_v := rfl
theorem c_IntProg_maxsmall_dec_v : NUM mlint.maxSmall_DEC IntProg.maxsmall_dec_v := rfl
theorem c_IntProg_exp_for_dec_enc_v : NUM mlint.exp_for_dec_enc IntProg.exp_for_dec_enc_v := rfl

theorem c_IntProg_int_plus_v : Arrow INT (Arrow INT INT) (fun x y : Int => x + y) IntProg.int_plus_v := by mc [intAdd]
theorem c_IntProg_int_minus_v : Arrow INT (Arrow INT INT) (fun x y : Int => x - y) IntProg.int_minus_v := by
  mc [_root_.Aux.M7PartE.intSub]
theorem c_IntProg_int_times_v : Arrow INT (Arrow INT INT) (fun x y : Int => x * y) IntProg.int_times_v := by mc [intMul]
theorem c_IntProg_int_lt_v : Arrow INT (Arrow INT BOOL) (fun x y : Int => x < y) IntProg.int_lt_v := by
  mc [_root_.Aux.M7PartE.intLt]
theorem c_IntProg_int_le_v : Arrow INT (Arrow INT BOOL) (fun x y : Int => x ≤ y) IntProg.int_le_v := by
  mc [_root_.Aux.M7PartE.intLe]
theorem c_IntProg_int_gt_v : Arrow INT (Arrow INT BOOL) (fun x y : Int => x > y) IntProg.int_gt_v := by mc [intGt]
theorem c_IntProg_int_ge_v : Arrow INT (Arrow INT BOOL) (fun x y : Int => x ≥ y) IntProg.int_ge_v := by mc [intGe]
theorem c_IntProg_int_uminus_v : Arrow INT INT Int.neg IntProg.int_uminus_v := by
  mc [_root_.Aux.M7PartE.intSub]
  exact Int.zero_sub _
theorem c_IntProg_abs_v : Arrow INT INT ABS IntProg.abs_v := by
  mc [_root_.Aux.M7PartE.intSub, _root_.Aux.M7PartE.intLt] <;> simp [ABS, *]

theorem c_IntProg_int_div_v (x y : Int) (h : y ≠ 0) :
    Ap (INT x) (Ap (INT y) (INT (int_div x y))) IntProg.int_div_v := by mc [intDiv]
theorem c_IntProg_int_mod_v (x y : Int) (h : y ≠ 0) :
    Ap (INT x) (Ap (INT y) (INT (int_mod x y))) IntProg.int_mod_v := by mc [intMod]
theorem c_IntProg_int_quot_v (x y : Int) (h : y ≠ 0) :
    Ap (INT x) (Ap (INT y) (INT (int_quot x y))) IntProg.int_quot_v := by mc [intQuot]
theorem c_IntProg_int_rem_v (x y : Int) (h : y ≠ 0) :
    Ap (INT x) (Ap (INT y) (INT (int_rem x y))) IntProg.int_rem_v := by mc [intRem]

theorem c_IntProg_int_cmp_v : Arrow INT (Arrow INT ORDERING_TYPE) mlint.int_cmp IntProg.int_cmp_v := by
  mc [_root_.Aux.M7PartE.intLt] <;> simp [mlint.int_cmp, *]

theorem c_IntProg_num_gcd_v : Arrow NUM (Arrow NUM NUM) mlint.num_gcd IntProg.num_gcd_v := by
  unfold IntProg.num_gcd_v
  refine recA2 (fun x _ => x) rfl rfl ?_
  mc []
  · simp [mlint.num_gcd, *]
  · exact Nat.mod_lt _ (by omega)
  · exact (Nat.gcd_rec _ _).symm

theorem c_IntProg_int_gcd_v : Arrow INT (Arrow INT INT) mlint.int_gcd IntProg.int_gcd_v := by
  mc []
  simp [mlint.int_gcd, _root_.Aux.M3PartC.num_abs]

theorem ord0 : ORD (chr '0') = 48 := rfl
theorem ordA : ORD (chr 'A') = 65 := rfl

theorem c_IntProg_tochar_v (n : Nat) (h : IntProg.tochar_side n) :
    Ap (NUM n) (CHAR (mlint.toChar n)) IntProg.tochar_v := by
  have h' : n < 201 := h
  have e1 : ORD (CHR 48) = 48 := rfl
  have e2 : ORD (CHR 65) = 65 := rfl
  mc_core [] <;> first | omega | (rw [e1]; omega) | (rw [e2]; omega) | skip
  · unfold mlint.toChar; rw [if_pos ‹_›]; rfl
  · unfold mlint.toChar; rw [if_neg ‹_›]; rfl

theorem hexDec {n : Nat} (h : n < 10) : HEX n = mlint.toChar n := by
  unfold HEX mlint.toChar
  rw [if_pos h, if_pos h, ord0]

theorem dec_small {n : Nat} (h : n < 10) : num_to_dec_string n = [mlint.toChar n] := by
  unfold num_to_dec_string n2s
  rw [n2l, dif_pos (Or.inl h), Nat.mod_eq_of_lt h, ← hexDec h]
  rfl

theorem dec_step {n : Nat} (h : 10 ≤ n) :
    num_to_dec_string n = num_to_dec_string (n / 10) ++ [mlint.toChar (n % 10)] := by
  unfold num_to_dec_string n2s
  rw [n2l, dif_neg (by omega), ← hexDec (Nat.mod_lt _ (by decide))]
  simp

theorem pow_split {i j k : Nat} (h : j ≠ 0) : (k + i * 10^j) / 10 = k / 10 + i * 10^(j-1) ∧
    (k + i * 10^j) % 10 = k % 10 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  have e : i * 10^(j+1) = 10 * (i * 10^j) := by rw [Nat.pow_succ]; ac_rfl
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, e]
  omega

theorem pow_ge {i j k : Nat} (h : j ≠ 0) (g : ¬(k < 10 ∧ i = 0)) : 10 ≤ k + i * 10^j := by
  by_cases hi : i = 0
  · omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have e : i * 10^(j+1) = 10 * (i * 10^j) := by rw [Nat.pow_succ]; ac_rfl
    have : 0 < i * 10^j := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    simp only [Nat.succ_eq_add_one, e]
    omega

theorem c_IntProg_num_to_chars_v :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE CHAR) (LIST_TYPE CHAR))))
      mlint.num_to_chars IntProg.num_to_chars_v := by
  unfold IntProg.num_to_chars_v
  refine recA4 (fun i j k _ => 2 * (k + i * 10^j) + (if j = 0 then 1 else 0)) rfl rfl ?_
  intro i j k acc
  have p8 : (10:Nat)^mlint.exp_for_dec_enc = 100000000 := rfl
  have e8 : mlint.exp_for_dec_enc ≠ 0 := by decide
  mc_core []
  all_goals first
    | omega
    | (unfold IntProg.tochar_side; omega)
    | (rename_i hj; subst hj; simp only [p8, e8, Nat.pow_zero, if_true, if_false]; omega)
    | (rename_i hj; subst hj; unfold mlint.num_to_chars
       rw [p8, Nat.pow_zero]; congr 2; omega)
    | (rename_i hj hk; obtain ⟨hk, hi⟩ := hk; subst hi; unfold mlint.num_to_chars
       rw [Nat.zero_mul, Nat.add_zero, dec_small hk]; rfl)
    | (rename_i hj hk
       have h1 := pow_split (i := i) (k := k) hj
       have h2 := pow_ge hj hk
       show 2 * (k / 10 + i * 10^(j-1)) + (if j - 1 = 0 then 1 else 0) <
         2 * (k + i * 10^j) + (if j = 0 then 1 else 0)
       rw [if_neg hj, ← h1.1]; split <;> omega)
    | (rename_i hj hk
       have h1 := pow_split (i := i) (k := k) hj
       have h2 := pow_ge hj hk
       unfold mlint.num_to_chars
       rw [dec_step h2, h1.1, h1.2, List.append_assoc]; rfl)
    | skip

theorem c_IntProg_int_to_string_v : Arrow CHAR (Arrow INT STRING_TYPE) mlint.int_to_string IntProg.int_to_string_v := by
  mc [_root_.Aux.M7PartE.intLe, @intNat] <;> simp [mlint.int_to_string, _root_.Aux.M3PartC.num_abs, *]

theorem c_IntProg_tostring_v : Arrow INT STRING_TYPE mlint.toString IntProg.tostring_v := by mc []

theorem c_IntProg_fromchar_unsafe_v : Arrow CHAR NUM mlint.fromChar_unsafe IntProg.fromchar_unsafe_v := by mc []

theorem c_IntProg_fromchars_range_unsafe_v (i n : Nat) (s : mlstring) (h : IntProg.fromchars_range_side i n s) :
    Ap (NUM i) (Ap (NUM n) (Ap (STRING_TYPE s) (NUM (mlint.fromChars_range_unsafe i n s))))
      IntProg.fromchars_range_unsafe_v := by
  unfold IntProg.fromchars_range_unsafe_v
  revert h
  refine recP3 (fun _ n _ => n) (fun i n s => n = 0 ∨ i + n ≤ strlen s) rfl rfl ?_ i n s
  mc [] <;> (try omega)
  · simp [mlint.fromChars_range_unsafe, *]
  · rename_i n _ _ _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) ‹_›
    rfl

theorem c_IntProg_fromchars_unsafe_v (n : Nat) (s : mlstring) (h : IntProg.fromchars_side n s) :
    Ap (NUM n) (Ap (STRING_TYPE s) (NUM (mlint.fromChars_unsafe n s))) IntProg.fromchars_unsafe_v := by
  unfold IntProg.fromchars_unsafe_v
  revert h
  refine recP2 (fun n _ => n) (fun n s => n ≤ strlen s) rfl rfl ?_ n s
  have e1 : mlint.padLen_DEC = 8 := rfl
  have e2 : mlint.maxSmall_DEC = 100000000 := rfl
  mc [] <;> first
    | omega
    | (unfold IntProg.fromchars_range_side; omega)
    | (conv => rhs; rw [mlint.fromChars_unsafe]
       simp only [e1, e2, *, if_true, if_false]; done)
    | skip

theorem sub_side {s : mlstring} (h : strlen s ≠ 0) :
    strlen s - 1 ≤ strlen (substring s 1 (strlen s - 1)) := by
  rw [strlen_substring, if_pos (by omega)]; exact Nat.le_refl _

theorem c_IntProg_fromstring_unsafe_v :
    Arrow STRING_TYPE INT mlint.fromString_unsafe IntProg.fromstring_unsafe_v := by
  have e : chr '~' = CHR 126 := rfl
  mc [_root_.Aux.M7PartE.intSub] <;> first
    | omega
    | exact sub_side ‹_›
    | exact Nat.le_refl _
    | (simp only [mlint.fromString_unsafe, e, *, if_true, if_false]; first | done | rfl | omega)
    | skip

theorem c_IntProg_fromchar_v : Arrow CHAR (OPTION_TYPE NUM) mlint.fromChar IntProg.fromchar_v := by
  mc [] <;> first
    | omega
    | (rw [IntProg.fromChar_thm]; simp only [*]; simp; done)
    | skip

theorem c_IntProg_fromchars_range_v (i n : Nat) (s : mlstring) (h : IntProg.fromchars_range_side i n s) :
    Ap (NUM i) (Ap (NUM n) (Ap (STRING_TYPE s) (OPTION_TYPE NUM (mlint.fromChars_range i n s))))
      IntProg.fromchars_range_v := by
  unfold IntProg.fromchars_range_v
  revert h
  refine recP3 (fun _ n _ => n) (fun i n s => n = 0 ∨ i + n ≤ strlen s) rfl rfl ?_ i n s
  mc [c_OptionProg_option_map_v NUM NUM, c_OptionProg_option_map2_v NUM NUM NUM] <;> (try omega)
  · simp [mlint.fromChars_range, *]
  · rename_i n _ _ _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) ‹_›
    simp only [mlint.fromChars_range, Nat.mul_comm, Nat.succ_eq_add_one, Nat.add_sub_cancel]

theorem c_IntProg_fromchars_v (n : Nat) (s : mlstring) (h : IntProg.fromchars_side n s) :
    Ap (NUM n) (Ap (STRING_TYPE s) (OPTION_TYPE NUM (mlint.fromChars n s))) IntProg.fromchars_v := by
  unfold IntProg.fromchars_v
  revert h
  refine recP2 (fun n _ => n) (fun n s => n ≤ strlen s) rfl rfl ?_ n s
  have e1 : mlint.padLen_DEC = 8 := rfl
  have e2 : mlint.maxSmall_DEC = 100000000 := rfl
  mc [c_OptionProg_option_map_v NUM NUM, c_OptionProg_option_map2_v NUM NUM NUM] <;> first
    | omega
    | (unfold IntProg.fromchars_range_side; omega)
    | (conv => rhs; rw [mlint.fromChars]
       simp only [e1, e2, *, if_true, if_false, Nat.mul_comm]; done)
    | skip

theorem c_IntProg_fromstring_v : Arrow STRING_TYPE (OPTION_TYPE INT) mlint.fromString IntProg.fromstring_v := by
  have e : chr '~' = CHR 126 := rfl
  have e2 : chr '-' = CHR 45 := rfl
  have e3 : chr '+' = CHR 43 := rfl
  mc [c_OptionProg_option_map_v NUM INT, c_std_prelude_o_1_v NUM INT INT, _root_.Aux.M7PartE.intSub] <;> first
    | omega
    | exact sub_side ‹_›
    | exact Nat.le_refl _
    | (simp only [mlint.fromString, e, e2, e3, *, if_true, if_false]; first | done | rfl | (simp; done))
    | skip
  rename_i s h1 h2
  have h0 : ((fun x : Int => 0 - x) ∘ Nat.cast : Nat → Int) = fun x : Nat => -(x : Int) := by
    funext x; exact Int.zero_sub _
  rw [h0]
  simp only [mlint.fromString, e, e2, h1, h2, if_true, if_false]
  cases mlint.fromChars (strlen s - 1) (substring s 1 (strlen s - 1)) <;> rfl

theorem c_IntProg_fromnatstring_v : Arrow STRING_TYPE (OPTION_TYPE NUM) mlint.fromNatString IntProg.fromnatstring_v := by
  mc [_root_.Aux.M7PartE.intLe, @intNat] <;> simp [mlint.fromNatString, *]

end Aux.MCUPartC
