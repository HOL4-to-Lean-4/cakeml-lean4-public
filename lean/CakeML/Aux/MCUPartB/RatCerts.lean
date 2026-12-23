/-
  Auxiliary (part B of the saved certificates): certificates of the functions on rational numbers.
-/
import CakeML.Aux.MCUPartB.PrettyCerts
import CakeML.Basis.RatProg

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL mlstring «namespace» semanticPrimitives ml_prog std_prelude mlrat RatProg
open PrettyPrinterProg (PP_DATA_TYPE)
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {env : sem_env v} {a b : ast.exp}

theorem ratPairE {i : Int} {n : Nat}
    (h : getName env.c (Short (mlit "Ratpair")) = some (2, TypeStamp (mlit "Ratpair") 8 0))
    (ha : ml_translator.Eval env a (INT i)) (hb : ml_translator.Eval env b (NUM n)) :
    ml_translator.Eval env (ast.Con (some (Short (mlit "Ratpair"))) [a, b]) (RATIONAL_TYPE (RatPair i n)) :=
  con2 h ha hb fun u w hu hw => ⟨u, w, rfl, hu, hw⟩

/-- a natural number read as an integer -/
theorem asInt {n : Nat} {u : v} (h : NUM n u) : INT (n : Int) u := h

theorem c_div_gcd : Arrow INT (Arrow NUM RATIONAL_TYPE) div_gcd div_gcd_v := by
  refine clA fun i u1 h1 => funA fun n u2 h2 => ?_
  refine letE (P := NUM (Nat.gcd (num_of_int i) n)) (apE (apE (varE rfl (arr2 IntProg.gcd_v_thm))
    (congrE (absE (varE rfl h1)) (Aux.M6PartB.numAbs i))) (varE rfl h2)) fun w hw => ?_
  refine iteE (T := RATIONAL_TYPE) (orE (numEq (varE rfl hw) (litNum 0 (by decide)))
    (numEq (varE rfl hw) (litNum 1 (by decide)))) (fun _ => ratPairE rfl (varE rfl h1) (varE rfl h2))
    (fun h => ?_)
  have h0 : Nat.gcd (num_of_int i) n ≠ 0 := fun e => h (Or.inl e)
  exact ratPairE rfl (intDiv (varE rfl h1) (varE rfl (asInt hw)) (by omega)) (divE (varE rfl h2) (varE rfl hw) h0)

theorem c_rational_of_int : Arrow INT RATIONAL_TYPE rational_of_int rational_of_int_v :=
  clA fun _ _ h => ratPairE rfl (varE rfl h) (litNum 1 (by decide))

theorem c_pair_le : Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE BOOL) pair_le pair_le_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => funA ?_
  rintro ⟨j, d⟩ u2 h2
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  obtain ⟨w3, w4, rfl, g3, g4⟩ := h2
  exact matV rfl rfl (matV rfl rfl (intLe (intMul (varE rfl g1) (varE rfl (asInt g4)))
    (intMul (varE rfl g3) (varE rfl (asInt g2)))))

theorem c_pair_lt : Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE BOOL) pair_lt pair_lt_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => funA ?_
  rintro ⟨j, d⟩ u2 h2
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  obtain ⟨w3, w4, rfl, g3, g4⟩ := h2
  exact matV rfl rfl (matV rfl rfl (intLt (intMul (varE rfl g1) (varE rfl (asInt g4)))
    (intMul (varE rfl g3) (varE rfl (asInt g2)))))

theorem c_pair_compare :
    Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE ORDERING_TYPE) pair_compare pair_compare_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => funA ?_
  rintro ⟨j, d⟩ u2 h2
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  obtain ⟨w3, w4, rfl, g3, g4⟩ := h2
  refine matV rfl rfl (matV rfl rfl (letE (intMul (varE rfl g1) (varE rfl (asInt g4))) fun w5 g5 =>
    letE (intMul (varE rfl g3) (varE rfl (asInt g2))) fun w6 g6 => ?_))
  exact iteE (T := ORDERING_TYPE) (intLt (varE rfl g5) (varE rfl g6)) (fun _ => con0 rfl rfl) fun _ =>
    iteE (T := ORDERING_TYPE) (intLt (varE rfl g6) (varE rfl g5)) (fun _ => con0 rfl rfl) fun _ => con0 rfl rfl

theorem c_pair_add : Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE RATIONAL_TYPE) pair_add pair_add_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => funA ?_
  rintro ⟨j, d⟩ u2 h2
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  obtain ⟨w3, w4, rfl, g3, g4⟩ := h2
  exact matV rfl rfl (matV rfl rfl (apE (apE (varE rfl (arr2 (x := i*d+j*n) (y := n*d) c_div_gcd))
    (intAdd (intMul (varE rfl g1) (varE rfl (asInt g4))) (intMul (varE rfl g3) (varE rfl (asInt g2)))))
    (numMul (varE rfl g2) (varE rfl g4))))

theorem c_pair_sub : Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE RATIONAL_TYPE) pair_sub pair_sub_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => funA ?_
  rintro ⟨j, d⟩ u2 h2
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  obtain ⟨w3, w4, rfl, g3, g4⟩ := h2
  exact matV rfl rfl (matV rfl rfl (apE (apE (varE rfl (arr2 (x := i*d-j*n) (y := n*d) c_div_gcd))
    (intSub (intMul (varE rfl g1) (varE rfl (asInt g4))) (intMul (varE rfl g3) (varE rfl (asInt g2)))))
    (numMul (varE rfl g2) (varE rfl g4))))

theorem c_pair_mul : Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE RATIONAL_TYPE) pair_mul pair_mul_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => funA ?_
  rintro ⟨j, d⟩ u2 h2
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  obtain ⟨w3, w4, rfl, g3, g4⟩ := h2
  exact matV rfl rfl (matV rfl rfl (apE (apE (varE rfl (arr2 (x := i*j) (y := n*d) c_div_gcd))
    (intMul (varE rfl g1) (varE rfl g3))) (numMul (varE rfl g2) (varE rfl g4))))

theorem c_pair_inv : Arrow RATIONAL_TYPE RATIONAL_TYPE pair_inv pair_inv_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => ?_
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  exact matV rfl rfl (ratPairE rfl
    (iteE (intLt (varE rfl g1) (intE 0)) (fun _ => intNeg (varE rfl (asInt g2))) (fun _ => varE rfl (asInt g2)))
    (congrE (absE (varE rfl g1)) (Aux.M6PartB.numAbs i)))

theorem c_pair_num : Arrow RATIONAL_TYPE INT pair_num pair_num_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => ?_
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  exact matV rfl rfl (varE rfl g1)

theorem c_pair_denom : Arrow RATIONAL_TYPE NUM pair_denom pair_denom_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => ?_
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  exact matV rfl rfl (varE rfl g2)

theorem c_pair_is_int : Arrow RATIONAL_TYPE BOOL pair_is_int pair_is_int_v := by
  rintro ⟨i, n⟩
  refine clE fun u1 h1 => ?_
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  exact matV rfl rfl (numEq (varE rfl g2) (litNum 1 (by decide)))

theorem ap_pair_floor (r : rational) (h : pair_denom r ≠ 0) :
    Ap (RATIONAL_TYPE r) (INT (pair_floor r)) pair_floor_v := by
  obtain ⟨i, n⟩ := r
  refine clE fun u1 h1 => ?_
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
  have h : n ≠ 0 := h
  exact matV rfl rfl (intDiv (varE rfl g1) (varE rfl (asInt g2)) (by omega))

theorem c_pp_rat : Arrow RATIONAL_TYPE PP_DATA_TYPE pp_rat pp_rat_v :=
  clA fun r _ h => apE (varE rfl (arr1 (x := mlrat.toString r) c_token))
    (apE (varE rfl (arr1 Aux.M6PartB.rationalArrow)) (varE rfl h))

/-! the type of normalized rational numbers -/

theorem ratIff (r : rat) (w : v) : RAT_TYPE r w ↔ RATIONAL_TYPE (RatPair r.num r.den) w := by
  constructor
  · rintro ⟨n, d, rfl, hc, hd, hw⟩
    rw [Aux.M6PartB.castDen _ _ hd, ← Rat.mk_eq_divInt (nz := hd) (c := hc)]
    exact hw
  · intro hw
    exact ⟨r.num, r.den, by rw [Aux.M6PartB.castDen _ _ r.den_nz, Rat.num_divInt_den], r.reduced, r.den_nz, hw⟩

theorem ratTo {r : rat} {w : v} (h : RAT_TYPE r w) : RATIONAL_TYPE (RatPair r.num r.den) w := (ratIff r w).mp h

theorem c_rat_le (x y : rat) : Ap (RAT_TYPE x) (Ap (RAT_TYPE y) (BOOL (x ≤ y))) pair_le_v := by
  rw [show (x ≤ y) = pair_le (RatPair x.num x.den) (RatPair y.num y.den) from propext (Rat.le_iff _ _)]
  intro u hu
  exact ap_mono (arr2 c_pair_le) (fun w hw z hz => hw z (ratTo hz)) u (ratTo hu)

theorem c_rat_lt (x y : rat) : Ap (RAT_TYPE x) (Ap (RAT_TYPE y) (BOOL (x < y))) pair_lt_v := by
  rw [show (x < y) = pair_lt (RatPair x.num x.den) (RatPair y.num y.den) from propext (Rat.lt_iff _ _)]
  intro u hu
  exact ap_mono (arr2 c_pair_lt) (fun w hw z hz => hw z (ratTo hz)) u (ratTo hu)

theorem c_rat_geq : Arrow RAT_TYPE (Arrow RAT_TYPE BOOL) GE.ge rat_geq_v :=
  clA fun x _ h1 => funA fun y _ h2 => apE (apE (varE rfl (c_rat_le y x)) (varE rfl h2)) (varE rfl h1)

theorem c_rat_gre : Arrow RAT_TYPE (Arrow RAT_TYPE BOOL) GT.gt rat_gre_v :=
  clA fun x _ h1 => funA fun y _ h2 => apE (apE (varE rfl (c_rat_lt y x)) (varE rfl h2)) (varE rfl h1)

theorem c_rat_min : Arrow RAT_TYPE (Arrow RAT_TYPE RAT_TYPE) rat_min rat_min_v :=
  clA fun x _ h1 => funA fun y _ h2 => iteE (T := RAT_TYPE)
    (apE (apE (varE rfl (c_rat_lt x y)) (varE rfl h1)) (varE rfl h2)) (fun _ => varE rfl h1) (fun _ => varE rfl h2)

theorem c_rat_max : Arrow RAT_TYPE (Arrow RAT_TYPE RAT_TYPE) rat_max rat_max_v :=
  clA fun x _ h1 => funA fun y _ h2 => iteE (T := RAT_TYPE)
    (apE (apE (varE rfl (arr2 (x := x) (y := y) c_rat_gre)) (varE rfl h1)) (varE rfl h2))
    (fun _ => varE rfl h1) (fun _ => varE rfl h2)

theorem ratOfInt {i : Int} {w : v} (h : RATIONAL_TYPE (rational_of_int i) w) : RAT_TYPE (rat_of_int i) w :=
  (ratIff _ _).mpr h

theorem evalMono {P Q : v → Prop} (h : ml_translator.Eval env a P) (g : ∀ w, P w → Q w) :
    ml_translator.Eval env a Q := by
  intro rs po
  obtain ⟨x, y, z, h1, h2⟩ := h rs po
  exact ⟨x, y, z, h1, g _ h2⟩

theorem c_rat_ainv : Arrow RAT_TYPE RAT_TYPE Neg.neg rat_ainv_v := by
  refine clA fun x u h => ?_
  refine evalMono (apE (apE (varE rfl (arr2 (x := rational_of_int 0) (y := RatPair x.num x.den) c_pair_sub))
    (apE (varE rfl (arr1 (x := 0) c_rational_of_int)) (intE 0))) (varE rfl (ratTo h))) fun w hw => ?_
  refine PAIR_TYPE_IMP_RAT_TYPE (-x) (0 * x.den - x.num * (1 : Nat)) (1 * x.den) w ⟨?_, ?_⟩ hw
  · rw [Nat.one_mul, Aux.M6PartB.castDen _ _ x.den_nz, show (0 * x.den - x.num * (1 : Nat) : Int) = -x.num by simp]
    exact (Rat.num_divInt_den (-x)).symm
  · rw [Nat.one_mul]; exact x.den_nz

theorem inv_eq (y : rat) (hy : y ≠ 0) :
    rat_minv y = Rat.divInt (if y.num < 0 then -(y.den : Int) else y.den) (y.num.natAbs : Int) := by
  rw [rat_minv, if_neg hy]
  have h : 1 / y = Rat.divInt y.den y.num := by
    rw [Rat.div_def, Rat.one_mul]
    conv => lhs; rw [← Rat.num_divInt_den y]
    rw [Rat.inv_divInt]
  rw [h]
  split
  · rw [show (y.num.natAbs : Int) = -y.num by omega, Rat.divInt_eq_div, Rat.divInt_eq_div]
    simp only [Rat.intCast_neg]
    grind
  · rw [show (y.num.natAbs : Int) = y.num by omega]

theorem ap_rat_div (x y : rat) (hy : y ≠ 0) :
    Ap (RAT_TYPE x) (Ap (RAT_TYPE y) (RAT_TYPE (rat_div x y))) rat_div_v := by
  refine clE fun u1 h1 => funE fun u2 h2 => ?_
  have hn : y.num.natAbs ≠ 0 := by
    have : y.num ≠ 0 := fun e => hy (Rat.num_eq_zero.mp e)
    omega
  refine evalMono (apE (apE (varE rfl (arr2 (x := RatPair x.num x.den) (y := pair_inv (RatPair y.num y.den))
    c_pair_mul)) (varE rfl (ratTo h1)))
    (apE (varE rfl (arr1 (x := RatPair y.num y.den) c_pair_inv)) (varE rfl (ratTo h2)))) fun w hw => ?_
  refine PAIR_TYPE_IMP_RAT_TYPE (rat_div x y) (x.num * (if y.num < 0 then -(y.den : Int) else y.den))
    (x.den * y.num.natAbs) w ⟨?_, ?_⟩ hw
  · rw [Aux.M6PartB.castDen _ _ (Nat.mul_ne_zero x.den_nz hn), rat_div, inv_eq y hy]
    conv => lhs; rw [← Rat.num_divInt_den x]
    rw [Rat.divInt_mul_divInt, Int.natCast_mul]
  · exact Nat.mul_ne_zero x.den_nz hn

theorem c_rat_ceiling (he : EqualityType RAT_TYPE) : Arrow RAT_TYPE INT RAT_INT_CEILING rat_int_ceiling_v := by
  refine clA fun x u h => ?_
  refine congrE (T := INT) ?_ (RAT_INT_CEILING_compute x).symm
  refine letE (P := INT (RAT_INT_FLOOR x)) (congrE (apE (varE rfl (ap_pair_floor (RatPair x.num x.den) x.den_nz))
    (varE rfl (ratTo h))) (RAT_INT_FLOOR_compute x).symm) fun w hw => ?_
  exact iteE (T := INT) (eqE he (evalMono (apE (varE rfl (arr1 c_rational_of_int)) (varE rfl hw))
    fun _ hw => ratOfInt hw) (varE rfl h)) (fun _ => varE rfl hw) (fun _ => intAdd (varE rfl hw) (intE 1))

end Aux.MCUPartB
end
