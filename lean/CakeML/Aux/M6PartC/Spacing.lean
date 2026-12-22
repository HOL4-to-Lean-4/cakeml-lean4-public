import CakeML.Aux.M6PartC.Cuts
import CakeML.Translator.MlTranslator
import CakeML.Prelude.BasisOperations

noncomputable section
open HOL Classical ml_translator
namespace Aux.M6PartC
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem ratLe (x y : Rat) : real_of_rat x ≤ real_of_rat y ↔ x ≤ y := by
  change (¬ ∃ q, ¬ q < y ∧ q < x) ↔ _
  constructor
  · intro h
    have : ¬ y < x := fun t => h ⟨y,by grind,t⟩
    grind
  · rintro h ⟨q,hq,h⟩; grind

theorem ratSub (x y : Rat) : real_of_rat x - real_of_rat y = real_of_rat (x-y) := by
  change real_of_rat x + -real_of_rat y = _
  rw [ratNeg,ratAdd]; congr 1; grind

theorem ratAbs (x : Rat) : HOL.abs (real_of_rat x) =
    real_of_rat (if 0 ≤ x then x else -x) := by
  change (if (real_of_rat 0 ≤ real_of_rat x) then real_of_rat x else -real_of_rat x) = _
  by_cases h : 0 ≤ x <;> simp only [ratLe,h,if_true,if_false,ratNeg]

theorem valueRat (f : F64) : ∃ x : Rat, float_to_real f = real_of_rat x := by
  unfold float_to_real
  split
  · rw [ratSign,ratTwo,ratTwo,real_of_num,show (2 : real) = real_of_rat 2 from rfl,
      ratDiv _ _ (posPow _),ratDiv _ _ (posPow _),ratMul,ratMul]
    exact ⟨_,rfl⟩
  · rw [normalRat]; exact ⟨_,rfl⟩

theorem exactClosest (x : Rat) (f : F64) (h : float_is_finite f)
    (e : float_to_real f = real_of_rat x) (P : F64 → Prop) :
    float_value_of (closest_such P float_is_finite (real_of_rat x)) = .Float (real_of_rat x) := by
  have hc : is_closest float_is_finite (real_of_rat x) f := by
    refine ⟨h,fun b _ => ?_⟩
    obtain ⟨y,hy⟩ := valueRat b
    rw [e,hy,ratSub,ratSub,ratAbs,ratAbs,ratLe]
    split <;> split <;> grind
  have ex : ∃ a : F64, is_closest float_is_finite (real_of_rat x) a ∧
      ∀ b, is_closest float_is_finite (real_of_rat x) b ∧ P b → P a := by
    by_cases t : ∃ b, is_closest float_is_finite (real_of_rat x) b ∧ P b
    · obtain ⟨b,hb,hp⟩ := t; exact ⟨b,hb,fun _ _ => hp⟩
    · exact ⟨f,hc,fun b hb => (t ⟨b,hb⟩).elim⟩
  let a := closest_such P float_is_finite (real_of_rat x)
  have ha : is_closest float_is_finite (real_of_rat x) a := (Classical.epsilon_spec ex).1
  obtain ⟨y,hy⟩ := valueRat a
  have lt := ha.2 f h
  rw [e,hy,ratSub,ratSub,ratAbs,ratAbs,ratLe] at lt
  have ey : y = x := by split at lt <;> split at lt <;> grind
  change float_value_of a = _
  have hf := ha.1
  unfold float_is_finite float_value_of at hf
  unfold float_value_of
  by_cases ht : a.Exponent = UINT_MAXw
  · rw [if_pos ht] at hf
    by_cases hs : a.Significand = 0
    · rw [if_pos hs] at hf; exact False.elim hf
    · rw [if_neg hs] at hf; exact False.elim hf
  · rw [if_neg ht,hy,ey]

theorem twoInv (n : Nat) : real_inv (HOL.pow 2 n) = real_of_rat (1/2^n) := by
  rw [ratTwo]
  have hy := posPow n
  have he : real_of_rat (2^n) ≠ real_of_num 0 := mt ratInj.mp (show (2 : Rat)^n ≠ 0 by grind)
  have hp : real_lt (real_of_num 0) (real_of_rat (2^n)) := ⟨0,show ¬ (0 : Rat) < 0 by grind,hy⟩
  rw [real_inv,if_neg he,if_pos hp]
  apply mkRatCut
  intro q
  change (q ≤ 0 ∨ ∃ b, ¬ b < 2^n ∧ 0 < b ∧ q < 1/b) ↔ _
  constructor
  · intro h
    have hpos := posDiv (by decide : (0 : Rat) < 1) hy
    by_cases hq : 0 ≤ q
    · rcases h with h | ⟨b,hb,hp,h⟩
      · grind
      have := (Rat.lt_div_iff hp).mp h
      have := Rat.mul_le_mul_of_nonneg_left (show 2^n ≤ b by grind) hq
      rw [Rat.lt_div_iff hy]
      grind
    · grind
  · exact fun h => .inr ⟨_,by grind,hy,h⟩

def stepVal (n : Nat) : Rat := 2^n / 2^1075

theorem stepPos (n : Nat) : 0 < stepVal n := posDiv (posPow _) (posPow _)

theorem stepInc (n : Nat) : stepVal (n+1) = stepVal n * 2 := by
  unfold stepVal
  rw [Rat.pow_succ]
  grind



theorem stepAdd (n m : Nat) : stepVal (n+m) = stepVal n * 2^m := by
  induction m with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ m ih => rw [← Nat.add_assoc,stepInc,ih,Rat.pow_succ,Rat.mul_assoc]

theorem normalScale (n : Nat) : (2 : Rat)^n / 2^1023 = stepVal n * 4503599627370496 := by
  induction n with
  | zero => unfold stepVal; grind
  | succ n ih =>
    rw [stepInc,Rat.pow_succ]
    rw [Rat.div_def] at ih ⊢
    grind

def magnitude (n m : Nat) : Rat :=
  if n = 0 then stepVal 1 * m else stepVal n * (4503599627370496 + m)

abbrev expN (f : F64) := f.Exponent.toNat
abbrev fracN (f : F64) := f.Significand.toNat

theorem magReal (f : F64) (hs : f.Sign = 0) :
    float_to_real f = real_of_rat (magnitude (expN f) (fracN f)) := by
  have hb : INT_MAX (Fin 11) = 1023 := by
    simp only [INT_MAX,INT_MIN,Aux.dimindex_fin 11 (by decide)]
  have hz : f.Exponent = 0 ↔ expN f = 0 := BitVec.toNat_inj.symm
  unfold float_to_real
  rw [hs,hb,Aux.dimindex_fin 52 (by decide)]
  split
  · next h =>
    rw [ratSign,ratTwo,ratTwo,real_of_num,show (2 : real) = real_of_rat 2 from rfl,
      ratDiv _ _ (posPow _),ratDiv _ _ (posPow _),ratMul,ratMul,ratInj,magnitude,if_pos (hz.mp h)]
    change ((-1 : Rat)^0 * (2 / 2^1023) * ((fracN f : Rat) / 2^52)) = _
    rw [Rat.pow_zero,Rat.one_mul,Rat.div_def (fracN f : Rat)]
    have he : (2 : Rat) / 2^1023 * ((2 : Rat)^52)⁻¹ = stepVal 1 := by unfold stepVal; grind
    rw [← he]; grind
  · next h =>
    rw [normalRat,ratInj,magnitude,if_neg (mt hz.mpr h)]
    change ((-1 : Rat)^0 * (2^expN f / 2^1023) * (1 + (fracN f : Rat) / 2^52)) = _
    rw [Rat.pow_zero,Rat.one_mul,normalScale,Rat.div_def]
    have he : (4503599627370496 : Rat) * ((2 : Rat)^52)⁻¹ = 1 := by grind
    grind

theorem expBound (f : F64) : float_is_finite f ↔ expN f < 2047 := by
  have h := f.Exponent.isLt
  have eq : f.Exponent = UINT_MAXw ↔ expN f = 2047 := by
    rw [← BitVec.toNat_inj]
    simp only [UINT_MAXw,word_T,UINT_MAX,dimword,n2w,BitVec.toNat_ofNat,Aux.dimindex_fin 11 (by decide)]
  unfold float_is_finite float_value_of
  change expN f < 2^dimindex (Fin 11) at h
  rw [Aux.dimindex_fin 11 (by decide)] at h
  by_cases hm : f.Exponent = UINT_MAXw
  · rw [if_pos hm]
    by_cases hs : f.Significand = 0
    · rw [if_pos hs]; exact iff_of_false id (by have := eq.mp hm; omega)
    · rw [if_neg hs]; exact iff_of_false id (by have := eq.mp hm; omega)
  · rw [if_neg hm]; exact iff_of_true trivial (by have := mt eq.mpr hm; omega)

theorem stepExists (n : Nat) (hn : 1 ≤ n) (hu : n ≤ 2046) :
    ∃ f : F64, float_is_finite f ∧ float_to_real f = real_of_rat (stepVal n) := by
  suffices ∃ e m : Nat, e < 2047 ∧ m < 2^52 ∧ magnitude e m = stepVal n by
    obtain ⟨e,m,he,hm,hh⟩ := this
    let f : F64 := ⟨0,n2w e,n2w m⟩
    refine ⟨f,?_,?_⟩
    · rw [expBound]
      simp only [f,expN,n2w,BitVec.toNat_ofNat,Aux.dimindex_fin 11 (by decide)]
      omega
    · rw [magReal f rfl]
      simp only [f,expN,fracN,n2w,BitVec.toNat_ofNat,Aux.dimindex_fin 11 (by decide),
        Aux.dimindex_fin 52 (by decide),Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt (show e < 2^11 by omega),hh]
  by_cases h : n ≤ 52
  · refine ⟨0,2^(n-1),by decide,Nat.pow_lt_pow_right (by decide) (by omega),?_⟩
    rw [magnitude,if_pos rfl,Rat.natCast_pow,show ((2 : Nat) : Rat) = 2 by rfl,
      ← stepAdd,show 1+(n-1)=n by omega]
  · refine ⟨n-52,0,by omega,by decide,?_⟩
    rw [magnitude,if_neg (by omega),show (4503599627370496 : Rat) + ↑(0 : Nat) = 2^52 by grind,
      ← stepAdd,show n-52+52 = n by omega]


def bound64 : Rat := (2^2046 / 2^1023) * (2 - 1/2^53)

theorem thresholdVal : threshold (Fin 52) (Fin 11) = real_of_rat bound64 := by
  unfold threshold
  rw [ratTwo,ratTwo,twoInv,ratDiv _ _ (posPow _),show (2 : real) = real_of_rat 2 from rfl,
    ratSub,ratMul]
  simp only [INT_MAX,INT_MIN,UINT_MAX,dimword,Aux.dimindex_fin 11 (by decide),
    Aux.dimindex_fin 52 (by decide)]
  rfl

theorem belowBound (n : Nat) (hu : n ≤ 2046) : stepVal n < bound64 := by
  have mono (m : Nat) (h : n ≤ m) : stepVal n ≤ stepVal m := by
    induction h with
    | refl => grind
    | step h ih => rw [stepInc]; have := stepPos n; grind
  have := mono _ hu
  have : stepVal 2046 < bound64 := by unfold stepVal bound64; grind
  grind

theorem roundStep (n : Nat) (hn : 1 ≤ n) (hu : n ≤ 2046) (t : Prop) :
    float_value_of (float_round (Fin 52) (Fin 11) roundTiesToEven t (real_of_rat (stepVal n))) =
      .Float (real_of_rat (stepVal n)) := by
  have h := belowBound n hu
  have hp := stepPos n
  have lo : ¬ real_of_rat (stepVal n) ≤ -threshold (Fin 52) (Fin 11) := by
    rw [thresholdVal,ratNeg,ratLe]; grind
  have hi : ¬ real_ge (real_of_rat (stepVal n)) (threshold (Fin 52) (Fin 11)) := by
    change ¬ threshold _ _ ≤ _
    rw [thresholdVal,ratLe]; grind
  have hr : float_value_of (round (Fin 52) (Fin 11) roundTiesToEven (real_of_rat (stepVal n))) =
      .Float (real_of_rat (stepVal n)) := by
    obtain ⟨f,hf,he⟩ := stepExists n hn hu
    simp only [round,if_neg lo,if_neg hi]
    exact exactClosest _ _ hf he _
  have nz : ¬ float_is_zero (round (Fin 52) (Fin 11) roundTiesToEven (real_of_rat (stepVal n))) := by
    rw [float_is_zero,hr]
    change ¬ real_of_rat (stepVal n) = real_of_rat 0
    rw [ratInj]; grind
  simp only [float_round,if_neg nz,hr]

theorem valFinite {f : F64} (h : float_is_finite f) :
    float_value_of f = .Float (float_to_real f) := by
  unfold float_is_finite at h
  unfold float_value_of at *
  by_cases ht : f.Exponent = UINT_MAXw
  · rw [if_pos ht] at h
    by_cases hs : f.Significand = 0
    · rw [if_pos hs] at h; exact False.elim h
    · rw [if_neg hs] at h; exact False.elim h
  · rw [if_neg ht]

theorem fixVal {f : F64} {r : real} (h : float_value_of f = .Float r) :
    float_to_real (float64_fix_NaN f) = r := by
  have hf : float_is_finite f := by rw [float_is_finite,h]; trivial
  rw [valFinite hf] at h
  have hn : ¬ float_is_nan f := by rw [float_is_nan,valFinite hf]; exact id
  simpa [float64_fix_NaN,fpSem.fix_NaN,fp64_isNan,Aux.M5PartA.floatRound,hn] using float_value.Float.inj h


theorem magDiff (e m : Nat) :
    magnitude e (m+1) - magnitude e m = stepVal (if e = 0 then 1 else e) := by
  unfold magnitude
  rw [Rat.natCast_add]
  split <;> grind

theorem magCarry (e : Nat) :
    magnitude (e+1) 0 - magnitude e 4503599627370495 = stepVal (if e = 0 then 1 else e) := by
  have hm : ((4503599627370495 : Nat) : Rat) = 4503599627370495 := rfl
  rw [magnitude,if_neg (by omega),magnitude,hm]
  by_cases h : e = 0
  · subst e; rw [if_pos rfl,if_pos rfl]; grind
  · rw [if_neg h,if_neg h,stepInc]; grind

theorem succFields (f : F64) (hs : f.Sign = 0) (hf : float_is_finite f)
    (ht : f ≠ float_top (Fin 52) (Fin 11)) :
    float_is_finite (next_hi f) ∧
      float_to_real (next_hi f) - float_to_real f =
        real_of_rat (stepVal (if expN f = 0 then 1 else expN f)) := by
  rw [expBound] at hf ⊢
  have hn : (next_hi f).Sign = 0 := by unfold next_hi; split <;> exact hs
  rw [magReal _ hn,magReal _ hs,ratSub,ratInj]
  have hm := f.Significand.isLt
  have one {n : Nat} : (1 : BitVec n).toNat = 1 % 2^n := rfl
  have zero {n : Nat} : (0 : BitVec n).toNat = 0 := rfl
  have mx : expN f ≠ 2046 ∨ fracN f ≠ 4503599627370495 := by
    apply Classical.byContradiction
    intro h
    apply ht
    cases f
    simp only [float_top,float.mk.injEq,hs,true_and,← BitVec.toNat_inj,UINT_MAXw,word_T,
      UINT_MAX,dimword,BitVec.toNat_sub,n2w,BitVec.toNat_ofNat,one,expN,fracN] at *
    simp only [Aux.dimindex_fin 11 (by decide),Aux.dimindex_fin 52 (by decide)] at *
    omega
  unfold next_hi
  split
  · next h =>
    refine ⟨hf,?_⟩
    have inc : (f.Significand + 1).toNat = fracN f + 1 := by
      simp only [word_lo,word_T,UINT_MAX,dimword,w2n,n2w,BitVec.toNat_ofNat,BitVec.toNat_add,one,fracN] at h ⊢
      simp only [Aux.dimindex_fin 52 (by decide)] at h ⊢
      omega
    exact (congrArg (fun m => magnitude (expN f) m - magnitude (expN f) (fracN f)) inc).trans (magDiff _ _)
  · next h =>
    have full : fracN f = 4503599627370495 := by
      simp only [word_lo,word_T,UINT_MAX,dimword,w2n,n2w,BitVec.toNat_ofNat,fracN] at h ⊢
      simp only [Aux.dimindex_fin 52 (by decide)] at h hm
      omega
    have inc : (f.Exponent + 1).toNat = expN f + 1 := by
      simp only [BitVec.toNat_add,one,expN,Aux.dimindex_fin 11 (by decide)] at hf ⊢
      omega
    change (f.Exponent + 1).toNat < 2047 ∧
      magnitude (f.Exponent + 1).toNat 0 - magnitude (expN f) (fracN f) = _
    rw [inc,full,magCarry]
    exact ⟨by omega,rfl⟩

theorem spacing (f : F64) (hs : f.Sign = 0) (hf : float_is_finite f)
    (ht : f ≠ float_top (Fin 52) (Fin 11)) :
    float_to_real (float64_sub (next_hi f) f) = float_ulp f := by
  obtain ⟨h,he⟩ := succFields f hs hf ht
  let n := if expN f = 0 then 1 else expN f
  have hb := (expBound f).mp hf
  have hx : float_ulp f = real_of_rat (stepVal n) := by
    have hz : f.Exponent = 0 ↔ expN f = 0 := BitVec.toNat_inj.symm
    rw [float_ulp,ULP,ratTwo,ratTwo,ratDiv _ _ (posPow _)]
    simp only [hz,INT_MAX,INT_MIN,Aux.dimindex_fin 11 (by decide),Aux.dimindex_fin 52 (by decide)]
    rfl
  rw [float64_sub_thm,hx]
  apply fixVal
  rw [float_sub,valFinite h,valFinite hf]
  simp only [float_round_with_flags,he]
  exact roundStep n (by unfold n; split <;> omega) (by unfold n; split <;> omega) _

end Aux.M6PartC
