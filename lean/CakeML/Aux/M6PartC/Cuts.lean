import CakeML.Prelude.Real

noncomputable section
open HOL Classical
namespace Aux.M6PartC
set_option maxHeartbeats 2000000

theorem cutExt {x y : real} (h : ∀ q, x.cut q ↔ y.cut q) : x = y := by
  have e : x.cut = y.cut := funext fun q => propext (h q)
  cases x; cases y; cases e; rfl

theorem upperCut {x : real} {a b : Rat} (ha : x.cut a) (hb : ¬ x.cut b) : a < b := by
  by_cases h : b < a
  · exact (hb (x.isCut.2.2.1 b a ha h)).elim
  have : a ≠ b := by rintro rfl; contradiction
  grind

theorem negCut (x : real) (q : Rat) : (-x).cut q ↔ ∃ b, ¬ x.cut b ∧ q < -b := by
  change (real_neg x).cut q ↔ _
  unfold real_neg mkReal
  rw [dif_pos]
  obtain ⟨a,ha⟩ := x.isCut.1
  obtain ⟨b,hb⟩ := x.isCut.2.1
  refine ⟨⟨-b-1,b,hb,by grind⟩,⟨-a,?_⟩,?_,?_⟩
  · rintro ⟨c,hc,h⟩
    have := upperCut ha hc
    grind
  · rintro p r ⟨c,hc,h⟩ hp
    exact ⟨c,hc,by grind⟩
  · rintro r ⟨c,hc,h⟩
    exact ⟨(r-c)/2,⟨c,hc,by grind⟩,by grind⟩

theorem addCut (x y : real) (q : Rat) : (x+y).cut q ↔ ∃ a b, x.cut a ∧ y.cut b ∧ q < a+b := by
  change (real_add x y).cut q ↔ _
  unfold real_add mkReal
  rw [dif_pos]
  obtain ⟨a,ha⟩ := x.isCut.1
  obtain ⟨b,hb⟩ := x.isCut.2.1
  obtain ⟨c,hc⟩ := y.isCut.1
  obtain ⟨d,hd⟩ := y.isCut.2.1
  refine ⟨⟨a+c-1,a,c,ha,hc,by grind⟩,⟨b+d,?_⟩,?_,?_⟩
  · rintro ⟨i,j,hi,hj,h⟩
    have := upperCut hi hb
    have := upperCut hj hd
    grind
  · rintro p r ⟨i,j,hi,hj,h⟩ hp
    exact ⟨i,j,hi,hj,by grind⟩
  · rintro r ⟨i,j,hi,hj,h⟩
    exact ⟨(r+i+j)/2,⟨i,j,hi,hj,by grind⟩,by grind⟩

theorem negNegCut (x : real) : - -x = x := by
  apply cutExt
  intro q
  rw [negCut]
  constructor
  · rintro ⟨b,hb,h⟩
    apply Classical.byContradiction
    intro hq
    exact hb ((negCut x b).mpr ⟨q,hq,by grind⟩)
  · intro h
    obtain ⟨a,ha,hh⟩ := x.isCut.2.2.2 _ h
    refine ⟨-a,?_,by grind⟩
    rw [negCut]
    rintro ⟨b,hb,hb'⟩
    have := upperCut ha hb
    grind

theorem subPosCut {x y : real} (h : y < x) : 0 ≤ x-y := by
  obtain ⟨b,hb,hx⟩ := h
  rintro ⟨q,hq,h0⟩
  change q < (0 : Rat) at h0
  exact hq ((addCut x (-y) q).mpr ⟨b,q/2-b,hx,(negCut y _).mpr ⟨b,hb,by grind⟩,by grind⟩)

theorem negSubCut (x y : real) : -x - -y = y - x := by
  change -x + - -y = y + -x
  rw [negNegCut]
  apply cutExt
  intro q
  rw [addCut,addCut]
  constructor <;> rintro ⟨a,b,ha,hb,h⟩ <;> exact ⟨b,a,hb,ha,by grind⟩

theorem absDiffCut (x y : real) (h : y < x) : HOL.abs (x-y) = x-y := if_pos (subPosCut h)


theorem negLtCut {x y : real} (h : -y < -x) : x < y := by
  obtain ⟨q,hq,h⟩ := h
  obtain ⟨a,ha,hh⟩ := (negCut x _).mp h
  refine ⟨a,ha,Classical.byContradiction fun hy => ?_⟩
  exact hq ((negCut y q).mpr ⟨a,hy,hh⟩)

theorem diffNegCut {x y : real} (h : x < y) : ¬ 0 ≤ x-y := by
  obtain ⟨a,ha,hy⟩ := h
  obtain ⟨b,hb,hab⟩ := y.isCut.2.2.2 a hy
  intro hn
  apply hn
  refine ⟨a-b,?_,show a-b < (0 : Rat) by grind⟩
  rw [show x-y = x + -y from rfl,addCut]
  rintro ⟨c,d,hc,hd,h⟩
  obtain ⟨e,he,he'⟩ := (negCut y _).mp hd
  have := upperCut hc ha
  have := upperCut hb he
  grind




theorem nearCut (x : real) (d : Rat) (hd : 0 < d) : ∃ a, x.cut a ∧ ¬ x.cut (a+d) := by
  obtain ⟨a,ha⟩ := x.isCut.1
  obtain ⟨b,hb⟩ := x.isCut.2.1
  apply Classical.byContradiction
  intro h
  have step (n : Nat) : x.cut (a + n*d) := by
    induction n with
    | zero => rw [show a + ↑(0 : Nat)*d = a by grind]; exact ha
    | succ n ih =>
      have hn : x.cut (a + n*d + d) := Classical.byContradiction fun he => h ⟨_,ih,he⟩
      rwa [show a + ↑(n+1)*d = a + n*d + d by grind]
  let z := ((b-a)/d).floor + 1
  have lt := (Rat.div_lt_iff hd).mp (Rat.lt_floor_add_one ((b-a)/d))
  have hz : (z : Rat) ≤ ↑z.toNat := by
    have ht := Rat.intCast_le_intCast.mpr (show z ≤ ↑z.toNat by omega)
    exact ht
  have hi := Rat.mul_le_mul_of_nonneg_right hz (show 0 ≤ d by grind)
  have ht := upperCut (step z.toNat) hb
  change b-a < (z : Rat)*d at lt
  grind


theorem mkRatCut {P : Rat → Prop} {r : Rat} (h : ∀ q, P q ↔ q < r) :
    mkReal P = real_of_rat r := by
  rw [show P = fun q => q < r from funext fun q => propext (h q)]
  unfold mkReal
  rw [dif_pos (isCut_lt r)]
  rfl

theorem ratInj {x y : Rat} : real_of_rat x = real_of_rat y ↔ x = y := by
  constructor
  · intro h
    have cut (q : Rat) : q < x ↔ q < y := by
      change (real_of_rat x).cut q ↔ (real_of_rat y).cut q
      rw [h]
    have := cut x
    have := cut y
    grind
  · exact congrArg _

theorem ratAdd (x y : Rat) : real_of_rat x + real_of_rat y = real_of_rat (x+y) := by
  apply mkRatCut
  intro q
  change (∃ a b, a < x ∧ b < y ∧ q < a+b) ↔ _
  constructor
  · rintro ⟨a,b,ha,hb,h⟩; grind
  · intro h; exact ⟨x-(x+y-q)/3,y-(x+y-q)/3,by grind⟩

theorem ratNeg (x : Rat) : -real_of_rat x = real_of_rat (-x) := by
  apply mkRatCut
  intro q
  change (∃ a, ¬ a < x ∧ q < -a) ↔ _
  constructor
  · rintro ⟨a,ha,h⟩; grind
  · intro h; exact ⟨x,by grind⟩

theorem mulNear {q x y : Rat} (h : q < x*y) :
    ∃ a, a < x ∧ ∀ b, a ≤ b → b ≤ x → q < b*y := by
  by_cases hy : 0 < y
  · have := (Rat.div_lt_iff hy).mpr h
    refine ⟨(q/y+x)/2,by grind,fun b l _ => (Rat.div_lt_iff hy).mp (by grind)⟩
  · refine ⟨x-1,by grind,?_⟩
    intro b _ u
    have := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ -y by grind)
    grind

theorem ratMul (x y : Rat) : real_of_rat x * real_of_rat y = real_of_rat (x*y) := by
  apply mkRatCut
  intro q
  change (∃ a b c d, a < x ∧ ¬ b < x ∧ c < y ∧ ¬ d < y ∧
      q < a*c ∧ q < a*d ∧ q < b*c ∧ q < b*d) ↔ _
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,h1,h2,h3,h4⟩
    have interp {u v z w : Rat} (hu : u < z) (hv : ¬ v < z)
        (l : q < u*w) (r : q < v*w) : q < z*w := by
      by_cases hw : 0 ≤ w
      · have := Rat.mul_le_mul_of_nonneg_right (show u ≤ z by grind) hw
        grind
      · have := Rat.mul_le_mul_of_nonneg_right (show z ≤ v by grind) (show 0 ≤ -w by grind)
        grind
    have t := interp ha hb h1 h3
    have u := interp ha hb h2 h4
    rw [Rat.mul_comm]
    exact interp hc hd (by rwa [Rat.mul_comm]) (by rwa [Rat.mul_comm])
  · intro h
    obtain ⟨a,ha,hh⟩ := mulNear h
    have ht := hh a (by grind) (by grind)
    rw [Rat.mul_comm] at ht
    obtain ⟨c,hc,hu⟩ := mulNear ht
    obtain ⟨d,hd,hv⟩ := mulNear (show q < y*x by rwa [Rat.mul_comm])
    let z := if c ≤ d then d else c
    have hz : z < y := by unfold z; split <;> grind
    exact ⟨a,x,z,y,ha,by grind,hz,by grind,
      by rw [Rat.mul_comm]; exact hu z (by unfold z; split <;> grind) (by grind),
      by rwa [Rat.mul_comm],
      by rw [Rat.mul_comm]; exact hv z (by unfold z; split <;> grind) (by grind),h⟩

theorem ratDiv (x y : Rat) (hy : 0 < y) : real_of_rat x / real_of_rat y = real_of_rat (x/y) := by
  have inv : real_inv (real_of_rat y) = real_of_rat (1/y) := by
    have he : real_of_rat y ≠ real_of_num 0 := mt ratInj.mp (show y ≠ 0 by grind)
    have hp : real_lt (real_of_num 0) (real_of_rat y) := ⟨0,show ¬ (0 : Rat) < 0 by grind,hy⟩
    rw [real_inv,if_neg he,if_pos hp]
    apply mkRatCut
    intro q
    change (q ≤ 0 ∨ ∃ b, ¬ b < y ∧ 0 < b ∧ q < 1/b) ↔ _
    constructor
    · intro h
      rw [Rat.lt_div_iff hy]
      by_cases hq : 0 ≤ q
      · rcases h with h | ⟨b,hb,hp,h⟩
        · have : q = 0 := by grind
          rw [this,Rat.zero_mul]; decide
        have := (Rat.lt_div_iff hp).mp h
        have := Rat.mul_le_mul_of_nonneg_left (show y ≤ b by grind) hq
        grind
      · have := Rat.mul_le_mul_of_nonneg_right (show q ≤ 0 by grind) (show 0 ≤ y by grind)
        grind
    · exact fun h => .inr ⟨y,by grind,hy,h⟩
  change real_of_rat x * real_inv (real_of_rat y) = _
  rw [inv,ratMul]
  congr 1
  grind

theorem ratPow (x : Rat) (n : Nat) : HOL.pow (real_of_rat x) n = real_of_rat (x^n) := by
  induction n with
  | zero => rw [Rat.pow_zero]; rfl
  | succ n ih =>
    change real_of_rat x * HOL.pow (real_of_rat x) n = _
    rw [ih,ratMul,Rat.pow_succ,Rat.mul_comm]


theorem posPow (n : Nat) : 0 < (2 : Rat)^n := Rat.pow_pos (by decide)

theorem ratTwo (n : Nat) : HOL.pow 2 n = real_of_rat (2^n) := ratPow 2 n

theorem ratSign (n : Nat) : HOL.pow (-1) n = real_of_rat ((-1)^n) := by
  rw [show (-1 : real) = real_of_rat (-1) from ratNeg 1,ratPow]

theorem ratNZ (n : Nat) {y : Rat} (hy : 0 < y) :
    ((-1 : Rat)^n * y) ≠ 0 := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.one_mul]; grind
  | succ n ih => rw [Rat.pow_succ]; grind

theorem posDiv {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a/b :=
  (Rat.lt_div_iff hb).mpr (by rwa [Rat.zero_mul])

theorem denormZero (s m b t : Nat) :
    HOL.pow (-1) s * (2 / HOL.pow 2 b) * (real_of_num m / HOL.pow 2 t) = 0 ↔ m = 0 := by
  rw [ratSign,ratTwo,ratTwo,show (2 : real) = real_of_rat 2 from rfl,
    ratDiv _ _ (posPow _),ratMul,real_of_num,ratDiv _ _ (posPow _),ratMul]
  change real_of_rat _ = real_of_rat 0 ↔ _
  rw [ratInj, Rat.mul_assoc]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hp : 0 < (m : Rat) := Rat.natCast_lt_natCast.mpr (Nat.pos_of_ne_zero hn)
    exact ratNZ s (Rat.mul_pos (posDiv (by decide) (posPow b)) (posDiv hp (posPow t))) h
  · rintro rfl; grind

theorem normalRat (s m e b t : Nat) :
    HOL.pow (-1) s * (HOL.pow 2 e / HOL.pow 2 b) * (1 + real_of_num m / HOL.pow 2 t) =
      real_of_rat ((-1)^s * (2^e / 2^b) * (1 + (m : Rat) / 2^t)) := by
  rw [ratSign,ratTwo,ratTwo,ratTwo,ratDiv _ _ (posPow _),ratMul,real_of_num,
    ratDiv _ _ (posPow _),show (1 : real) = real_of_rat 1 from rfl,ratAdd,ratMul]

theorem normalNZ (s m e b t : Nat) :
    HOL.pow (-1) s * (HOL.pow 2 e / HOL.pow 2 b) * (1 + real_of_num m / HOL.pow 2 t) ≠ 0 := by
  rw [normalRat,show (0 : real) = real_of_rat 0 from rfl, Ne,ratInj,Rat.mul_assoc]
  have h : 0 ≤ (m : Rat)/2^t := by
    cases m with
    | zero => grind
    | succ m =>
      have := posDiv (show 0 < ((m+1 : Nat) : Rat) from Rat.natCast_lt_natCast.mpr (Nat.succ_pos _)) (posPow t)
      grind
  exact ratNZ s (Rat.mul_pos (posDiv (posPow _) (posPow _)) (by grind))

end Aux.M6PartC
