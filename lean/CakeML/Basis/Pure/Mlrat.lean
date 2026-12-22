import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlint
import CakeML.Prelude.RatBasis
import CakeML.Prelude.BasisSizes

noncomputable section
namespace Aux.M6PartB
open HOL Classical
set_option maxHeartbeats 1000000

theorem cutEq (p : Rat → Prop) (a : Rat) (h : ∀ x, p x ↔ x < a) :
    Aux.mkReal p = real_of_rat a := by
  rw [show p = fun x => x < a from funext fun x => propext (h x)]
  unfold Aux.mkReal
  rw [dif_pos (Aux.isCut_lt a)]
  rfl

theorem cutLt (a b : Rat) : real_of_rat a < real_of_rat b ↔ a < b := by
  change (∃ q, ¬ q < a ∧ q < b) ↔ _
  exact ⟨by rintro ⟨q,h,k⟩; grind, fun h => ⟨a,by grind,h⟩⟩

theorem cutInj (a b : Rat) : real_of_rat a = real_of_rat b ↔ a = b := by
  refine ⟨fun he => ?_, fun h => congrArg _ h⟩
  have h : ∀ q, (q < a) = (q < b) := fun q => congrArg (fun x : real => x.cut q) he
  have := h a
  have := h b
  grind

theorem cutNeg (a : Rat) : -real_of_rat a = real_of_rat (-a) := by
  apply cutEq
  intro x
  change (∃ b, ¬ b < a ∧ x < -b) ↔ _
  exact ⟨by rintro ⟨b,h,h'⟩; grind, fun h => ⟨a,by grind,h⟩⟩

theorem cutAdd (a b : Rat) : real_of_rat a + real_of_rat b = real_of_rat (a+b) := by
  apply cutEq
  intro x
  change (∃ c d, c < a ∧ d < b ∧ x < c+d) ↔ _
  constructor
  · rintro ⟨c,d,hc,hd,h⟩; grind
  · intro h
    exact ⟨a-(a+b-x)/4,b-(a+b-x)/4,by grind,by grind,by grind⟩

theorem approach (a b x : Rat) (h : x < a*b) :
    ∃ c, c < a ∧ ∀ y, c ≤ y → y ≤ a → x < y*b := by
  by_cases hb : 0 < b
  · have he := (Rat.div_lt_iff hb).mpr h
    refine ⟨(x/b+a)/2,by grind,?_⟩
    intro y hy _
    apply (Rat.div_lt_iff hb).mp
    grind
  · refine ⟨a-1,by grind,?_⟩
    intro y _ hy
    have := Rat.mul_le_mul_of_nonneg_left hy (show 0 ≤ -b by grind)
    grind

theorem betweenProduct (a b c d x : Rat) (h1 : c ≤ a) (h2 : a ≤ d)
    (h3 : x < c*b) (h4 : x < d*b) : x < a*b := by
  by_cases hb : 0 ≤ b
  · have := Rat.mul_le_mul_of_nonneg_left h1 hb
    grind
  · have := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ -b by grind)
    grind

theorem cutMul (a b : Rat) : real_of_rat a * real_of_rat b = real_of_rat (a*b) := by
  apply cutEq
  intro x
  change (∃ c d e f, c < a ∧ ¬ d < a ∧ e < b ∧ ¬ f < b ∧
    x < c*e ∧ x < c*f ∧ x < d*e ∧ x < d*f) ↔ _
  constructor
  · rintro ⟨c,d,e,f,hc,hd,he,hf,h1,h2,h3,h4⟩
    have h5 := betweenProduct a e c d x (by grind) (by grind) h1 h3
    have h6 := betweenProduct a f c d x (by grind) (by grind) h2 h4
    rw [Rat.mul_comm]
    exact betweenProduct b a e f x (by grind) (by grind) (by rwa [Rat.mul_comm]) (by rwa [Rat.mul_comm])
  · intro h
    obtain ⟨c,hc,pc⟩ := approach a b x h
    have hcb := pc c (by grind) (by grind)
    obtain ⟨e,he,pe⟩ := approach b c x (by rwa [Rat.mul_comm])
    obtain ⟨f,hf,pf⟩ := approach b a x (by rwa [Rat.mul_comm])
    let y := if e < f then f else e
    have hy : y < b ∧ e ≤ y ∧ f ≤ y := by unfold y; split <;> grind
    exact ⟨c,a,y,b,hc,by grind,hy.1,by grind,
      by rw [Rat.mul_comm]; exact pe y hy.2.1 (by grind),hcb,
      by rw [Rat.mul_comm]; exact pf y hy.2.2 (by grind),h⟩

theorem cutRecipPos (a : Rat) (ha : 0 < a) :
    Aux.mkReal (fun q => q ≤ 0 ∨ ∃ b, ¬ (real_of_rat a).cut b ∧ 0 < b ∧ q < 1 / b)
    = real_of_rat (1/a) := by
  apply cutEq
  intro q
  change (q ≤ 0 ∨ ∃ b, ¬ b < a ∧ 0 < b ∧ q < 1 / b) ↔ _
  constructor
  · intro h
    apply (Rat.lt_div_iff ha).mpr
    rcases h with h|⟨b,hb,hp,ht⟩
    · have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ a by grind)
      grind
    · have := (Rat.lt_div_iff hp).mp ht
      by_cases hq : 0 ≤ q
      · have := Rat.mul_le_mul_of_nonneg_left (show a ≤ b by grind) hq
        grind
      · have := Rat.mul_le_mul_of_nonneg_left (show q ≤ 0 by grind) (show 0 ≤ a by grind)
        grind
  · exact fun h => Or.inr ⟨a,by grind,ha,h⟩

theorem cutInv (a : Rat) : real_inv (real_of_rat a) = real_of_rat (1/a) := by
  unfold real_inv
  change (if real_of_rat a = real_of_rat 0 then real_of_rat 0 else
    if real_of_rat 0 < real_of_rat a then _ else _) = _
  rw [cutInj,cutLt]
  split
  · subst a; congr 1; grind
  · split
    · apply cutRecipPos; assumption
    · change -(Aux.mkReal (fun q => q ≤ 0 ∨ ∃ b, ¬ (-real_of_rat a).cut b ∧ 0 < b ∧ q < 1/b)) = _
      rw [cutNeg, cutRecipPos _ (by grind), cutNeg]
      congr 1
      grind

theorem cutDiv (a b : Rat) : real_of_rat a / real_of_rat b = real_of_rat (a/b) := by
  change real_of_rat a * real_inv (real_of_rat b) = _
  rw [cutInv, cutMul, Rat.div_def, Rat.div_def, Rat.one_mul]

theorem castDen (n : Int) (d : Nat) (hd : d ≠ 0) :
    rat_div (rat_of_int n) (rat_of_num d) = Rat.divInt n d := by
  have hn : rat_of_num d ≠ 0 := fun h => hd ((Rat.natCast_inj (b := 0)).mp h)
  rw [rat_div,rat_minv,if_neg hn,Rat.divInt_eq_div,Rat.intCast_natCast]
  unfold rat_of_num rat_of_int
  rw [Rat.div_def,Rat.one_mul,Rat.div_def]

theorem numAbs (n : Int) : Num (ABS n) = n.natAbs := by
  have h : ABS n = (n.natAbs : Int) := by unfold ABS; split <;> omega
  have hp : (0 : Int) ≤ ABS n := by omega
  have h' := Classical.epsilon_spec
    (p := fun a : Nat => if (0 : Int) ≤ ABS n then ABS n = (a : Int) else ABS n = -(a : Int))
    ⟨n.natAbs, by simp only [if_pos hp]; exact h⟩
  simp only [if_pos hp] at h'
  have h'' : ABS n = (Num (ABS n) : Int) := by unfold Num; simp only [if_pos hp]; exact h'
  omega

theorem castRed (n : Int) (d : Nat) (hc : gcd (Num (ABS n)) d = 1) (hd : d ≠ 0) :
    RATN (rat_div (rat_of_int n) (rat_of_num d)) = n ∧
    RATD (rat_div (rat_of_int n) (rat_of_num d)) = d := by
  rw [numAbs] at hc
  rw [castDen n d hd, ← Rat.mk_eq_divInt (nz := hd) (c := hc)]
  exact ⟨rfl,rfl⟩

theorem embed (r : Rat) :
    real_of_int r.num / real_of_num r.den = real_of_rat r := by
  unfold real_of_int rat_of_int real_of_num
  rw [cutDiv, ← Rat.intCast_natCast, ← Rat.divInt_eq_div, Rat.num_divInt_den]

theorem chooseRat (r : Rat) :
    (Classical.epsilon fun p : Int × Nat =>
      real_of_rat r = real_of_int p.1 / real_of_num p.2 ∧
      Nat.Coprime p.1.natAbs p.2 ∧ p.2 ≠ 0) = (r.num,r.den) := by
  let P := fun p : Int × Nat =>
    real_of_rat r = real_of_int p.1 / real_of_num p.2 ∧
    Nat.Coprime p.1.natAbs p.2 ∧ p.2 ≠ 0
  have hex : ∃ p, P p := ⟨(r.num,r.den),(embed r).symm,r.reduced,r.den_nz⟩
  have hp := Classical.epsilon_spec hex
  change Classical.epsilon P = _
  generalize Classical.epsilon P = p at *
  obtain ⟨n,d⟩ := p
  change real_of_rat r = real_of_int n / real_of_num d ∧ Nat.Coprime n.natAbs d ∧ d ≠ 0 at hp
  obtain ⟨h,hc,hd⟩ := hp
  unfold real_of_int real_of_num rat_of_int at h
  rw [cutDiv,cutInj,← Rat.intCast_natCast,← Rat.divInt_eq_div,
    ← Rat.mk_eq_divInt (nz := hd) (c := hc)] at h
  rw [h]

theorem normRat (n : Int) (d : Nat) (hd : d ≠ 0) :
    Rat.divInt n d = Rat.normalize n d hd := by
  rw [Rat.divInt_ofNat]
  simp [mkRat,hd]

theorem byCuts {x y : real} (h : ∀ q, x.cut q ↔ y.cut q) : x = y := by
  cases x; cases y
  congr 1
  exact funext fun q => propext (h q)

theorem sepCut {x : real} {a b : Rat} (ha : x.cut a) (hb : ¬x.cut b) : a < b := by
  by_cases h : a < b
  · exact h
  obtain ⟨p,hp,hq⟩ := x.isCut.2.2.2 _ ha
  exact False.elim (hb (x.isCut.2.2.1 _ _ hp (by grind)))

theorem negIff (x : real) (q : Rat) : (-x).cut q ↔ ∃ b, ¬x.cut b ∧ q < -b := by
  have h : Aux.IsCut (fun p => ∃ b, ¬x.cut b ∧ p < -b) := by
    obtain ⟨a,ha⟩ := x.isCut.1
    obtain ⟨b,hb⟩ := x.isCut.2.1
    refine ⟨⟨-b-1,b,hb,by grind⟩,⟨-a,?_⟩,?_,?_⟩
    · rintro ⟨c,hc,h⟩; have := sepCut ha hc; grind
    · rintro p q ⟨d,hd,h⟩ hp; exact ⟨d,hd,by grind⟩
    · rintro p ⟨d,hd,h⟩; exact ⟨(p-d)/2,⟨d,hd,by grind⟩,by grind⟩
  change (real_neg x).cut q ↔ _
  rw [real_neg,Aux.mkReal,dif_pos h]

theorem negOutside {x : real} {a : Rat} (ha : x.cut a) : ¬(-x).cut (-a) := by
  rw [negIff]
  rintro ⟨b,hb,h⟩
  have := sepCut ha hb
  grind

theorem negTwice (x : real) : - -x = x := by
  apply byCuts
  intro q
  rw [negIff]
  constructor
  · rintro ⟨a,ha,h⟩
    exact Classical.byContradiction fun hn => ha ((negIff x a).mpr ⟨q,hn,by grind⟩)
  · intro h
    obtain ⟨p,hp,hq⟩ := x.isCut.2.2.2 _ h
    exact ⟨-p,negOutside hp,by grind⟩

theorem posCase {x : real} (hx : x ≠ 0) : x.cut 0 ∨ (-x).cut 0 := by
  apply Classical.byContradiction
  intro hn
  apply hx
  apply byCuts
  intro q
  change x.cut q ↔ q < 0
  constructor
  · intro h; exact sepCut h (fun h0 => hn (.inl h0))
  · intro h
    exact Classical.byContradiction fun hb => hn (.inr ((negIff _ _).mpr ⟨q,hb,by grind⟩))

theorem positiveInv {x : real} (hx : x.cut 0) (q : Rat) :
    (real_inv x).cut q ↔ ∃ b, ¬x.cut b ∧ q < 1/b := by
  let P := fun q : Rat => q ≤ 0 ∨ ∃ b, ¬x.cut b ∧ 0 < b ∧ q < 1/b
  have eq (q : Rat) : P q ↔ ∃ b, ¬x.cut b ∧ q < 1/b := by
    constructor
    · rintro (hq|⟨b,hb,_,h⟩)
      · obtain ⟨b,hb⟩ := x.isCut.2.1
        have := Rat.inv_pos.mpr (sepCut hx hb)
        exact ⟨b,hb,by rw [Rat.div_def,Rat.one_mul]; grind⟩
      · exact ⟨b,hb,h⟩
    · rintro ⟨b,hb,h⟩; exact Or.inr ⟨b,hb,sepCut hx hb,h⟩
  have hc : Aux.IsCut P := by
    obtain ⟨a,ha,hp⟩ := x.isCut.2.2.2 _ hx
    refine ⟨⟨0,Or.inl (by grind)⟩,⟨1/a,?_⟩,?_,?_⟩
    · rw [eq]
      rintro ⟨b,hb,h⟩
      have := (Rat.div_lt_iff hp).mp h
      have h' := Rat.mul_lt_mul_of_pos_left (sepCut ha hb) (Rat.inv_pos.mpr (sepCut hx hb))
      rw [Rat.inv_mul_cancel _ (by have := sepCut hx hb; grind)] at h'
      rw [Rat.div_def,Rat.one_mul] at this
      grind
    · intro p q h hp
      obtain ⟨b,hb,h⟩ := (eq _).mp h
      exact (eq _).mpr ⟨b,hb,by grind⟩
    · intro p h
      obtain ⟨b,hb,h⟩ := (eq _).mp h
      exact ⟨(p+1/b)/2,(eq _).mpr ⟨b,hb,by grind⟩,by grind⟩
  have nz : x ≠ real_of_num 0 := by rintro rfl; change (0 : Rat) < 0 at hx; grind
  have pos : real_lt (real_of_num 0) x := ⟨0,by change ¬ (0 : Rat) < 0; grind,hx⟩
  rw [real_inv,if_neg nz,if_pos pos,Aux.mkReal,dif_pos hc]
  exact eq q

theorem invCutPos {x : real} (hx : x.cut 0) : (real_inv x).cut 0 := by
  obtain ⟨b,hb⟩ := x.isCut.2.1
  exact (positiveInv hx _).mpr ⟨b,hb,by rw [Rat.div_def,Rat.one_mul]; exact Rat.inv_pos.mpr (sepCut hx hb)⟩

theorem invOfNeg {x : real} (hx : x.cut 0) : real_inv (-x) = -real_inv x := by
  have nz {y : real} (h : y.cut 0) : y ≠ real_of_num 0 := by rintro rfl; change (0 : Rat) < 0 at h; grind
  have n : -x ≠ real_of_num 0 := by
    intro h
    have hh := congrArg Neg.neg h
    rw [negTwice,real_of_num,cutNeg] at hh
    exact nz hx (by simpa [real_of_num] using hh)
  have notpos : ¬ real_lt (real_of_num 0) (-x) := by
    rintro ⟨q,hq,h⟩
    change ¬q < 0 at hq
    have := sepCut h (negOutside hx)
    grind
  have pos : real_lt (real_of_num 0) x := ⟨0,by change ¬ (0 : Rat) < 0; grind,hx⟩
  unfold real_inv
  rw [if_neg n,if_neg notpos,if_neg (nz hx),if_pos pos]
  change -(Aux.mkReal (fun q => q ≤ 0 ∨ ∃ b, ¬(- -x).cut b ∧ 0 < b ∧ q < 1/b)) = _
  rw [negTwice]

def boxCut (x y : real) (q : Rat) :=
  ∃ a b c d, x.cut a ∧ ¬x.cut b ∧ y.cut c ∧ ¬y.cut d ∧
    q < a*c ∧ q < a*d ∧ q < b*c ∧ q < b*d

theorem boxBound {x y : real} {a b c d q : Rat} (ha : x.cut a) (hb : ¬x.cut b)
    (hc : y.cut c) (hd : ¬y.cut d) (h : boxCut x y q) :
    ∃ u v, a ≤ u ∧ u ≤ b ∧ c ≤ v ∧ v ≤ d ∧ q < u*v := by
  obtain ⟨l,r,i,j,hl,hr,hi,hj,h1,h2,h3,h4⟩ := h
  let u := if a < l then l else a
  let v := if c < i then i else c
  have hu : a ≤ u ∧ u ≤ b ∧ l ≤ u ∧ u ≤ r := by
    have := sepCut ha hb
    have := sepCut ha hr
    have := sepCut hl hb
    have := sepCut hl hr
    unfold u; split <;> grind
  have hv : c ≤ v ∧ v ≤ d ∧ i ≤ v ∧ v ≤ j := by
    have := sepCut hc hd
    have := sepCut hc hj
    have := sepCut hi hd
    have := sepCut hi hj
    unfold v; split <;> grind
  refine ⟨u,v,hu.1,hu.2.1,hv.1,hv.2.1,?_⟩
  rw [Rat.mul_comm]
  apply betweenProduct v u i j q hv.2.2.1 hv.2.2.2
  · rw [Rat.mul_comm]; exact betweenProduct _ _ _ _ _ hu.2.2.1 hu.2.2.2 h1 h3
  · rw [Rat.mul_comm]; exact betweenProduct _ _ _ _ _ hu.2.2.1 hu.2.2.2 h2 h4

theorem boxIff (x y : real) (q : Rat) : (x*y).cut q ↔ boxCut x y q := by
  have cut : Aux.IsCut (boxCut x y) := by
    obtain ⟨a,ha⟩ := x.isCut.1
    obtain ⟨b,hb⟩ := x.isCut.2.1
    obtain ⟨c,hc⟩ := y.isCut.1
    obtain ⟨d,hd⟩ := y.isCut.2.1
    refine ⟨?_,?_,?_,?_⟩
    · refine ⟨min (min (a*c) (a*d)) (min (b*c) (b*d)) - 1,a,b,c,d,ha,hb,hc,hd,?_⟩
      grind
    · refine ⟨max (max (a*c) (a*d)) (max (b*c) (b*d)) + 1,?_⟩
      intro h
      obtain ⟨u,v,h1,h2,h3,h4,h5⟩ := boxBound ha hb hc hd h
      have hu (z : Rat) : u*z ≤ max (a*z) (b*z) := by
        by_cases hz : 0 ≤ z
        · have := Rat.mul_le_mul_of_nonneg_left h2 hz; grind
        · have := Rat.mul_le_mul_of_nonneg_left h1 (show 0 ≤ -z by grind); grind
      have := hu c
      have := hu d
      by_cases hz : 0 ≤ u
      · have := Rat.mul_le_mul_of_nonneg_left h4 hz; grind
      · have := Rat.mul_le_mul_of_nonneg_left h3 (show 0 ≤ -u by grind); grind
    · rintro p q ⟨l,r,i,j,hl,hr,hi,hj,h⟩ hp
      exact ⟨l,r,i,j,hl,hr,hi,hj,by grind⟩
    · rintro q ⟨l,r,i,j,hl,hr,hi,hj,h⟩
      refine ⟨(q + min (min (l*i) (l*j)) (min (r*i) (r*j)))/2,⟨l,r,i,j,hl,hr,hi,hj,?_⟩,?_⟩ <;> grind
  change (Aux.mkReal (boxCut x y)).cut q ↔ _
  rw [Aux.mkReal,dif_pos cut]

theorem realComm (x y : real) : x*y = y*x := by
  apply byCuts
  intro q
  rw [boxIff,boxIff]
  constructor <;> rintro ⟨a,b,c,d,ha,hb,hc,hd,h⟩ <;>
    exact ⟨c,d,a,b,hc,hd,ha,hb,by grind⟩

theorem lowerMul {x y : real} (hx : x.cut 0) (hy : y.cut 0) (q : Rat) :
    (x*y).cut q ↔ ∃ a c, x.cut a ∧ y.cut c ∧ 0 < a ∧ 0 < c ∧ q < a*c := by
  rw [boxIff]
  constructor
  · rintro ⟨l,b,i,d,hl,hb,hi,hd,h⟩
    obtain ⟨a,ha,hp⟩ := x.isCut.2.2.2 _ hx
    obtain ⟨c,hc,hr⟩ := y.isCut.2.2.2 _ hy
    let u := if l < a then a else l
    let v := if i < c then c else i
    have hu : x.cut u ∧ l ≤ u ∧ 0 < u := by unfold u; split <;> grind
    have hv : y.cut v ∧ i ≤ v ∧ 0 < v := by unfold v; split <;> grind
    have hu' := sepCut hu.1 hb
    have hv' := sepCut hv.1 hd
    refine ⟨u,v,hu.1,hv.1,hu.2.2,hv.2.2,?_⟩
    rw [Rat.mul_comm]
    apply betweenProduct v u i d q hv.2.1 (by grind)
    · rw [Rat.mul_comm]; exact betweenProduct _ _ _ _ _ hu.2.1 (by exact Rat.le_of_lt hu') h.1 h.2.2.1
    · rw [Rat.mul_comm]; exact betweenProduct _ _ _ _ _ hu.2.1 (by exact Rat.le_of_lt hu') h.2.1 h.2.2.2
  · rintro ⟨a,c,ha,hc,pa,pc,h⟩
    obtain ⟨b,hb⟩ := x.isCut.2.1
    obtain ⟨d,hd⟩ := y.isCut.2.1
    have := Rat.mul_lt_mul_of_pos_left (sepCut hc hd) pa
    have := Rat.mul_lt_mul_of_pos_right (sepCut ha hb) pc
    have := Rat.mul_lt_mul_of_pos_right (sepCut ha hb) (sepCut hy hd)
    exact ⟨a,b,c,d,ha,hb,hc,hd,h,by grind⟩

theorem productPos {x y : real} (hx : x.cut 0) (hy : y.cut 0) : (x*y).cut 0 := by
  obtain ⟨a,ha,pa⟩ := x.isCut.2.2.2 _ hx
  obtain ⟨c,hc,pc⟩ := y.isCut.2.2.2 _ hy
  exact (lowerMul hx hy _).mpr ⟨a,c,ha,hc,pa,pc,Rat.mul_pos pa pc⟩

theorem upperMul {x y : real} (hx : x.cut 0) (hy : y.cut 0)
    {b d : Rat} (hb : ¬x.cut b) (hd : ¬y.cut d) : ¬(x*y).cut (b*d) := by
  rw [lowerMul hx hy]
  rintro ⟨a,c,ha,hc,pa,pc,h⟩
  have := Rat.mul_lt_mul_of_pos_left (sepCut hc hd) pa
  have := Rat.mul_lt_mul_of_pos_right (sepCut ha hb) (sepCut hy hd)
  grind

theorem bracket {x : real} {a ε : Rat} (ha : x.cut a) (hp : 0 < ε) :
    ∃ b, a ≤ b ∧ x.cut b ∧ ¬x.cut (b+ε) := by
  obtain ⟨d,hd⟩ := x.isCut.2.1
  have big : ∃ n : Nat, ¬ x.cut (a+n*ε) := by
    let q := (d-a)/ε
    have h : q < ((q.floor+1).toNat : Rat) := by
      have := Rat.lt_floor_add_one q
      have h1 : q.floor+1 ≤ (q.floor+1).toNat := by omega
      have h2 := Rat.intCast_le_intCast.mpr h1
      rw [Rat.intCast_natCast] at h2
      grind
    have := (Rat.div_lt_iff hp).mp h
    exact ⟨(q.floor+1).toNat,fun he => by have := sepCut he hd; grind⟩
  obtain ⟨n,hn⟩ := big
  induction n with
  | zero => simp [Rat.add_zero,ha] at hn
  | succ n ih =>
    by_cases h : x.cut (a+n*ε)
    · have pn : 0 ≤ (n : Rat) := by grind
      have := Rat.mul_le_mul_of_nonneg_left pn (show 0 ≤ ε by grind)
      exact ⟨a+n*ε,by grind,h,by grind⟩
    · exact ih h

theorem upperNear {x y : real} (hx : x.cut 0) (hy : y.cut 0)
    {q r : Rat} (hq : ¬(x*y).cut q) (hr : q < r) :
    ∃ b d, ¬x.cut b ∧ ¬y.cut d ∧ b*d < r := by
  have pq := sepCut (productPos hx hy) hq
  obtain ⟨a,ha,pa⟩ := x.isCut.2.2.2 _ hx
  let ε := ((r-q)*a/2)/q
  have hp : 0 < ε := (Rat.lt_div_iff pq).mpr (by
    have := Rat.mul_pos (show 0 < r-q by grind) pa; grind)
  obtain ⟨b,ab,hb,hb'⟩ := bracket ha hp
  have pb : 0 < b := by grind
  have pd : 0 < q/b := (Rat.lt_div_iff pb).mpr (by grind)
  refine ⟨b+ε,q/b,hb',?_,?_⟩
  · intro hd
    obtain ⟨c,hc,hcp⟩ := y.isCut.2.2.2 _ hd
    have := (Rat.div_lt_iff pb).mp hcp
    exact hq ((lowerMul hx hy _).mpr ⟨b,c,hb,hc,pb,by grind,by grind⟩)
  · rw [Rat.mul_comm,Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹, ← Rat.mul_assoc, ← Rat.div_def]
    apply (Rat.div_lt_iff pb).mpr
    have eq : ε*q = (r-q)*a/2 := by
        unfold ε; rw [Rat.div_def,Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind),Rat.mul_one]
    have le := Rat.mul_le_mul_of_nonneg_left ab (show 0 ≤ r-q by grind)
    have ne := Rat.mul_lt_mul_of_pos_left hr pb
    grind

theorem downProd {x y : real} (hx : x.cut 0) (hy : y.cut 0) {a c q : Rat}
    (ha : ∀ u, u < a → x.cut u) (hc : ∀ u, u < c → y.cut u)
    (_pa : 0 < a) (pc : 0 < c) (h : q < a*c) : (x*y).cut q := by
  by_cases hq : q < 0
  · exact (x*y).isCut.2.2.1 _ _ (productPos hx hy) hq
  have mid := (Rat.div_lt_iff pc).mpr h
  let u := (q/c + a)/2
  have hu : q/c < u ∧ u < a := by unfold u; grind
  have pu : 0 < u := by
    have h0 : ¬ q/c < 0 := fun e => by have := (Rat.div_lt_iff pc).mp e; grind
    grind
  have m : q/u < c := (Rat.div_lt_iff pu).mpr (by have := (Rat.div_lt_iff pc).mp hu.1; grind)
  let v := (q/u + c)/2
  have hv : q/u < v ∧ v < c := by unfold v; grind
  have pv : 0 < v := by
    have h0 : ¬ q/u < 0 := fun e => by have := (Rat.div_lt_iff pu).mp e; grind
    grind
  exact (lowerMul hx hy _).mpr ⟨u,v,ha _ hu.2,hc _ hv.2,pu,pv,by
    have := (Rat.div_lt_iff pu).mp hv.1; grind⟩

theorem negBoth {x y : real} (hx : x.cut 0) (hy : y.cut 0) : (-x)*(-y) = x*y := by
  apply byCuts
  intro q
  rw [boxIff]
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,h⟩
    by_cases hp : q < 0
    · exact (x*y).isCut.2.2.1 _ _ (productPos hx hy) hp
    obtain ⟨k,hk,hak⟩ := (negIff _ _).mp ha
    obtain ⟨l,hl,hcl⟩ := (negIff _ _).mp hc
    have := sepCut hx hk
    have := sepCut hy hl
    have pb : b < 0 := by
      by_cases e : b < 0
      · exact e
      have := Rat.mul_le_mul_of_nonneg_left (show c ≤ 0 by grind) (show 0 ≤ b by grind)
      grind
    have pd : d < 0 := by
      by_cases e : d < 0
      · exact e
      have := Rat.mul_le_mul_of_nonneg_left (show a ≤ 0 by grind) (show 0 ≤ d by grind)
      grind
    apply downProd hx hy (a := -b) (c := -d) _ _ (by grind) (by grind) (by grind)
    · intro u hu; exact Classical.byContradiction fun hn => hb ((negIff _ _).mpr ⟨u,hn,by grind⟩)
    · intro u hu; exact Classical.byContradiction fun hn => hd ((negIff _ _).mpr ⟨u,hn,by grind⟩)
  · intro h
    obtain ⟨a,c,ha,hc,pa,pc,hq⟩ := (lowerMul hx hy _).mp h
    obtain ⟨b,hb⟩ := (-x).isCut.1
    obtain ⟨d,hd⟩ := (-y).isCut.1
    have ba := sepCut hb (negOutside ha)
    have dc := sepCut hd (negOutside hc)
    have := Rat.mul_lt_mul_of_pos_left dc pa
    have := Rat.mul_lt_mul_of_pos_right ba pc
    have := Rat.mul_lt_mul_of_pos_right ba (show 0 < -d by grind)
    exact ⟨b,-a,d,-c,hb,negOutside ha,hd,negOutside hc,by grind⟩

theorem negLeft {x y : real} (hx : x.cut 0) (hy : y.cut 0) : (-x)*y = -(x*y) := by
  apply byCuts
  intro q
  rw [boxIff,negIff]
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,h⟩
    obtain ⟨z,hz,ha⟩ := (negIff _ _).mp ha
    have := Rat.mul_lt_mul_of_pos_right ha (sepCut hy hd)
    exact ⟨z*d,upperMul hx hy hz hd,by grind⟩
  · rintro ⟨r,hr,hq⟩
    obtain ⟨b,d,hb,hd,h⟩ := upperNear hx hy hr (show r < -q by grind)
    have pd := sepCut hy hd
    have pb := sepCut hx hb
    have m : q/d < -b := (Rat.div_lt_iff pd).mpr (by grind)
    let a := (q/d - b)/2
    have ha : q/d < a ∧ a < -b := by unfold a; grind
    have := (Rat.div_lt_iff pd).mp ha.1
    have := Rat.mul_lt_mul_of_pos_right (show a < 0 by grind) pd
    have hn : ¬(-x).cut 0 := negOutside hx
    exact ⟨a,0,0,d,(negIff _ _).mpr ⟨b,hb,ha.2⟩,hn,hy,hd,by grind⟩

theorem recipPos {a : Rat} (h : 0 < a) : 0 < 1/a := by
  rw [Rat.div_def,Rat.one_mul]
  exact Rat.inv_pos.mpr h

theorem recipTwice (a : Rat) : 1/(1/a) = a := by
  rw [Rat.div_def,Rat.div_def,Rat.one_mul,Rat.one_mul,Rat.inv_inv]

theorem recipLt {a b : Rat} (ha : 0 < a) (hb : 0 < b) : a < 1/b ↔ b < 1/a := by
  rw [Rat.lt_div_iff hb,Rat.lt_div_iff ha,Rat.mul_comm]

theorem twiceInv {x : real} (hx : x.cut 0) : real_inv (real_inv x) = x := by
  apply byCuts
  intro q
  rw [positiveInv (invCutPos hx)]
  constructor
  · rintro ⟨b,hb,h⟩
    by_cases hq : 0 < q
    · exact Classical.byContradiction fun hn =>
        hb ((positiveInv hx _).mpr ⟨q,hn,(recipLt hq (sepCut (invCutPos hx) hb)).mp h⟩)
    · obtain ⟨p,hp,h'⟩ := x.isCut.2.2.2 _ hx
      exact x.isCut.2.2.1 _ _ hp (by grind)
  · intro h
    obtain ⟨p,hp,hq⟩ := x.isCut.2.2.2 _ h
    obtain ⟨a,ha,pa⟩ := x.isCut.2.2.2 _ hx
    let v := if a < p then p else a
    have hv : x.cut v ∧ q < v ∧ 0 < v := by unfold v; split <;> grind
    refine ⟨1/v,?_,by rw [recipTwice]; exact hv.2.1⟩
    rw [positiveInv hx]
    rintro ⟨d,hd,hlt⟩
    have := (recipLt (recipPos hv.2.2) (sepCut hx hd)).mp hlt
    rw [recipTwice] at this
    have := sepCut hv.1 hd
    grind

theorem invProd {x y : real} (hx : x.cut 0) (hy : y.cut 0) :
    real_inv (x*y) = real_inv x * real_inv y := by
  apply byCuts
  intro q
  have px := invCutPos hx
  have py := invCutPos hy
  rw [positiveInv (productPos hx hy)]
  constructor
  · rintro ⟨r,hr,h⟩
    by_cases hp : 0 < q
    · have := (recipLt hp (sepCut (productPos hx hy) hr)).mp h
      obtain ⟨b,d,hb,hd,lt⟩ := upperNear hx hy hr this
      have hq := (recipLt hp (Rat.mul_pos (sepCut hx hb) (sepCut hy hd))).mpr lt
      rw [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev,Rat.mul_comm] at hq
      apply downProd px py _ _ (Rat.inv_pos.mpr (sepCut hx hb)) (Rat.inv_pos.mpr (sepCut hy hd)) hq
      · intro u hu; exact (positiveInv hx _).mpr ⟨b,hb,by rw [Rat.div_def,Rat.one_mul]; exact hu⟩
      · intro u hu; exact (positiveInv hy _).mpr ⟨d,hd,by rw [Rat.div_def,Rat.one_mul]; exact hu⟩
    · obtain ⟨u,hu,pu⟩ := (real_inv x * real_inv y).isCut.2.2.2 _ (productPos px py)
      exact (real_inv x * real_inv y).isCut.2.2.1 _ _ hu (by grind)
  · intro h
    obtain ⟨a,c,ha,hc,pa,pc,hq⟩ := (lowerMul px py q).mp h
    obtain ⟨b,hb,ab⟩ := (positiveInv hx _).mp ha
    obtain ⟨d,hd,cd⟩ := (positiveInv hy _).mp hc
    refine ⟨b*d,upperMul hx hy hb hd,?_⟩
    have := Rat.mul_lt_mul_of_pos_left cd pa
    have := Rat.mul_lt_mul_of_pos_right ab (recipPos (sepCut hy hd))
    rw [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
    grind

theorem posInvDiv {x y : real} (hx : x.cut 0) (hy : y.cut 0) :
    real_inv (x * real_inv y) = y * real_inv x := by
  rw [invProd hx (invCutPos hy),twiceInv hy,realComm]

theorem mixedInvDiv {x y : real} (hx : x.cut 0) (hy : y.cut 0) :
    real_inv ((-x) * real_inv y) = y * real_inv (-x) := by
  rw [negLeft hx (invCutPos hy),invOfNeg (productPos hx (invCutPos hy)),posInvDiv hx hy,
    invOfNeg hx,realComm y (-real_inv x),negLeft (invCutPos hx) hy,realComm y]

theorem invDivReal (x y : real) : x ≠ 0 ∧ y ≠ 0 → real_inv (x / y) = y / x := by
  rintro ⟨nx,ny⟩
  change real_inv (x * real_inv y) = y * real_inv x
  rcases posCase nx with hx|hx <;> rcases posCase ny with hy|hy
  · exact posInvDiv hx hy
  · have aux {a b : real} (ha : a.cut 0) (hb : b.cut 0) :
        real_inv (a * real_inv (-b)) = (-b) * real_inv a := by
      rw [invOfNeg hb,realComm a,negLeft (invCutPos hb) ha,
        invOfNeg (productPos (invCutPos hb) ha),realComm (real_inv b),posInvDiv ha hb,negLeft hb (invCutPos ha)]
    simpa only [negTwice] using aux hx hy
  · simpa only [negTwice] using mixedInvDiv hx hy
  · have h := posInvDiv hx hy
    have aux {a b : real} (ha : a.cut 0) (hb : b.cut 0) :
        (-a)*real_inv (-b) = a * real_inv b := by rw [invOfNeg hb,negBoth ha (invCutPos hb)]
    rw [← aux hx hy,← aux hy hx,negTwice,negTwice] at h
    exact h

end Aux.M6PartB

open Classical
namespace mlrat
open HOL mlstring
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Datatype: rational = RatPair int num -/
inductive rational where
  | RatPair : Int → Nat → rational
  deriving Nonempty
export rational (RatPair)
/- HOL4: ∀n. rational_of_num n = RatPair (&n) 1 -/
def rational_of_num (n : Nat) := RatPair n 1
/- HOL4: ∀n. rational_of_int n = RatPair n 1 -/
def rational_of_int (n : Int) := RatPair n 1
/- HOL4: ∀r. real_of_rat r = real_of_int (RATN r) / &RATD r -/
def real_of_rat (r : rat) := real_of_int (RATN r) / real_of_num (RATD r)
/- HOL4: ∀i n. toString (RatPair i n) = if n = 1 then toString i else concat [toString i; «/»; toString (&n)] -/
def toString : rational → mlstring
  | .RatPair i n => if n = 1 then mlint.toString i else concat [mlint.toString i,mlit "/",mlint.toString n]
/- HOL4: ∀r. real_to_rational r =
      (let (n,d) = @x. ∃n d. x = (n,d) ∧ r = real_of_int n / &d ∧ coprime (Num (ABS n)) d ∧ d ≠ 0 in RatPair n d) -/
def real_to_rational (r : real) :=
  let x := Classical.epsilon fun p : Int × Nat => r = real_of_int p.1 / real_of_num p.2 ∧ Nat.Coprime p.1.natAbs p.2 ∧ p.2 ≠ 0
  RatPair x.1 x.2
/- HOL4: ∀r. real_to_str r = toString (real_to_rational r) -/
def real_to_str (r : real) := mlrat.toString (real_to_rational r)
/- HOL4: ∀a0 a1. rational_size (RatPair a0 a1) = 1 + a1 -/
def rational_size : rational → Nat
  | .RatPair _ d => 1+d
/- HOL4: ∀a0 a1 f. rational_CASE (RatPair a0 a1) f = f a0 a1 -/
def rational_CASE {ρ : Type} (z : rational) (h0 : (Int) → (Nat) → ρ) : ρ :=
  match z with
  | .RatPair x0 x1 => h0 x0 x1
/- HOL4: (∀a. rational_ABS (rational_REP a) = a) ∧ ∀r. (λx. T) r ⇔ rational_REP (rational_ABS r) = r -/
private structure rationalBij where
  abs : ((Int) × (Nat)) → rational
  rep : rational → ((Int) × (Nat))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def rationalFrom : ((Int) × (Nat)) → rational
  | (x0,x1) => .RatPair x0 x1
private def rationalTo : rational → ((Int) × (Nat))
  | .RatPair x0 x1 => (x0,x1)
private def rationalChoice : rationalBij  :=
  Classical.choice ⟨⟨rationalFrom, rationalTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. rational_ABS (rational_REP a) = a) ∧ ∀r. (λx. T) r ⇔ rational_REP (rational_ABS r) = r -/
def rational_ABS := (rationalChoice ).abs
/- HOL4: (∀a. rational_ABS (rational_REP a) = a) ∧ ∀r. (λx. T) r ⇔ rational_REP (rational_ABS r) = r -/
def rational_REP := (rationalChoice ).rep
/- HOL4: rational_CONS = rational_ABS -/
/- HOL4: rational_CONS = rational_ABS -/
def rational_CONS := (rationalChoice ).abs

/- HOL4: real_of_rat (&x) = &x -/
theorem real_of_rat_int (x : Nat) : real_of_rat (rat_of_num x) = real_of_num x := by
  exact Aux.M6PartB.embed _

/- HOL4: ∀r1 r2. real_of_rat r1 ≤ real_of_rat r2 ⇔ r1 ≤ r2 -/
theorem real_of_rat_le : ∀ r1 r2, real_of_rat r1 ≤ real_of_rat r2 ↔ r1 ≤ r2 := by
  intro a b
  change (¬ real_of_rat b < real_of_rat a) ↔ _
  simp only [real_of_rat, RATN, RATD, Aux.M6PartB.embed, Aux.M6PartB.cutLt]
  grind

/- HOL4: ∀r1 r2. real_of_rat r1 = real_of_rat r2 ⇔ r1 = r2 -/
theorem real_of_rat_eq : ∀ r1 r2, real_of_rat r1 = real_of_rat r2 ↔ r1 = r2 := by
  intro a b
  simp only [real_of_rat, RATN, RATD, Aux.M6PartB.embed, Aux.M6PartB.cutInj]

/- HOL4: ∀r1 r2. real_of_rat r1 < real_of_rat r2 ⇔ r1 < r2 -/
theorem real_of_rat_lt : ∀ r1 r2, real_of_rat r1 < real_of_rat r2 ↔ r1 < r2 := by
  intro a b
  simp only [real_of_rat, RATN, RATD, Aux.M6PartB.embed, Aux.M6PartB.cutLt]

/- HOL4: ∀r1 r2. real_of_rat (r1 + r2) = real_of_rat r1 + real_of_rat r2 -/
theorem real_of_rat_add : ∀ r1 r2 : rat, real_of_rat (r1 + r2) = real_of_rat r1 + real_of_rat r2 := by
  intro a b
  simp only [real_of_rat, RATN, RATD, Aux.M6PartB.embed, Aux.M6PartB.cutAdd]

/- HOL4: ∀r1 r2. real_of_rat (r1 * r2) = real_of_rat r1 * real_of_rat r2 -/
theorem real_of_rat_mul : ∀ r1 r2 : rat, real_of_rat (r1 * r2) = real_of_rat r1 * real_of_rat r2 := by
  intro a b
  simp only [real_of_rat, RATN, RATD, Aux.M6PartB.embed, Aux.M6PartB.cutMul]

/- HOL4: ∀r. real_of_rat (-r) = -real_of_rat r -/
theorem real_of_rat_ainv : ∀ r : rat, real_of_rat (-r) = -real_of_rat r := by
  intro a
  simp only [real_of_rat, RATN, RATD, Aux.M6PartB.embed, Aux.M6PartB.cutNeg]

/- HOL4: ∀r1 r2. real_of_rat (r1 - r2) = real_of_rat r1 - real_of_rat r2 -/
theorem real_of_rat_sub : ∀ r1 r2 : rat, real_of_rat (r1 - r2) = real_of_rat r1 - real_of_rat r2 := by
  intro a b
  change real_of_rat (a-b) = real_of_rat a + -real_of_rat b
  rw [← real_of_rat_ainv, ← real_of_rat_add]
  congr 1; grind

/- HOL4: x ≠ 0r ∧ y ≠ 0 ⇒ (inv (x / y) = y / x) -/
theorem inv_div (x y : real) : x ≠ 0 ∧ y ≠ 0 → real_inv (x / y) = y / x := by
  exact Aux.M6PartB.invDivReal x y

/- HOL4: ((real_of_int i = &n) <=> (i = &n)) /\
   ((&n = real_of_int i) <=> (i = &n)) -/
theorem real_of_int_eq_num (i : Int) (n : Nat) :
    (real_of_int i = real_of_num n ↔ i = (n : Int)) ∧
    (real_of_num n = real_of_int i ↔ i = (n : Int)) := by
  simp only [real_of_int, real_of_num, rat_of_int, Aux.M6PartB.cutInj, ← Rat.intCast_natCast, Rat.intCast_inj]
  simp [eq_comm]

/- HOL4: ((rat_of_int i = &n) <=> (i = &n)) /\
   ((&n = rat_of_int i) <=> (i = &n)) -/
theorem rat_of_int_eq_num (i : Int) (n : Nat) :
    (rat_of_int i = rat_of_num n ↔ i = (n : Int)) ∧
    (rat_of_num n = rat_of_int i ↔ i = (n : Int)) := by
  change ((i : Rat) = (n : Rat) ↔ _) ∧ ((n : Rat) = (i : Rat) ↔ _)
  rw [← Rat.intCast_natCast]
  simp [eq_comm]

/- HOL4: !r. r ≠ 0 ==> real_of_rat (rat_minv r) = inv (real_of_rat r) -/
theorem real_of_rat_inv : ∀ r : rat, r ≠ 0 → real_of_rat (rat_minv r) = real_inv (real_of_rat r) := by
  intro r hr
  rw [rat_minv,if_neg hr]
  simp only [real_of_rat, RATN, RATD, Aux.M6PartB.embed, Aux.M6PartB.cutInv]

/- HOL4: x ≠ 0 ⇒ real_of_rat (x' / x) = real_of_rat x' / real_of_rat x -/
theorem real_of_rat_div (x x' : rat) : x ≠ 0 → real_of_rat (rat_div x' x) = real_of_rat x' / real_of_rat x := by
  intro h
  rw [rat_div,real_of_rat_mul, real_of_rat_inv _ h]
  rfl

/- HOL4: real_of_int i = real_of_rat (rat_of_int i) -/
theorem real_of_int_of_rat (i : Int) : real_of_int i = real_of_rat (rat_of_int i) := by
  exact (Aux.M6PartB.embed _).symm

/- HOL4: gcd (Num (ABS n1)) d1 = 1 ∧ d1 ≠ 0 ∧
  gcd (Num (ABS n2)) d2 = 1 ∧ d2 ≠ 0 ∧
  rat_of_int n1 / &d1 = rat_of_int n2 / &d2 ⇒
  n1 = n2 ∧ d1 = d2 -/
theorem rat_of_int_eq (n1 n2 : Int) (d1 d2 : Nat) :
    gcd (Num (ABS n1)) d1 = 1 ∧ d1 ≠ 0 ∧ gcd (Num (ABS n2)) d2 = 1 ∧ d2 ≠ 0 ∧
    rat_div (rat_of_int n1) (rat_of_num d1) = rat_div (rat_of_int n2) (rat_of_num d2) →
    n1 = n2 ∧ d1 = d2 := by
  rintro ⟨h1,h2,h3,h4,h⟩
  have ha := Aux.M6PartB.castRed _ _ h1 h2
  have hb := Aux.M6PartB.castRed _ _ h3 h4
  rw [h] at ha
  exact ⟨ha.1.symm.trans hb.1, ha.2.symm.trans hb.2⟩

/- HOL4: ∀n d n' d'.
    gcd (Num (ABS n')) d' = 1 ∧ d' ≠ 0 ∧
    gcd (Num (ABS n)) d = 1 ∧ d ≠ 0 ⇒
    (real_of_int n / &d = real_of_int n' / &d' ⇔ n = n' ∧ d = d') -/
theorem real_of_int_div_eq :
    ∀ n d n' d', gcd (Num (ABS n')) d' = 1 ∧ d' ≠ 0 ∧ gcd (Num (ABS n)) d = 1 ∧ d ≠ 0 →
      (real_of_int n / real_of_num d = real_of_int n' / real_of_num d' ↔ n = n' ∧ d = d') := by
  rintro n d m e ⟨h1,h2,h3,h4⟩
  constructor
  · intro h
    apply rat_of_int_eq n m d e
    refine ⟨h3,h4,h1,h2,?_⟩
    rw [Aux.M6PartB.castDen _ _ h4, Aux.M6PartB.castDen _ _ h2]
    unfold real_of_int real_of_num rat_of_int at h
    simpa only [Aux.M6PartB.cutDiv, Aux.M6PartB.cutInj, Rat.divInt_eq_div,Rat.intCast_natCast] using h
  · rintro ⟨rfl,rfl⟩; rfl

/- HOL4: real_to_str (& n) = toString (RatPair (&n) 1) -/
theorem real_to_str_num (n : Nat) : real_to_str (real_of_num n) = mlrat.toString (RatPair (n : Int) 1) := by
  unfold real_to_str
  unfold real_of_num
  unfold real_to_rational
  rw [Aux.M6PartB.chooseRat]
  simp only [← Rat.intCast_natCast, Rat.num_intCast, Rat.den_intCast]

/- HOL4: real_to_str (-& n) = toString (RatPair (-&n) 1) -/
theorem real_to_str_neg_num (n : Nat) : real_to_str (-real_of_num n) = mlrat.toString (RatPair (-(n : Int)) 1) := by
  unfold real_to_str
  unfold real_of_num
  rw [Aux.M6PartB.cutNeg]
  unfold real_to_rational
  rw [Aux.M6PartB.chooseRat]
  simp only [← Rat.intCast_natCast, ← Rat.intCast_neg, Rat.num_intCast, Rat.den_intCast]

/- HOL4: real_to_str (& n / & d) =
  toString (if d = 0 then real_to_rational (& n / & d)
            else let k = gcd n d in RatPair (& (n DIV k)) (d DIV k)) -/
theorem real_to_str_rat (n d : Nat) :
    real_to_str (real_of_num n / real_of_num d) =
    mlrat.toString (if d = 0 then real_to_rational (real_of_num n / real_of_num d)
      else let k := gcd n d
           RatPair (((n / k : Nat) : Int)) (d / k)) := by
  split
  · rfl
  · rename_i hd
    unfold real_to_str
    unfold real_of_num
    rw [Aux.M6PartB.cutDiv, ← Rat.intCast_natCast, ← Rat.intCast_natCast d, ← Rat.divInt_eq_div,
      Aux.M6PartB.normRat _ _ hd]
    unfold real_to_rational
    rw [Aux.M6PartB.chooseRat]
    simp only [Rat.normalize_eq, Int.natAbs_natCast, ← Int.natCast_ediv, gcd]

/- HOL4: real_to_str (-& n / & d) =
  toString (if d = 0 then real_to_rational (-& n / & d)
            else let k = gcd n d in RatPair (-& (n DIV k)) (d DIV k)) -/
theorem real_to_str_neg_rat (n d : Nat) :
    real_to_str (-real_of_num n / real_of_num d) =
    mlrat.toString (if d = 0 then real_to_rational (-real_of_num n / real_of_num d)
      else let k := gcd n d
           RatPair (-((n / k : Nat) : Int)) (d / k)) := by
  split
  · rfl
  · rename_i hd
    unfold real_to_str
    unfold real_of_num
    rw [Aux.M6PartB.cutNeg, Aux.M6PartB.cutDiv, ← Rat.intCast_natCast, ← Rat.intCast_neg, ← Rat.intCast_natCast d, ← Rat.divInt_eq_div,
      Aux.M6PartB.normRat _ _ hd]
    unfold real_to_rational
    rw [Aux.M6PartB.chooseRat]
    simp only [Rat.normalize_eq, Int.natAbs_natCast, Int.natAbs_neg, gcd]
    rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left n d)),Int.natCast_ediv]

/- HOL4: INT_FLOOR (real_of_int i) = i -/
theorem INT_FLOOR_real_of_int (i : Int) : INT_FLOOR (real_of_int i) = i := by
  have hu (j : Int) : (real_of_int j ≤ real_of_int i ∧ real_of_int i < real_of_int (j+1)) ↔ j = i := by
    change (¬ real_of_int i < real_of_int j) ∧ _ ↔ _
    simp only [real_of_int,rat_of_int,Aux.M6PartB.cutLt,Rat.intCast_lt_intCast]
    omega
  exact (hu _).mp (Classical.epsilon_spec (p := fun j => real_of_int j ≤ real_of_int i ∧ real_of_int i < real_of_int (j+1)) ⟨i,(hu i).mpr rfl⟩)

end mlrat
