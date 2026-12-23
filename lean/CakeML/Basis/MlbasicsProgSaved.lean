import CakeML.Basis.MlbasicsProg
import CakeML.Aux.MCUPartA.Rules

namespace mlbasicsProg
open HOL mlstring semanticPrimitives
open ml_translator hiding Eq And
open std_prelude (OPTION_TYPE ORDERING_TYPE)
open Aux.M7PartE Aux.MCUPartA

/- HOL4: ⊢ (INT --> INT) numeric_negate uminus_v -/
theorem uminus_v_thm :
    Arrow INT INT Neg.neg uminus_v := by
  refine clA fun x u h => ?_
  exact congrE (intSub (intE 0) (varE rfl h)) (Int.zero_sub x)

/- HOL4: ⊢ (INT --> INT --> INT) $* times_v -/
theorem times_v_thm :
    Arrow INT (Arrow INT INT) Mul.mul times_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact intMul (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> STRING_TYPE) strcat strcat_1_v -/
theorem strcat_1_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat strcat_1_v := by
  have hs : Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat StringProg.strcat_v := by
    refine clA fun x u h => funA fun y w g => ?_
    cert_go []
    rfl
  refine clA fun x u h => funA fun y w g => ?_
  cert_syn [hs]

/- HOL4: ⊢ (INT --> INT --> INT) $+ plus_v -/
theorem plus_v_thm :
    Arrow INT (Arrow INT INT) Add.add plus_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact intAdd (varE rfl h) (varE rfl g)

/- HOL4: ⊢ ((a --> STRING_TYPE) --> (b --> STRING_TYPE) --> PAIR_TYPE a b --> STRING_TYPE) pair_toString pair_tostring_v -/
theorem pair_tostring_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop)
    (b : β → v → Prop) :
    Arrow (Arrow a STRING_TYPE) (Arrow (Arrow b STRING_TYPE) (Arrow (PAIR_TYPE a b) STRING_TYPE))
      pair_toString pair_tostring_v := by
  refine clA fun f u1 h1 => funA fun g u2 h2 => funA fun p u3 h3 => ?_
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h3
  cert_go []
  rfl

/- HOL4: ⊢ ((a --> b --> ORDERING_TYPE) --> (c --> d --> ORDERING_TYPE) --> PAIR_TYPE a c --> PAIR_TYPE b d --> ORDERING_TYPE)
  pair_cmp pair_compare_v -/
theorem pair_compare_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE))
      (Arrow (Arrow c (Arrow d ORDERING_TYPE))
        (Arrow (PAIR_TYPE a c) (Arrow (PAIR_TYPE b d) ORDERING_TYPE)))
      pair_cmp pair_compare_v := by
  refine clA fun f u1 h1 => funA fun g u2 h2 => funA fun p u3 h3 => funA fun q u4 h4 => ?_
  refine matE (P := ORDERING_TYPE (f p.1 q.1))
    (apE (apE (varE rfl (arr2 h1)) (apE (varE rfl (arr1 (fst_cert a c))) (varE rfl h3)))
      (apE (varE rfl (arr1 (fst_cert b d))) (varE rfl h4))) ?_
  intro w hw
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  cases e : f p1 q1 with
  | LESS =>
    simp only [e] at hw
    obtain rfl : w = _ := hw
    refine ⟨_, _, rfl, congrE (lessE rfl) ?_⟩
    simp [HOL.pair_compare, e]
  | EQUAL =>
    simp only [e] at hw
    obtain rfl : w = _ := hw
    refine ⟨_, _, rfl, congrE (apE (apE (varE rfl (arr2 h2)) (apE (varE rfl (arr1 (snd_cert a c))) (varE rfl h3)))
      (apE (varE rfl (arr1 (snd_cert b d))) (varE rfl h4))) ?_⟩
    simp [HOL.pair_compare, e]
  | GREATER =>
    simp only [e] at hw
    obtain rfl : w = _ := hw
    refine ⟨_, _, rfl, congrE (greaterE rfl) ?_⟩
    simp [HOL.pair_compare, e]

/- HOL4: ⊢ (BOOL --> BOOL) $¬ not_v -/
theorem not_v_thm :
    Arrow BOOL BOOL Not not_v := by
  refine clA fun x u h => ?_
  exact notE (varE rfl h)

/- HOL4: EqualityType a
⊢ (a --> a --> BOOL) (λx1 x2. x1 ≠ x2) neq_v -/
theorem neq_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow a (Arrow a BOOL) (fun x₁ x₂ => x₁ ≠ x₂) neq_v := by
  intro ha
  refine clA fun x u h => funA fun y w g => ?_
  exact notE (polyEq ha (varE rfl h) (varE rfl g))

/- HOL4: PRECONDITION (v2 ≠ 0)
⊢ (Eq INT v1 --> Eq INT v2 --> INT) $% mod_1_v -/
theorem mod_1_v_thm (v1 : Int) (v2 : Int) :
    PRECONDITION (v2 ≠ 0) →
    Arrow (ml_translator.Eq INT v1) (Arrow (ml_translator.Eq INT v2) INT) HOL.int_mod mod_1_v := by
  intro hv
  refine clA fun x u h => funA fun y w g => ?_
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, g⟩ := g
  exact intMod (varE rfl h) (varE rfl g) hv

/- HOL4: ⊢ (INT --> INT --> INT) $- minus_v -/
theorem minus_v_thm :
    Arrow INT (Arrow INT INT) Sub.sub minus_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact intSub (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (INT --> INT --> BOOL) $< lt_v -/
theorem lt_v_thm :
    Arrow INT (Arrow INT BOOL) LT.lt lt_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact intLt (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (INT --> INT --> BOOL) $<= le_v -/
theorem le_v_thm :
    Arrow INT (Arrow INT BOOL) LE.le le_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact intLe (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (INT --> INT --> BOOL) $> gt_v -/
theorem gt_v_thm :
    Arrow INT (Arrow INT BOOL) GT.gt gt_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact intGt (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (INT --> INT --> BOOL) $>= ge_v -/
theorem ge_v_thm :
    Arrow INT (Arrow INT BOOL) GE.ge ge_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact intGe (varE rfl h) (varE rfl g)

/- HOL4: ⊢ ((a --> b) --> (c --> d) --> PAIR_TYPE a c --> PAIR_TYPE b d) $## f_v -/
theorem f_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow c d)
      (Arrow (PAIR_TYPE a c) (PAIR_TYPE b d))) HOL.PAIR_MAP f_v := by
  refine clA fun f u1 h1 => funA fun g u2 h2 => funA fun p u3 h3 => ?_
  obtain ⟨w1, w2, rfl, g1, g2⟩ := h3
  cert_go []
  rfl

/- HOL4: EqualityType a
⊢ (a --> a --> BOOL) $= eq_v -/
theorem eq_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow a (Arrow a BOOL) Eq eq_v := by
  intro ha
  refine clA fun x u h => funA fun y w g => ?_
  exact polyEq ha (varE rfl h) (varE rfl g)

/- HOL4: PRECONDITION (v2 ≠ 0)
⊢ (Eq INT v1 --> Eq INT v2 --> INT) $/ div_1_v -/
theorem div_1_v_thm (v1 : Int) (v2 : Int) :
    PRECONDITION (v2 ≠ 0) →
    Arrow (ml_translator.Eq INT v1) (Arrow (ml_translator.Eq INT v2) INT) HOL.int_div div_1_v := by
  intro hv
  refine clA fun x u h => funA fun y w g => ?_
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, g⟩ := g
  exact intDiv (varE rfl h) (varE rfl g) hv

/- HOL4: ⊢ (BOOL --> STRING_TYPE) bool_toString bool_tostring_v -/
theorem bool_tostring_v_thm :
    Arrow BOOL STRING_TYPE bool_toString bool_tostring_v := by
  refine clA fun x u h => ?_
  exact ifT (varE rfl h) (strE _) (strE _)

/- HOL4: ⊢ (BOOL --> BOOL) $¬ bool_not_v -/
theorem bool_not_v_thm :
    Arrow BOOL BOOL Not bool_not_v := by
  refine clA fun x u h => ?_
  exact notE (varE rfl h)

/- HOL4: ⊢ (STRING_TYPE --> OPTION_TYPE BOOL) bool_fromString bool_fromstring_v -/
theorem bool_fromstring_v_thm :
    Arrow STRING_TYPE (OPTION_TYPE BOOL) bool_fromString bool_fromstring_v := by
  refine clA fun x u h => ?_
  exact ifT (strEq (varE rfl h) (strE _)) (someE rfl trueE)
    (ifT (strEq (varE rfl h) (strE _)) (someE rfl falseE) (noneE rfl))

/- HOL4: ⊢ (BOOL --> BOOL --> BOOL) $<=> bool_eq_v -/
theorem bool_eq_v_thm :
    Arrow BOOL (Arrow BOOL BOOL) Iff bool_eq_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact boolEq (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (BOOL --> BOOL --> ORDERING_TYPE) bool_cmp bool_compare_v -/
theorem bool_compare_v_thm :
    Arrow BOOL (Arrow BOOL ORDERING_TYPE) HOL.bool_cmp bool_compare_v := by
  refine clA fun x u h => funA fun y w g => ?_
  refine congrE (ifT (varE rfl h) (ifT (varE rfl g) (equalE rfl) (greaterE rfl))
    (ifT (varE rfl g) (lessE rfl) (equalE rfl))) ?_
  by_cases hx : x <;> by_cases hy : y <;> simp [HOL.bool_compare, hx, hy]

/- HOL4: ⊢ (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) $++ append_1_v -/
theorem append_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) HOL.APPEND append_1_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact appendE (varE rfl h) (varE rfl g)

end mlbasicsProg
