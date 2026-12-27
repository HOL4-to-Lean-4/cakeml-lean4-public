import CakeML.Prelude.IntBitwise
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace hol_baseProg
open HOL
open mlstring (implode mlstring)
open semanticPrimitives (Conv TypeStamp stamp v)

/- HOL4: ∀a0 a1. l2n_side a0 a1 ⇔ ∀x2_v2_ x1_v1_. a1 = x2_v2_::x1_v1_ ⇒ (T ∧ l2n_side a0 x1_v1_) ∧ a0 ≠ 0 -/
def l2n_side (a0 : Nat) (a1 : List Nat) : Prop :=
  ∀ (x2_v2_ : Nat) (x1_v1_ : List Nat), a1 = x2_v2_ :: x1_v1_ → (True ∧ l2n_side a0 x1_v1_) ∧ ¬a0 = 0

/- HOL4: (∀a v. SPTREE_SPT_TYPE a LN v ⇔ v = Conv (SOME (TypeStamp «Ln» 50 0)) []) ∧
  (∀a x_1_x2_1_ v.
     SPTREE_SPT_TYPE a ⦕ 0 ↦ x_1_x2_1_ ⦖ v ⇔ ∃v3_1. v = Conv (SOME (TypeStamp «Ls» 50 1)) [v3_1] ∧ a x_1_x2_1_ v3_1) ∧
  (∀a x_3_x3_1_ x_2_x3_2_ v.
     SPTREE_SPT_TYPE a (BN x_3_x3_1_ x_2_x3_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Bn» 50 2)) [v2_1; v2_2] ∧ SPTREE_SPT_TYPE a x_3_x3_1_ v2_1 ∧
       SPTREE_SPT_TYPE a x_2_x3_2_ v2_2) ∧
  ∀a x_6_x4_1_ x_5_x4_2_ x_4_x4_3_ v.
    SPTREE_SPT_TYPE a (BS x_6_x4_1_ x_5_x4_2_ x_4_x4_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Bs» 50 3)) [v1_1; v1_2; v1_3] ∧ SPTREE_SPT_TYPE a x_6_x4_1_ v1_1 ∧ a x_5_x4_2_ v1_2 ∧
      SPTREE_SPT_TYPE a x_4_x4_3_ v1_3 -/
def SPTREE_SPT_TYPE {α : Type} : (α → semanticPrimitives.v → Prop) → spt α → semanticPrimitives.v → Prop
  | a, LN, v => v = Conv (some (TypeStamp (implode (lit "Ln")) 50 0)) []
  | a, LS x_1_x2_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Ls")) 50 1)) [v3_1] ∧ a x_1_x2_1_ v3_1
  | a, BN x_3_x3_1_ x_2_x3_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Bn")) 50 2)) [v2_1, v2_2] ∧
        SPTREE_SPT_TYPE a x_3_x3_1_ v2_1 ∧ SPTREE_SPT_TYPE a x_2_x3_2_ v2_2
  | a, BS x_6_x4_1_ x_5_x4_2_ x_4_x4_3_, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Bs")) 50 3)) [v1_1, v1_2, v1_3] ∧
        SPTREE_SPT_TYPE a x_6_x4_1_ v1_1 ∧ a x_5_x4_2_ v1_2 ∧ SPTREE_SPT_TYPE a x_4_x4_3_ v1_3

/- HOL4: (∀t_'a_v. SPTREE_SPT_v t_'a_v LN = Conv (SOME (TypeStamp «Ln» 50 0)) []) ∧
  (∀t_'a_v a. SPTREE_SPT_v t_'a_v ⦕ 0 ↦ a ⦖ = Conv (SOME (TypeStamp «Ls» 50 1)) [t_'a_v a]) ∧
  (∀t_'a_v s s0.
     SPTREE_SPT_v t_'a_v (BN s s0) = Conv (SOME (TypeStamp «Bn» 50 2)) [SPTREE_SPT_v t_'a_v s; SPTREE_SPT_v t_'a_v s0]) ∧
  ∀t_'a_v s a s0.
    SPTREE_SPT_v t_'a_v (BS s a s0) =
    Conv (SOME (TypeStamp «Bs» 50 3)) [SPTREE_SPT_v t_'a_v s; t_'a_v a; SPTREE_SPT_v t_'a_v s0] -/
def SPTREE_SPT_v {α : Type} : (α → v) → spt α → v
  | t_'a_v, LN => Conv (some (TypeStamp (implode (lit "Ln")) 50 0)) []
  | t_'a_v, LS a => Conv (some (TypeStamp (implode (lit "Ls")) 50 1)) [t_'a_v a]
  | t_'a_v, BN s s0 =>
    Conv (some (TypeStamp (implode (lit "Bn")) 50 2)) [SPTREE_SPT_v t_'a_v s, SPTREE_SPT_v t_'a_v s0]
  | t_'a_v, BS s a s0 =>
    Conv (some (TypeStamp (implode (lit "Bs")) 50 3)) [SPTREE_SPT_v t_'a_v s, t_'a_v a, SPTREE_SPT_v t_'a_v s0]

/- HOL4: multiword_n2mw_ind ⇔ ∀P. (∀v1. (∀x1_n_. v1 = SUC x1_n_ ⇒ P (SUC x1_n_ DIV 4294967296)) ⇒ P v1) ⇒ ∀v1. P v1 -/
def multiword_n2mw_ind : Prop :=
  ∀ (P : Nat → Prop),
    (∀ (v1 : Nat), (∀ (x1_n_ : Nat), v1 = Nat.succ x1_n_ → P (Nat.succ x1_n_ / 4294967296)) → P v1) → ∀ (v1 : Nat), P v1

/- HOL4: multiword_n2mw_1_ind ⇔ ∀P. (∀v1. (∀x1_n_. v1 = SUC x1_n_ ⇒ P (SUC x1_n_ DIV 18446744073709551616)) ⇒ P v1) ⇒ ∀v1. P v1 -/
def multiword_n2mw_1_ind : Prop :=
  ∀ (P : Nat → Prop),
    (∀ (v1 : Nat), (∀ (x1_n_ : Nat), v1 = Nat.succ x1_n_ → P (Nat.succ x1_n_ / 18446744073709551616)) → P v1) →
      ∀ (v1 : Nat), P v1

end hol_baseProg

namespace hol_baseProg
open HOL
open int_bitwise (int_not)



/- HOL4: ∀v2. int_bitwise_bits_of_int_side v2 ⇔ (v2 < 0 ⇒ 0 ≤ int_not v2) ∧ (¬(v2 < 0) ⇒ 0 ≤ v2) -/
def int_bitwise_bits_of_int_side (v2 : Int) : Prop :=
  (v2 < int_of_num 0 → int_of_num 0 ≤ int_not v2) ∧ (¬v2 < int_of_num 0 → int_of_num 0 ≤ v2)

end hol_baseProg

namespace hol_baseProg
open HOL

/- HOL4: list_list_to_set_ind (:α) ⇔
  ∀P. (∀v3 v4. (∀x2_v2_ x1_v1_. v3 = x2_v2_::x1_v1_ ⇒ v4 ≠ x2_v2_ ⇒ P x1_v1_ v4) ⇒ P v3 v4) ⇒ ∀v3 v4. P v3 v4 -/
def list_list_to_set_ind (α : Type) : Prop :=
  ∀ (P : List α → α → Prop),
    (∀ (v3 : List α) (v4 : α),
        (∀ (x2_v2_ : α) (x1_v1_ : List α), v3 = x2_v2_ :: x1_v1_ → ¬v4 = x2_v2_ → P x1_v1_ v4) → P v3 v4) →
      ∀ (v3 : List α) (v4 : α), P v3 v4

/- HOL4: misc_anub_ind (:α) (:β) ⇔
  ∀P. (∀v5 v6.
         (∀x4_v4_ x3_v3_.
            v5 = x4_v4_::x3_v3_ ⇒
            ∀x2_v2_ x1_v1_.
              x4_v4_ = (x2_v2_,x1_v1_) ⇒ (MEM x2_v2_ v6 ⇒ P x3_v3_ v6) ∧ (¬MEM x2_v2_ v6 ⇒ P x3_v3_ (x2_v2_::v6))) ⇒
         P v5 v6) ⇒
      ∀v5 v6. P v5 v6 -/
def misc_anub_ind (α β : Type) : Prop :=
  ∀ (P : List (α × β) → List α → Prop),
    (∀ (v5 : List (α × β)) (v6 : List α),
        (∀ (x4_v4_ : α × β) (x3_v3_ : List (α × β)),
            v5 = x4_v4_ :: x3_v3_ →
              ∀ (x2_v2_ : α) (x1_v1_ : β),
                x4_v4_ = (x2_v2_, x1_v1_) →
                  (MEM x2_v2_ v6 → P x3_v3_ v6) ∧
                    (¬MEM x2_v2_ v6 → P x3_v3_ (x2_v2_ :: v6))) →
          P v5 v6) →
      ∀ (v5 : List (α × β)) (v6 : List α), P v5 v6

end hol_baseProg

namespace hol_baseProg
open HOL
open location (locn locnle)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: list_list_to_set_ind (:α) -/
theorem list_list_to_set_ind_thm {α : Type} : list_list_to_set_ind α := by
  intro P step xs y
  induction xs with
  | nil => exact step [] y (by simp)
  | cons x xs ih =>
    apply step
    intro z zs h _
    cases h
    exact ih

/- HOL4: misc_anub_ind (:α) (:β) -/
theorem misc_anub_ind_thm {β α : Type} : misc_anub_ind α β := by
  intro P step xs
  induction xs with
  | nil => exact fun ys => step [] ys (by simp)
  | cons x xs ih =>
    intro ys
    apply step
    intro z zs h a b _
    cases h
    exact ⟨fun _ => ih _, fun _ => ih _⟩

/- HOL4: ∀i. int_bitwise_bits_of_int_side i -/
theorem int_bitwise_bits_of_int_side_thm (i : Int) : int_bitwise_bits_of_int_side i := by
  unfold int_bitwise_bits_of_int_side int_of_num int_bitwise.int_not
  omega

/- HOL4: $/\ = (λx y. x ∧ y) ∧ $\/ = (λx y. x ∨ y) -/
theorem boolean_ops : (And = fun x y => x ∧ y) ∧ Or = fun x y => x ∨ y := by
  exact ⟨rfl, rfl⟩

theorem locnle (x : locn) (y : locn) :
    locnle x y =
      match (x, y) with
      | (v2, v3) =>
        match v2 with
        | .UNKNOWNpt => True
        | .EOFpt =>
          (match v3 with
          | .EOFpt => True
          | _ => False)
        | .POSN x1 x2 =>
          match v3 with
          | .UNKNOWNpt => False
          | .EOFpt => True
          | .POSN y1 y2 => x1 < y1 ∨ x1 = y1 ∧ x2 ≤ y2 := by
  cases x <;> cases y <;>
    simp [location.locnle, location.locnrow, location.locncol] <;>
    omega

/- HOL4: ∀b a. a ≠ 0 ⇒ l2n_side a b -/
theorem l2n_side_thm (b : List Nat) (a : Nat) : ¬a = 0 → l2n_side a b := by
  intro ha
  induction b with
  | nil =>
    rw [l2n_side]
    simp
  | cons x xs ih =>
    rw [l2n_side]
    intro y ys h
    cases h
    exact ⟨⟨trivial, ih⟩, ha⟩

/- HOL4: multiword_n2mw_ind -/
theorem multiword_n2mw_ind_total : multiword_n2mw_ind := by
  intro P step n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply step
    intro k hk
    subst n
    exact ih _ (Nat.div_lt_self (Nat.succ_pos _) (by decide))

/- HOL4: multiword_n2mw_1_ind -/
theorem multiword_n2mw_1_ind_total : multiword_n2mw_1_ind := by
  intro P step n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply step
    intro k hk
    subst n
    exact ih _ (Nat.div_lt_self (Nat.succ_pos _) (by decide))

end hol_baseProg
