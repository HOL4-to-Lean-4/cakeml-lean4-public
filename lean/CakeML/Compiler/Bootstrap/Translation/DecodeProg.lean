import CakeML.Compiler.Backend.Serialiser.NumTreeEncDec
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Aux.M16PartX.Config

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace decodeProg
open HOL
open num_tree_enc_dec (list_dec' nth num_tree option_dec')

/- HOL4: bvi_exp_dec'_ind ⇔
  ∀P. (∀v10.
         (∀x9_v9_ x8_v8_.
            v10 = Tree x9_v9_ x8_v8_ ⇒
            ∀x7_n_.
              x9_v9_ = SUC x7_n_ ⇒
              (SUC x7_n_ = 1 ⇒ (P (nth 2 x8_v8_) ∧ P (nth 1 x8_v8_)) ∧ P (nth 0 x8_v8_)) ∧
              (SUC x7_n_ ≠ 1 ⇒
               (SUC x7_n_ = 2 ⇒ P (nth 1 x8_v8_) ∧ ∀x1_v1_. MEM x1_v1_ (list_dec' I (nth 0 x8_v8_)) ⇒ P x1_v1_) ∧
               (SUC x7_n_ ≠ 2 ⇒
                (SUC x7_n_ = 3 ⇒ P (nth 0 x8_v8_)) ∧
                (SUC x7_n_ ≠ 3 ⇒
                 (SUC x7_n_ = 4 ⇒ P (nth 0 x8_v8_)) ∧
                 (SUC x7_n_ ≠ 4 ⇒
                  (SUC x7_n_ = 5 ⇒
                   (∀x2_v3_. MEM x2_v3_ (list_dec' I (nth 2 x8_v8_)) ⇒ P x2_v3_) ∧
                   ∀x3_v4_. option_dec' I (nth 3 x8_v8_) = SOME x3_v4_ ⇒ P x3_v4_) ∧
                  (SUC x7_n_ ≠ 5 ⇒
                   SUC x7_n_ ≠ 6 ⇒
                   (SUC x7_n_ = 7 ⇒ ∀x4_v5_. MEM x4_v5_ (list_dec' I (nth 1 x8_v8_)) ⇒ P x4_v5_) ∧
                   (SUC x7_n_ ≠ 7 ⇒
                    (SUC x7_n_ = 8 ⇒ P (nth 4 x8_v8_) ∧ ∀x5_v6_. MEM x5_v6_ (list_dec' I (nth 3 x8_v8_)) ⇒ P x5_v6_) ∧
                    (SUC x7_n_ ≠ 8 ⇒ ∀x6_v7_. MEM x6_v7_ (list_dec' I (nth 0 x8_v8_)) ⇒ P x6_v7_)))))))) ⇒
         P v10) ⇒
      ∀v10. P v10 -/
def bvi_exp_dec'_ind : Prop :=
  ∀ (P : num_tree → Prop),
    (∀ (v10 : num_tree),
        (∀ (x9_v9_ : Nat) (x8_v8_ : List num_tree),
            v10 = num_tree.Tree x9_v9_ x8_v8_ →
              ∀ (x7_n_ : Nat),
                x9_v9_ = Nat.succ x7_n_ →
                  (Nat.succ x7_n_ = 1 → (P (nth 2 x8_v8_) ∧ P (nth 1 x8_v8_)) ∧ P (nth 0 x8_v8_)) ∧
                    (¬Nat.succ x7_n_ = 1 →
                      (Nat.succ x7_n_ = 2 →
                          P (nth 1 x8_v8_) ∧
                            ∀ (x1_v1_ : num_tree), MEM x1_v1_ (list_dec' I (nth 0 x8_v8_)) → P x1_v1_) ∧
                        (¬Nat.succ x7_n_ = 2 →
                          (Nat.succ x7_n_ = 3 → P (nth 0 x8_v8_)) ∧
                            (¬Nat.succ x7_n_ = 3 →
                              (Nat.succ x7_n_ = 4 → P (nth 0 x8_v8_)) ∧
                                (¬Nat.succ x7_n_ = 4 →
                                  (Nat.succ x7_n_ = 5 →
                                      (∀ (x2_v3_ : num_tree),
                                          MEM x2_v3_ (list_dec' I (nth 2 x8_v8_)) → P x2_v3_) ∧
                                        ∀ (x3_v4_ : num_tree), option_dec' I (nth 3 x8_v8_) = some x3_v4_ → P x3_v4_) ∧
                                    (¬Nat.succ x7_n_ = 5 →
                                      ¬Nat.succ x7_n_ = 6 →
                                        (Nat.succ x7_n_ = 7 →
                                            ∀ (x4_v5_ : num_tree),
                                              MEM x4_v5_ (list_dec' I (nth 1 x8_v8_)) → P x4_v5_) ∧
                                          (¬Nat.succ x7_n_ = 7 →
                                            (Nat.succ x7_n_ = 8 →
                                                P (nth 4 x8_v8_) ∧
                                                  ∀ (x5_v6_ : num_tree),
                                                    MEM x5_v6_ (list_dec' I (nth 3 x8_v8_)) → P x5_v6_) ∧
                                              (¬Nat.succ x7_n_ = 8 →
                                                ∀ (x6_v7_ : num_tree),
                                                  MEM x6_v7_ (list_dec' I (nth 0 x8_v8_)) →
                                                    P x6_v7_)))))))) →
          P v10) →
      ∀ (v10 : num_tree), P v10

/- HOL4: closlang_exp_dec'_ind ⇔
  ∀P. (∀v8.
         (∀x8_v7_ x7_v6_.
            v8 = Tree x8_v7_ x7_v6_ ⇒
            ∀x6_n_.
              x8_v7_ = SUC x6_n_ ⇒
              (SUC x6_n_ = 1 ⇒ (P (nth 2 x7_v6_) ∧ P (nth 3 x7_v6_)) ∧ P (nth 1 x7_v6_)) ∧
              (SUC x6_n_ ≠ 1 ⇒
               (SUC x6_n_ = 2 ⇒ P (nth 2 x7_v6_) ∧ ∀x1_v1_. MEM x1_v1_ (list_dec' I (nth 1 x7_v6_)) ⇒ P x1_v1_) ∧
               (SUC x6_n_ ≠ 2 ⇒
                (SUC x6_n_ = 3 ⇒ P (nth 1 x7_v6_)) ∧
                (SUC x6_n_ ≠ 3 ⇒
                 (SUC x6_n_ = 4 ⇒ P (nth 2 x7_v6_) ∧ P (nth 1 x7_v6_)) ∧
                 (SUC x6_n_ ≠ 4 ⇒
                  (SUC x6_n_ = 5 ⇒ P (nth 1 x7_v6_)) ∧
                  (SUC x6_n_ ≠ 5 ⇒
                   (SUC x6_n_ = 6 ⇒ ∀x2_v2_. MEM x2_v2_ (list_dec' I (nth 3 x7_v6_)) ⇒ P x2_v2_) ∧
                   (SUC x6_n_ ≠ 6 ⇒
                    (SUC x6_n_ = 7 ⇒ P (nth 2 x7_v6_) ∧ ∀x3_v3_. MEM x3_v3_ (list_dec' I (nth 3 x7_v6_)) ⇒ P x3_v3_) ∧
                    (SUC x6_n_ ≠ 7 ⇒
                     (SUC x6_n_ = 8 ⇒ P (nth 4 x7_v6_)) ∧
                     (SUC x6_n_ ≠ 8 ⇒
                      (SUC x6_n_ = 9 ⇒
                       P (nth 4 x7_v6_) ∧
                       ∀x4_v4_. MEM x4_v4_ (list_dec' I (nth 3 x7_v6_)) ⇒ P (nth 1 (list_dec' I x4_v4_))) ∧
                      (SUC x6_n_ ≠ 9 ⇒ ∀x5_v5_. MEM x5_v5_ (list_dec' I (nth 2 x7_v6_)) ⇒ P x5_v5_)))))))))) ⇒
         P v8) ⇒
      ∀v8. P v8 -/
def closlang_exp_dec'_ind : Prop :=
  ∀ (P : num_tree → Prop),
    (∀ (v8 : num_tree),
        (∀ (x8_v7_ : Nat) (x7_v6_ : List num_tree),
            v8 = num_tree.Tree x8_v7_ x7_v6_ →
              ∀ (x6_n_ : Nat),
                x8_v7_ = Nat.succ x6_n_ →
                  (Nat.succ x6_n_ = 1 → (P (nth 2 x7_v6_) ∧ P (nth 3 x7_v6_)) ∧ P (nth 1 x7_v6_)) ∧
                    (¬Nat.succ x6_n_ = 1 →
                      (Nat.succ x6_n_ = 2 →
                          P (nth 2 x7_v6_) ∧
                            ∀ (x1_v1_ : num_tree), MEM x1_v1_ (list_dec' I (nth 1 x7_v6_)) → P x1_v1_) ∧
                        (¬Nat.succ x6_n_ = 2 →
                          (Nat.succ x6_n_ = 3 → P (nth 1 x7_v6_)) ∧
                            (¬Nat.succ x6_n_ = 3 →
                              (Nat.succ x6_n_ = 4 → P (nth 2 x7_v6_) ∧ P (nth 1 x7_v6_)) ∧
                                (¬Nat.succ x6_n_ = 4 →
                                  (Nat.succ x6_n_ = 5 → P (nth 1 x7_v6_)) ∧
                                    (¬Nat.succ x6_n_ = 5 →
                                      (Nat.succ x6_n_ = 6 →
                                          ∀ (x2_v2_ : num_tree),
                                            MEM x2_v2_ (list_dec' I (nth 3 x7_v6_)) → P x2_v2_) ∧
                                        (¬Nat.succ x6_n_ = 6 →
                                          (Nat.succ x6_n_ = 7 →
                                              P (nth 2 x7_v6_) ∧
                                                ∀ (x3_v3_ : num_tree),
                                                  MEM x3_v3_ (list_dec' I (nth 3 x7_v6_)) → P x3_v3_) ∧
                                            (¬Nat.succ x6_n_ = 7 →
                                              (Nat.succ x6_n_ = 8 → P (nth 4 x7_v6_)) ∧
                                                (¬Nat.succ x6_n_ = 8 →
                                                  (Nat.succ x6_n_ = 9 →
                                                      P (nth 4 x7_v6_) ∧
                                                        ∀ (x4_v4_ : num_tree),
                                                          MEM x4_v4_ (list_dec' I (nth 3 x7_v6_)) →
                                                            P (nth 1 (list_dec' I x4_v4_))) ∧
                                                    (¬Nat.succ x6_n_ = 9 →
                                                      ∀ (x5_v5_ : num_tree),
                                                        MEM x5_v5_ (list_dec' I (nth 2 x7_v6_)) →
                                                          P x5_v5_)))))))))) →
          P v8) →
      ∀ (v8 : num_tree), P v8

end decodeProg

namespace Aux.M16PartX
open HOL num_tree_enc_dec

theorem decodedKids (t : num_tree) : list_dec' I t = kids t := by
  cases t
  simp [list_dec', kids, MAP, show @I num_tree = id from rfl]

theorem childInduction (P : num_tree → Prop)
    (zero : ∀ xs, P (.Tree 0 xs))
    (step : ∀ n xs, (∀ k, P (nth k xs)) →
      (∀ k x, MEM x (list_dec' I (nth k xs)) → P x) →
      (∀ k x, option_dec' I (nth k xs) = some x → P x) →
      (∀ k x, MEM x (list_dec' I (nth k xs)) → P (nth 1 (list_dec' I x))) →
      P (.Tree (n+1) xs)) (t : num_tree) : P t := by
  induction t using (_root_.measure (sizeOf : num_tree → Nat)).wf.induction with
  | h t ih =>
    obtain ⟨n, xs⟩ := t
    cases n with
    | zero => exact zero xs
    | succ n =>
      apply step
      · intro k
        apply ih
        have := nth_sizeOf k xs
        simp_wf
        omega
      · intro k x hx
        rw [decodedKids] at hx
        have := nth_kids hx
        apply ih
        simp_wf
        omega
      · intro k x hx
        have h := nth_sizeOf k xs
        cases he : nth k xs with
        | Tree m ys =>
          rw [he, option_dec'] at hx
          split at hx
          · contradiction
          · obtain rfl := Option.some.inj hx
            rw [he] at h
            simp at h
            have := nth_sizeOf 0 ys
            apply ih
            simp_wf
            unfold I
            omega
      · intro k x hx
        rw [decodedKids] at hx
        rw [decodedKids]
        have := nth_kids hx
        have := kids_sizeOf x
        have := nth_sizeOf 1 (kids x)
        apply ih
        simp_wf
        omega

end Aux.M16PartX

namespace decodeProg
open HOL
open backend (config)
open from_labProg (BACKEND_CONFIG_TYPE BACKEND_CONFIG_v)
open ml_translator (EqualityType IsTypeRep)
open num_tree_enc_dec (list_dec' nth num_tree option_dec' pair_dec')
open semanticPrimitives (v)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: IsTypeRep BACKEND_CONFIG_v BACKEND_CONFIG_TYPE -/
theorem IsTypeRep_BACKEND_CONFIG_v : IsTypeRep BACKEND_CONFIG_v BACKEND_CONFIG_TYPE := by
  intro x
  exact ((Aux.M16PartX.valid_BACKEND_CONFIG_v x).graph _).2 rfl

/- HOL4: EqualityType BACKEND_CONFIG_TYPE -/
theorem EqualityType_BACKEND_CONFIG_TYPE : EqualityType BACKEND_CONFIG_TYPE := by
  have h := Aux.M16PartX.valid_BACKEND_CONFIG_v
  refine ⟨?_, ?_, ?_⟩
  · intro x u hu
    rw [(h x).graph u] at hu
    exact hu.symm ▸ (h x).clean
  · rintro x u y w ⟨hu, hw⟩
    rw [((h x).graph u).1 hu, ((h y).graph w).1 hw]
    exact (h x).inj y
  · rintro x u y w ⟨hu, hw⟩
    rw [((h x).graph u).1 hu, ((h y).graph w).1 hw]
    exact (h x).matching y

/- HOL4: INJ BACKEND_CONFIG_v 𝕌(:backend$config) 𝕌(:v) -/
theorem INJ_BACKEND_CONFIG_v : INJ BACKEND_CONFIG_v UNIV UNIV := by
  exact ⟨fun _ _ => trivial, fun x y _ _ => (Aux.M16PartX.valid_BACKEND_CONFIG_v x).inj y |>.mp⟩

/- HOL4: ∀f t. list_dec' f t = MAP f (list_dec' I t) -/
theorem list_dec'_eq_MAP {α : Type} (f : num_tree → α) (t : num_tree) :
    list_dec' f t = MAP f (list_dec' I t) := by
  cases t
  simp [list_dec', MAP, I, Function.comp_def]

/- HOL4: ∀f t. option_dec' f t = case option_dec' I t of NONE => NONE | SOME res => SOME (f res) -/
theorem option_dec'_eq_OPTION_MAP {α : Type} (f : num_tree → α) (t : num_tree) :
    option_dec' f t =
      match option_dec' I t with
      | none => none
      | some res => some (f res) := by
  cases t
  simp only [option_dec']
  split <;> rfl

/- HOL4: bvi_exp_dec'_ind -/
theorem bvi_exp_dec'_ind_thm : bvi_exp_dec'_ind := by
  intro P step
  apply Aux.M16PartX.childInduction P
  · intro xs
    apply step
    intro n ys h k hk
    cases h
    contradiction
  · intro n xs child member opt nested
    apply step
    intro m ys h k hk
    cases h
    cases hk
    repeat' (first | apply And.intro | apply child | apply member | apply opt | apply nested | intro _)

/- HOL4: pair_dec' d1 d2 = (λt. (d1 (nth 0 (list_dec' I t)),d2 (nth 1 (list_dec' I t)))) -/
theorem pair_dec'_eq {α β : Type} (d1 : num_tree → α) (d2 : num_tree → β) :
    pair_dec' d1 d2 = fun t => (d1 (nth 0 (list_dec' I t)), d2 (nth 1 (list_dec' I t))) := by
  funext t
  rw [Aux.M16PartX.decodedKids]
  cases t
  rfl

/- HOL4: closlang_exp_dec'_ind -/
theorem closlang_exp_dec'_ind_thm : closlang_exp_dec'_ind := by
  intro P step
  apply Aux.M16PartX.childInduction P
  · intro xs
    apply step
    intro n ys h k hk
    cases h
    contradiction
  · intro n xs child member opt nested
    apply step
    intro m ys h k hk
    cases h
    cases hk
    repeat' (first | apply And.intro | apply child | apply member | apply opt | apply nested | intro _)

end decodeProg
