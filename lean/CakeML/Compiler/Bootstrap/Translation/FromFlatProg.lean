import CakeML.Compiler.Backend.ClosInterp
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace from_flatProg
open HOL
open backend_common (tra)
open closLang (App Handle If Let Op Raise Tick exp op)
open clos_interp (check_size check_size_list check_size_op)
open ml_translator (sub_check)

/- HOL4: ∀v7 v6 v5. flat_to_clos_copyword_checked_side v7 v6 v5 ⇔ 2 ≤ (if v5 then 2 else 4) ∧ 1 ≤ if v5 then 2 else 4 -/
def flat_to_clos_copyword_checked_side (v7 : tra) (v6 : Prop) (v5 : Prop) : Prop :=
  (2 ≤ if v5 then 2 else 4) ∧ 1 ≤ if v5 then 2 else 4

/- HOL4: clos_interp_check_size_ind ⇔
  ∀P0 P1.
    (∀v44 v45.
       (∀x27_v8_ x26_v7_ x25_v6_ x24_v5_ x23_v12_ x22_v11_ x21_v10_ x20_v14_ x19_v13_ x18_v18_ x17_v17_ x16_v16_
            x15_v20_ x14_v19_ x13_v29_ x12_v28_ x11_v27_ x10_v26_ x9_v43_ x8_v42_ x7_v41_.
          (v45 = If x27_v8_ x26_v7_ x25_v6_ x24_v5_ ⇒
           P0 v44 x26_v7_ ∧
           ∀x2_n_.
             check_size v44 x26_v7_ = SUC x2_n_ ⇒
             P0 (SUC x2_n_) x25_v6_ ∧ ∀x1_n'_. check_size (SUC x2_n_) x25_v6_ = SUC x1_n'_ ⇒ P0 (SUC x1_n'_) x24_v5_) ∧
          (v45 = Let x23_v12_ x22_v11_ x21_v10_ ⇒
           P1 v44 x22_v11_ ∧ ∀x3_n_. check_size_list v44 x22_v11_ = SUC x3_n_ ⇒ P0 (SUC x3_n_) x21_v10_) ∧
          (v45 = Raise x20_v14_ x19_v13_ ⇒ P0 v44 x19_v13_) ∧
          (v45 = Handle x18_v18_ x17_v17_ x16_v16_ ⇒
           P0 v44 x17_v17_ ∧ ∀x4_n_. check_size v44 x17_v17_ = SUC x4_n_ ⇒ P0 (SUC x4_n_) x16_v16_) ∧
          (v45 = Tick x15_v20_ x14_v19_ ⇒ P0 v44 x14_v19_) ∧
          (v45 = App x13_v29_ x12_v28_ x11_v27_ x10_v26_ ⇒
           P0 (sub_check v44 1) x11_v27_ ∧
           ∀x5_n_. check_size (sub_check v44 1) x11_v27_ = SUC x5_n_ ⇒ P1 (SUC x5_n_) x10_v26_) ∧
          (v45 = Op x9_v43_ x8_v42_ x7_v41_ ⇒
           ∀x6_n_. check_size_op v44 x8_v42_ (LENGTH x7_v41_) = SUC x6_n_ ⇒ P1 (SUC x6_n_) x7_v41_)) ⇒
       P0 v44 v45) ∧
    (∀v4 v5.
       (∀x3_v3_ x2_v2_.
          v5 = x3_v3_::x2_v2_ ⇒ P0 v4 x3_v3_ ∧ ∀x1_n_. check_size v4 x3_v3_ = SUC x1_n_ ⇒ P1 (SUC x1_n_) x2_v2_) ⇒
       P1 v4 v5) ⇒
    (∀v44 v45. P0 v44 v45) ∧ ∀v4 v5. P1 v4 v5 -/
def clos_interp_check_size_ind : Prop :=
  ∀ (P0 : Nat → exp → Prop) (P1 : Nat → List exp → Prop),
    ((∀ (v44 : Nat) (v45 : exp),
          (∀ (x27_v8_ : tra) (x26_v7_ x25_v6_ x24_v5_ : exp) (x23_v12_ : tra) (x22_v11_ : List exp) (x21_v10_ : exp)
              (x20_v14_ : tra) (x19_v13_ : exp) (x18_v18_ : tra) (x17_v17_ x16_v16_ : exp) (x15_v20_ : tra)
              (x14_v19_ : exp) (x13_v29_ : tra) (x12_v28_ : Option Nat) (x11_v27_ : exp) (x10_v26_ : List exp)
              (x9_v43_ : tra) (x8_v42_ : op) (x7_v41_ : List exp),
              (v45 = If x27_v8_ x26_v7_ x25_v6_ x24_v5_ →
                  P0 v44 x26_v7_ ∧
                    ∀ (x2_n_ : Nat),
                      check_size v44 x26_v7_ = Nat.succ x2_n_ →
                        P0 (Nat.succ x2_n_) x25_v6_ ∧
                          ∀ (x1_n'_ : Nat),
                            check_size (Nat.succ x2_n_) x25_v6_ = Nat.succ x1_n'_ → P0 (Nat.succ x1_n'_) x24_v5_) ∧
                (v45 = Let x23_v12_ x22_v11_ x21_v10_ →
                    P1 v44 x22_v11_ ∧
                      ∀ (x3_n_ : Nat), check_size_list v44 x22_v11_ = Nat.succ x3_n_ → P0 (Nat.succ x3_n_) x21_v10_) ∧
                  (v45 = Raise x20_v14_ x19_v13_ → P0 v44 x19_v13_) ∧
                    (v45 = Handle x18_v18_ x17_v17_ x16_v16_ →
                        P0 v44 x17_v17_ ∧
                          ∀ (x4_n_ : Nat), check_size v44 x17_v17_ = Nat.succ x4_n_ → P0 (Nat.succ x4_n_) x16_v16_) ∧
                      (v45 = Tick x15_v20_ x14_v19_ → P0 v44 x14_v19_) ∧
                        (v45 = App x13_v29_ x12_v28_ x11_v27_ x10_v26_ →
                            P0 (sub_check v44 1) x11_v27_ ∧
                              ∀ (x5_n_ : Nat),
                                check_size (sub_check v44 1) x11_v27_ = Nat.succ x5_n_ → P1 (Nat.succ x5_n_) x10_v26_) ∧
                          (v45 = Op x9_v43_ x8_v42_ x7_v41_ →
                            ∀ (x6_n_ : Nat),
                              check_size_op v44 x8_v42_ (LENGTH x7_v41_) = Nat.succ x6_n_ →
                                P1 (Nat.succ x6_n_) x7_v41_)) →
            P0 v44 v45) ∧
        ∀ (v4 : Nat) (v5 : List exp),
          (∀ (x3_v3_ : exp) (x2_v2_ : List exp),
              v5 = x3_v3_ :: x2_v2_ →
                P0 v4 x3_v3_ ∧ ∀ (x1_n_ : Nat), check_size v4 x3_v3_ = Nat.succ x1_n_ → P1 (Nat.succ x1_n_) x2_v2_) →
            P1 v4 v5) →
      (∀ (v44 : Nat) (v45 : exp), P0 v44 v45) ∧ ∀ (v4 : Nat) (v5 : List exp), P1 v4 v5

end from_flatProg

namespace from_flatProg
open HOL
open backend_common (tra)
open closLang (App Call Fn Handle If Let Letrec Op Raise Tick Var exp op)
open clos_interp (check_size check_size_list check_size_op)
open mlstring (mlstring)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: ∀trace source_array alloc_new. flat_to_clos_copyword_checked_side trace source_array alloc_new ⇔ T -/
theorem flat_to_clos_copyword_checked_total (trace : tra) (source_array : Prop) (alloc_new : Prop) :
    flat_to_clos_copyword_checked_side trace source_array alloc_new = True := by
  by_cases h : alloc_new <;> simp [flat_to_clos_copyword_checked_side, h]

/- HOL4: ∀P0 P1.
    (∀t n. P0 (Var t n)) ∧ (∀t e1 e2 e3. P0 e1 ∧ P0 e2 ∧ P0 e3 ⇒ P0 (If t e1 e2 e3)) ∧
    (∀t es e. P0 e ∧ P1 es ⇒ P0 (Let t es e)) ∧ (∀t p es. P1 es ⇒ P0 (Op t p es)) ∧ (∀t e. P0 e ⇒ P0 (Raise t e)) ∧
    (∀t e. P0 e ⇒ P0 (Tick t e)) ∧ (∀v0 v1 v2 v3 e. P0 (Fn v0 v1 v2 v3 e)) ∧
    (∀t e1 e2. P0 e1 ∧ P0 e2 ⇒ P0 (Handle t e1 e2)) ∧ (∀v4 v5 v6 es. P0 (Call v4 v5 v6 es)) ∧
    (∀v7 opt e es. P0 e ∧ P1 es ⇒ P0 (App v7 opt e es)) ∧ (∀v8 v9 v10 fns e. P0 (Letrec v8 v9 v10 fns e)) ∧ P1 [] ∧
    (∀x xs. P0 x ∧ P1 xs ⇒ P1 (x::xs)) ⇒
    (∀v0. P0 v0) ∧ ∀v0. P1 v0 -/
theorem can_interpret_ind (P0 : exp → Prop) (P1 : List exp → Prop) :
    ((∀ (t : tra) (n : Nat), P0 (Var t n)) ∧
        (∀ (t : tra) (e1 e2 e3 : exp), P0 e1 ∧ P0 e2 ∧ P0 e3 → P0 (If t e1 e2 e3)) ∧
          (∀ (t : tra) (es : List exp) (e : exp), P0 e ∧ P1 es → P0 (Let t es e)) ∧
            (∀ (t : tra) (p : op) (es : List exp), P1 es → P0 (Op t p es)) ∧
              (∀ (t : tra) (e : exp), P0 e → P0 (Raise t e)) ∧
                (∀ (t : tra) (e : exp), P0 e → P0 (Tick t e)) ∧
                  (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat) (e : exp),
                      P0 (Fn v0 v1 v2 v3 e)) ∧
                    (∀ (t : tra) (e1 e2 : exp), P0 e1 ∧ P0 e2 → P0 (Handle t e1 e2)) ∧
                      (∀ (v4 : tra) (v5 v6 : Nat) (es : List exp), P0 (Call v4 v5 v6 es)) ∧
                        (∀ (v7 : tra) (opt : Option Nat) (e : exp) (es : List exp), P0 e ∧ P1 es → P0 (App v7 opt e es)) ∧
                          (∀ (v8 : List mlstring) (v9 : Option Nat) (v10 : Option (List Nat)) (fns : List (Nat × exp))
                              (e : exp), P0 (Letrec v8 v9 v10 fns e)) ∧
                            P1 [] ∧ ∀ (x : exp) (xs : List exp), P0 x ∧ P1 xs → P1 (x :: xs)) →
      (∀ (v0 : exp), P0 v0) ∧ ∀ (v0 : List exp), P1 v0 := by
  rintro ⟨hv, hi, hl, ho, hr, ht, hf, hh, hc, ha, hrec, hn, hcons⟩
  have both (n : Nat) : (∀ x, sizeOf x < n → P0 x) ∧ ∀ xs, sizeOf xs < n → P1 xs := by
    induction n with
    | zero => exact ⟨fun _ h => by omega, fun _ h => by omega⟩
    | succ n ih =>
      constructor <;> intro x hx <;> cases x
      all_goals
        first | apply hv | apply hi | apply hl | apply ho | apply hr | apply ht
              | apply hf | apply hh | apply hc | apply ha | apply hrec | apply hn | apply hcons
      all_goals simp at hx
      all_goals repeat' first | apply And.intro | apply ih.1 | apply ih.2
      all_goals omega
  exact ⟨fun x => (both _).1 x (Nat.lt_succ_self _), fun xs => (both _).2 xs (Nat.lt_succ_self _)⟩

/- HOL4: ∀P0 P1.
    (∀k t n. P0 k (Var t n)) ∧
    (∀k t e1 e2 e3.
       (∀k' k''. k' = check_size k e1 ∧ k' ≠ 0 ∧ k'' = check_size k' e2 ∧ k'' ≠ 0 ⇒ P0 k'' e3) ∧
       (∀k'. k' = check_size k e1 ∧ k' ≠ 0 ⇒ P0 k' e2) ∧ P0 k e1 ⇒
       P0 k (If t e1 e2 e3)) ∧
    (∀k t es e. (∀k'. k' = check_size_list k es ∧ k' ≠ 0 ⇒ P0 k' e) ∧ P1 k es ⇒ P0 k (Let t es e)) ∧
    (∀k t p es. (∀k'. k' = check_size_op k p (LENGTH es) ∧ k' ≠ 0 ⇒ P1 k' es) ⇒ P0 k (Op t p es)) ∧
    (∀k t e. P0 k e ⇒ P0 k (Raise t e)) ∧ (∀k t e. P0 k e ⇒ P0 k (Tick t e)) ∧
    (∀k v0 v1 v2 v3 e. P0 k (Fn v0 v1 v2 v3 e)) ∧
    (∀k t e1 e2. (∀k'. k' = check_size k e1 ∧ k' ≠ 0 ⇒ P0 k' e2) ∧ P0 k e1 ⇒ P0 k (Handle t e1 e2)) ∧
    (∀k v4 v5 v6 es. P0 k (Call v4 v5 v6 es)) ∧
    (∀k v7 v8 e es. (∀k'. k' = check_size (k − 1) e ∧ k' ≠ 0 ⇒ P1 k' es) ∧ P0 (k − 1) e ⇒ P0 k (App v7 v8 e es)) ∧
    (∀k v9 v10 v11 fns e. P0 k (Letrec v9 v10 v11 fns e)) ∧ (∀k. P1 k []) ∧
    (∀k x xs. (∀k'. k' = check_size k x ∧ k' ≠ 0 ⇒ P1 k' xs) ∧ P0 k x ⇒ P1 k (x::xs)) ⇒
    (∀v0 v1. P0 v0 v1) ∧ ∀v0 v1. P1 v0 v1 -/
theorem check_size_ind (P0 : Nat → exp → Prop) (P1 : Nat → List exp → Prop) :
    ((∀ (k : Nat) (t : tra) (n : Nat), P0 k (Var t n)) ∧
        (∀ (k : Nat) (t : tra) (e1 e2 e3 : exp),
            (∀ (k' k'' : Nat), k' = check_size k e1 ∧ ¬k' = 0 ∧ k'' = check_size k' e2 ∧ ¬k'' = 0 → P0 k'' e3) ∧
                (∀ (k' : Nat), k' = check_size k e1 ∧ ¬k' = 0 → P0 k' e2) ∧ P0 k e1 →
              P0 k (If t e1 e2 e3)) ∧
          (∀ (k : Nat) (t : tra) (es : List exp) (e : exp),
              (∀ (k' : Nat), k' = check_size_list k es ∧ ¬k' = 0 → P0 k' e) ∧ P1 k es → P0 k (Let t es e)) ∧
            (∀ (k : Nat) (t : tra) (p : op) (es : List exp),
                (∀ (k' : Nat), k' = check_size_op k p (LENGTH es) ∧ ¬k' = 0 → P1 k' es) → P0 k (Op t p es)) ∧
              (∀ (k : Nat) (t : tra) (e : exp), P0 k e → P0 k (Raise t e)) ∧
                (∀ (k : Nat) (t : tra) (e : exp), P0 k e → P0 k (Tick t e)) ∧
                  (∀ (k : Nat) (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat) (e : exp),
                      P0 k (Fn v0 v1 v2 v3 e)) ∧
                    (∀ (k : Nat) (t : tra) (e1 e2 : exp),
                        (∀ (k' : Nat), k' = check_size k e1 ∧ ¬k' = 0 → P0 k' e2) ∧ P0 k e1 → P0 k (Handle t e1 e2)) ∧
                      (∀ (k : Nat) (v4 : tra) (v5 v6 : Nat) (es : List exp), P0 k (Call v4 v5 v6 es)) ∧
                        (∀ (k : Nat) (v7 : tra) (v8 : Option Nat) (e : exp) (es : List exp),
                            (∀ (k' : Nat), k' = check_size (k - 1) e ∧ ¬k' = 0 → P1 k' es) ∧ P0 (k - 1) e →
                              P0 k (App v7 v8 e es)) ∧
                          (∀ (k : Nat) (v9 : List mlstring) (v10 : Option Nat) (v11 : Option (List Nat))
                              (fns : List (Nat × exp)) (e : exp), P0 k (Letrec v9 v10 v11 fns e)) ∧
                            (∀ (k : Nat), P1 k []) ∧
                              ∀ (k : Nat) (x : exp) (xs : List exp),
                                (∀ (k' : Nat), k' = check_size k x ∧ ¬k' = 0 → P1 k' xs) ∧ P0 k x → P1 k (x :: xs)) →
      (∀ (v0 : Nat) (v1 : exp), P0 v0 v1) ∧ ∀ (v0 : Nat) (v1 : List exp), P1 v0 v1 := by
  rintro ⟨hv, hi, hl, ho, hr, ht, hf, hh, hc, ha, hrec, hn, hcons⟩
  suffices h : (∀ e, ∀ k, P0 k e) ∧ (∀ es, ∀ k, P1 k es) from
    ⟨fun k e => h.1 e k, fun k es => h.2 es k⟩
  apply can_interpret_ind (fun e => ∀ k, P0 k e) (fun es => ∀ k, P1 k es)
  repeat' apply And.intro
  all_goals intros
  all_goals
        first | apply hv | apply hi | apply hl | apply ho | apply hr | apply ht
              | apply hf | apply hh | apply hc | apply ha | apply hrec | apply hn | apply hcons
  all_goals grind only

/- HOL4: clos_interp_check_size_ind -/
theorem clos_interp_check_size_ind_thm : clos_interp_check_size_ind := by
  rintro P0 P1 ⟨h0,h1⟩
  suffices h : (∀ e, ∀ k, P0 k e) ∧ (∀ es, ∀ k, P1 k es) from
    ⟨fun k e => h.1 e k, fun k es => h.2 es k⟩
  apply can_interpret_ind (fun e => ∀ k, P0 k e) (fun es => ∀ k, P1 k es)
  repeat' apply And.intro
  all_goals intros
  all_goals first | apply h0 | apply h1
  all_goals intros
  all_goals try simp only [reduceCtorEq, false_implies, true_and, and_true]
  all_goals grind only

end from_flatProg
