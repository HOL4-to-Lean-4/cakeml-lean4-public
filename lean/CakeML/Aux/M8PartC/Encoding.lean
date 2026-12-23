import CakeML.Basis.Pure.BasisCvSaved
import CakeML.Semantics.Proofs.SourceCv
import CakeML.Prelude.CvInference

namespace Aux.M8PartC
open HOL source_cv «namespace» basis_cv mlstring

theorem modules {α β γ : Type} (a : α → cv) (b : β → cv) (c : γ → cv)
    (xs : List (α × «namespace».namespace α β γ)) :
    from_namespace_namespace_namespace___1 a b c xs =
    from_list (from_pair a (from_namespace_namespace_namespace a b c)) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p
    rw [from_namespace_namespace_namespace___1, ih]
    rfl

theorem lookup {α β : Type} {a : α → cv} {t : cv → α} (ht : from_to a t)
    (b : β → cv) (xs : List (α × β)) (x : α) :
    cv_ALOOKUP (from_list (from_pair a b) xs) (a x) = from_option b (ALOOKUP xs x) := by
  have hi : Function.Injective a := Function.LeftInverse.injective ht
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨y,v⟩
    by_cases h : y = x <;>
      simp [from_list, from_pair, cv_ALOOKUP, hi.eq_iff, ALOOKUP, h, Ne.symm,
        from_option, ih, eq_comm]

theorem stringInverse : from_to from_mlstring_mlstring_mlstring to_mlstring_mlstring := by
  rintro ⟨cs⟩
  simp only [to_mlstring_mlstring, from_mlstring_mlstring_mlstring, cv_snd]
  congr 1
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    simp [from_list, to_list, to_char, from_char, c2n, CHR, ORD, x.val.isLt, ih]

theorem genZero {α : Type} (f : Nat → α) (n : Nat) : GENLIST f n = genlist 0 f n := by
  have step : ∀ i n, genlist i f (n+1) = genlist i f n ++ [f (i+n)] := by
    intro i k
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [genlist, ih, genlist]
      simp [Nat.add_assoc, Nat.add_comm 1]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GENLIST, ih, step, Nat.zero_add]
    generalize genlist 0 f n = xs
    induction xs <;> simp_all only [SNOC, List.cons_append, List.nil_append]

end Aux.M8PartC
