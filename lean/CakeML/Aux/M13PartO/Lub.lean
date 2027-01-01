import CakeML.Aux.PartA.PrefixLub
import CakeML.Prelude.PrefixLub
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Aux.M12PartC.Tree

/-! The least upper bound of a growing sequence of finite traces is above each of them. -/

open Classical
noncomputable section
namespace Aux.M13PartO
open HOL

theorem option_some_spec {β : Type} {P : β → Prop} {x : β} (h : HOL.option_some P = some x) : P x := by
  unfold HOL.option_some at h
  split at h
  · rename_i h'
    cases h
    exact @Classical.epsilon_spec _ P h'
  · cases h

theorem lub_from {β : Type} (f : Nat → List β) (mono : ∀ i j, i ≤ j → f i <+: f j) (a : List β) (k : Nat)
    (ha : a <+: f k) :
    LPREFIX (llist.fromList a) (build_lprefix_lub (IMAGE (fun k => llist.fromList (f k)) UNIV)) := by
  have lp : ∀ x y : List β, x <+: y → LPREFIX (llist.fromList x) (llist.fromList y) := by
    intro x y h
    rw [_root_.Aux.M5PartC.belowIff, _root_.Aux.M5PartC.belowList]
    exact (_root_.Aux.isPREFIX_iff _ _).2 h
  have hc : lprefix_chain (IMAGE (fun k => llist.fromList (f k)) UNIV) := by
    rintro _ _ ⟨i, rfl, _⟩ ⟨j, rfl, _⟩
    rcases Nat.le_total i j with h | h
    · exact Or.inl (lp _ _ (mono _ _ h))
    · exact Or.inr (lp _ _ (mono _ _ h))
  have hl : lprefix_lub (IMAGE (fun k => llist.fromList (f k)) UNIV)
      (build_lprefix_lub (IMAGE (fun k => llist.fromList (f k)) UNIV)) :=
    _root_.Aux.PrefixLub.build_lprefix_lub_thm hc
  have h1 := hl.1 (llist.fromList (f k)) ⟨k, rfl, trivial⟩
  have h2 := lp _ _ ha
  rw [_root_.Aux.M5PartC.belowIff] at h1 h2 ⊢
  exact fun n b h => h1 n b (h2 n b h)

end Aux.M13PartO
