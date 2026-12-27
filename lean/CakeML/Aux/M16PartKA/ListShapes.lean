import CakeML.Candle.Prover.CandleKernelProg

namespace Aux.M16PartKA

open HOL semanticPrimitives ast ml_translator

theorem listShape (c : env_ctor) (sa : shape_assert) (p : v → Prop) (w : v)
    (head : ∀ x, check_shape c sa x → p x) (hs : check_shape c (ListA sa) w) :
    ∃ l : List Unit, LIST_TYPE (K p) l w := by
  rw [check_shape] at hs
  cases hv : v_to_list w with
  | none => simp [hv] at hs
  | some vs =>
    rw [hv] at hs
    change EVERY (check_shape c sa) vs at hs
    induction vs generalizing w with
    | nil =>
      refine ⟨[], ?_⟩
      rw [LIST_TYPE]
      rw [v_to_list.eq_def] at hv
      split at hv <;> (try split at hv) <;> try contradiction
      · subst_vars
        rfl
      · split at hv <;> cases hv
    | cons x xs ih =>
      rw [v_to_list.eq_def] at hv
      split at hv <;> (try split at hv) <;> try contradiction
      · cases hv
      split at hv <;> try contradiction
      rename_i _ st y z hst _ ys hys
      obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj hv)
      obtain ⟨l, hl⟩ := ih z hys hs.2
      refine ⟨() :: l, ?_⟩
      rw [LIST_TYPE]
      subst st
      exact ⟨y, z, rfl, head y hs.1, hl⟩

theorem pairShape (c : env_ctor) (sa : shape_assert) (p : v → Prop) (w : v)
    (head : ∀ x, check_shape c sa x → p x) (hs : check_shape c (TupleA [sa, sa]) w) :
    PAIR_TYPE (K p) (K p) ((), ()) w := by
  cases w <;> simp only [check_shape] at hs
  case Conv st vs =>
    cases st <;> simp only at hs
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [check_shapes, and_true, and_false] at hs
    exact ⟨x, y, rfl, head x hs.1, head y hs.2⟩

end Aux.M16PartKA
