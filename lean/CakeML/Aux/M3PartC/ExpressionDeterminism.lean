import CakeML.Semantics.AltSemantics.BigStep

namespace Aux.M3PartC
open HOL ast semanticPrimitives bigStep Classical

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem expression_determinism {φ : Type} :
    (∀ ck env s e r1, bigStep.evaluate (φ := φ) ck env s e r1 → (∀ r2, bigStep.evaluate (φ := φ) ck env s e r2 →
      r1 = r2)) ∧ (∀ ck env s es r1, bigStep.evaluate_list (φ := φ) ck env s es r1 →
      (∀ r2, bigStep.evaluate_list (φ := φ) ck env s es r2 → r1 = r2)) ∧ (∀ ck env s v pes err_v r1, bigStep.evaluate_match
      (φ := φ) ck env s v pes err_v r1 → (∀ r2, bigStep.evaluate_match (φ := φ) ck env s v pes err_v r2 →
      r1 = r2)) := by
  have expr : ∀ ck env s e r1, bigStep.evaluate (φ := φ) ck env s e r1 →
      ∀ r2, bigStep.evaluate ck env s e r2 → r1 = r2 := by
    intro ck
    apply evaluate.rec (motive_1 := fun en s e r _ => ∀ r', evaluate ck en s e r' → r = r')
      (motive_2 := fun en s e r _ => ∀ r', evaluate_list ck en s e r' → r = r')
      (motive_3 := fun en s v ps err r _ => ∀ r', evaluate_match ck en s v ps err r' → r = r')
    all_goals intros; rename_i other; cases other
    all_goals try rfl
    all_goals try contradiction
    all_goals try
      have arity := congrArg (@List.length v) (show REVERSE _ = [_,_] from by assumption)
      simp only [REVERSE,List.length_reverse,List.length_cons,List.length_nil] at arity
    all_goals first | (solve | grind (splits := 0)) | (by_cases hc : ck <;> simp_all only [if_pos,if_neg] <;> grind)
  refine ⟨expr,?_,?_⟩
  · intro ck en s es
    induction es generalizing s with
    | nil => intro r h r' h'; cases h; cases h'; rfl
    | cons e es ih =>
      intro r h r' h'
      cases h <;> cases h' <;> grind
  · intro ck en s v ps err
    induction ps with
    | nil => intro r h r' h'; cases h; cases h'; rfl
    | cons p ps ih =>
      intro r h r' h'
      cases h <;> cases h' <;> grind

end Aux.M3PartC
