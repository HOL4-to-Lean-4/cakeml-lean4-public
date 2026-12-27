import CakeML.Compiler.Backend.StackRawcall
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Aux.PartA.Spt

namespace Aux.M20PartN
open HOL stackLang stackProps stack_rawcall sptree

theorem seq_result (i : spt Nat) (a b fallback : prog) :
    comp_seq a b i fallback = fallback ∨
    ∃ d, domain i d ∧ get_code_labels (.Seq a b) (d, 0) ∧
      (∀ x, get_code_labels (comp_seq a b i fallback) x → x = (d, 1)) ∧
      (∀ n, stack_get_handler_labels n (comp_seq a b i fallback) = stack_get_handler_labels n (.Seq a b)) := by
  unfold comp_seq
  split
  · rename_i k d h
    split
    · exact .inl rfl
    · rename_i l hl
      right
      refine ⟨d, (Aux.domain_iff _ _).mpr ⟨l, hl⟩, ?_⟩
      unfold dest_case at h
      split at h <;> simp at h
      rcases h with ⟨rfl,rfl⟩
      split <;> (try split) <;>
        simp [get_code_labels, stack_get_handler_labels, UNION, INSERT, EMPTY]
      all_goals funext x <;> simp [UNION, EMPTY]
  · exact .inl rfl

theorem comp_handlers (i : spt Nat) (n : Nat) (p : prog) :
    stack_get_handler_labels n (comp i p) = stack_get_handler_labels n p := by
  fun_induction comp i p
  case case1 a b ih₁ ih₂ =>
    rcases seq_result i a b (.Seq (comp i a) (comp i b)) with h | ⟨d, _, _, _, h⟩
    · rw [h]
      simp [stack_get_handler_labels, ih₁, ih₂]
    · exact h n
  all_goals simp [stack_get_handler_labels, *]

theorem top_handlers (i : spt Nat) (n : Nat) (p : prog) :
    stack_get_handler_labels n (comp_top i p) = stack_get_handler_labels n p := by
  cases p <;> try exact comp_handlers i n _
  simp [comp_top, stack_get_handler_labels, comp_handlers]

def shifted (i : spt Nat) (a b : Nat) (p : prog) : Prop :=
  get_code_labels p (a,b) ∨
    (get_code_labels p (a,0) ∧ b = 1 ∧ domain i a)

theorem comp_refs (i : spt Nat) (a b : Nat) (p : prog) :
    get_code_labels (comp i p) (a,b) → shifted i a b p := by
  fun_induction comp i p
  case case1 p q hp hq =>
    rcases seq_result i p q (.Seq (comp i p) (comp i q)) with h | ⟨d, hd, href, eq, _⟩
    · rw [h]
      simp only [shifted, get_code_labels, UNION] at *
      grind
    · intro hx
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq _ hx)
      exact .inr ⟨href, rfl, hd⟩
  all_goals simp only [shifted, get_code_labels, UNION] at * <;> grind

theorem top_refs (i : spt Nat) (a b : Nat) (p : prog) :
    get_code_labels (comp_top i p) (a,b) → shifted i a b p := by
  cases p <;> try exact comp_refs i a b _
  rename_i p q
  have hp := comp_refs i a b p
  have hq := comp_refs i a b q
  simp only [comp_top, shifted, get_code_labels, UNION] at *
  grind

theorem unshift (i : spt Nat) (a b : Nat) (p : prog) (h : shifted i a b p) :
    ∃ k, IN (a,k) (get_code_labels p) ∧ (¬b = k → b = 1 ∧ k = 0 ∧ IN a (domain i)) := by
  rcases h with h | ⟨h, e, d⟩
  · exact ⟨b, h, fun ne => (ne rfl).elim⟩
  · exact ⟨0, h, fun _ => ⟨e, rfl, d⟩⟩

end Aux.M20PartN
