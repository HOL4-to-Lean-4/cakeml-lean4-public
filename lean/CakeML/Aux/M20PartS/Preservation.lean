import CakeML.Compiler.Backend.StackRawcall

namespace Aux.M20PartS

open HOL stackLang stack_rawcall

-- Only a direct tail call following StackFree can change the shape of a sequence.
theorem direct {p q : prog} {k d : Nat} (h : dest_case p q = some (k, d)) :
    p = .StackFree k ∧ q = .Call none (.inl d) none := by
  unfold dest_case at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · contradiction

-- It suffices to check the three replacements and congruence on the
-- constructors whose subprograms the pass visits.
theorem preserves {α : Sort _} (F : prog → α) (i : spt Nat) (p : prog)
    (raw : ∀ k d n,
      let src := prog.Seq (.StackFree k) (.Call none (.inl d) none)
      F (.RawCall d) = F src ∧
      F (.Seq (.StackFree n) (.RawCall d)) = F src ∧
      F (.Seq .Tick (.Seq (.StackAlloc n) (.RawCall d))) = F src)
    (seq : ∀ a b, F (comp i a) = F a → F (comp i b) = F b →
      F (.Seq (comp i a) (comp i b)) = F (.Seq a b))
    (branch : ∀ c r ri a b, F (comp i a) = F a → F (comp i b) = F b →
      F (.If c r ri (comp i a) (comp i b)) = F (.If c r ri a b))
    (loop : ∀ a, F (comp i a) = F a → F (.Loop (comp i a)) = F (.Loop a))
    (ret : ∀ a r x y d, F (comp i a) = F a →
      F (.Call (some (comp i a, r, x, y)) d none) = F (.Call (some (a, r, x, y)) d none))
    (handler : ∀ a r x y d b u v, F (comp i a) = F a → F (comp i b) = F b →
      F (.Call (some (comp i a, r, x, y)) d (some (comp i b, u, v))) =
      F (.Call (some (a, r, x, y)) d (some (b, u, v)))) :
    F (comp i p) = F p ∧ F (comp_top i p) = F p := by
  have ih (q : prog) (lt : sizeOf q < sizeOf p) :=
    (preserves F i q raw seq branch loop ret handler).1
  cases p
  case Seq a b =>
    have same := seq a b (ih a (by simp <;> omega)) (ih b (by simp <;> omega))
    simp only [comp_top, comp]
    refine ⟨?_, same⟩
    unfold comp_seq
    split
    · rename_i k d hd
      obtain ⟨rfl, rfl⟩ := direct hd
      split
      · exact same
      · rename_i l _
        split
        · exact (raw k d 0).1
        · split
          · exact (raw k d (k - l)).2.1
          · exact (raw k d (l - k)).2.2
    · exact same
  case If c r ri a b =>
    simp only [comp_top, comp, and_self]
    exact branch c r ri a b (ih a (by simp <;> omega)) (ih b (by simp <;> omega))
  case Loop a =>
    simp only [comp_top, comp, and_self]
    exact loop a (ih a (by simp))
  case Call retInfo d exc =>
    rcases retInfo with _ | ⟨a, r, x, y⟩
    · simp [comp_top, comp]
    rcases exc with _ | ⟨b, u, v⟩
    · simp only [comp_top, comp, and_self]
      exact ret a r x y d (ih a (by simp <;> omega))
    · simp only [comp_top, comp, and_self]
      exact handler a r x y d b u v (ih a (by simp <;> omega)) (ih b (by simp <;> omega))
  all_goals simp [comp_top, comp]
termination_by sizeOf p

end Aux.M20PartS
