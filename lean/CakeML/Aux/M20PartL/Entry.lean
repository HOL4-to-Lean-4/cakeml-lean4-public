import CakeML.Aux.M20PartL.Flow
open HOL stackSem
namespace Aux.M20PartL

theorem resolve {α β γ : Type} (n : Nat) (s u : state α β γ) (r : Option (result α))
    (he : evaluate (.Call none (.inl n) none,s) = (r,u))
    (hn : r ≠ some .Error) :
    (s.clock = 0 ∧ r = some .TimeOut ∧ u.ffi = s.ffi) ∨
    ∃ p md, sptree.lookup n s.code = some (p,md) ∧ evaluate (p,dec_clock s) = (r,u) := by
  rw [evaluate_def] at he
  cases hl : sptree.lookup n s.code with
  | none => simp [find_code,hl] at he; exact (hn he.1.symm).elim
  | some pm =>
    rcases pm with ⟨p,md⟩
    simp only [find_code,hl,Option.map,Option.isSome_none,Bool.false_eq_true,if_false] at he
    split at he
    · cases he
      exact .inl ⟨by assumption,rfl,rfl⟩
    · right
      refine ⟨p,md,rfl,?_⟩
      split at he
      · cases he
        contradiction
      · exact he

theorem timeout {α β γ : Type} (s : labSem.state α β γ) (h : s.clock = 0) :
    labSem.evaluate s = (.TimeOut,s) := by
  rw [labSem.evaluate,if_pos h]

end Aux.M20PartL
