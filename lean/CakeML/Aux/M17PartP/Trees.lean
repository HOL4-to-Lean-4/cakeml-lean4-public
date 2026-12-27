import CakeML.Aux.PartA.Spt

namespace Aux.M17PartP
open HOL sptree

variable {α : Type}

theorem empty_tree (a : spt α) (h : ∀ k, lookup k a = none) : mk_wf a = LN := by
  induction a with
  | LN => rfl
  | LS x => simpa [lookup_LS_zero] using h 0
  | BS l x r => simpa [lookup_BS_zero] using h 0
  | BN l r il ir =>
    rw [forall_key] at h
    simp only [lookup_BN_odd, lookup_BN_even] at h
    rw [mk_wf, il h.2.2, ir h.2.1]
    rfl

theorem canonical (a b : spt α) (h : ∀ k, lookup k a = lookup k b) :
    mk_wf a = mk_wf b := by
  induction a generalizing b with
  | LN =>
    exact (empty_tree b fun k => (h k).symm.trans (lookup_LN k)).symm
  | LS x =>
    cases b <;> rw [forall_key] at h <;>
      simp only [lookup_LN, lookup_LS_zero, lookup_LS_even, lookup_LS_odd,
      lookup_BN_zero, lookup_BN_even, lookup_BN_odd, lookup_BS_zero, lookup_BS_even,
      lookup_BS_odd, Option.some.injEq, reduceCtorEq, mk_wf] at h ⊢
    all_goals try exact h.1.elim
    · rw [h.1]
    · rw [h.1, empty_tree _ (fun k => (h.2.2 k).symm), empty_tree _ (fun k => (h.2.1 k).symm)]
      rfl
  | BN l r il ir =>
    cases b <;> rw [forall_key] at h <;>
      simp only [lookup_LN, lookup_LS_zero, lookup_LS_even, lookup_LS_odd,
      lookup_BN_zero, lookup_BN_even, lookup_BN_odd, lookup_BS_zero, lookup_BS_even,
      lookup_BS_odd, reduceCtorEq, mk_wf] at h ⊢
    all_goals try exact h.1.elim
    · rw [empty_tree l h.2.2, empty_tree r h.2.1]
      rfl
    · rw [il _ h.2.2, ir _ h.2.1]
  | BS l x r il ir =>
    cases b <;> rw [forall_key] at h <;>
      simp only [lookup_LN, lookup_LS_zero, lookup_LS_even, lookup_LS_odd,
      lookup_BN_zero, lookup_BN_even, lookup_BN_odd, lookup_BS_zero, lookup_BS_even,
      lookup_BS_odd, Option.some.injEq, reduceCtorEq, mk_wf] at h ⊢
    all_goals try exact h.1.elim
    · rw [empty_tree l h.2.2, empty_tree r h.2.1, h.1]
      rfl
    · rw [il _ h.2.2, ir _ h.2.1, h.1]

end Aux.M17PartP
