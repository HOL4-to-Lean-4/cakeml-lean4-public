import CakeML.Compiler.Backend.WordAlloc

noncomputable section
namespace Aux.M12PartA
open HOL word_alloc

theorem merge_swap (ls : List Nat) (ssaL ssaR : num_map Nat) (na : Nat) :
    let q := merge_moves ls ssaL ssaR na
    merge_moves ls ssaR ssaL na = (q.2.1,q.1,q.2.2.1,q.2.2.2.2,q.2.2.2.1) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
      simp only [merge_moves]
      generalize hq : merge_moves xs ssaL ssaR na = q at ih ⊢
      obtain ⟨l,r,n,sl,sr⟩ := q
      dsimp only at ih
      rw [ih]
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;> simp only
      all_goals first | rfl | (rename_i a b; by_cases he : a = b <;> simp [he,eq_comm])

theorem priority_swap (prio : Option (Sum Unit Unit)) (b : Bool) :
    priority (prio.map Sum.swap) b = priority prio (!b) := by
  cases prio with
  | none => cases b <;> rfl
  | some p => cases p <;> cases b <;> rfl

theorem fake_swap (prio : Option (Sum Unit Unit)) (ls : List Nat)
    (ssaL ssaR : num_map Nat) (na : Nat) :
    let q := fake_moves prio ls ssaL ssaR na
    fake_moves (prio.map Sum.swap) ls ssaR ssaL na =
      (q.2.1,q.1,q.2.2.1,q.2.2.2.2,q.2.2.2.1) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
      simp only [fake_moves]
      generalize hq : fake_moves prio xs ssaL ssaR na = q at ih ⊢
      obtain ⟨l,r,n,sl,sr⟩ := q
      dsimp only at ih
      rw [ih]
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;>
        simp [priority_swap]

end Aux.M12PartA
