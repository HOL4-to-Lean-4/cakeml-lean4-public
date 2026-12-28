import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs

open HOL Classical
namespace Aux.M19PartF

theorem numNat (n : Nat) : Num (int_of_num n) = n := by
  have h := Classical.epsilon_spec (p := fun m : Nat =>
    if 0 ≤ int_of_num n then int_of_num n = (m : Int) else int_of_num n = -(m : Int))
    ⟨n, by simp [int_of_num]⟩
  rw [if_pos (Int.natCast_nonneg _)] at h
  exact (Int.ofNat_inj.mp h).symm

theorem natWord {α : Type} (n : Nat) : (i2w (int_of_num n) : word α) = n2w n := by
  rw [i2w, if_neg (Int.not_lt.mpr (Int.natCast_nonneg _)), numNat]

open dataSem semanticPrimitives

def GoodCmp (c : cmp_result) : Prop :=
  ∀ r, c = Cmp_val r → r = -int_of_num 1 ∨ r = int_of_num 0 ∨ r = int_of_num 1

theorem goodIte (p : Prop) [Decidable p] (x y : cmp_result) (hx : GoodCmp x) (hy : GoodCmp y) :
    GoodCmp (if p then x else y) := by split <;> assumption

theorem goodRef {α : Type} (refs : spt (bvlSem.ref α)) (a b : Prop) (n m : Nat) :
    GoodCmp (do_cmp refs (.RefPtr a n) (.RefPtr b m)) := by
  rw [do_cmp]
  split
  · rcases sptree.lookup m refs with _ | (_ | _ | _ | _) <;>
      rcases sptree.lookup n refs with _ | (_ | _ | _ | _)
    all_goals
      simp [GoodCmp, compare_lit, int_of_num]
      <;> grind
  · simp [GoodCmp]

mutual
theorem goodVal {α : Type} (refs : spt (bvlSem.ref α)) (x y : dataSem.v) :
    GoodCmp (do_cmp refs x y) := by
  cases x <;> cases y
  all_goals try exact goodRef refs _ _ _ _
  all_goals rw [do_cmp] <;> try simp [GoodCmp]
  all_goals try
    rename_i _ t xs _ u ys
    have ih := goodList refs xs ys
    unfold GoodCmp at ih
  all_goals simp [compare_int, int_of_num] <;> grind
termination_by sizeOf x

theorem goodList {α : Type} (refs : spt (bvlSem.ref α)) (xs ys : List dataSem.v) :
    GoodCmp (do_cmp_list refs xs ys) := by
  cases xs <;> cases ys <;> rw [do_cmp_list]
  all_goals try simp [GoodCmp]
  rename_i x xs y ys
  have ih := goodVal refs x y
  have it := goodList refs xs ys
  unfold GoodCmp at ih it
  grind
termination_by sizeOf xs
end

end Aux.M19PartF
