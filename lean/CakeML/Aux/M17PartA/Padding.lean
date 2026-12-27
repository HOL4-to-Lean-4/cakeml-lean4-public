import CakeML.Compiler.Backend.Semantics.TargetProps

namespace Aux.M17PartA

open HOL targetProps asmSem targetSem

theorem disjoint_prefix {α β γ : Type} (c : machine_config α β γ)
    (s1 : asm_state α) (l1 l2 : Nat) :
    ffi_entry_pcs_disjoint c s1 l1 ∧ l2 ≤ l1 → ffi_entry_pcs_disjoint c s1 l2 := by
  rintro ⟨h, le⟩
  funext x
  have hx := congrFun h x
  simp only [INTER, EMPTY, GSPEC, Prod.mk.injEq, true_iff, eq_iff_iff, iff_false] at hx ⊢
  rintro ⟨hm, a, e, ha⟩
  exact hx ⟨hm, a, e, Nat.lt_of_lt_of_le ha le⟩

theorem disjoint_suffix {α β γ : Type} (c : machine_config α β γ)
    (s t : asm_state α) (n m : Nat)
    (h : ffi_entry_pcs_disjoint c s (n + m)) (hp : t.pc = s.pc + n2w n) :
    ffi_entry_pcs_disjoint c t m := by
  funext x
  have hx := congrFun h x
  simp only [INTER, EMPTY, GSPEC, Prod.mk.injEq, true_iff, eq_iff_iff, iff_false] at hx ⊢
  rintro ⟨hm, a, e, ha⟩
  apply hx
  refine ⟨hm, n + a, ?_, Nat.add_lt_add_left ha n⟩
  simpa only [word_add, hp, Aux.n2w_add'] using e

theorem padding_effect {α : Type} (s : asm_state α) (i : asm.asm) (pc pc' : word α)
    (h : ∀ x, i ≠ asm.Call x) :
    asmSem.asm i pc' s = asmSem.asm i pc s ∨
      ((asmSem.asm i pc s).pc = pc ∧
       asmSem.asm i pc' s = upd_pc pc' (asmSem.asm i pc s)) := by
  cases i with
  | Call x => exact False.elim (h x rfl)
  | JumpCmp cmp r ri l =>
    simp only [asmSem.asm]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩
  | Inst _ | Loc _ _ => exact Or.inr ⟨rfl, rfl⟩
  | Jump _ | JumpReg _ => exact Or.inl rfl

theorem padding_length {α : Type} (n : Nat) (bytes : List α) :
    LENGTH (FLAT (REPLICATE n bytes)) = n * LENGTH bytes := by
  induction n with
  | zero => simp [REPLICATE, FLAT, LENGTH]
  | succ n ih =>
    simp only [REPLICATE, FLAT, LENGTH, List.length_append, Nat.succ_mul] at ih ⊢
    rw [ih, Nat.add_comm]

end Aux.M17PartA
