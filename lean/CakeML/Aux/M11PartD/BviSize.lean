import CakeML.Compiler.Backend.Bvi

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL bvi

/-- The fuelled size functions are monotone in the fuel. -/
theorem expSizeFuel_mono : ∀ n,
    (∀ (e : bvi.exp) m, n ≤ m → bvi.exp_size_fuel n e ≤ bvi.exp_size_fuel m e) ∧
    (∀ (xs : List bvi.exp) m, n ≤ m → bvi.exps_size_fuel n xs ≤ bvi.exps_size_fuel m xs) := by
  intro n
  induction n with
  | zero =>
      constructor
      · intro e m _
        simp [bvi.exp_size_fuel]
      · intro xs m _
        cases xs <;> simp [bvi.exps_size_fuel]
  | succ n ih =>
      obtain ⟨ih1,ih2⟩ := ih
      constructor
      · intro e m hm
        obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
        have hm' : n ≤ m := by omega
        cases e with
        | Var k => simp [bvi.exp_size_fuel]
        | If a b c =>
            have h1 := ih1 a m hm'
            have h2 := ih1 b m hm'
            have h3 := ih1 c m hm'
            simp only [bvi.exp_size_fuel]
            omega
        | Let xs e =>
            have h1 := ih2 xs m hm'
            have h2 := ih1 e m hm'
            simp only [bvi.exp_size_fuel]
            omega
        | Raise e =>
            have h1 := ih1 e m hm'
            simp only [bvi.exp_size_fuel]
            omega
        | Tick e =>
            have h1 := ih1 e m hm'
            simp only [bvi.exp_size_fuel]
            omega
        | Call k d xs h =>
            have h1 := ih2 xs m hm'
            simp only [bvi.exp_size_fuel]
            cases h with
            | none => simp only [option_size]; omega
            | some e =>
                have h2 := ih1 e m hm'
                simp only [option_size]
                omega
        | Force k v => simp [bvi.exp_size_fuel]
        | Op o xs =>
            have h1 := ih2 xs m hm'
            simp only [bvi.exp_size_fuel]
            omega
        | LetCall r t d xs e =>
            have h1 := ih2 xs m hm'
            have h2 := ih1 e m hm'
            simp only [bvi.exp_size_fuel]
            omega
        | Return xs =>
            have h1 := ih2 xs m hm'
            simp only [bvi.exp_size_fuel]
            omega
      · intro xs m hm
        obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
        have hm' : n ≤ m := by omega
        cases xs with
        | nil => simp [bvi.exps_size_fuel]
        | cons x xs =>
            have h1 := ih1 x m hm'
            have h2 := ih2 xs m hm'
            simp only [bvi.exps_size_fuel]
            omega

theorem expSize_binop (o : closLang.op) (a b : bvi.exp) :
    bvi.exp_size a + bvi.exp_size b < bvi.exp_size (.Op o [a,b]) := by
  unfold bvi.exp_size
  have ha := (expSizeFuel_mono (sizeOf a + 1)).1 a (sizeOf (bvi.exp.Op o [a,b]) - 1)
    (by simp; omega)
  have hb := (expSizeFuel_mono (sizeOf b + 1)).1 b (sizeOf (bvi.exp.Op o [a,b]) - 2)
    (by simp; omega)
  obtain ⟨k,hk⟩ : ∃ k, sizeOf (bvi.exp.Op o [a,b]) = k + 2 :=
    ⟨sizeOf (bvi.exp.Op o [a,b]) - 2, by simp; omega⟩
  rw [hk] at ha hb ⊢
  simp only [bvi.exp_size_fuel,bvi.exps_size_fuel,Nat.add_sub_cancel,
    show k + 2 - 1 = k + 1 from rfl] at ha hb ⊢
  omega

end Aux.M11PartD
