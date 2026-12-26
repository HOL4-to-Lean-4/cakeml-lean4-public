import CakeML.Compiler.Backend.Bvi

open Classical
noncomputable section
namespace Aux.M11PartC
open HOL bvi closLang

theorem bvi_size_fuel : ∀ n : Nat,
    (∀ (e : bvi.exp) m, sizeOf e < n → sizeOf e < m → exp_size_fuel n e = exp_size_fuel m e) ∧
    (∀ (xs : List bvi.exp) m, sizeOf xs < n → sizeOf xs < m → exps_size_fuel n xs = exps_size_fuel m xs) := by
  intro n
  induction n with
  | zero => constructor <;> intros <;> omega
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro e m h1 h2
      cases m with
      | zero => omega
      | succ m =>
        cases e with
        | Var k => simp only [exp_size_fuel]
        | If a b c =>
          simp only [bvi.exp.If.sizeOf_spec] at h1 h2
          simp only [exp_size_fuel]
          rw [ih1 a m (by omega) (by omega), ih1 b m (by omega) (by omega), ih1 c m (by omega) (by omega)]
        | Let xs a =>
          simp only [bvi.exp.Let.sizeOf_spec] at h1 h2
          simp only [exp_size_fuel]
          rw [ih1 a m (by omega) (by omega), ih2 xs m (by omega) (by omega)]
        | Raise a =>
          simp only [bvi.exp.Raise.sizeOf_spec] at h1 h2
          simp only [exp_size_fuel]
          rw [ih1 a m (by omega) (by omega)]
        | Tick a =>
          simp only [bvi.exp.Tick.sizeOf_spec] at h1 h2
          simp only [exp_size_fuel]
          rw [ih1 a m (by omega) (by omega)]
        | Call k d xs h =>
          simp only [bvi.exp.Call.sizeOf_spec] at h1 h2
          simp only [exp_size_fuel]
          rw [ih2 xs m (by omega) (by omega)]
          cases h with
          | none => rfl
          | some a =>
            simp only [Option.some.sizeOf_spec] at h1 h2
            have := ih1 a m (by omega) (by omega)
            simp only [option_size, this]
        | Force a b => simp only [exp_size_fuel]
        | Op o xs =>
          simp only [bvi.exp.Op.sizeOf_spec] at h1 h2
          simp only [exp_size_fuel]
          rw [ih2 xs m (by omega) (by omega)]
        | LetCall r t d xs a =>
          simp only [bvi.exp.LetCall.sizeOf_spec] at h1 h2
          simp only [exp_size_fuel]
          rw [ih1 a m (by omega) (by omega), ih2 xs m (by omega) (by omega)]
        | Return xs =>
          simp only [bvi.exp.Return.sizeOf_spec] at h1 h2
          simp only [exp_size_fuel]
          rw [ih2 xs m (by omega) (by omega)]
    · intro xs m h1 h2
      cases m with
      | zero => omega
      | succ m =>
        cases xs with
        | nil => simp only [exps_size_fuel]
        | cons x xs =>
          simp only [List.cons.sizeOf_spec] at h1 h2
          simp only [exps_size_fuel]
          rw [ih1 x m (by omega) (by omega), ih2 xs m (by omega) (by omega)]

theorem bvi_exp_fuel (n : Nat) (e : bvi.exp) (h : sizeOf e < n) : exp_size_fuel n e = bvi.exp_size e :=
  (bvi_size_fuel n).1 e _ h (Nat.lt_succ_self _)

theorem bvi_exps_fuel (n : Nat) (xs : List bvi.exp) (h : sizeOf xs < n) :
    exps_size_fuel n xs = HOL.list_size bvi.exp_size xs := by
  induction xs generalizing n with
  | nil => simp only [exps_size_fuel, HOL.list_size]
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.cons.sizeOf_spec] at h
      simp only [exps_size_fuel, HOL.list_size]
      rw [bvi_exp_fuel n x (by omega), ih n (by omega)]

theorem bvi_size_Var (k : Nat) : bvi.exp_size (.Var k) = 1 + k := by
  simp only [bvi.exp_size, exp_size_fuel]

theorem bvi_size_If (a b c : bvi.exp) :
    bvi.exp_size (.If a b c) = 1 + bvi.exp_size a + bvi.exp_size b + bvi.exp_size c := by
  rw [bvi.exp_size]; simp only [exp_size_fuel, bvi.exp.If.sizeOf_spec]
  rw [bvi_exp_fuel _ a (by omega), bvi_exp_fuel _ b (by omega), bvi_exp_fuel _ c (by omega)]

theorem bvi_size_Let (xs : List bvi.exp) (a : bvi.exp) :
    bvi.exp_size (.Let xs a) = 1 + HOL.list_size bvi.exp_size xs + bvi.exp_size a := by
  rw [bvi.exp_size]; simp only [exp_size_fuel, bvi.exp.Let.sizeOf_spec]
  rw [bvi_exp_fuel _ a (by omega), bvi_exps_fuel _ xs (by omega)]

theorem bvi_size_Raise (a : bvi.exp) : bvi.exp_size (.Raise a) = 1 + bvi.exp_size a := by
  rw [bvi.exp_size]; simp only [exp_size_fuel, bvi.exp.Raise.sizeOf_spec]
  rw [bvi_exp_fuel _ a (by omega)]

theorem bvi_size_Tick (a : bvi.exp) : bvi.exp_size (.Tick a) = 1 + bvi.exp_size a := by
  rw [bvi.exp_size]; simp only [exp_size_fuel, bvi.exp.Tick.sizeOf_spec]
  rw [bvi_exp_fuel _ a (by omega)]

theorem bvi_size_Call (k : Nat) (d : Option Nat) (xs : List bvi.exp) (h : Option bvi.exp) :
    bvi.exp_size (.Call k d xs h) =
      1 + k + option_size id d + HOL.list_size bvi.exp_size xs + option_size bvi.exp_size h := by
  rw [bvi.exp_size]; simp only [exp_size_fuel, bvi.exp.Call.sizeOf_spec]
  rw [bvi_exps_fuel _ xs (by omega)]
  cases h with
  | none => rfl
  | some a =>
    simp only [Option.some.sizeOf_spec, option_size]
    rw [bvi_exp_fuel _ a (by omega)]

theorem bvi_size_Force (a b : Nat) : bvi.exp_size (.Force a b) = 1 + a + b := by
  simp only [bvi.exp_size, exp_size_fuel]

theorem bvi_size_Op (o : closLang.op) (xs : List bvi.exp) :
    bvi.exp_size (.Op o xs) = 1 + closLang.op_size o + HOL.list_size bvi.exp_size xs := by
  rw [bvi.exp_size]; simp only [exp_size_fuel, bvi.exp.Op.sizeOf_spec]
  rw [bvi_exps_fuel _ xs (by omega)]

theorem bvi_size_LetCall (r t d : Nat) (xs : List bvi.exp) (a : bvi.exp) :
    bvi.exp_size (.LetCall r t d xs a) =
      1 + r + t + d + HOL.list_size bvi.exp_size xs + bvi.exp_size a := by
  rw [bvi.exp_size]; simp only [exp_size_fuel, bvi.exp.LetCall.sizeOf_spec]
  rw [bvi_exp_fuel _ a (by omega), bvi_exps_fuel _ xs (by omega)]

theorem bvi_size_Return (xs : List bvi.exp) :
    bvi.exp_size (.Return xs) = 1 + HOL.list_size bvi.exp_size xs := by
  rw [bvi.exp_size]; simp only [exp_size_fuel, bvi.exp.Return.sizeOf_spec]
  rw [bvi_exps_fuel _ xs (by omega)]

theorem list_size_append {α : Type} (f : α → Nat) (xs ys : List α) :
    HOL.list_size f (xs ++ ys) = HOL.list_size f xs + HOL.list_size f ys := by
  induction xs with
  | nil => simp [HOL.list_size]
  | cons x xs ih => simp only [List.cons_append, HOL.list_size, ih]; omega

end Aux.M11PartC
