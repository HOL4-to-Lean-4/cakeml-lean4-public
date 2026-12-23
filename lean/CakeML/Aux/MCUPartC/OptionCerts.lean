/-
  Auxiliary (part C of the saved certificates): certificates of functions of `OptionProg` that the
  integer functions use, and a conversion of integers to natural numbers.
-/
import CakeML.Basis.OptionProg
import CakeML.Aux.MCUPartC.Tactic

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open _root_.Aux.M7PartE (Ap clA funA)

variable {α β γ : Type}

theorem c_OptionProg_is_some_v (a : α → v → Prop) :
    Arrow (OPTION_TYPE a) BOOL IS_SOME OptionProg.is_some_v := by
  mc [] <;> simp [IS_SOME]

theorem c_OptionProg_the_v (a : α → v → Prop) (x : Option α) (h : x.isSome) :
    Ap (OPTION_TYPE a x) (a (x.get h)) OptionProg.the_v := by
  cases x with
  | none => cases h
  | some x => mc []

theorem c_OptionProg_option_map_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (OPTION_TYPE a) (OPTION_TYPE b)) Option.map OptionProg.option_map_v := by mc []

theorem c_OptionProg_option_map2_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow a (Arrow b c)) (Arrow (OPTION_TYPE a) (Arrow (OPTION_TYPE b) (OPTION_TYPE c)))
      OPTION_MAP2 OptionProg.option_map2_v := by
  refine clA fun f u hf => funA fun x u2 hx => funA fun y u3 hy => ?_
  mc [] <;> cases x <;> cases y <;> rename_i h <;> first
    | exact False.elim h.1
    | exact False.elim h.2
    | rfl
    | exact absurd ⟨trivial, trivial⟩ h

theorem intNat {i : Int} {w : v} (h : 0 ≤ i) (g : INT i w) : NUM (Num i) w := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [_root_.Aux.M3PartC.num_nat]
  exact g

end Aux.MCUPartC
