import CakeML.Compiler.Dafny.Translation.Proofs.FrontCodeRules
import CakeML.Compiler.Dafny.SexpToDafny
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.DafnyCompiler
import CakeML.Compiler.Dafny.Translation.Generated.ResultMonadProg
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] HOL.lit
open Classical
open Aux.CodeProof (unEq unEq')
namespace result_monadProg
open HOL
open ml_translator (Arrow LIST_TYPE STRING_TYPE)
open mlstring (mlstring)
open result_monad (bind extend_path prefix_error result_mmap result_mmap2)
open semanticPrimitives (v)
open std_prelude (SUM_TYPE)

/- HOL4: (SUM_TYPE a c --> (c --> SUM_TYPE a b) --> SUM_TYPE a b) monad_bind bind_v -/
theorem bind_v_thm {α γ β : Type} (a : α → v → Prop) (c : γ → v → Prop) (b : β → v → Prop) :
    Arrow (SUM_TYPE a c) (Arrow (Arrow c (SUM_TYPE a b)) (SUM_TYPE a b)) result_monad.bind bind_v := by
  code_proof; front_side

theorem result_mmap_v.recur {β α : Type} (b : β → v → Prop) (a : α → v → Prop) (n : Nat) :
    (∀ x2, sizeOf x2 < n → Arrow (Arrow b (SUM_TYPE STRING_TYPE a)) (Arrow (ml_translator.Eq (LIST_TYPE b) x2) (SUM_TYPE STRING_TYPE (LIST_TYPE a))) result_mmap result_mmap_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x2 hm; code_rec; front_side


/- HOL4: ((b --> SUM_TYPE STRING_TYPE a) --> LIST_TYPE b --> SUM_TYPE STRING_TYPE (LIST_TYPE a)) result_mmap result_mmap_v -/
theorem result_mmap_v_thm {β α : Type} (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow b (SUM_TYPE STRING_TYPE a)) (Arrow (LIST_TYPE b) (SUM_TYPE STRING_TYPE (LIST_TYPE a))) result_mmap
      result_mmap_v := by
  exact unEq' (fun x2 => ((result_mmap_v.recur b a _) x2 (Nat.lt_succ_self _))) (fun _ _ h => (unEq h))

theorem result_mmap2_v.recur {β γ α : Type} (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) (n : Nat) :
    (∀ x2, sizeOf x2 < n → Arrow (Arrow b (Arrow c (SUM_TYPE STRING_TYPE a))) (Arrow (ml_translator.Eq (LIST_TYPE b) x2) (Arrow (LIST_TYPE c) (SUM_TYPE STRING_TYPE (LIST_TYPE a)))) result_mmap2 result_mmap2_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x2 hm; code_rec; front_side


/- HOL4: ((b --> c --> SUM_TYPE STRING_TYPE a) --> LIST_TYPE b --> LIST_TYPE c --> SUM_TYPE STRING_TYPE (LIST_TYPE a))
    result_mmap2 result_mmap2_v -/
theorem result_mmap2_v_thm {β γ α : Type} (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow b (Arrow c (SUM_TYPE STRING_TYPE a)))
      (Arrow (LIST_TYPE b) (Arrow (LIST_TYPE c) (SUM_TYPE STRING_TYPE (LIST_TYPE a)))) result_mmap2 result_mmap2_v := by
  exact unEq' (fun x2 => ((result_mmap2_v.recur b c a _) x2 (Nat.lt_succ_self _))) (fun _ _ h => (unEq h))

/- HOL4: (STRING_TYPE --> SUM_TYPE STRING_TYPE a --> SUM_TYPE STRING_TYPE a) prefix_error prefix_error_v -/
theorem prefix_error_v_thm {α : Type} (a : α → v → Prop) :
    Arrow STRING_TYPE (Arrow (SUM_TYPE STRING_TYPE a) (SUM_TYPE STRING_TYPE a)) prefix_error prefix_error_v := by
  code_proof; front_side

/- HOL4: (STRING_TYPE --> STRING_TYPE --> STRING_TYPE) extend_path extend_path_v -/
theorem extend_path_v_thm : Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) extend_path extend_path_v := by
  code_proof; front_side

end result_monadProg
