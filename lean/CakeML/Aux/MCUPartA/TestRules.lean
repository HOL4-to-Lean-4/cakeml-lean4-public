/-
  Auxiliary (certificates of the translated programs, part A): evaluation rules for the translator test programs.
-/
import CakeML.Aux.MCUPartA.Rules
import CakeML.Characteristic.CfLetAuto
import CakeML.Translator.MlTranslatorTest

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type} {env : sem_env v} {a b c d e : exp} {P Q R S : v → Prop}

/-! numbers -/

theorem oneE : Eval env (Lit (IntLit 1)) (NUM 1) := litNum 1 (by decide)
theorem zeroE : Eval env (Lit (IntLit 0)) (NUM 0) := litNum 0 (by decide)

theorem succE {n : Nat} (h : Eval env a (NUM n)) :
    Eval env (App (Arith ast.Add IntT) [a, Lit (IntLit 1)]) (NUM (n + 1)) := numAdd h oneE

theorem predE {n : Nat} (h : Eval env a (NUM (n + 1))) :
    Eval env (App (Arith ast.Sub IntT) [a, Lit (IntLit 1)]) (NUM n) :=
  congrE (numSub (by omega) h oneE) (by omega)

/-! the option type of the test theory -/

theorem tNone {A : α → v → Prop} (h : getName env.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0)) :
    Eval env (ast.Con (some (Short (mlit "None"))) []) (ml_translator_test.OPTION_TYPE A none) := con0 h rfl
theorem tSome {A : α → v → Prop} {x : α}
    (h : getName env.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1)) (ha : Eval env a (A x)) :
    Eval env (ast.Con (some (Short (mlit "Some"))) [a]) (ml_translator_test.OPTION_TYPE A (some x)) :=
  con1 h ha fun u hu => ⟨u, rfl, hu⟩

/-- a function expression evaluates to its closure -/
theorem funV {n : mlstring} (h : P (Closure env n e)) : Eval env (Fun n e) P :=
  Aux.M5PartA.funIff.mpr h

/-! words -/

theorem w64E (w : word64) : Eval env (Lit (ast.Word64 w)) (WORD w) :=
  Aux.M5PartA.litEval ((Aux.M5PartA.word64Eq _ _).mpr rfl)

theorem w64And {w z : word64} (h : Eval env a (WORD w)) (g : Eval env b (WORD z)) :
    Eval env (App (Arith ast.And (WordT W64)) [a,b]) (WORD (word_and w z)) := by
  have := Eval_word_and env a b w z ⟨h,g⟩
  rwa [if_neg (by rw [Aux.dimindex_64]; decide)] at this

theorem w64Eq {w z : word64} (h : Eval env a (WORD w)) (g : Eval env b (WORD z)) :
    Eval env (App (Test ast.Equal (WordT W64)) [a,b]) (BOOL (w = z)) := by
  have := Eval_word_eq env a b w z ⟨h,g⟩
  rwa [if_neg (by rw [Aux.dimindex_64]; decide)] at this

theorem w64Asr {w : word64} (n : Nat) (hn : n < 64) (h : Eval env a (WORD w)) :
    Eval env (App (Arith (Shift Asr) (WordT W64)) [a, Lit (ast.Word64 (n2w n))]) (WORD (word_asr w n)) := by
  have := Eval_ShiftExp64 env a Asr n w h
  rw [shift_count64, if_neg (by decide), Nat.min_eq_left (by omega)] at this
  exact this

theorem w64Ror {w : word64} (n : Nat) (hn : n < 64) (h : Eval env a (WORD w)) :
    Eval env (App (Arith (Shift Ror) (WordT W64)) [a, Lit (ast.Word64 (n2w n))]) (WORD (word_ror w n)) := by
  have := Eval_ShiftExp64 env a Ror n w h
  rw [shift_count64, if_pos rfl, Nat.mod_eq_of_lt hn] at this
  exact this

/-! strings of the logic -/

theorem hLit (s : String) : Eval env (Lit (StrLit (mlit s))) (HOL_STRING_TYPE (HOL.lit s)) :=
  Eval_HOL_STRING_LITERAL env _

theorem hEq {s t : string} (h : Eval env a (HOL_STRING_TYPE s)) (g : Eval env b (HOL_STRING_TYPE t)) :
    Eval env (App Equality [a,b]) (BOOL (s = t)) :=
  boolC (polyEq (A := STRING_TYPE) (x := implode s) (y := implode t) eqString h g)
    ⟨fun h => by injection h, fun h => by rw [h]⟩

theorem eqNums : EqualityType (LIST_TYPE NUM) := cfLetAuto.EqualityType_LIST_TYPE NUM eqNum

end Aux.MCUPartA
