import CakeML.Basis.AstProg
import CakeML.Basis.BasisProg
import CakeML.Basis.IntProg
import CakeML.Semantics.Evaluate
import CakeML.Aux.PartA.Basic
import CakeML.Compiler.Bootstrap.Translation.Generated.BasisDefProgCode
import CakeML.Compiler.Bootstrap.Translation.Generated.BasisDefProg
/-! # `basis_v` represents the program `basis`

HOL4 proves this by evaluating the code of `basis`, a term of 45,000 nodes. The proof here is written by hand: an induction over programs covers all nodes
at once, and Lean's kernel then only compares the code with the one that the induction describes and looks up the constructors in the environment. -/
open Lean Meta Elab Tactic in
/-- the proof is `rfl`, checked by the kernel alone: Lean's elaborator would compare a program piece by piece first -/
elab "basis_def_kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (t, a, _) := (← g.getType).eq? | throwError "no equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel t]) t a)
/-! Looking a name up in an environment of the release, by computation. `ALOOKUP` compares with a classical test, which does not compute; `look` is the same
with the decidable one. -/
namespace Aux.BasisDefValue
open «namespace»
def alook {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: r, k => if k = a then some b else alook r k
theorem alook_eq {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) : HOL.ALOOKUP l k = alook l k := by
  induction l with
  | nil => rfl
  | cons p r ih => obtain ⟨a, b⟩ := p; rw [HOL.ALOOKUP, alook, ih]; by_cases h : k = a <;> simp [h, eq_comm]
def look {m n v : Type} [DecidableEq m] [DecidableEq n] : «namespace».«namespace» m n v → «namespace».id m n → Option v
  | .Bind v _, .Short n => alook v n
  | .Bind _ m, .Long mn i => match alook m mn with | none => none | some e => look e i
theorem look_eq {m n v : Type} [DecidableEq m] [DecidableEq n] (e : «namespace».«namespace» m n v) (i : «namespace».id m n) : «namespace».nsLookup e i = look e i := by
  induction i generalizing e with
  | Short n => cases e; simp [«namespace».nsLookup, look, alook_eq]
  | Long mn i ih => cases e with | Bind v m => simp only [«namespace».nsLookup, look, alook_eq, ih]; cases alook m mn <;> rfl
deriving instance DecidableEq for HOL.char
deriving instance DecidableEq for mlstring.mlstring
instance : DecidableEq ast.modN := inferInstanceAs (DecidableEq mlstring.mlstring)
instance : DecidableEq ast.conN := inferInstanceAs (DecidableEq mlstring.mlstring)
instance : DecidableEq ast.varN := inferInstanceAs (DecidableEq mlstring.mlstring)
end Aux.BasisDefValue
namespace Aux.BasisDefValue
open evaluate semanticPrimitives ast HOL
theorem ev_nil {φ : Type} : type_of% (evaluate.evaluate_def (φ := φ)).1 := (evaluate.evaluate_def (φ := φ)).1
theorem ev_cons {φ : Type} : type_of% (evaluate.evaluate_def (φ := φ)).2.1 := (evaluate.evaluate_def (φ := φ)).2.1
theorem ev_lit {φ : Type} : type_of% (evaluate.evaluate_def (φ := φ)).2.2.1 := (evaluate.evaluate_def (φ := φ)).2.2.1
theorem ev_con {φ : Type} : type_of% (evaluate.evaluate_def (φ := φ)).2.2.2.2.2.1 := (evaluate.evaluate_def (φ := φ)).2.2.2.2.2.1
end Aux.BasisDefValue
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.all false
/-! The code of a CakeML program, as HOL4's translator writes a constant, evaluates to a value that represents the program. `tab` lists the constructors
(name, number of arguments, stamp) and `Env` says that an environment has them; `cDec` is the code of a declaration, and `rDec` is the theorem. -/
open Classical
attribute [-instance] Classical.propDecidable
open semanticPrimitives ml_translator std_prelude AstProg mlstring
open Word8Prog (WORD8)
namespace Aux.BasisDefValue
theorem dim8 : HOL.dimindex (Fin 8) = 8 := by first | exact Aux.dimindex_8 | exact HOL.Aux.dimindex_8
theorem dim64 : HOL.dimindex (Fin 64) = 64 := by first | exact Aux.dimindex_64 | exact HOL.Aux.dimindex_64
theorem align8 (s : HOL.word8) : WORD s (.Litv (.Word8 s)) := by
  refine ⟨by rw [dim8]; decide, ?_⟩
  have h : 8 - HOL.dimindex (Fin 8) = 0 := by rw [dim8]
  rw [WORD_v, if_pos (by rw [dim8]; decide), h]; simp [HOL.w2w, HOL.n2w, HOL.w2n]
theorem align64 (s : HOL.word64) : WORD s (.Litv (.Word64 s)) := by
  refine ⟨by rw [dim64]; decide, ?_⟩
  have h : 64 - HOL.dimindex (Fin 64) = 0 := by rw [dim64]
  rw [WORD_v, if_neg (by rw [dim64]; decide), if_pos (by rw [dim64]; decide), h]; simp [HOL.w2w, HOL.n2w, HOL.w2n]
def ident (m : List (List HOL.char)) (n : List HOL.char) : «namespace».id mlstring.mlstring mlstring.mlstring := m.foldr (fun a b => .Long (mlstring.implode a) b) (.Short (mlstring.implode n))
def tab : List («namespace».id mlstring.mlstring mlstring.mlstring × Nat × semanticPrimitives.stamp) := [
  (ident [] [HOL.CHR 58, HOL.CHR 58], 2, .TypeStamp (mlstring.mlit "::") 1 1),
  (ident [] [HOL.CHR 91, HOL.CHR 93], 0, .TypeStamp (mlstring.mlit "[]") 1 0),
  (ident [] [HOL.CHR 83, HOL.CHR 111, HOL.CHR 109, HOL.CHR 101], 1, .TypeStamp (mlstring.mlit "Some") 2 1),
  (ident [] [HOL.CHR 78, HOL.CHR 111, HOL.CHR 110, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "None") 2 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 104, HOL.CHR 111, HOL.CHR 114, HOL.CHR 116], 1, .TypeStamp (mlstring.mlit "Short") 22 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 111, HOL.CHR 110, HOL.CHR 103], 2, .TypeStamp (mlstring.mlit "Long") 22 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 73, HOL.CHR 110, HOL.CHR 116, HOL.CHR 108, HOL.CHR 105, HOL.CHR 116], 1, .TypeStamp (mlstring.mlit "Intlit") 21 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 104, HOL.CHR 97, HOL.CHR 114], 1, .TypeStamp (mlstring.mlit "Char") 21 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 116, HOL.CHR 114, HOL.CHR 108, HOL.CHR 105, HOL.CHR 116], 1, .TypeStamp (mlstring.mlit "Strlit") 21 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 87, HOL.CHR 111, HOL.CHR 114, HOL.CHR 100, HOL.CHR 56], 1, .TypeStamp (mlstring.mlit "Word8") 21 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 87, HOL.CHR 111, HOL.CHR 114, HOL.CHR 100, HOL.CHR 54, HOL.CHR 52], 1, .TypeStamp (mlstring.mlit "Word64") 21 4),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 70, HOL.CHR 108, HOL.CHR 111, HOL.CHR 97, HOL.CHR 116, HOL.CHR 54, HOL.CHR 52], 1, .TypeStamp (mlstring.mlit "Float64") 21 5),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 116, HOL.CHR 118, HOL.CHR 97, HOL.CHR 114], 1, .TypeStamp (mlstring.mlit "Atvar") 23 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 116, HOL.CHR 102, HOL.CHR 117, HOL.CHR 110], 2, .TypeStamp (mlstring.mlit "Atfun") 23 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 116, HOL.CHR 116, HOL.CHR 117, HOL.CHR 112], 1, .TypeStamp (mlstring.mlit "Attup") 23 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 116, HOL.CHR 97, HOL.CHR 112, HOL.CHR 112], 2, .TypeStamp (mlstring.mlit "Atapp") 23 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 97, HOL.CHR 110, HOL.CHR 121], 0, .TypeStamp (mlstring.mlit "Pany") 24 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 118, HOL.CHR 97, HOL.CHR 114], 1, .TypeStamp (mlstring.mlit "Pvar") 24 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 108, HOL.CHR 105, HOL.CHR 116], 1, .TypeStamp (mlstring.mlit "Plit") 24 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 99, HOL.CHR 111, HOL.CHR 110], 2, .TypeStamp (mlstring.mlit "Pcon") 24 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 114, HOL.CHR 101, HOL.CHR 102], 1, .TypeStamp (mlstring.mlit "Pref") 24 4),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 97, HOL.CHR 115], 2, .TypeStamp (mlstring.mlit "Pas") 24 5),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 116, HOL.CHR 97, HOL.CHR 110, HOL.CHR 110, HOL.CHR 111, HOL.CHR 116], 2, .TypeStamp (mlstring.mlit "Ptannot") 24 6),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 110, HOL.CHR 100, HOL.CHR 97, HOL.CHR 108, HOL.CHR 115, HOL.CHR 111], 0, .TypeStamp (mlstring.mlit "Andalso") 25 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 79, HOL.CHR 114, HOL.CHR 101, HOL.CHR 108, HOL.CHR 115, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Orelse") 25 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 115, HOL.CHR 108], 0, .TypeStamp (mlstring.mlit "Lsl") 26 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 115, HOL.CHR 114], 0, .TypeStamp (mlstring.mlit "Lsr") 26 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 115, HOL.CHR 114], 0, .TypeStamp (mlstring.mlit "Asr") 26 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 82, HOL.CHR 111, HOL.CHR 114], 0, .TypeStamp (mlstring.mlit "Ror") 26 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 87, HOL.CHR 56], 0, .TypeStamp (mlstring.mlit "W8") 27 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 87, HOL.CHR 54, HOL.CHR 52], 0, .TypeStamp (mlstring.mlit "W64") 27 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 66, HOL.CHR 111, HOL.CHR 111, HOL.CHR 108, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Boolt") 28 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 73, HOL.CHR 110, HOL.CHR 116, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Intt") 28 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 104, HOL.CHR 97, HOL.CHR 114, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Chart") 28 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 116, HOL.CHR 114, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Strt") 28 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 87, HOL.CHR 111, HOL.CHR 114, HOL.CHR 100, HOL.CHR 116], 1, .TypeStamp (mlstring.mlit "Wordt") 28 4),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 70, HOL.CHR 108, HOL.CHR 111, HOL.CHR 97, HOL.CHR 116, HOL.CHR 54, HOL.CHR 52, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Float64t") 28 5),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 84, HOL.CHR 111, HOL.CHR 119, HOL.CHR 97, HOL.CHR 114, HOL.CHR 100, HOL.CHR 115, HOL.CHR 122, HOL.CHR 101, HOL.CHR 114, HOL.CHR 111], 0, .TypeStamp (mlstring.mlit "Towardszero") 29 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 82, HOL.CHR 111, HOL.CHR 117, HOL.CHR 110, HOL.CHR 100, HOL.CHR 100, HOL.CHR 111, HOL.CHR 119, HOL.CHR 110], 0, .TypeStamp (mlstring.mlit "Rounddown") 29 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 100, HOL.CHR 100], 0, .TypeStamp (mlstring.mlit "Add") 30 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 117, HOL.CHR 98], 0, .TypeStamp (mlstring.mlit "Sub") 30 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 77, HOL.CHR 117, HOL.CHR 108], 0, .TypeStamp (mlstring.mlit "Mul") 30 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 105, HOL.CHR 118, HOL.CHR 95, HOL.CHR 49], 1, .TypeStamp (mlstring.mlit "Div_1") 30 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 77, HOL.CHR 111, HOL.CHR 100], 1, .TypeStamp (mlstring.mlit "Mod") 30 4),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 78, HOL.CHR 101, HOL.CHR 103], 0, .TypeStamp (mlstring.mlit "Neg") 30 5),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 110, HOL.CHR 100], 0, .TypeStamp (mlstring.mlit "And") 30 6),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 88, HOL.CHR 111, HOL.CHR 114], 0, .TypeStamp (mlstring.mlit "Xor") 30 7),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 79, HOL.CHR 114], 0, .TypeStamp (mlstring.mlit "Or") 30 8),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 78, HOL.CHR 111, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Not") 30 9),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 98, HOL.CHR 115, HOL.CHR 111, HOL.CHR 108, HOL.CHR 117, HOL.CHR 116, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Absolute") 30 10),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 113, HOL.CHR 114, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Sqrt") 30 11),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 70, HOL.CHR 109, HOL.CHR 97], 0, .TypeStamp (mlstring.mlit "Fma") 30 12),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 104, HOL.CHR 105, HOL.CHR 102, HOL.CHR 116], 1, .TypeStamp (mlstring.mlit "Shift") 30 13),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Lt") 31 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 71, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Gt") 31 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 101, HOL.CHR 113], 0, .TypeStamp (mlstring.mlit "Leq") 31 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 71, HOL.CHR 101, HOL.CHR 113], 0, .TypeStamp (mlstring.mlit "Geq") 31 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 69, HOL.CHR 113, HOL.CHR 117, HOL.CHR 97, HOL.CHR 108, HOL.CHR 95, HOL.CHR 49], 0, .TypeStamp (mlstring.mlit "Equal_1") 32 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 109, HOL.CHR 112, HOL.CHR 97, HOL.CHR 114, HOL.CHR 101], 1, .TypeStamp (mlstring.mlit "Compare") 32 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 108, HOL.CHR 116, HOL.CHR 99, HOL.CHR 111, HOL.CHR 109, HOL.CHR 112, HOL.CHR 97, HOL.CHR 114, HOL.CHR 101], 1, .TypeStamp (mlstring.mlit "Altcompare") 32 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 69, HOL.CHR 118, HOL.CHR 97, HOL.CHR 108, HOL.CHR 117, HOL.CHR 97, HOL.CHR 116, HOL.CHR 101, HOL.CHR 100], 0, .TypeStamp (mlstring.mlit "Evaluated") 33 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 78, HOL.CHR 111, HOL.CHR 116, HOL.CHR 101, HOL.CHR 118, HOL.CHR 97, HOL.CHR 108, HOL.CHR 117, HOL.CHR 97, HOL.CHR 116, HOL.CHR 101, HOL.CHR 100], 0, .TypeStamp (mlstring.mlit "Notevaluated") 33 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 108, HOL.CHR 108, HOL.CHR 111, HOL.CHR 99, HOL.CHR 116, HOL.CHR 104, HOL.CHR 117, HOL.CHR 110, HOL.CHR 107], 1, .TypeStamp (mlstring.mlit "Allocthunk") 34 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 85, HOL.CHR 112, HOL.CHR 100, HOL.CHR 97, HOL.CHR 116, HOL.CHR 101, HOL.CHR 116, HOL.CHR 104, HOL.CHR 117, HOL.CHR 110, HOL.CHR 107], 1, .TypeStamp (mlstring.mlit "Updatethunk") 34 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 70, HOL.CHR 111, HOL.CHR 114, HOL.CHR 99, HOL.CHR 101, HOL.CHR 116, HOL.CHR 104, HOL.CHR 117, HOL.CHR 110, HOL.CHR 107], 0, .TypeStamp (mlstring.mlit "Forcethunk") 34 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 114, HOL.CHR 105, HOL.CHR 116, HOL.CHR 104], 2, .TypeStamp (mlstring.mlit "Arith") 35 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 85, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101, HOL.CHR 105, HOL.CHR 110, HOL.CHR 100, HOL.CHR 101, HOL.CHR 120, HOL.CHR 97, HOL.CHR 114, HOL.CHR 105, HOL.CHR 116, HOL.CHR 104], 1, .TypeStamp (mlstring.mlit "Unsafeindexarith") 35 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 85, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101, HOL.CHR 105, HOL.CHR 110, HOL.CHR 100, HOL.CHR 101, HOL.CHR 120, HOL.CHR 116, HOL.CHR 101, HOL.CHR 115, HOL.CHR 116], 1, .TypeStamp (mlstring.mlit "Unsafeindextest") 35 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 70, HOL.CHR 114, HOL.CHR 111, HOL.CHR 109, HOL.CHR 116, HOL.CHR 111], 2, .TypeStamp (mlstring.mlit "Fromto") 35 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 69, HOL.CHR 113, HOL.CHR 117, HOL.CHR 97, HOL.CHR 108, HOL.CHR 105, HOL.CHR 116, HOL.CHR 121], 0, .TypeStamp (mlstring.mlit "Equality") 35 4),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 111, HOL.CHR 108, HOL.CHR 121, HOL.CHR 99, HOL.CHR 111, HOL.CHR 109, HOL.CHR 112, HOL.CHR 97, HOL.CHR 114, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Polycompare") 35 5),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 116, HOL.CHR 114, HOL.CHR 101, HOL.CHR 113], 0, .TypeStamp (mlstring.mlit "Ptreq") 35 6),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 84, HOL.CHR 101, HOL.CHR 115, HOL.CHR 116], 2, .TypeStamp (mlstring.mlit "Test") 35 7),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 79, HOL.CHR 112, HOL.CHR 97, HOL.CHR 112, HOL.CHR 112], 0, .TypeStamp (mlstring.mlit "Opapp") 35 8),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 79, HOL.CHR 112, HOL.CHR 97, HOL.CHR 115, HOL.CHR 115, HOL.CHR 105, HOL.CHR 103, HOL.CHR 110], 0, .TypeStamp (mlstring.mlit "Opassign") 35 9),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 79, HOL.CHR 112, HOL.CHR 114, HOL.CHR 101, HOL.CHR 102], 0, .TypeStamp (mlstring.mlit "Opref") 35 10),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 79, HOL.CHR 112, HOL.CHR 100, HOL.CHR 101, HOL.CHR 114, HOL.CHR 101, HOL.CHR 102], 0, .TypeStamp (mlstring.mlit "Opderef") 35 11),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 97, HOL.CHR 108, HOL.CHR 108, HOL.CHR 111, HOL.CHR 99], 0, .TypeStamp (mlstring.mlit "Aw8alloc") 35 12),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98], 0, .TypeStamp (mlstring.mlit "Aw8sub") 35 13),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 108, HOL.CHR 101, HOL.CHR 110, HOL.CHR 103, HOL.CHR 116, HOL.CHR 104], 0, .TypeStamp (mlstring.mlit "Aw8length") 35 14),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 115, HOL.CHR 99, HOL.CHR 97, HOL.CHR 110, HOL.CHR 101, HOL.CHR 113], 0, .TypeStamp (mlstring.mlit "Aw8scaneq") 35 15),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 115, HOL.CHR 99, HOL.CHR 97, HOL.CHR 110, HOL.CHR 110, HOL.CHR 101, HOL.CHR 113], 0, .TypeStamp (mlstring.mlit "Aw8scanneq") 35 16),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 117, HOL.CHR 112, HOL.CHR 100, HOL.CHR 97, HOL.CHR 116, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Aw8update") 35 17),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98, HOL.CHR 98, HOL.CHR 105, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Aw8subbit") 35 18),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 117, HOL.CHR 112, HOL.CHR 100, HOL.CHR 97, HOL.CHR 116, HOL.CHR 101, HOL.CHR 98, HOL.CHR 105, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Aw8updatebit") 35 19),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 112, HOL.CHR 121, HOL.CHR 115, HOL.CHR 116, HOL.CHR 114, HOL.CHR 115, HOL.CHR 116, HOL.CHR 114], 0, .TypeStamp (mlstring.mlit "Copystrstr") 35 20),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 112, HOL.CHR 121, HOL.CHR 115, HOL.CHR 116, HOL.CHR 114, HOL.CHR 97, HOL.CHR 119, HOL.CHR 56], 0, .TypeStamp (mlstring.mlit "Copystraw8") 35 21),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 112, HOL.CHR 121, HOL.CHR 97, HOL.CHR 119, HOL.CHR 56, HOL.CHR 115, HOL.CHR 116, HOL.CHR 114], 0, .TypeStamp (mlstring.mlit "Copyaw8str") 35 22),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 112, HOL.CHR 121, HOL.CHR 97, HOL.CHR 119, HOL.CHR 56, HOL.CHR 97, HOL.CHR 119, HOL.CHR 56], 0, .TypeStamp (mlstring.mlit "Copyaw8aw8") 35 23),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 112, HOL.CHR 121, HOL.CHR 118, HOL.CHR 101, HOL.CHR 99, HOL.CHR 118, HOL.CHR 101, HOL.CHR 99], 0, .TypeStamp (mlstring.mlit "Copyvecvec") 35 24),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 112, HOL.CHR 121, HOL.CHR 118, HOL.CHR 101, HOL.CHR 99, HOL.CHR 97, HOL.CHR 114, HOL.CHR 114], 0, .TypeStamp (mlstring.mlit "Copyvecarr") 35 25),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 112, HOL.CHR 121, HOL.CHR 97, HOL.CHR 114, HOL.CHR 114, HOL.CHR 118, HOL.CHR 101, HOL.CHR 99], 0, .TypeStamp (mlstring.mlit "Copyarrvec") 35 26),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 112, HOL.CHR 121, HOL.CHR 97, HOL.CHR 114, HOL.CHR 114, HOL.CHR 97, HOL.CHR 114, HOL.CHR 114], 0, .TypeStamp (mlstring.mlit "Copyarrarr") 35 27),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 88, HOL.CHR 111, HOL.CHR 114, HOL.CHR 97, HOL.CHR 119, HOL.CHR 56, HOL.CHR 115, HOL.CHR 116, HOL.CHR 114, HOL.CHR 95, HOL.CHR 117, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Xoraw8str_unsafe") 35 28),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 73, HOL.CHR 109, HOL.CHR 112, HOL.CHR 108, HOL.CHR 111, HOL.CHR 100, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Implode") 35 29),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 69, HOL.CHR 120, HOL.CHR 112, HOL.CHR 108, HOL.CHR 111, HOL.CHR 100, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Explode") 35 30),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 116, HOL.CHR 114, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98], 0, .TypeStamp (mlstring.mlit "Strsub") 35 31),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 116, HOL.CHR 114, HOL.CHR 108, HOL.CHR 101, HOL.CHR 110], 0, .TypeStamp (mlstring.mlit "Strlen") 35 32),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 116, HOL.CHR 114, HOL.CHR 115, HOL.CHR 99, HOL.CHR 97, HOL.CHR 110, HOL.CHR 101, HOL.CHR 113], 0, .TypeStamp (mlstring.mlit "Strscaneq") 35 33),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 116, HOL.CHR 114, HOL.CHR 115, HOL.CHR 99, HOL.CHR 97, HOL.CHR 110, HOL.CHR 110, HOL.CHR 101, HOL.CHR 113], 0, .TypeStamp (mlstring.mlit "Strscanneq") 35 34),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 116, HOL.CHR 114, HOL.CHR 99, HOL.CHR 97, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Strcat") 35 35),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 86, HOL.CHR 102, HOL.CHR 114, HOL.CHR 111, HOL.CHR 109, HOL.CHR 108, HOL.CHR 105, HOL.CHR 115, HOL.CHR 116], 0, .TypeStamp (mlstring.mlit "Vfromlist") 35 36),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 86, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98], 0, .TypeStamp (mlstring.mlit "Vsub") 35 37),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 86, HOL.CHR 108, HOL.CHR 101, HOL.CHR 110, HOL.CHR 103, HOL.CHR 116, HOL.CHR 104], 0, .TypeStamp (mlstring.mlit "Vlength") 35 38),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 97, HOL.CHR 108, HOL.CHR 108, HOL.CHR 111, HOL.CHR 99], 0, .TypeStamp (mlstring.mlit "Aalloc") 35 39),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 97, HOL.CHR 108, HOL.CHR 108, HOL.CHR 111, HOL.CHR 99, HOL.CHR 101, HOL.CHR 109, HOL.CHR 112, HOL.CHR 116, HOL.CHR 121], 0, .TypeStamp (mlstring.mlit "Aallocempty") 35 40),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 97, HOL.CHR 108, HOL.CHR 108, HOL.CHR 111, HOL.CHR 99, HOL.CHR 102, HOL.CHR 105, HOL.CHR 120, HOL.CHR 101, HOL.CHR 100], 0, .TypeStamp (mlstring.mlit "Aallocfixed") 35 41),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98], 0, .TypeStamp (mlstring.mlit "Asub") 35 42),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 108, HOL.CHR 101, HOL.CHR 110, HOL.CHR 103, HOL.CHR 116, HOL.CHR 104], 0, .TypeStamp (mlstring.mlit "Alength") 35 43),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 117, HOL.CHR 112, HOL.CHR 100, HOL.CHR 97, HOL.CHR 116, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Aupdate") 35 44),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 83, HOL.CHR 116, HOL.CHR 114, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98, HOL.CHR 95, HOL.CHR 117, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Strsub_unsafe") 35 45),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 86, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98, HOL.CHR 95, HOL.CHR 117, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Vsub_unsafe") 35 46),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98, HOL.CHR 95, HOL.CHR 117, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Asub_unsafe") 35 47),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 117, HOL.CHR 112, HOL.CHR 100, HOL.CHR 97, HOL.CHR 116, HOL.CHR 101, HOL.CHR 95, HOL.CHR 117, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Aupdate_unsafe") 35 48),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98, HOL.CHR 95, HOL.CHR 117, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Aw8sub_unsafe") 35 49),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 117, HOL.CHR 112, HOL.CHR 100, HOL.CHR 97, HOL.CHR 116, HOL.CHR 101, HOL.CHR 95, HOL.CHR 117, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Aw8update_unsafe") 35 50),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 115, HOL.CHR 117, HOL.CHR 98, HOL.CHR 98, HOL.CHR 105, HOL.CHR 116, HOL.CHR 95, HOL.CHR 117, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Aw8subbit_unsafe") 35 51),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 119, HOL.CHR 56, HOL.CHR 117, HOL.CHR 112, HOL.CHR 100, HOL.CHR 97, HOL.CHR 116, HOL.CHR 101, HOL.CHR 98, HOL.CHR 105, HOL.CHR 116, HOL.CHR 95, HOL.CHR 117, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97, HOL.CHR 102, HOL.CHR 101], 0, .TypeStamp (mlstring.mlit "Aw8updatebit_unsafe") 35 52),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 84, HOL.CHR 104, HOL.CHR 117, HOL.CHR 110, HOL.CHR 107, HOL.CHR 111, HOL.CHR 112], 1, .TypeStamp (mlstring.mlit "Thunkop") 35 53),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 105, HOL.CHR 115, HOL.CHR 116, HOL.CHR 97, HOL.CHR 112, HOL.CHR 112, HOL.CHR 101, HOL.CHR 110, HOL.CHR 100], 0, .TypeStamp (mlstring.mlit "Listappend") 35 54),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 110, HOL.CHR 102, HOL.CHR 105, HOL.CHR 103, HOL.CHR 103, HOL.CHR 99], 0, .TypeStamp (mlstring.mlit "Configgc") 35 55),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 70, HOL.CHR 102, HOL.CHR 105], 1, .TypeStamp (mlstring.mlit "Ffi") 35 56),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 69, HOL.CHR 118, HOL.CHR 97, HOL.CHR 108], 0, .TypeStamp (mlstring.mlit "Eval") 35 57),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 69, HOL.CHR 110, HOL.CHR 118, HOL.CHR 95, HOL.CHR 105, HOL.CHR 100], 0, .TypeStamp (mlstring.mlit "Env_id") 35 58),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 78, HOL.CHR 111, HOL.CHR 108, HOL.CHR 111, HOL.CHR 99, HOL.CHR 115], 0, .TypeStamp (mlstring.mlit "Nolocs") 36 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 111, HOL.CHR 99, HOL.CHR 115], 2, .TypeStamp (mlstring.mlit "Locs") 36 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 110, HOL.CHR 121, HOL.CHR 97], 0, .TypeStamp (mlstring.mlit "Anya") 37 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 80, HOL.CHR 114, HOL.CHR 105, HOL.CHR 109, HOL.CHR 97], 1, .TypeStamp (mlstring.mlit "Prima") 37 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 110, HOL.CHR 115, HOL.CHR 97], 1, .TypeStamp (mlstring.mlit "Consa") 37 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 84, HOL.CHR 117, HOL.CHR 112, HOL.CHR 108, HOL.CHR 101, HOL.CHR 97], 1, .TypeStamp (mlstring.mlit "Tuplea") 37 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 105, HOL.CHR 115, HOL.CHR 116, HOL.CHR 97], 1, .TypeStamp (mlstring.mlit "Lista") 37 4),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 82, HOL.CHR 97, HOL.CHR 105, HOL.CHR 115, HOL.CHR 101], 1, .TypeStamp (mlstring.mlit "Raise") 38 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 72, HOL.CHR 97, HOL.CHR 110, HOL.CHR 100, HOL.CHR 108, HOL.CHR 101], 2, .TypeStamp (mlstring.mlit "Handle") 38 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 105, HOL.CHR 116], 1, .TypeStamp (mlstring.mlit "Lit") 38 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 67, HOL.CHR 111, HOL.CHR 110], 2, .TypeStamp (mlstring.mlit "Con") 38 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 73, HOL.CHR 100, HOL.CHR 101, HOL.CHR 110, HOL.CHR 116], 1, .TypeStamp (mlstring.mlit "Ident") 38 4),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 70, HOL.CHR 117, HOL.CHR 110], 2, .TypeStamp (mlstring.mlit "Fun") 38 5),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 112, HOL.CHR 112], 2, .TypeStamp (mlstring.mlit "App") 38 6),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 111, HOL.CHR 103], 3, .TypeStamp (mlstring.mlit "Log") 38 7),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 73, HOL.CHR 102], 3, .TypeStamp (mlstring.mlit "If") 38 8),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 77, HOL.CHR 97, HOL.CHR 116], 2, .TypeStamp (mlstring.mlit "Mat") 38 9),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 101, HOL.CHR 116], 3, .TypeStamp (mlstring.mlit "Let") 38 10),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 101, HOL.CHR 116, HOL.CHR 114, HOL.CHR 101, HOL.CHR 99], 2, .TypeStamp (mlstring.mlit "Letrec") 38 11),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 84, HOL.CHR 97, HOL.CHR 110, HOL.CHR 110, HOL.CHR 111, HOL.CHR 116], 2, .TypeStamp (mlstring.mlit "Tannot") 38 12),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 76, HOL.CHR 97, HOL.CHR 110, HOL.CHR 110, HOL.CHR 111, HOL.CHR 116], 2, .TypeStamp (mlstring.mlit "Lannot") 38 13),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 79, HOL.CHR 112, HOL.CHR 101, HOL.CHR 110], 2, .TypeStamp (mlstring.mlit "Open") 38 14),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 65, HOL.CHR 115, HOL.CHR 115, HOL.CHR 101, HOL.CHR 114, HOL.CHR 116], 2, .TypeStamp (mlstring.mlit "Assert") 38 15),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 108, HOL.CHR 101, HOL.CHR 116], 3, .TypeStamp (mlstring.mlit "Dlet") 39 0),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 108, HOL.CHR 101, HOL.CHR 116, HOL.CHR 114, HOL.CHR 101, HOL.CHR 99], 2, .TypeStamp (mlstring.mlit "Dletrec") 39 1),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 116, HOL.CHR 121, HOL.CHR 112, HOL.CHR 101], 2, .TypeStamp (mlstring.mlit "Dtype") 39 2),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 116, HOL.CHR 97, HOL.CHR 98, HOL.CHR 98, HOL.CHR 114, HOL.CHR 101, HOL.CHR 118], 4, .TypeStamp (mlstring.mlit "Dtabbrev") 39 3),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 101, HOL.CHR 120, HOL.CHR 110], 3, .TypeStamp (mlstring.mlit "Dexn") 39 4),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 109, HOL.CHR 111, HOL.CHR 100], 2, .TypeStamp (mlstring.mlit "Dmod") 39 5),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 108, HOL.CHR 111, HOL.CHR 99, HOL.CHR 97, HOL.CHR 108], 2, .TypeStamp (mlstring.mlit "Dlocal") 39 6),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 101, HOL.CHR 110, HOL.CHR 118], 1, .TypeStamp (mlstring.mlit "Denv") 39 7),
  (ident [[HOL.CHR 65, HOL.CHR 115, HOL.CHR 116]] [HOL.CHR 68, HOL.CHR 111, HOL.CHR 112, HOL.CHR 101, HOL.CHR 110], 2, .TypeStamp (mlstring.mlit "Dopen") 39 8)]
def key (i : Nat) : «namespace».id mlstring.mlstring mlstring.mlstring := match tab[i]? with | some r => r.1 | none => .Short (mlstring.implode [])
def con (n : «namespace».id mlstring.mlstring mlstring.mlstring) (es : List ast.exp) : ast.exp := .Con (some n) es
/-- the constructors in the environment -/
def Env (E : sem_env v) : Prop := ∀ (i : Nat) r, tab[i]? = some r → «namespace».nsLookup E.c r.1 = some r.2
def Ev (E : sem_env v) (e : ast.exp) (w : v) : Prop := ∀ st : semanticPrimitives.state Unit, evaluate.evaluate st E [e] = (st, semanticPrimitives.result.Rval [w])
/-- the values of a list of expressions (from the library's `Forall₂` and no `inductive` of its own, because a pack holds definitions and theorems only) -/
def EvL (E : sem_env v) (es : List ast.exp) (ws : List v) : Prop := List.Forall₂ (Ev E) es ws
theorem EvL.nil {E} : EvL E [] [] := List.Forall₂.nil
theorem EvL.cons {E e w es ws} (h : Ev E e w) (t : EvL E es ws) : EvL E (e :: es) (w :: ws) := List.Forall₂.cons h t
theorem EvL.len {E es ws} (h : EvL E es ws) : es.length = ws.length := by induction h <;> simp_all
theorem EvL.app {E es ws es' ws'} (h : EvL E es ws) (g : EvL E es' ws') : EvL E (es ++ es') (ws ++ ws') := by
  induction h with
  | nil => exact g
  | cons a _ i => exact .cons a i
theorem EvL.rev {E es ws} (h : EvL E es ws) : EvL E es.reverse ws.reverse := by
  induction h with
  | nil => exact .nil
  | cons a _ i => simpa using i.app (.cons a .nil)
theorem EvL.run {E es ws} (h : EvL E es ws) : ∀ st : semanticPrimitives.state Unit, evaluate.evaluate st E es = (st, semanticPrimitives.result.Rval ws) := by
  induction h with
  | nil => intro st; simp [Aux.BasisDefValue.ev_nil]
  | @cons e w es ws a g i =>
    intro st
    cases g with
    | nil => exact a st
    | cons b g' => rw [Aux.BasisDefValue.ev_cons, a st]; simp [i st, HOL.HD]
theorem evT {E es ws} (h : EvL E es ws) : Ev E (.Con none es) (.Conv none ws) := by
  intro st; simp [Aux.BasisDefValue.ev_con, do_con_check, build_conv, HOL.REVERSE, h.rev.run st]
theorem evC {E n s es ws a} (h : «namespace».nsLookup E.c n = some (a, s)) (g : EvL E es ws) (l : a = es.length) : Ev E (con n es) (.Conv (some s) ws) := by
  intro st; subst l; simp [con, Aux.BasisDefValue.ev_con, do_con_check, build_conv, HOL.LENGTH, HOL.REVERSE, h, g.rev.run st]
def cStr (s : mlstring.mlstring) : ast.exp := .Lit (.StrLit s)
def cInt (s : Int) : ast.exp := .Lit (.IntLit s)
def cChr (s : HOL.char) : ast.exp := .Lit (.Char s)
def cW8 (s : HOL.word8) : ast.exp := .Lit (.Word8 s)
def cW64 (s : HOL.word64) : ast.exp := .Lit (.Word64 s)
theorem evLit {E l} : Ev E (.Lit l) (.Litv l) := by intro st; simp [Aux.BasisDefValue.ev_lit]
theorem rStr {E} (H : Env E) (s) : ∃ w, Ev E (cStr s) w ∧ STRING_TYPE s w := ⟨_, evLit, rfl⟩
theorem rInt {E} (H : Env E) (s) : ∃ w, Ev E (cInt s) w ∧ INT s w := ⟨_, evLit, rfl⟩
theorem rChr {E} (H : Env E) (s) : ∃ w, Ev E (cChr s) w ∧ CHAR s w := ⟨_, evLit, rfl⟩
theorem rW8 {E} (H : Env E) (s) : ∃ w, Ev E (cW8 s) w ∧ WORD8 s w := ⟨_, evLit, by exact align8 s⟩
theorem rW64 {E} (H : Env E) (s : HOL.word64) : ∃ w, Ev E (cW64 s) w ∧ WORD s w := ⟨_, evLit, by exact align64 s⟩
def cId : «namespace».id mlstring.mlstring mlstring.mlstring → ast.exp
  | .Short n => con (key 4) [cStr n]
  | .Long m n => con (key 5) [cStr m, cId n]
theorem rId {E} (H : Env E) : ∀ x, ∃ w, Ev E (cId x) w ∧ ID_TYPE STRING_TYPE STRING_TYPE x w
  | .Short n => ⟨_, evC (H 4 _ rfl) (.cons evLit .nil) rfl, _, rfl, rfl⟩
  | .Long m n => by obtain ⟨w, h, k⟩ := rId H n; exact ⟨_, evC (H 5 _ rfl) (.cons evLit (.cons h .nil)) rfl, _, _, rfl, rfl, k⟩
def cList {α : Type} (c : α → ast.exp) : List α → ast.exp
  | [] => con (key 1) []
  | x :: l => con (key 0) [c x, cList c l]
def cOpt {α : Type} (c : α → ast.exp) : Option α → ast.exp
  | none => con (key 3) []
  | some x => con (key 2) [c x]
def cPair {α β : Type} (c : α → ast.exp) (d : β → ast.exp) (p : α × β) : ast.exp := .Con none [c p.1, d p.2]
theorem rList {α : Type} {E} (H : Env E) {c : α → ast.exp} {R : α → v → Prop} (h : ∀ x, ∃ w, Ev E (c x) w ∧ R x w) (l : List α) : ∃ w, Ev E (cList c l) w ∧ LIST_TYPE R l w := by
  induction l with
  | nil => exact ⟨_, evC (H 1 _ rfl) .nil rfl, rfl⟩
  | cons t l j => obtain ⟨w, h, k⟩ := h t; obtain ⟨w', h', k'⟩ := j; exact ⟨_, evC (H 0 _ rfl) (.cons h (.cons h' .nil)) rfl, _, _, rfl, k, k'⟩
theorem rOpt {α : Type} {E} (H : Env E) {c : α → ast.exp} {R : α → v → Prop} (h : ∀ x, ∃ w, Ev E (c x) w ∧ R x w) (l : Option α) : ∃ w, Ev E (cOpt c l) w ∧ OPTION_TYPE R l w := by
  cases l with
  | none => exact ⟨_, evC (H 3 _ rfl) .nil rfl, rfl⟩
  | some t => obtain ⟨w, h, k⟩ := h t; exact ⟨_, evC (H 2 _ rfl) (.cons h .nil) rfl, _, rfl, k⟩
theorem rPair {α β : Type} {E} (H : Env E) {c : α → ast.exp} {R : α → v → Prop} {d : β → ast.exp} {S : β → v → Prop} (h : ∀ x, ∃ w, Ev E (c x) w ∧ R x w)
    (g : ∀ x, ∃ w, Ev E (d x) w ∧ S x w) (p : α × β) : ∃ w, Ev E (cPair c d p) w ∧ PAIR_TYPE R S p w := by
  obtain ⟨w, h, k⟩ := h p.1; obtain ⟨w', h', k'⟩ := g p.2; exact ⟨_, evT (.cons h (.cons h' .nil)), _, _, rfl, k, k'⟩
def cLit : ast.lit → ast.exp
  | .IntLit x_1_x1_1_ => con (key 6) [cInt x_1_x1_1_]
  | .Char x_2_x2_1_ => con (key 7) [cChr x_2_x2_1_]
  | .StrLit x_3_x3_1_ => con (key 8) [cStr x_3_x3_1_]
  | .Word8 x_4_x4_1_ => con (key 9) [cW8 x_4_x4_1_]
  | .Word64 x_5_x5_1_ => con (key 10) [cW64 x_5_x5_1_]
  | .Float64 x_6_x6_1_ => con (key 11) [cW64 x_6_x6_1_]
mutual
def cAstT : ast.ast_t → ast.exp
  | .Atvar x_1_x1_1_ => con (key 12) [cStr x_1_x1_1_]
  | .Atfun x_3_x2_1_ x_2_x2_2_ => con (key 13) [cAstT x_3_x2_1_, cAstT x_2_x2_2_]
  | .Attup x_4_x3_1_ => con (key 14) [cAstTList x_4_x3_1_]
  | .Atapp x_6_x4_1_ x_5_x4_2_ => con (key 15) [cAstTList x_6_x4_1_, cId x_5_x4_2_]
def cAstTList : List ast.ast_t → ast.exp
  | x :: xs => con (key 0) [cAstT x, cAstTList xs]
  | [] => con (key 1) []
end
mutual
def cPat : ast.pat → ast.exp
  | .Pany => con (key 16) []
  | .Pvar x_1_x2_1_ => con (key 17) [cStr x_1_x2_1_]
  | .Plit x_2_x3_1_ => con (key 18) [cLit x_2_x3_1_]
  | .Pcon x_4_x4_1_ x_3_x4_2_ => con (key 19) [(cOpt cId) x_4_x4_1_, cPatList x_3_x4_2_]
  | .Pref x_5_x5_1_ => con (key 20) [cPat x_5_x5_1_]
  | .Pas x_7_x6_1_ x_6_x6_2_ => con (key 21) [cPat x_7_x6_1_, cStr x_6_x6_2_]
  | .Ptannot x_9_x7_1_ x_8_x7_2_ => con (key 22) [cPat x_9_x7_1_, cAstT x_8_x7_2_]
def cPatList : List ast.pat → ast.exp
  | x :: xs => con (key 0) [cPat x, cPatList xs]
  | [] => con (key 1) []
end
def cLop : ast.lop → ast.exp
  | .Andalso => con (key 23) []
  | .Orelse => con (key 24) []
def cShift : ast.shift → ast.exp
  | .Lsl => con (key 25) []
  | .Lsr => con (key 26) []
  | .Asr => con (key 27) []
  | .Ror => con (key 28) []
def cWordSize : ast.word_size → ast.exp
  | .W8 => con (key 29) []
  | .W64 => con (key 30) []
def cPrim : ast.prim_type → ast.exp
  | .BoolT => con (key 31) []
  | .IntT => con (key 32) []
  | .CharT => con (key 33) []
  | .StrT => con (key 34) []
  | .WordT x_1_x5_1_ => con (key 35) [cWordSize x_1_x5_1_]
  | .Float64T => con (key 36) []
def cDivRound : ast.div_round → ast.exp
  | .TowardsZero => con (key 37) []
  | .RoundDown => con (key 38) []
def cArith : ast.arith → ast.exp
  | .Add => con (key 39) []
  | .Sub => con (key 40) []
  | .Mul => con (key 41) []
  | .Div x_1_x4_1_ => con (key 42) [cDivRound x_1_x4_1_]
  | .Mod x_2_x5_1_ => con (key 43) [cDivRound x_2_x5_1_]
  | .Neg => con (key 44) []
  | .And => con (key 45) []
  | .Xor => con (key 46) []
  | .Or => con (key 47) []
  | .Not => con (key 48) []
  | .Absolute => con (key 49) []
  | .Sqrt => con (key 50) []
  | .FMA => con (key 51) []
  | .Shift x_3_x14_1_ => con (key 52) [cShift x_3_x14_1_]
def cOpb : ast.opb → ast.exp
  | .Lt => con (key 53) []
  | .Gt => con (key 54) []
  | .Leq => con (key 55) []
  | .Geq => con (key 56) []
def cTest : ast.test → ast.exp
  | .Equal => con (key 57) []
  | .Compare x_1_x2_1_ => con (key 58) [cOpb x_1_x2_1_]
  | .AltCompare x_2_x3_1_ => con (key 59) [cOpb x_2_x3_1_]
def cThunkMode : ast.thunk_mode → ast.exp
  | .Evaluated => con (key 60) []
  | .NotEvaluated => con (key 61) []
def cThunkOp : ast.thunk_op → ast.exp
  | .AllocThunk x_1_x1_1_ => con (key 62) [cThunkMode x_1_x1_1_]
  | .UpdateThunk x_2_x2_1_ => con (key 63) [cThunkMode x_2_x2_1_]
  | .ForceThunk => con (key 64) []
def cOp : ast.op → ast.exp
  | .Arith x_2_x1_1_ x_1_x1_2_ => con (key 65) [cArith x_2_x1_1_, cPrim x_1_x1_2_]
  | .UnsafeIndexArith x_3_x2_1_ => con (key 66) [cArith x_3_x2_1_]
  | .UnsafeIndexTest x_4_x3_1_ => con (key 67) [cTest x_4_x3_1_]
  | .FromTo x_6_x4_1_ x_5_x4_2_ => con (key 68) [cPrim x_6_x4_1_, cPrim x_5_x4_2_]
  | .Equality => con (key 69) []
  | .PolyCompare => con (key 70) []
  | .PtrEq => con (key 71) []
  | .Test x_8_x8_1_ x_7_x8_2_ => con (key 72) [cTest x_8_x8_1_, cPrim x_7_x8_2_]
  | .Opapp => con (key 73) []
  | .Opassign => con (key 74) []
  | .Opref => con (key 75) []
  | .Opderef => con (key 76) []
  | .Aw8alloc => con (key 77) []
  | .Aw8sub => con (key 78) []
  | .Aw8length => con (key 79) []
  | .Aw8ScanEq => con (key 80) []
  | .Aw8ScanNeq => con (key 81) []
  | .Aw8update => con (key 82) []
  | .Aw8subBit => con (key 83) []
  | .Aw8updateBit => con (key 84) []
  | .CopyStrStr => con (key 85) []
  | .CopyStrAw8 => con (key 86) []
  | .CopyAw8Str => con (key 87) []
  | .CopyAw8Aw8 => con (key 88) []
  | .CopyVecVec => con (key 89) []
  | .CopyVecArr => con (key 90) []
  | .CopyArrVec => con (key 91) []
  | .CopyArrArr => con (key 92) []
  | .XorAw8Str_unsafe => con (key 93) []
  | .Implode => con (key 94) []
  | .Explode => con (key 95) []
  | .Strsub => con (key 96) []
  | .Strlen => con (key 97) []
  | .StrScanEq => con (key 98) []
  | .StrScanNeq => con (key 99) []
  | .Strcat => con (key 100) []
  | .VfromList => con (key 101) []
  | .Vsub => con (key 102) []
  | .Vlength => con (key 103) []
  | .Aalloc => con (key 104) []
  | .AallocEmpty => con (key 105) []
  | .AallocFixed => con (key 106) []
  | .Asub => con (key 107) []
  | .Alength => con (key 108) []
  | .Aupdate => con (key 109) []
  | .Strsub_unsafe => con (key 110) []
  | .Vsub_unsafe => con (key 111) []
  | .Asub_unsafe => con (key 112) []
  | .Aupdate_unsafe => con (key 113) []
  | .Aw8sub_unsafe => con (key 114) []
  | .Aw8update_unsafe => con (key 115) []
  | .Aw8subBit_unsafe => con (key 116) []
  | .Aw8updateBit_unsafe => con (key 117) []
  | .ThunkOp x_9_x54_1_ => con (key 118) [cThunkOp x_9_x54_1_]
  | .ListAppend => con (key 119) []
  | .ConfigGC => con (key 120) []
  | .FFI x_10_x57_1_ => con (key 121) [cStr x_10_x57_1_]
  | .Eval => con (key 122) []
  | .Env_id => con (key 123) []
def cLocs : ast.locs → ast.exp
  | .NoLocs => con (key 124) []
  | .Locs x_2_x2_1_ x_1_x2_2_ => con (key 125) [(cPair cInt cInt) x_2_x2_1_, (cPair cInt cInt) x_1_x2_2_]
mutual
def cShapeAssert : ast.shape_assert → ast.exp
  | .AnyA => con (key 126) []
  | .PrimA x_1_x2_1_ => con (key 127) [cPrim x_1_x2_1_]
  | .ConsA x_2_x3_1_ => con (key 128) [cId x_2_x3_1_]
  | .TupleA x_3_x4_1_ => con (key 129) [cShapeAssertList x_3_x4_1_]
  | .ListA x_4_x5_1_ => con (key 130) [cShapeAssert x_4_x5_1_]
def cShapeAssertList : List ast.shape_assert → ast.exp
  | x :: xs => con (key 0) [cShapeAssert x, cShapeAssertList xs]
  | [] => con (key 1) []
end
mutual
def cExp : ast.exp → ast.exp
  | .Raise x_1_x1_1_ => con (key 131) [cExp x_1_x1_1_]
  | .Handle x_3_x2_1_ x_2_x2_2_ => con (key 132) [cExp x_3_x2_1_, cExpPes x_2_x2_2_]
  | .Lit x_4_x3_1_ => con (key 133) [cLit x_4_x3_1_]
  | .Con x_6_x4_1_ x_5_x4_2_ => con (key 134) [(cOpt cId) x_6_x4_1_, cExpList x_5_x4_2_]
  | .Ident x_7_x5_1_ => con (key 135) [cId x_7_x5_1_]
  | .Fun x_9_x6_1_ x_8_x6_2_ => con (key 136) [cStr x_9_x6_1_, cExp x_8_x6_2_]
  | .App x_11_x7_1_ x_10_x7_2_ => con (key 137) [cOp x_11_x7_1_, cExpList x_10_x7_2_]
  | .Log x_14_x8_1_ x_13_x8_2_ x_12_x8_3_ => con (key 138) [cLop x_14_x8_1_, cExp x_13_x8_2_, cExp x_12_x8_3_]
  | .If x_17_x9_1_ x_16_x9_2_ x_15_x9_3_ => con (key 139) [cExp x_17_x9_1_, cExp x_16_x9_2_, cExp x_15_x9_3_]
  | .Mat x_19_x10_1_ x_18_x10_2_ => con (key 140) [cExp x_19_x10_1_, cExpPes x_18_x10_2_]
  | .Let x_22_x11_1_ x_21_x11_2_ x_20_x11_3_ => con (key 141) [(cOpt cStr) x_22_x11_1_, cExp x_21_x11_2_, cExp x_20_x11_3_]
  | .Letrec x_24_x12_1_ x_23_x12_2_ => con (key 142) [cExpFuns x_24_x12_1_, cExp x_23_x12_2_]
  | .Tannot x_26_x13_1_ x_25_x13_2_ => con (key 143) [cExp x_26_x13_1_, cAstT x_25_x13_2_]
  | .Lannot x_28_x14_1_ x_27_x14_2_ => con (key 144) [cExp x_28_x14_1_, cLocs x_27_x14_2_]
  | .Open x_30_x15_1_ x_29_x15_2_ => con (key 145) [(cList cStr) x_30_x15_1_, cExp x_29_x15_2_]
  | .Assert x_32_x16_1_ x_31_x16_2_ => con (key 146) [cExp x_32_x16_1_, cShapeAssert x_31_x16_2_]
def cExpList : List ast.exp → ast.exp
  | x :: xs => con (key 0) [cExp x, cExpList xs]
  | [] => con (key 1) []
def cExpPes : List (ast.pat × ast.exp) → ast.exp
  | x :: xs => con (key 0) [cExpPe x, cExpPes xs]
  | [] => con (key 1) []
def cExpPe : ast.pat × ast.exp → ast.exp
  | (p, e) => .Con none [cPat p, cExp e]
def cExpFuns : List (mlstring × mlstring × ast.exp) → ast.exp
  | x :: xs => con (key 0) [cExpFun x, cExpFuns xs]
  | [] => con (key 1) []
def cExpFun : mlstring × mlstring × ast.exp → ast.exp
  | (f, p) => .Con none [cStr f, cExpArg p]
def cExpArg : mlstring × ast.exp → ast.exp
  | (n, e) => .Con none [cStr n, cExp e]
end
mutual
def cDec : ast.dec → ast.exp
  | .Dlet x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ => con (key 147) [cLocs x_3_x1_1_, cPat x_2_x1_2_, cExp x_1_x1_3_]
  | .Dletrec x_5_x2_1_ x_4_x2_2_ => con (key 148) [cLocs x_5_x2_1_, (cList (cPair cStr (cPair cStr cExp))) x_4_x2_2_]
  | .Dtype x_7_x3_1_ x_6_x3_2_ => con (key 149) [cLocs x_7_x3_1_, (cList (cPair (cList cStr) (cPair cStr (cList (cPair cStr (cList cAstT)))))) x_6_x3_2_]
  | .Dtabbrev x_11_x4_1_ x_10_x4_2_ x_9_x4_3_ x_8_x4_4_ => con (key 150) [cLocs x_11_x4_1_, (cList cStr) x_10_x4_2_, cStr x_9_x4_3_, cAstT x_8_x4_4_]
  | .Dexn x_14_x5_1_ x_13_x5_2_ x_12_x5_3_ => con (key 151) [cLocs x_14_x5_1_, cStr x_13_x5_2_, (cList cAstT) x_12_x5_3_]
  | .Dmod x_16_x6_1_ x_15_x6_2_ => con (key 152) [cStr x_16_x6_1_, cDecList x_15_x6_2_]
  | .Dlocal x_18_x7_1_ x_17_x7_2_ => con (key 153) [cDecList x_18_x7_1_, cDecList x_17_x7_2_]
  | .Denv x_19_x8_1_ => con (key 154) [cStr x_19_x8_1_]
  | .Dopen x_21_x9_1_ x_20_x9_2_ => con (key 155) [cLocs x_21_x9_1_, (cList cStr) x_20_x9_2_]
def cDecList : List ast.dec → ast.exp
  | x :: xs => con (key 0) [cDec x, cDecList xs]
  | [] => con (key 1) []
end
theorem rLit {E} (H : Env E) : ∀ x : ast.lit, ∃ w, Ev E (cLit x) w ∧ LIT_TYPE x w
  | .IntLit x_1_x1_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rInt H) x_1_x1_1_
    exact ⟨_, evC (H 6 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Char x_2_x2_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rChr H) x_2_x2_1_
    exact ⟨_, evC (H 7 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .StrLit x_3_x3_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rStr H) x_3_x3_1_
    exact ⟨_, evC (H 8 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Word8 x_4_x4_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rW8 H) x_4_x4_1_
    exact ⟨_, evC (H 9 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Word64 x_5_x5_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rW64 H) x_5_x5_1_
    exact ⟨_, evC (H 10 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Float64 x_6_x6_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rW64 H) x_6_x6_1_
    exact ⟨_, evC (H 11 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
mutual
theorem rAstT {E} (H : Env E) : ∀ x : ast.ast_t, ∃ w, Ev E (cAstT x) w ∧ AST_T_TYPE x w
  | .Atvar x_1_x1_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rStr H) x_1_x1_1_
    exact ⟨_, evC (H 12 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Atfun x_3_x2_1_ x_2_x2_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rAstT H) x_3_x2_1_
    obtain ⟨w2, h2, k2⟩ := (rAstT H) x_2_x2_2_
    exact ⟨_, evC (H 13 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Attup x_4_x3_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rAstTList H) x_4_x3_1_
    exact ⟨_, evC (H 14 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Atapp x_6_x4_1_ x_5_x4_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rAstTList H) x_6_x4_1_
    obtain ⟨w2, h2, k2⟩ := (rId H) x_5_x4_2_
    exact ⟨_, evC (H 15 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
theorem rAstTList {E} (H : Env E) : ∀ x : List ast.ast_t, ∃ w, Ev E (cAstTList x) w ∧ Aux.AST_T_TYPE_list x w
  | x :: xs => by
    obtain ⟨w1, h1, k1⟩ := (rAstT H) x
    obtain ⟨w2, h2, k2⟩ := (rAstTList H) xs
    exact ⟨_, evC (H 0 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | [] => by
    exact ⟨_, evC (H 1 _ rfl) .nil rfl, rfl⟩
end
mutual
theorem rPat {E} (H : Env E) : ∀ x : ast.pat, ∃ w, Ev E (cPat x) w ∧ PAT_TYPE x w
  | .Pany => by
    exact ⟨_, evC (H 16 _ rfl) .nil rfl, rfl⟩
  | .Pvar x_1_x2_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rStr H) x_1_x2_1_
    exact ⟨_, evC (H 17 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Plit x_2_x3_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rLit H) x_2_x3_1_
    exact ⟨_, evC (H 18 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Pcon x_4_x4_1_ x_3_x4_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rOpt H (rId H)) x_4_x4_1_
    obtain ⟨w2, h2, k2⟩ := (rPatList H) x_3_x4_2_
    exact ⟨_, evC (H 19 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Pref x_5_x5_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rPat H) x_5_x5_1_
    exact ⟨_, evC (H 20 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Pas x_7_x6_1_ x_6_x6_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rPat H) x_7_x6_1_
    obtain ⟨w2, h2, k2⟩ := (rStr H) x_6_x6_2_
    exact ⟨_, evC (H 21 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Ptannot x_9_x7_1_ x_8_x7_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rPat H) x_9_x7_1_
    obtain ⟨w2, h2, k2⟩ := (rAstT H) x_8_x7_2_
    exact ⟨_, evC (H 22 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
theorem rPatList {E} (H : Env E) : ∀ x : List ast.pat, ∃ w, Ev E (cPatList x) w ∧ Aux.PAT_TYPE_list x w
  | x :: xs => by
    obtain ⟨w1, h1, k1⟩ := (rPat H) x
    obtain ⟨w2, h2, k2⟩ := (rPatList H) xs
    exact ⟨_, evC (H 0 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | [] => by
    exact ⟨_, evC (H 1 _ rfl) .nil rfl, rfl⟩
end
theorem rLop {E} (H : Env E) : ∀ x : ast.lop, ∃ w, Ev E (cLop x) w ∧ LOP_TYPE x w
  | .Andalso => by
    exact ⟨_, evC (H 23 _ rfl) .nil rfl, rfl⟩
  | .Orelse => by
    exact ⟨_, evC (H 24 _ rfl) .nil rfl, rfl⟩
theorem rShift {E} (H : Env E) : ∀ x : ast.shift, ∃ w, Ev E (cShift x) w ∧ SHIFT_TYPE x w
  | .Lsl => by
    exact ⟨_, evC (H 25 _ rfl) .nil rfl, rfl⟩
  | .Lsr => by
    exact ⟨_, evC (H 26 _ rfl) .nil rfl, rfl⟩
  | .Asr => by
    exact ⟨_, evC (H 27 _ rfl) .nil rfl, rfl⟩
  | .Ror => by
    exact ⟨_, evC (H 28 _ rfl) .nil rfl, rfl⟩
theorem rWordSize {E} (H : Env E) : ∀ x : ast.word_size, ∃ w, Ev E (cWordSize x) w ∧ WORD_SIZE_TYPE x w
  | .W8 => by
    exact ⟨_, evC (H 29 _ rfl) .nil rfl, rfl⟩
  | .W64 => by
    exact ⟨_, evC (H 30 _ rfl) .nil rfl, rfl⟩
theorem rPrim {E} (H : Env E) : ∀ x : ast.prim_type, ∃ w, Ev E (cPrim x) w ∧ PRIM_TYPE_TYPE x w
  | .BoolT => by
    exact ⟨_, evC (H 31 _ rfl) .nil rfl, rfl⟩
  | .IntT => by
    exact ⟨_, evC (H 32 _ rfl) .nil rfl, rfl⟩
  | .CharT => by
    exact ⟨_, evC (H 33 _ rfl) .nil rfl, rfl⟩
  | .StrT => by
    exact ⟨_, evC (H 34 _ rfl) .nil rfl, rfl⟩
  | .WordT x_1_x5_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rWordSize H) x_1_x5_1_
    exact ⟨_, evC (H 35 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Float64T => by
    exact ⟨_, evC (H 36 _ rfl) .nil rfl, rfl⟩
theorem rDivRound {E} (H : Env E) : ∀ x : ast.div_round, ∃ w, Ev E (cDivRound x) w ∧ DIV_ROUND_TYPE x w
  | .TowardsZero => by
    exact ⟨_, evC (H 37 _ rfl) .nil rfl, rfl⟩
  | .RoundDown => by
    exact ⟨_, evC (H 38 _ rfl) .nil rfl, rfl⟩
theorem rArith {E} (H : Env E) : ∀ x : ast.arith, ∃ w, Ev E (cArith x) w ∧ ARITH_TYPE x w
  | .Add => by
    exact ⟨_, evC (H 39 _ rfl) .nil rfl, rfl⟩
  | .Sub => by
    exact ⟨_, evC (H 40 _ rfl) .nil rfl, rfl⟩
  | .Mul => by
    exact ⟨_, evC (H 41 _ rfl) .nil rfl, rfl⟩
  | .Div x_1_x4_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rDivRound H) x_1_x4_1_
    exact ⟨_, evC (H 42 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Mod x_2_x5_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rDivRound H) x_2_x5_1_
    exact ⟨_, evC (H 43 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Neg => by
    exact ⟨_, evC (H 44 _ rfl) .nil rfl, rfl⟩
  | .And => by
    exact ⟨_, evC (H 45 _ rfl) .nil rfl, rfl⟩
  | .Xor => by
    exact ⟨_, evC (H 46 _ rfl) .nil rfl, rfl⟩
  | .Or => by
    exact ⟨_, evC (H 47 _ rfl) .nil rfl, rfl⟩
  | .Not => by
    exact ⟨_, evC (H 48 _ rfl) .nil rfl, rfl⟩
  | .Absolute => by
    exact ⟨_, evC (H 49 _ rfl) .nil rfl, rfl⟩
  | .Sqrt => by
    exact ⟨_, evC (H 50 _ rfl) .nil rfl, rfl⟩
  | .FMA => by
    exact ⟨_, evC (H 51 _ rfl) .nil rfl, rfl⟩
  | .Shift x_3_x14_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rShift H) x_3_x14_1_
    exact ⟨_, evC (H 52 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
theorem rOpb {E} (H : Env E) : ∀ x : ast.opb, ∃ w, Ev E (cOpb x) w ∧ OPB_TYPE x w
  | .Lt => by
    exact ⟨_, evC (H 53 _ rfl) .nil rfl, rfl⟩
  | .Gt => by
    exact ⟨_, evC (H 54 _ rfl) .nil rfl, rfl⟩
  | .Leq => by
    exact ⟨_, evC (H 55 _ rfl) .nil rfl, rfl⟩
  | .Geq => by
    exact ⟨_, evC (H 56 _ rfl) .nil rfl, rfl⟩
theorem rTest {E} (H : Env E) : ∀ x : ast.test, ∃ w, Ev E (cTest x) w ∧ TEST_TYPE x w
  | .Equal => by
    exact ⟨_, evC (H 57 _ rfl) .nil rfl, rfl⟩
  | .Compare x_1_x2_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rOpb H) x_1_x2_1_
    exact ⟨_, evC (H 58 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .AltCompare x_2_x3_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rOpb H) x_2_x3_1_
    exact ⟨_, evC (H 59 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
theorem rThunkMode {E} (H : Env E) : ∀ x : ast.thunk_mode, ∃ w, Ev E (cThunkMode x) w ∧ THUNK_MODE_TYPE x w
  | .Evaluated => by
    exact ⟨_, evC (H 60 _ rfl) .nil rfl, rfl⟩
  | .NotEvaluated => by
    exact ⟨_, evC (H 61 _ rfl) .nil rfl, rfl⟩
theorem rThunkOp {E} (H : Env E) : ∀ x : ast.thunk_op, ∃ w, Ev E (cThunkOp x) w ∧ THUNK_OP_TYPE x w
  | .AllocThunk x_1_x1_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rThunkMode H) x_1_x1_1_
    exact ⟨_, evC (H 62 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .UpdateThunk x_2_x2_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rThunkMode H) x_2_x2_1_
    exact ⟨_, evC (H 63 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .ForceThunk => by
    exact ⟨_, evC (H 64 _ rfl) .nil rfl, rfl⟩
theorem rOp {E} (H : Env E) : ∀ x : ast.op, ∃ w, Ev E (cOp x) w ∧ OP_TYPE x w
  | .Arith x_2_x1_1_ x_1_x1_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rArith H) x_2_x1_1_
    obtain ⟨w2, h2, k2⟩ := (rPrim H) x_1_x1_2_
    exact ⟨_, evC (H 65 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .UnsafeIndexArith x_3_x2_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rArith H) x_3_x2_1_
    exact ⟨_, evC (H 66 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .UnsafeIndexTest x_4_x3_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rTest H) x_4_x3_1_
    exact ⟨_, evC (H 67 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .FromTo x_6_x4_1_ x_5_x4_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rPrim H) x_6_x4_1_
    obtain ⟨w2, h2, k2⟩ := (rPrim H) x_5_x4_2_
    exact ⟨_, evC (H 68 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Equality => by
    exact ⟨_, evC (H 69 _ rfl) .nil rfl, rfl⟩
  | .PolyCompare => by
    exact ⟨_, evC (H 70 _ rfl) .nil rfl, rfl⟩
  | .PtrEq => by
    exact ⟨_, evC (H 71 _ rfl) .nil rfl, rfl⟩
  | .Test x_8_x8_1_ x_7_x8_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rTest H) x_8_x8_1_
    obtain ⟨w2, h2, k2⟩ := (rPrim H) x_7_x8_2_
    exact ⟨_, evC (H 72 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Opapp => by
    exact ⟨_, evC (H 73 _ rfl) .nil rfl, rfl⟩
  | .Opassign => by
    exact ⟨_, evC (H 74 _ rfl) .nil rfl, rfl⟩
  | .Opref => by
    exact ⟨_, evC (H 75 _ rfl) .nil rfl, rfl⟩
  | .Opderef => by
    exact ⟨_, evC (H 76 _ rfl) .nil rfl, rfl⟩
  | .Aw8alloc => by
    exact ⟨_, evC (H 77 _ rfl) .nil rfl, rfl⟩
  | .Aw8sub => by
    exact ⟨_, evC (H 78 _ rfl) .nil rfl, rfl⟩
  | .Aw8length => by
    exact ⟨_, evC (H 79 _ rfl) .nil rfl, rfl⟩
  | .Aw8ScanEq => by
    exact ⟨_, evC (H 80 _ rfl) .nil rfl, rfl⟩
  | .Aw8ScanNeq => by
    exact ⟨_, evC (H 81 _ rfl) .nil rfl, rfl⟩
  | .Aw8update => by
    exact ⟨_, evC (H 82 _ rfl) .nil rfl, rfl⟩
  | .Aw8subBit => by
    exact ⟨_, evC (H 83 _ rfl) .nil rfl, rfl⟩
  | .Aw8updateBit => by
    exact ⟨_, evC (H 84 _ rfl) .nil rfl, rfl⟩
  | .CopyStrStr => by
    exact ⟨_, evC (H 85 _ rfl) .nil rfl, rfl⟩
  | .CopyStrAw8 => by
    exact ⟨_, evC (H 86 _ rfl) .nil rfl, rfl⟩
  | .CopyAw8Str => by
    exact ⟨_, evC (H 87 _ rfl) .nil rfl, rfl⟩
  | .CopyAw8Aw8 => by
    exact ⟨_, evC (H 88 _ rfl) .nil rfl, rfl⟩
  | .CopyVecVec => by
    exact ⟨_, evC (H 89 _ rfl) .nil rfl, rfl⟩
  | .CopyVecArr => by
    exact ⟨_, evC (H 90 _ rfl) .nil rfl, rfl⟩
  | .CopyArrVec => by
    exact ⟨_, evC (H 91 _ rfl) .nil rfl, rfl⟩
  | .CopyArrArr => by
    exact ⟨_, evC (H 92 _ rfl) .nil rfl, rfl⟩
  | .XorAw8Str_unsafe => by
    exact ⟨_, evC (H 93 _ rfl) .nil rfl, rfl⟩
  | .Implode => by
    exact ⟨_, evC (H 94 _ rfl) .nil rfl, rfl⟩
  | .Explode => by
    exact ⟨_, evC (H 95 _ rfl) .nil rfl, rfl⟩
  | .Strsub => by
    exact ⟨_, evC (H 96 _ rfl) .nil rfl, rfl⟩
  | .Strlen => by
    exact ⟨_, evC (H 97 _ rfl) .nil rfl, rfl⟩
  | .StrScanEq => by
    exact ⟨_, evC (H 98 _ rfl) .nil rfl, rfl⟩
  | .StrScanNeq => by
    exact ⟨_, evC (H 99 _ rfl) .nil rfl, rfl⟩
  | .Strcat => by
    exact ⟨_, evC (H 100 _ rfl) .nil rfl, rfl⟩
  | .VfromList => by
    exact ⟨_, evC (H 101 _ rfl) .nil rfl, rfl⟩
  | .Vsub => by
    exact ⟨_, evC (H 102 _ rfl) .nil rfl, rfl⟩
  | .Vlength => by
    exact ⟨_, evC (H 103 _ rfl) .nil rfl, rfl⟩
  | .Aalloc => by
    exact ⟨_, evC (H 104 _ rfl) .nil rfl, rfl⟩
  | .AallocEmpty => by
    exact ⟨_, evC (H 105 _ rfl) .nil rfl, rfl⟩
  | .AallocFixed => by
    exact ⟨_, evC (H 106 _ rfl) .nil rfl, rfl⟩
  | .Asub => by
    exact ⟨_, evC (H 107 _ rfl) .nil rfl, rfl⟩
  | .Alength => by
    exact ⟨_, evC (H 108 _ rfl) .nil rfl, rfl⟩
  | .Aupdate => by
    exact ⟨_, evC (H 109 _ rfl) .nil rfl, rfl⟩
  | .Strsub_unsafe => by
    exact ⟨_, evC (H 110 _ rfl) .nil rfl, rfl⟩
  | .Vsub_unsafe => by
    exact ⟨_, evC (H 111 _ rfl) .nil rfl, rfl⟩
  | .Asub_unsafe => by
    exact ⟨_, evC (H 112 _ rfl) .nil rfl, rfl⟩
  | .Aupdate_unsafe => by
    exact ⟨_, evC (H 113 _ rfl) .nil rfl, rfl⟩
  | .Aw8sub_unsafe => by
    exact ⟨_, evC (H 114 _ rfl) .nil rfl, rfl⟩
  | .Aw8update_unsafe => by
    exact ⟨_, evC (H 115 _ rfl) .nil rfl, rfl⟩
  | .Aw8subBit_unsafe => by
    exact ⟨_, evC (H 116 _ rfl) .nil rfl, rfl⟩
  | .Aw8updateBit_unsafe => by
    exact ⟨_, evC (H 117 _ rfl) .nil rfl, rfl⟩
  | .ThunkOp x_9_x54_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rThunkOp H) x_9_x54_1_
    exact ⟨_, evC (H 118 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .ListAppend => by
    exact ⟨_, evC (H 119 _ rfl) .nil rfl, rfl⟩
  | .ConfigGC => by
    exact ⟨_, evC (H 120 _ rfl) .nil rfl, rfl⟩
  | .FFI x_10_x57_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rStr H) x_10_x57_1_
    exact ⟨_, evC (H 121 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Eval => by
    exact ⟨_, evC (H 122 _ rfl) .nil rfl, rfl⟩
  | .Env_id => by
    exact ⟨_, evC (H 123 _ rfl) .nil rfl, rfl⟩
theorem rLocs {E} (H : Env E) : ∀ x : ast.locs, ∃ w, Ev E (cLocs x) w ∧ LOCS_TYPE x w
  | .NoLocs => by
    exact ⟨_, evC (H 124 _ rfl) .nil rfl, rfl⟩
  | .Locs x_2_x2_1_ x_1_x2_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rPair H (rInt H) (rInt H)) x_2_x2_1_
    obtain ⟨w2, h2, k2⟩ := (rPair H (rInt H) (rInt H)) x_1_x2_2_
    exact ⟨_, evC (H 125 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
mutual
theorem rShapeAssert {E} (H : Env E) : ∀ x : ast.shape_assert, ∃ w, Ev E (cShapeAssert x) w ∧ SHAPE_ASSERT_TYPE x w
  | .AnyA => by
    exact ⟨_, evC (H 126 _ rfl) .nil rfl, rfl⟩
  | .PrimA x_1_x2_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rPrim H) x_1_x2_1_
    exact ⟨_, evC (H 127 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .ConsA x_2_x3_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rId H) x_2_x3_1_
    exact ⟨_, evC (H 128 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .TupleA x_3_x4_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rShapeAssertList H) x_3_x4_1_
    exact ⟨_, evC (H 129 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .ListA x_4_x5_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rShapeAssert H) x_4_x5_1_
    exact ⟨_, evC (H 130 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
theorem rShapeAssertList {E} (H : Env E) : ∀ x : List ast.shape_assert, ∃ w, Ev E (cShapeAssertList x) w ∧ Aux.SHAPE_ASSERT_TYPE_list x w
  | x :: xs => by
    obtain ⟨w1, h1, k1⟩ := (rShapeAssert H) x
    obtain ⟨w2, h2, k2⟩ := (rShapeAssertList H) xs
    exact ⟨_, evC (H 0 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | [] => by
    exact ⟨_, evC (H 1 _ rfl) .nil rfl, rfl⟩
end
mutual
theorem rExp {E} (H : Env E) : ∀ x : ast.exp, ∃ w, Ev E (cExp x) w ∧ EXP_TYPE x w
  | .Raise x_1_x1_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rExp H) x_1_x1_1_
    exact ⟨_, evC (H 131 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Handle x_3_x2_1_ x_2_x2_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rExp H) x_3_x2_1_
    obtain ⟨w2, h2, k2⟩ := (rExpPes H) x_2_x2_2_
    exact ⟨_, evC (H 132 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Lit x_4_x3_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rLit H) x_4_x3_1_
    exact ⟨_, evC (H 133 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Con x_6_x4_1_ x_5_x4_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rOpt H (rId H)) x_6_x4_1_
    obtain ⟨w2, h2, k2⟩ := (rExpList H) x_5_x4_2_
    exact ⟨_, evC (H 134 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Ident x_7_x5_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rId H) x_7_x5_1_
    exact ⟨_, evC (H 135 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Fun x_9_x6_1_ x_8_x6_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rStr H) x_9_x6_1_
    obtain ⟨w2, h2, k2⟩ := (rExp H) x_8_x6_2_
    exact ⟨_, evC (H 136 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .App x_11_x7_1_ x_10_x7_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rOp H) x_11_x7_1_
    obtain ⟨w2, h2, k2⟩ := (rExpList H) x_10_x7_2_
    exact ⟨_, evC (H 137 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Log x_14_x8_1_ x_13_x8_2_ x_12_x8_3_ => by
    obtain ⟨w1, h1, k1⟩ := (rLop H) x_14_x8_1_
    obtain ⟨w2, h2, k2⟩ := (rExp H) x_13_x8_2_
    obtain ⟨w3, h3, k3⟩ := (rExp H) x_12_x8_3_
    exact ⟨_, evC (H 138 _ rfl) (.cons h1 (.cons h2 (.cons h3 .nil))) rfl, w1, w2, w3, rfl, k1, k2, k3⟩
  | .If x_17_x9_1_ x_16_x9_2_ x_15_x9_3_ => by
    obtain ⟨w1, h1, k1⟩ := (rExp H) x_17_x9_1_
    obtain ⟨w2, h2, k2⟩ := (rExp H) x_16_x9_2_
    obtain ⟨w3, h3, k3⟩ := (rExp H) x_15_x9_3_
    exact ⟨_, evC (H 139 _ rfl) (.cons h1 (.cons h2 (.cons h3 .nil))) rfl, w1, w2, w3, rfl, k1, k2, k3⟩
  | .Mat x_19_x10_1_ x_18_x10_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rExp H) x_19_x10_1_
    obtain ⟨w2, h2, k2⟩ := (rExpPes H) x_18_x10_2_
    exact ⟨_, evC (H 140 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Let x_22_x11_1_ x_21_x11_2_ x_20_x11_3_ => by
    obtain ⟨w1, h1, k1⟩ := (rOpt H (rStr H)) x_22_x11_1_
    obtain ⟨w2, h2, k2⟩ := (rExp H) x_21_x11_2_
    obtain ⟨w3, h3, k3⟩ := (rExp H) x_20_x11_3_
    exact ⟨_, evC (H 141 _ rfl) (.cons h1 (.cons h2 (.cons h3 .nil))) rfl, w1, w2, w3, rfl, k1, k2, k3⟩
  | .Letrec x_24_x12_1_ x_23_x12_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rExpFuns H) x_24_x12_1_
    obtain ⟨w2, h2, k2⟩ := (rExp H) x_23_x12_2_
    exact ⟨_, evC (H 142 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Tannot x_26_x13_1_ x_25_x13_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rExp H) x_26_x13_1_
    obtain ⟨w2, h2, k2⟩ := (rAstT H) x_25_x13_2_
    exact ⟨_, evC (H 143 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Lannot x_28_x14_1_ x_27_x14_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rExp H) x_28_x14_1_
    obtain ⟨w2, h2, k2⟩ := (rLocs H) x_27_x14_2_
    exact ⟨_, evC (H 144 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Open x_30_x15_1_ x_29_x15_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rList H (rStr H)) x_30_x15_1_
    obtain ⟨w2, h2, k2⟩ := (rExp H) x_29_x15_2_
    exact ⟨_, evC (H 145 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Assert x_32_x16_1_ x_31_x16_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rExp H) x_32_x16_1_
    obtain ⟨w2, h2, k2⟩ := (rShapeAssert H) x_31_x16_2_
    exact ⟨_, evC (H 146 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
theorem rExpList {E} (H : Env E) : ∀ x : List ast.exp, ∃ w, Ev E (cExpList x) w ∧ Aux.EXP_TYPE_list x w
  | x :: xs => by
    obtain ⟨w1, h1, k1⟩ := (rExp H) x
    obtain ⟨w2, h2, k2⟩ := (rExpList H) xs
    exact ⟨_, evC (H 0 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | [] => by
    exact ⟨_, evC (H 1 _ rfl) .nil rfl, rfl⟩
theorem rExpPes {E} (H : Env E) : ∀ x : List (ast.pat × ast.exp), ∃ w, Ev E (cExpPes x) w ∧ Aux.EXP_TYPE_pes x w
  | x :: xs => by
    obtain ⟨w1, h1, k1⟩ := (rExpPe H) x
    obtain ⟨w2, h2, k2⟩ := (rExpPes H) xs
    exact ⟨_, evC (H 0 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | [] => by
    exact ⟨_, evC (H 1 _ rfl) .nil rfl, rfl⟩
theorem rExpPe {E} (H : Env E) : ∀ x : ast.pat × ast.exp, ∃ w, Ev E (cExpPe x) w ∧ Aux.EXP_TYPE_pe x w
  | (p, e) => by
    obtain ⟨w1, h1, k1⟩ := (rPat H) p
    obtain ⟨w2, h2, k2⟩ := (rExp H) e
    exact ⟨_, evT (.cons h1 (.cons h2 .nil)), w1, w2, rfl, k1, k2⟩
theorem rExpFuns {E} (H : Env E) : ∀ x : List (mlstring × mlstring × ast.exp), ∃ w, Ev E (cExpFuns x) w ∧ Aux.EXP_TYPE_funs x w
  | x :: xs => by
    obtain ⟨w1, h1, k1⟩ := (rExpFun H) x
    obtain ⟨w2, h2, k2⟩ := (rExpFuns H) xs
    exact ⟨_, evC (H 0 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | [] => by
    exact ⟨_, evC (H 1 _ rfl) .nil rfl, rfl⟩
theorem rExpFun {E} (H : Env E) : ∀ x : mlstring × mlstring × ast.exp, ∃ w, Ev E (cExpFun x) w ∧ Aux.EXP_TYPE_fun x w
  | (f, p) => by
    obtain ⟨w1, h1, k1⟩ := (rStr H) f
    obtain ⟨w2, h2, k2⟩ := (rExpArg H) p
    exact ⟨_, evT (.cons h1 (.cons h2 .nil)), w1, w2, rfl, k1, k2⟩
theorem rExpArg {E} (H : Env E) : ∀ x : mlstring × ast.exp, ∃ w, Ev E (cExpArg x) w ∧ Aux.EXP_TYPE_arg x w
  | (n, e) => by
    obtain ⟨w1, h1, k1⟩ := (rStr H) n
    obtain ⟨w2, h2, k2⟩ := (rExp H) e
    exact ⟨_, evT (.cons h1 (.cons h2 .nil)), w1, w2, rfl, k1, k2⟩
end
mutual
theorem rDec {E} (H : Env E) : ∀ x : ast.dec, ∃ w, Ev E (cDec x) w ∧ DEC_TYPE x w
  | .Dlet x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ => by
    obtain ⟨w1, h1, k1⟩ := (rLocs H) x_3_x1_1_
    obtain ⟨w2, h2, k2⟩ := (rPat H) x_2_x1_2_
    obtain ⟨w3, h3, k3⟩ := (rExp H) x_1_x1_3_
    exact ⟨_, evC (H 147 _ rfl) (.cons h1 (.cons h2 (.cons h3 .nil))) rfl, w1, w2, w3, rfl, k1, k2, k3⟩
  | .Dletrec x_5_x2_1_ x_4_x2_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rLocs H) x_5_x2_1_
    obtain ⟨w2, h2, k2⟩ := (rList H (rPair H (rStr H) (rPair H (rStr H) (rExp H)))) x_4_x2_2_
    exact ⟨_, evC (H 148 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Dtype x_7_x3_1_ x_6_x3_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rLocs H) x_7_x3_1_
    obtain ⟨w2, h2, k2⟩ := (rList H (rPair H (rList H (rStr H)) (rPair H (rStr H) (rList H (rPair H (rStr H) (rList H (rAstT H))))))) x_6_x3_2_
    exact ⟨_, evC (H 149 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Dtabbrev x_11_x4_1_ x_10_x4_2_ x_9_x4_3_ x_8_x4_4_ => by
    obtain ⟨w1, h1, k1⟩ := (rLocs H) x_11_x4_1_
    obtain ⟨w2, h2, k2⟩ := (rList H (rStr H)) x_10_x4_2_
    obtain ⟨w3, h3, k3⟩ := (rStr H) x_9_x4_3_
    obtain ⟨w4, h4, k4⟩ := (rAstT H) x_8_x4_4_
    exact ⟨_, evC (H 150 _ rfl) (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) rfl, w1, w2, w3, w4, rfl, k1, k2, k3, k4⟩
  | .Dexn x_14_x5_1_ x_13_x5_2_ x_12_x5_3_ => by
    obtain ⟨w1, h1, k1⟩ := (rLocs H) x_14_x5_1_
    obtain ⟨w2, h2, k2⟩ := (rStr H) x_13_x5_2_
    obtain ⟨w3, h3, k3⟩ := (rList H (rAstT H)) x_12_x5_3_
    exact ⟨_, evC (H 151 _ rfl) (.cons h1 (.cons h2 (.cons h3 .nil))) rfl, w1, w2, w3, rfl, k1, k2, k3⟩
  | .Dmod x_16_x6_1_ x_15_x6_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rStr H) x_16_x6_1_
    obtain ⟨w2, h2, k2⟩ := (rDecList H) x_15_x6_2_
    exact ⟨_, evC (H 152 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Dlocal x_18_x7_1_ x_17_x7_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rDecList H) x_18_x7_1_
    obtain ⟨w2, h2, k2⟩ := (rDecList H) x_17_x7_2_
    exact ⟨_, evC (H 153 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | .Denv x_19_x8_1_ => by
    obtain ⟨w1, h1, k1⟩ := (rStr H) x_19_x8_1_
    exact ⟨_, evC (H 154 _ rfl) (.cons h1 .nil) rfl, w1, rfl, k1⟩
  | .Dopen x_21_x9_1_ x_20_x9_2_ => by
    obtain ⟨w1, h1, k1⟩ := (rLocs H) x_21_x9_1_
    obtain ⟨w2, h2, k2⟩ := (rList H (rStr H)) x_20_x9_2_
    exact ⟨_, evC (H 155 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
theorem rDecList {E} (H : Env E) : ∀ x : List ast.dec, ∃ w, Ev E (cDecList x) w ∧ Aux.DEC_TYPE_list x w
  | x :: xs => by
    obtain ⟨w1, h1, k1⟩ := (rDec H) x
    obtain ⟨w2, h2, k2⟩ := (rDecList H) xs
    exact ⟨_, evC (H 0 _ rfl) (.cons h1 (.cons h2 .nil)) rfl, w1, w2, rfl, k1, k2⟩
  | [] => by
    exact ⟨_, evC (H 1 _ rfl) .nil rfl, rfl⟩
end
end Aux.BasisDefValue

set_option maxRecDepth 1000000 in
theorem Aux.BasisDefValue.codeOK : Aux.BasisDefValue.cList Aux.BasisDefValue.cDec basisProg.basis = progcode.code := by basis_def_kernel_rfl
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
/-! HOL4's property of `basis_v` holds, so `basis_v` represents the program `basis`. The environment of the translated compiler has every constructor of `Aux.BasisDefValue.tab`: the kernel looks
each name up. HOL4 runs the 45,000 nodes of the code one by one; here an induction over programs (`Aux.BasisDefValue.rDec`) covers them all. -/
open ml_prog ml_translator semanticPrimitives decodeProg
noncomputable def Aux.BasisDefValue.E0 : sem_env v := merge_env empty_env (merge_env decodeProg_env_114 init_env)
theorem Aux.BasisDefValue.look0 : Aux.BasisDefValue.tab.map (fun r => Aux.BasisDefValue.look Aux.BasisDefValue.E0.c r.1) = Aux.BasisDefValue.tab.map (fun r => some r.2) := by basis_def_kernel_rfl
theorem Aux.BasisDefValue.env0 : Aux.BasisDefValue.Env Aux.BasisDefValue.E0 := by
  intro i r h
  have g := congrArg (fun l => l[i]?) Aux.BasisDefValue.look0
  simp only [List.getElem?_map, h, Option.map_some, Option.some.injEq] at g
  rw [Aux.BasisDefValue.look_eq]; exact g
def Aux.BasisDefValue.P (x : v) : Prop := LIST_TYPE AstProg.DEC_TYPE basisProg.basis x ∧
    ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop), ∃ refs' po',
      eval_rel (build_state refs po) (merge_env empty_env (merge_env decodeProg_env_114 init_env)) progcode.code (build_state (HOL.APPEND refs refs') po') x ∧
        (no_change_refs progcode.code → refs' = [])
theorem Aux.BasisDefValue.basis_v_full : Aux.BasisDefValue.P basis_defProg.basis_v := by
  obtain ⟨w, h, k⟩ := Aux.BasisDefValue.rList Aux.BasisDefValue.env0 (Aux.BasisDefValue.rDec Aux.BasisDefValue.env0) basisProg.basis
  rw [Aux.BasisDefValue.codeOK] at h
  have ex : ∃ x, Aux.BasisDefValue.P x := by
   refine ⟨w, k, fun refs po => ⟨[], po, ⟨rfl, 0, 0, ?_⟩, fun _ => rfl⟩⟩
   have e : HOL.APPEND refs [] = refs := by simp [HOL.APPEND]
   rw [e]; exact h _
  exact (HOL.Aux.specPick Aux.BasisDefValue.P).property ex
theorem basis_defProg.basis_v_thm : LIST_TYPE AstProg.DEC_TYPE basisProg.basis basis_defProg.basis_v := Aux.BasisDefValue.basis_v_full.1
