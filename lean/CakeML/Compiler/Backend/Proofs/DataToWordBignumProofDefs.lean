import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Basis.Pure.Mllist
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordGcProofDefs
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Proofs.WordDepthProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProofDefs
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordDepth

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_bignumProof
open HOL
open data_to_word (Add_location AnyArith_location Div_location Mod_location Mul_location Sub_location)
open multiword (mw_op)
open wordLang (Assign Call Const exp prog)

/- HOL4: ∀n. get_iop n = if n = 0 then Add else if n = 1 then Sub else if n = 4 then Mul else if n = 5 then Div else Mod -/
def get_iop (n : Nat) : mw_op :=
  if n = 0 then multiword.Add
  else if n = 1 then multiword.Sub else if n = 4 then multiword.Mul else if n = 5 then multiword.Div else multiword.Mod

/- HOL4: ∀op_index i j.
    int_op op_index i j =
    if op_index = 0 then SOME (i + j)
    else if op_index = 1 then SOME (i − j)
    else if op_index = 4 then SOME (i * j)
    else if op_index = 5 ∧ j ≠ 0 then SOME (i / j)
    else if op_index = 6 ∧ j ≠ 0 then SOME (i % j)
    else NONE -/
def int_op (op_index : Nat) (i : Int) (j : Int) : Option Int :=
  if op_index = 0 then some (i + j)
  else
    if op_index = 1 then some (i - j)
    else
      if op_index = 4 then some (i * j)
      else
        if op_index = 5 ∧ ¬j = int_of_num 0 then some (int_div i j)
        else if op_index = 6 ∧ ¬j = int_of_num 0 then some (int_mod i j) else none

/- HOL4: ∀index.
    Arith_location index =
    if index = 0 then Add_location
    else if index = 1 then Sub_location
    else if index = 4 then Mul_location
    else if index = 5 then Div_location
    else if index = 6 then Mod_location
    else ARB -/
def Arith_location (index : Nat) : Nat :=
  if index = 0 then Add_location
  else
    if index = 1 then Sub_location
    else if index = 4 then Mul_location else if index = 5 then Div_location else if index = 6 then Mod_location else ARB

/- HOL4: ∀index.
    Arith_code index = Seq (Assign 6 (Const (&(2 * index)))) (Call NONE (SOME AnyArith_location) [0; 2; 4; 6] NONE) -/
def Arith_code (index : Nat) : prog :=
  wordLang.Seq (Assign 6 (Const (int_of_num (2 * index)))) (Call none (some AnyArith_location) [0, 2, 4, 6] none)

end data_to_word_bignumProof
