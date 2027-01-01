import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Inference.Tests.BasisTypeCheck
import CakeML.Compiler.Printing.AddPrintVals
import CakeML.Compiler.Printing.TypeDecToPP
import CakeML.Compiler.Printing.PrintTweaks
import CakeML.Compiler.Inference.InferCv
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Printing.AddPrintValsCvDefs
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlmap
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace printingTest
open HOL
open mlint (int_cmp)
open mlmap (fromList map)
open mlstring (implode mlstring)

inductive «example» where
  | Ex_A (_ : Nat) (_ : List «example»)
  | Ex_B (_ : Nat)
  deriving Inhabited

/- HOL4: (∀ys xs j i.
     muddle i xs (Ex_A j ys) = Ex_A (i + j) (TAKE 2 xs ++ DROP 2 (MAP (muddle (i + 1) (DROP 2 xs ++ TAKE 2 ys)) ys))) ∧
  ∀xs n i. muddle i xs (Ex_B n) = Ex_A (i + n) xs -/
def muddle : Nat → List «example» → «example» → «example»
  | i, xs, «example».Ex_A j ys =>
    «example».Ex_A (i + j) (APPEND (TAKE 2 xs) (DROP 2 (MAP (muddle (i + 1) (APPEND (DROP 2 xs) (TAKE 2 ys))) ys)))
  | i, xs, «example».Ex_B n => «example».Ex_A (i + n) xs

/- HOL4: x1 = Ex_A 42 [Ex_B 5; Ex_B 7] -/
def x1 : «example» := «example».Ex_A 42 [«example».Ex_B 5, «example».Ex_B 7]

/- HOL4: x2 = muddle 3 [x1] x1 -/
def x2 : «example» := muddle 3 [x1] x1

/- HOL4: x3 = [muddle 17 [x2; x1] x2] -/
def x3 : List «example» := [muddle 17 [x2, x1] x2]

/- HOL4: x4 = SOME (Ex_A 3 x3) -/
def x4 : Option «example» := some («example».Ex_A 3 x3)

/- HOL4: x_list_bool = [T; F; T] -/
def x_list_bool : List Prop := [True, False, True]

/- HOL4: x_list_chars = ["hello"; "there"] ++ GENLIST (λn. if n < 32 then "dummy" else STRING (CHR n) "") 127 -/
def x_list_chars : List (List char) :=
  APPEND [lit "hello", lit "there"] (GENLIST (fun n => if n < 32 then lit "dummy" else [CHR n]) 127)

/- HOL4: x_list_strs = MAP implode x_list_chars ++ [implode (CONCAT x_list_chars)] -/
def x_list_strs : List mlstring := APPEND (MAP implode x_list_chars) [implode (FLAT x_list_chars)]

/- HOL4: x_maps = [(1,fromList int_cmp [(1,"x"); (2,"y")])] -/
def x_maps : List (Int × map Int (List char)) :=
  [(int_of_num 1, fromList int_cmp [(int_of_num 1, lit "x"), (int_of_num 2, lit "y")])]

end printingTest
