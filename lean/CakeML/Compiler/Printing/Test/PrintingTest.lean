import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Printing.Test.PrintingTestDefs
import CakeML.Compiler.Inference.Tests.BasisTypeCheck
import CakeML.Compiler.Printing.AddPrintVals
import CakeML.Compiler.Printing.TypeDecToPP
import CakeML.Compiler.Printing.PrintTweaks
import CakeML.Compiler.Inference.InferCv
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Printing.AddPrintValsCv

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace printingTest
open HOL

/- HOL4: x_list_chars =
  ["hello"; "there"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy";
   "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy";
   "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; "dummy"; " "; "!"; "\""; "#"; "$"; "%"; "&"; "'"; "(";
   ")"; "*"; "+"; ","; "-"; "."; "/"; "0"; "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "9"; ":"; ";"; "<"; "="; ">"; "?";
   "@"; "A"; "B"; "C"; "D"; "E"; "F"; "G"; "H"; "I"; "J"; "K"; "L"; "M"; "N"; "O"; "P"; "Q"; "R"; "S"; "T"; "U"; "V";
   "W"; "X"; "Y"; "Z"; "["; "\\"; "]"; "^"; "_"; "`"; "a"; "b"; "c"; "d"; "e"; "f"; "g"; "h"; "i"; "j"; "k"; "l"; "m";
   "n"; "o"; "p"; "q"; "r"; "s"; "t"; "u"; "v"; "w"; "x"; "y"; "z"; "{"; "|"; "}"; "~"] -/
theorem x_list_chars_thm :
    x_list_chars =
      [lit "hello", lit "there", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy",
        lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy",
        lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy",
        lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy", lit "dummy",
        lit "dummy", lit "dummy", lit " ", lit "!", lit "\"", lit "#", lit "$", lit "%", lit "&", lit "'", lit "(",
        lit ")", lit "*", lit "+", lit ",", lit "-", lit ".", lit "/", lit "0", lit "1", lit "2", lit "3", lit "4",
        lit "5", lit "6", lit "7", lit "8", lit "9", lit ":", lit ";", lit "<", lit "=", lit ">", lit "?", lit "@",
        lit "A", lit "B", lit "C", lit "D", lit "E", lit "F", lit "G", lit "H", lit "I", lit "J", lit "K", lit "L",
        lit "M", lit "N", lit "O", lit "P", lit "Q", lit "R", lit "S", lit "T", lit "U", lit "V", lit "W", lit "X",
        lit "Y", lit "Z", lit "[", lit "\\", lit "]", lit "^", lit "_", lit "`", lit "a", lit "b", lit "c", lit "d",
        lit "e", lit "f", lit "g", lit "h", lit "i", lit "j", lit "k", lit "l", lit "m", lit "n", lit "o", lit "p",
        lit "q", lit "r", lit "s", lit "t", lit "u", lit "v", lit "w", lit "x", lit "y", lit "z", lit "{", lit "|",
        lit "}", lit "~"] := by
  set_option maxRecDepth 20000 in rfl

end printingTest
