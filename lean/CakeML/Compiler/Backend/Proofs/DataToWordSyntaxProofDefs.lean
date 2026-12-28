import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.WordConvsProof
import CakeML.Compiler.Backend.Proofs.WordToWordProof
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosLang
import CakeML.Misc.Misc

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_syntaxProof
open HOL

/- HOL4: stubs_fst =
  [7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 29; 30; 31; 33; 34; 35; 36; 37; 38; 39; 40; 24; 25;
   26; 27; 28; 41; 42; 43; 44; 32; 45; 67; 66; 65; 64; 60; 63; 62; 61; 59; 58; 57; 56; 55; 53; 54; 52; 51; 50; 49; 48;
   47; 46] -/
def stubs_fst : List Nat :=
  [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 24, 25,
    26, 27, 28, 41, 42, 43, 44, 32, 45, 67, 66, 65, 64, 60, 63, 62, 61, 59, 58, 57, 56, 55, 53, 54, 52, 51, 50, 49, 48,
    47, 46]

end data_to_word_syntaxProof
