import CakeML.Compiler.Backend.WordUnreach

open Classical
noncomputable section
namespace word_unreach_test
open HOL wordLang word_unreach

/- HOL4: remove_unreach (Seq (Move 1 [(1,11);(2,22);(3,33)]) (Move 1 [(3,1);(2,99)])) = Move 1 [(3,11);(2,99);(1,11)] -/
theorem remove_unreach_test :
  remove_unreach (.Seq (.Move 1 [(1,11), (2,22), (3,33)]) (.Move 1 [(3,1), (2,99)])) =
    .Move 1 [(3,11), (2,99), (1,11)] := by simp [remove_unreach, Seq_assoc_right, Seq_assoc_right_fuel, SimpSeq, dest_Seq_Move, merge_moves, ALOOKUP, misc.anub]


