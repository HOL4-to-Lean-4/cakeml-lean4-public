import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
/-! The REPL's program as the list of its declarations. HOL4's proof that the program is the beginning of the compiler's program looks at both lists, and the packs
`ReplProofs*` use the names that the release gives the compiler's declarations. -/
set_option maxRecDepth 100000
/- HOL4: repl_prog = [...], with the declarations written out -/
theorem replProgCells : repl_moduleProg.repl_prog =
    [Aux.M22Programs.dec_0, Aux.M22Programs.dec_1, Aux.M22Programs.dec_2, Aux.M22Programs.dec_3, Aux.M22Programs.dec_5, Aux.M22Programs.dec_7,
      Aux.M22Programs.dec_8, Aux.M22Programs.dec_9, Aux.M22Programs.dec_10, Aux.M22Programs.dec_11, Aux.M22Programs.dec_12, Aux.M22Programs.dec_13,
      Aux.M22Programs.dec_14, Aux.M22Programs.dec_15, Aux.M22Programs.dec_16, Aux.M22Programs.dec_17, Aux.M22Programs.dec_18, Aux.M22Programs.dec_20,
      Aux.M22Programs.dec_21, Aux.M22Programs.dec_22, Aux.M22Programs.dec_23, Aux.M22Programs.dec_26, Aux.M22Programs.dec_27, Aux.M22Programs.dec_28,
      Aux.M22Programs.dec_29, Aux.M22Programs.dec_32, Aux.M22Programs.dec_33, Aux.M22Programs.dec_44, Aux.M22Programs.dec_61, Aux.M22Programs.dec_161,
      Aux.M22Programs.dec_169, Aux.M22Programs.dec_215, Aux.M22Programs.dec_282, Aux.M22Programs.dec_283, Aux.M22Programs.dec_284,
      Aux.M22Programs.dec_285, Aux.M22Programs.dec_286, Aux.M22Programs.dec_287, Aux.M22Programs.dec_288, Aux.M22Programs.dec_289,
      Aux.M22Programs.dec_290, Aux.M22Programs.dec_291, Aux.M22Programs.dec_292, Aux.M22Programs.dec_75, Aux.M22Programs.dec_293,
      Aux.M22Programs.dec_294, Aux.M22Programs.dec_295, Aux.M22Programs.dec_296, Aux.M22Programs.dec_297, Aux.M22Programs.dec_298,
      Aux.M22Programs.dec_299, Aux.M22Programs.dec_306, Aux.M22Programs.dec_312, Aux.M22Programs.dec_313, Aux.M22Programs.dec_343,
      Aux.M22Programs.dec_372, Aux.M22Programs.dec_373, Aux.M22Programs.dec_374, Aux.M22Programs.dec_375, Aux.M22Programs.dec_376,
      Aux.M22Programs.dec_377, Aux.M22Programs.dec_378, Aux.M22Programs.dec_379, Aux.M22Programs.dec_380, Aux.M22Programs.dec_381,
      Aux.M22Programs.dec_382, Aux.M22Programs.dec_383, Aux.M22Programs.dec_384, Aux.M22Programs.dec_385, Aux.M22Programs.dec_387,
      Aux.M22Programs.dec_389, Aux.M22Programs.dec_391, Aux.M22Programs.dec_392, Aux.M22Programs.dec_393, Aux.M22Programs.dec_394,
      Aux.M22Programs.dec_421, Aux.M22Programs.dec_449, Aux.M22Programs.dec_471, Aux.M22Programs.dec_472, Aux.M22Programs.dec_493,
      Aux.M22Programs.dec_494, Aux.M22Programs.dec_513, Aux.M22Programs.dec_582, Aux.M22Programs.dec_583, Aux.M22Programs.dec_584,
      Aux.M22Programs.dec_715, Aux.M22Programs.dec_739, Aux.M22Programs.dec_761, Aux.M22Programs.dec_773, Aux.M22Programs.dec_848,
      Aux.M22Programs.dec_853, Aux.M22Programs.dec_978, Aux.M22Programs.dec_1025, Aux.M22Programs.dec_1091, Aux.M22Programs.dec_1155,
      Aux.M22Programs.dec_1271, Aux.M22Programs.dec_1272, Aux.M22Programs.dec_1280, Aux.M22Programs.dec_1281, Aux.M22Programs.dec_1282,
      Aux.M22Programs.dec_1283, Aux.M22Programs.dec_1284, Aux.M22Programs.dec_1285, Aux.M22Programs.dec_1286, Aux.M22Programs.dec_1287,
      Aux.M22Programs.dec_1288, Aux.M22Programs.dec_1289, Aux.M22Programs.dec_1558, Aux.M22Programs.dec_1560, Aux.M22Programs.dec_1561,
      Aux.M22Programs.dec_1562, Aux.M22Programs.dec_1563, Aux.M22Programs.dec_1564, Aux.M22Programs.dec_1565, Aux.M22Programs.dec_1574,
      Aux.M22Programs.dec_1585] := rfl
