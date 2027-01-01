import Lake
open Lake DSL

package «cakeml» where

-- Batteries v4.28.0, rev 495c008c
require batteries from git "https://github.com/leanprover-community/batteries" @ "v4.28.0"

@[default_target]
lean_lib «CakeML» where
  -- the two theorems that run the compiler (CakeML.CvTranslator.Native) need a stack of more than 8 MB
  weakLeanArgs := #["-s", "262144"]

-- The evaluator for these two theorems, compiled to machine code. The interpreter that `native_decide` uses otherwise is about 15 times slower.
lean_lib «CvNativeEval» where
  precompileModules := true
