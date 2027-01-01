import CakeML.Replay.ParserProofs5
/-!
# HOL4's `finite_map.FLOOKUP_SIMP` with its variables in the order of a second recording

HOL4 states this theorem for a function `f` and an operation `op`, among other variables. Two recordings of HOL4 list these two in different orders,
because the order follows from the names that HOL4 made up. `parserProg`'s proof uses the theorem of one recording, and the packed proof comes from
the other (`K4.finite_map.FLOOKUP_SIMQ`). Here the same theorem gets the other order. Lean's kernel checks it like every declaration.
-/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let old := `K4.finite_map.FLOOKUP_SIMQ
  forallBoundedTelescope (← getConstInfo old).type (some 10) fun x body => do
    let y := (x.extract 0 8).push x[9]! |>.push x[8]!
    let type ← mkForallFVars y body
    let value ← mkLambdaFVars y (mkAppN (mkConst old) x)
    addDecl (.thmDecl { name := `K4.finite_map.FLOOKUP_SIMP, levelParams := [], type, value })
