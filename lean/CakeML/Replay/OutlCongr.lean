import CakeML.Replay.HolBaseProofs15
/-! `Klign.outl.congr_simp`, which one proof of `FromCakeProofs` names. Lean makes such a lemma only when a tactic asks for it, so the proof file can't count on it being there:
it depends on which facts were proved earlier in the same file. This module makes it once and keeps it. -/
open Lean in
run_cmd Elab.Command.liftCoreM do
  executeReservedNameAction `Klign.outl.congr_simp
  unless (← getEnv).contains `Klign.outl.congr_simp do throwError "not made"
