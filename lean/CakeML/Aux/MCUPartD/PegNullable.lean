/-
  Auxiliary (part D): nonterminals of the CakeML PEG that cannot succeed without consuming a token.
-/
import CakeML.Compiler.Parsing.CmlPEG

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL peg

variable {α β γ δ : Type}

theorem not_peg0 {G : peg.peg α β γ δ} (eps : grammar.inf β → Bool)
    {xs : List (grammar.inf β × pegsym α β γ δ)} (hG : G.rules = FUPDATE_LIST FEMPTY xs)
    (h : xs.all (fun p => !Aux.M3PartA.canEmpty eps p.2 || eps p.1) = true)
    {n : grammar.inf β} {f : γ → γ} (hn : eps n = false) : ¬ peg0 G (.nt n f) := by
  intro hp
  have key := Aux.M3PartA.canEmpty_sound G eps (fun m e hl he => by
    rw [hG] at hl
    rcases Aux.M3PartA.lookup_mem hl with hm | hm
    · have := List.all_eq_true.mp h (m, e) hm
      simpa [he] using this
    · cases hm) hp
  simp only [Aux.M3PartA.canEmpty] at key
  rw [hn] at key
  cases key

set_option maxRecDepth 8000 in
theorem cml_not_peg0 {n : gram.NT} {f : List gram.mlptree → List gram.mlptree}
    (hn : Aux.M3PartA.nullableNonterminal n = false) : ¬ peg0 cmlPEG.cmlPEG (.nt n f) := by
  apply not_peg0 Aux.M3PartA.nullableNonterminal (G := cmlPEG.cmlPEG) ?hG ?h hn
  case hG =>
    unfold cmlPEG.cmlPEG
    dsimp only
  rfl

end Aux.MCUPartD
