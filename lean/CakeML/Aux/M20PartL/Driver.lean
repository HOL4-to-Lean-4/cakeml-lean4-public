import CakeML.Aux.M20PartL.Install

open Classical HOL
open backend_common (metadata)
open ffi (ffiname)
open labLang (Section_num line sec Label LabAsm Lab Jump)
open labProps (sec_labels_ok)
open labSem (loc_to_pc asm_fetch_aux is_Label upd_pc upd_reg inc_pc)
open misc (good_dimindex app_list append)
open sptree (domain lookup)
open stackLang (prog)
open stackProps (call_args)
open stackSem (result evaluate)
open stack_alloc (next_lab)
open stack_to_lab (flatten find_lab compile_jump prog_to_section)
open targetSem (machine_result)
open wordSem (word_loc Word Loc)
namespace Aux.M20PartL
variable {α β γ : Type} {I : Layout} {s u : stackSem.state α β γ}
    {t v w : labSem.state α β γ} {p q : prog} {n l pc : Nat} {cs bs : List Nat}
    {r : Option (result α)} {top : Prop} {ls : List line} {code : List sec}

/-- Calls and back edges consume clock. Structural subprograms only need a
nonincreasing clock, since they decrease the second coordinate. -/
theorem driver (L : Rules I) (E : Extend I)
    (lookupLoc : ∀ {s : stackSem.state α β γ} {t : labSem.state α β γ} {a b},
      Rel I s t → stackSem.loc_check s.code (a,b) → Has t.code a b)
    (neg : ∀ c (x y : word_loc α), wordSem.word_cmp (stack_to_lab.negate c) x y =
      OPTION_MAP (fun z => ¬z) (wordSem.word_cmp c x y))
    (p : prog) (s : stackSem.state α β γ) : Correct I p s := by
  have ih : Earlier I p s := by
    intro q u h
    exact driver L E lookupLoc neg q u
  cases p
  case Skip => exact doSkip
  case Tick => exact doTick L
  case Halt a => exact doHalt L a
  case Inst i => exact doInst L i
  case Return a => exact doReturn L a
  case Raise a => exact doRaise L a
  case Continue a => exact doContinue a
  case Break a => exact doBreak L a
  case LocValue a m k => exact doLoc L lookupLoc a m k
  case Seq => exact doSeq L ih
  case Loop => exact doLoop L ih
  case If => exact doIf L neg ih
  case JumpLower a b m => exact doLower L a b m ih
  case RawCall m => exact doRaw L m ih
  case Call ret d handler =>
    rcases ret with _|⟨q,lr,a,b⟩
    · exact doTail L ih
    · exact doCall L ih
  case Install => exact doInstall L E _ _ _ _ _ _
  case FFI => exact doIo L _ _ _ _ _ _
  case ShMemOp op i a => cases a; exact doShared L _ _ _ _
  all_goals
    intro r u top n l cs bs t he hn h _ _ _
    have h0 := flags h
    rw [stackSem.evaluate_def] at he
    simp [h0.1,h0.2.1,h0.2.2] at he
    exact (hn he.1.symm).elim
termination_by (s.clock,stackLang.prog_size p)
decreasing_by
  rcases h with ha | ⟨ha,hb⟩
  · exact Prod.Lex.left _ _ ha
  · rcases Nat.lt_or_eq_of_le ha with hl|he
    · exact Prod.Lex.left _ _ hl
    · rw [he]; exact Prod.Lex.right _ hb

theorem toTags (h : EVERY (fun k => IS_SOME (loc_to_pc n k code)) (APPEND (APPEND cs bs) [0])) :
    Tags code n cs bs := by
  intro k hk
  have hh := every.mp h k hk
  cases he : loc_to_pc n k code with
  | none => rw [he] at hh; exact False.elim hh
  | some pc => exact ⟨_,he⟩

end Aux.M20PartL
