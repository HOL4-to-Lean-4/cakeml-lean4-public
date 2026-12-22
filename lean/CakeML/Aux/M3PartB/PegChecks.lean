import CakeML.Aux.M3PartB.PegGrammar

noncomputable section
namespace Aux.M3PartB
open HOL grammar gram tokens location mlstring cmlPEG peg tokenUtils

def tableRows {α β : Type} (m : fmap α β) (xs : List (α × β)) (_ : m = FUPDATE_LIST FEMPTY xs) := xs

def parserRows := tableRows cmlPEG.rules _ rfl

def entryOK (i : Nat) : Prop :=
  let row := parserRows[i]?.getD (mkNT nV, .empty [])
  Checks row.2 (TreeResult row.1)

theorem checksChoices (a as Q) : Checks (choicel (a :: as)) Q ↔ Checks a Q ∧ Checks (choicel as) Q := by
  exact checksChoice .. 

theorem checksEqTok (t Q) : Checks (tokeq t) Q ↔ ∀ l, Q [Lf (TK t,l)] [(TK t,l)] := by
  simp [tokeq, checksToken, mktokLf] <;> grind

theorem checksNamed (n Q) : Checks (pnt n) Q ↔
    ∀ t, ptree_head t = NN n → valid_lptree cmlG t → Q [t] (real_fringe t) :=
  checksNT ..

theorem checksMap (p f Q) : Checks (pegf p f) Q ↔ Checks p (fun x u => Q (f x) u) := by
  simp only [pegf,checksSeq,checksEmpty,List.append_nil]

theorem checksSeries (ps f Q) : Checks (seql ps f) Q ↔
    Checks (ps.foldr (fun p acc => peg.seq p acc (· ++ ·)) (.empty [])) (fun x u => Q (f x) u) :=
  checksMap ..

theorem isAlphaSymCases (t) : isAlphaSym t ↔ (∃ s, t = AlphaT s) ∨ ∃ s, t = SymbolT s := by
  cases t <;> simp [isAlphaSym]
theorem isIntCases (t) : isInt t ↔ ∃ s, t = IntT s := by
  cases t <;> simp [isInt]
theorem isStringCases (t) : isString t ↔ ∃ s, t = StringT s := by
  cases t <;> simp [isString]
theorem isWordTCases (t) : isWordT t ↔ ∃ s, t = WordT s := by
  cases t <;> simp [isWordT]
theorem isCharTCases (t) : isCharT t ↔ ∃ s, t = CharT s := by
  cases t <;> simp [isCharT]
theorem isTyvarTCases (t) : isTyvarT t ↔ ∃ s, t = TyvarT s := by
  cases t <;> simp [isTyvarT]
theorem isLongidCases (t) : isLongidT t ↔ ∃ p s, t = LongidT p s := by
  cases t <;> simp [isLongidT]
theorem isFFICases (t) : IS_SOME (destFFIT t) ↔ ∃ s, t = FFIT s := by
  cases t <;> simp [destFFIT,IS_SOME]
theorem isModCases (t) : isLongModidT t ↔ ∃ p s, t = LongidT p s ∧ validModPath p ∧ validModName s := by
  cases t <;> simp [isLongModidT] <;> grind
theorem destLongidPair (t p s) : destLongidT t = some (p,s) ↔ t = LongidT p s := by
  cases t <;> simp [destLongidT]

end Aux.M3PartB
