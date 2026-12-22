/-
  Translation of CakeML `semantics/tokenUtilsScript.sml` (milestone 1).
  Everything of HOL4 theory `tokenUtils` is in namespace `tokenUtils`.
  Ancestors: tokens grammar[qualified]. `tokenUtils.destTOK` (on symbols) differs from
  `grammar.destTOK` (on symbol/location pairs).
-/
import CakeML.Semantics.Tokens
import CakeML.Prelude.Grammar
open Classical

noncomputable section

namespace tokenUtils
open HOL tokens mlstring

/- HOL4: Definition isInt_def[simp]:
  isInt (IntT i) = T ∧
  isInt _ = F -/
def isInt : token → Prop
  | IntT _ => True
  | _ => False

/- HOL4: Definition isString_def[simp]:
  isString (StringT _) = T ∧
  isString _ = F -/
def isString : token → Prop
  | StringT _ => True
  | _ => False

/- HOL4: Definition isAlphaT_def[simp]:
  isAlphaT (AlphaT s) = T ∧
  isAlphaT _ = F -/
def isAlphaT : token → Prop
  | AlphaT _ => True
  | _ => False

/- HOL4: Definition isSymbolT_def[simp]:
  isSymbolT (SymbolT s) = T ∧
  isSymbolT _ = F -/
def isSymbolT : token → Prop
  | SymbolT _ => True
  | _ => False

/- HOL4: Definition isAlphaSym_def[simp]:
  isAlphaSym (AlphaT _) = T ∧
  isAlphaSym (SymbolT _) = T ∧
  isAlphaSym _ = F -/
def isAlphaSym : token → Prop
  | AlphaT _ => True
  | SymbolT _ => True
  | _ => False

/- HOL4: Definition isTyvarT_def[simp]:
  isTyvarT (TyvarT _) = T ∧
  isTyvarT _ = F -/
def isTyvarT : token → Prop
  | TyvarT _ => True
  | _ => False

/- HOL4: Definition isWhitespaceT_def[simp]:
  (isWhitespaceT (WhitespaceT _) ⇔ T) ∧
  (isWhitespaceT _ ⇔ F) -/
def isWhitespaceT : token → Prop
  | WhitespaceT _ => True
  | _ => False

/- HOL4: Definition isCharT_def[simp]:
  (isCharT (CharT _) ⇔ T) ∧
  (isCharT _ ⇔ F) -/
def isCharT : token → Prop
  | CharT _ => True
  | _ => False

/- HOL4: Definition isWordT_def[simp]:
  (isWordT (WordT _) ⇔ T) ∧
  (isWordT _ ⇔ F) -/
def isWordT : token → Prop
  | WordT _ => True
  | _ => False

/- HOL4: Definition isLongidT_def[simp]:
  (isLongidT (LongidT _ _) ⇔ T) ∧
  (isLongidT _ ⇔ F) -/
def isLongidT : token → Prop
  | LongidT _ _ => True
  | _ => False

/- HOL4: Definition destLongidT_def[simp]:
  (destLongidT (LongidT str s) = SOME (str,s)) ∧
  (destLongidT _ = NONE) -/
def destLongidT : token → Option (path × mlstring)
  | LongidT str s => some (str, s)
  | _ => none

/- HOL4: Theorem destLongidT_EQ_SOME[simp]:
   destLongidT t = SOME strs ⇔ ∃str s. t = LongidT str s ∧ strs = (str, s) -/
theorem destLongidT_EQ_SOME :
    ∀ (t : token) (strs : path × mlstring),
      destLongidT t = some strs ↔ ∃ str s, t = LongidT str s ∧ strs = (str, s) := by
  intro t strs
  cases t with
  | LongidT p s =>
    simp only [destLongidT, Option.some.injEq]
    constructor
    · intro h; exact ⟨p, s, rfl, h.symm⟩
    · rintro ⟨_, _, h, rfl⟩; injection h with h1 h2; subst h1; subst h2; rfl
  | _ => simp [destLongidT]

/- HOL4: Definition destTyvarPT_def[simp]:
  (destTyvarPT (Lf (TOK (TyvarT s),_)) = SOME s) ∧
  (destTyvarPT _ = NONE) -/
def destTyvarPT {β γ : Type} : grammar.parsetree token β γ → Option mlstring
  | grammar.Lf (grammar.TOK (TyvarT s), _) => some s
  | _ => none

/- HOL4: Definition destLf_def[simp]:
  (destLf (Lf (x,_)) = SOME x) ∧ (destLf _ = NONE) -/
def destLf {α β γ : Type} : grammar.parsetree α β γ → Option (grammar.symbol α β)
  | grammar.Lf (x, _) => some x
  | _ => none

/- HOL4: Definition destTOK_def[simp]:
  (destTOK (TOK t) = SOME t) ∧ (destTOK _ = NONE) -/
def destTOK {α β : Type} : grammar.symbol α β → Option α
  | grammar.TOK t => some t
  | _ => none

/- HOL4: Definition destAlphaT_def[simp]:
  (destAlphaT (AlphaT s) = SOME s) ∧ (destAlphaT _ = NONE) -/
def destAlphaT : token → Option mlstring
  | AlphaT s => some s
  | _ => none

/- HOL4: Theorem destAlphaT_EQ_SOME[simp]:
   destAlphaT t = SOME s ⇔ t = AlphaT s -/
theorem destAlphaT_EQ_SOME : ∀ (t : token) (s : mlstring), destAlphaT t = some s ↔ t = AlphaT s := by
  intro t s
  cases t <;> simp [destAlphaT]

/- HOL4: Definition destSymbolT_def[simp]:
  (destSymbolT (SymbolT s) = SOME s) ∧
  (destSymbolT _ = NONE) -/
def destSymbolT : token → Option mlstring
  | SymbolT s => some s
  | _ => none

/- HOL4: Theorem destSymbolT_EQ_SOME[simp]:
   destSymbolT t = SOME s ⇔ t = SymbolT s -/
theorem destSymbolT_EQ_SOME : ∀ (t : token) (s : mlstring), destSymbolT t = some s ↔ t = SymbolT s := by
  intro t s
  cases t <;> simp [destSymbolT]

/- HOL4: Definition destIntT_def[simp]:
  (destIntT (IntT i) = SOME i) ∧
  (destIntT _ = NONE) -/
def destIntT : token → Option Int
  | IntT i => some i
  | _ => none

/- HOL4: Definition destCharT_def[simp]:
  (destCharT (CharT c) = SOME c) ∧
  (destCharT _ = NONE) -/
def destCharT : token → Option char
  | CharT c => some c
  | _ => none

/- HOL4: Definition destStringT_def[simp]:
  (destStringT (StringT s) = SOME s) ∧
  (destStringT _ = NONE) -/
def destStringT : token → Option mlstring
  | StringT s => some s
  | _ => none

/- HOL4: Definition destWordT_def[simp]:
  (destWordT (WordT w) = SOME w) ∧
  (destWordT _ = NONE) -/
def destWordT : token → Option Nat
  | WordT w => some w
  | _ => none

/- HOL4: Definition destFFIT_def[simp]:
  (destFFIT (FFIT s) = SOME s) ∧
  (destFFIT _ = NONE) -/
def destFFIT : token → Option mlstring
  | FFIT s => some s
  | _ => none

/- HOL4: Definition destREPLIDT_def[simp]:
  (destREPLIDT (REPLIDT s) = SOME s) ∧
  (destREPLIDT _ = NONE) -/
def destREPLIDT : token → Option mlstring
  | REPLIDT s => some s
  | _ => none

end tokenUtils

end
