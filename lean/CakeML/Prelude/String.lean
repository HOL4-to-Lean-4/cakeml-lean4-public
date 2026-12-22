/-
  HOL4 library: string (type char with 256 values, string = char list), numposrep, ASCIInumbers.
-/
import CakeML.Prelude.Toto
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace HOL

/- HOL4: string$char: new type in bijection with {n | n < 256} (ABS = CHR, REP = ORD) -/
structure char where
  val : Fin 256
  deriving DecidableEq, Repr, Inhabited

/- HOL4: string$ORD (representation function of char) -/
def ORD (c : char) : Nat := c.val.val
/-- Unspecified value of `CHR n` for `n ≥ 256` (abstraction function applied outside the representing set). -/
opaque CHR_unspec : Nat → char
/- HOL4: string$CHR (abstraction function of char): CHR (ORD c) = c, n < 256 ==> ORD (CHR n) = n -/
def CHR (n : Nat) : char := if h : n < 256 then ⟨⟨n, h⟩⟩ else CHR_unspec n

/- HOL4: string$string (type abbreviation string = char list) -/
abbrev string := List char

/-- Helper (not a HOL4 constant): the HOL4 string literal "s" for an ASCII Lean string `s`. -/
def lit (s : String) : string := s.toList.map (fun c => CHR c.toNat)
/-- Helper (not a HOL4 constant): the HOL4 character literal #"c" for an ASCII Lean char `c`. -/
def chr (c : Char) : char := CHR c.toNat

/- HOL4: string$isLower / isUpper / isDigit / isAlpha / isHexDigit / isAlphaNum / isPrint / isSpace /
   isGraph / isPunct / isAscii / isCntrl -/
def isLower (c : char) : Prop := 97 ≤ ORD c ∧ ORD c ≤ 122
def isUpper (c : char) : Prop := 65 ≤ ORD c ∧ ORD c ≤ 90
def isDigit (c : char) : Prop := 48 ≤ ORD c ∧ ORD c ≤ 57
def isAlpha (c : char) : Prop := isLower c ∨ isUpper c
def isHexDigit (c : char) : Prop :=
  (48 ≤ ORD c ∧ ORD c ≤ 57) ∨ (97 ≤ ORD c ∧ ORD c ≤ 102) ∨ (65 ≤ ORD c ∧ ORD c ≤ 70)
def isAlphaNum (c : char) : Prop := isAlpha c ∨ isDigit c
def isPrint (c : char) : Prop := 32 ≤ ORD c ∧ ORD c < 127
def isSpace (c : char) : Prop := ORD c = 32 ∨ (9 ≤ ORD c ∧ ORD c ≤ 13)
def isGraph (c : char) : Prop := isPrint c ∧ ¬ isSpace c
def isPunct (c : char) : Prop := isGraph c ∧ ¬ isAlphaNum c
def isAscii (c : char) : Prop := ORD c ≤ 127
def isCntrl (c : char) : Prop := ORD c < 32 ∨ 127 ≤ ORD c
/- HOL4: string$toLower / toUpper -/
def toLower (c : char) : char := if isUpper c then CHR (ORD c + 32) else c
def toUpper (c : char) : char := if isLower c then CHR (ORD c - 32) else c
/- HOL4: string$char_lt / char_le / char_gt / char_ge (overloaded <, <=, >, >= on char) -/
def char_lt (a b : char) : Prop := ORD a < ORD b
def char_le (a b : char) : Prop := ORD a ≤ ORD b
def char_gt (a b : char) : Prop := ORD a > ORD b
def char_ge (a b : char) : Prop := ORD a ≥ ORD b
/- HOL4: string$char_compare: char_compare c1 c2 = num_compare (ORD c1) (ORD c2) -/
def char_compare (c1 c2 : char) : ordering := num_compare (ORD c1) (ORD c2)
/- HOL4: comparison$char_cmp (overload) -/
abbrev char_cmp := char_compare
/- HOL4: string$char_size: char_size c = 0 -/
def char_size (_ : char) : Nat := 0
/- HOL4: string$string_compare: string_compare = list_compare char_compare -/
def string_compare (s1 s2 : string) : ordering := list_compare char_compare s1 s2
abbrev string_cmp := string_compare
/- HOL4: string$STRING (overload of CONS), EMPTYSTRING, CONCAT (overload of FLAT), STRCAT (overload of APPEND),
   STRLEN (overload of LENGTH) -/
abbrev STRING (c : char) (s : string) : string := c :: s
abbrev CONCAT (l : List string) : string := FLAT l
abbrev STRCAT (s1 s2 : string) : string := s1 ++ s2
abbrev STRLEN (s : string) : Nat := s.length
/- HOL4: string$IMPLODE / EXPLODE (both the identity on char lists) -/
def IMPLODE : List char → string
  | [] => []
  | c :: cs => c :: IMPLODE cs
def EXPLODE : string → List char
  | [] => []
  | c :: s => c :: EXPLODE s
/- HOL4: string$SUB: SUB (s,n) = EL n s -/
def SUB (p : string × Nat) : char := EL p.2 p.1
/- HOL4: string$STR: STR c = [c] -/
def STR (c : char) : string := [c]
/- HOL4: string$SUBSTRING: SUBSTRING (s,i,n) = SEG n i s -/
def SUBSTRING (p : string × Nat × Nat) : string := SEG p.2.2 p.2.1 p.1
/- HOL4: string$TRANSLATE: TRANSLATE f s = CONCAT (MAP f s) -/
def TRANSLATE (f : char → string) (s : string) : string := FLAT (s.map f)
/- HOL4: string$EXTRACT -/
def EXTRACT : string × Nat × Option Nat → string
  | (s, i, none) => SUBSTRING (s, i, s.length - i)
  | (s, i, some n) => SUBSTRING (s, i, n)
/- HOL4: string$DEST_STRING -/
def DEST_STRING : string → Option (char × string)
  | [] => none
  | c :: rst => some (c, rst)
/- HOL4: string$string_lt (overloaded < on strings) -/
def string_lt : string → string → Prop
  | _, [] => False
  | [], _ :: _ => True
  | c1 :: s1, c2 :: s2 => char_lt c1 c2 ∨ (c1 = c2 ∧ string_lt s1 s2)
def string_le (s1 s2 : string) : Prop := s1 = s2 ∨ string_lt s1 s2
def string_gt (s1 s2 : string) : Prop := string_lt s2 s1
def string_ge (s1 s2 : string) : Prop := string_le s2 s1

namespace Aux
theorem SPLITP_snd_le {α : Type} (P : α → Prop) : ∀ l : List α, (SPLITP P l).2.length ≤ l.length
  | [] => by simp [SPLITP]
  | x :: l => by
    unfold SPLITP
    by_cases h : P x
    · simp [h]
    · simp [h]; have := SPLITP_snd_le P l; omega
theorem SPLITP_snd_lt {α : Type} (P : α → Prop) (x : α) (l : List α)
    (h : ¬ (SPLITP P (x :: l)).1 = []) : (SPLITP P (x :: l)).2.length < l.length + 1 := by
  unfold SPLITP at *
  by_cases hp : P x
  · simp [hp] at h
  · simp [hp]; have := SPLITP_snd_le P l; omega
theorem TL_length_le {α : Type} (l : List α) : (TL l).length ≤ l.length - 1 := by
  cases l <;> simp [TL]
end Aux

/- HOL4: string$TOKENS:
     TOKENS P [] = [] /\
     TOKENS P (h::t) = let (l,r) = SPLITP P (h::t) in if NULL l then TOKENS P (TL r) else l::TOKENS P r -/
def TOKENS {α : Type} (P : α → Prop) : List α → List (List α)
  | [] => []
  | h :: t =>
    if hn : (SPLITP P (h :: t)).1 = [] then TOKENS P (TL (SPLITP P (h :: t)).2)
    else (SPLITP P (h :: t)).1 :: TOKENS P (SPLITP P (h :: t)).2
termination_by l => l.length
decreasing_by
  · have := Aux.SPLITP_snd_le P (h :: t)
    have := Aux.TL_length_le (SPLITP P (h :: t)).2
    simp at *; omega
  · have := Aux.SPLITP_snd_lt P h t hn; simp; omega
/- HOL4: string$FIELDS:
     FIELDS P [] = [[]] /\
     FIELDS P (h::t) = let (l,r) = SPLITP P (h::t) in
       if NULL l then []::FIELDS P (TL r) else if NULL r then [l] else l::FIELDS P (TL r) -/
def FIELDS {α : Type} (P : α → Prop) : List α → List (List α)
  | [] => [[]]
  | h :: t =>
    if (SPLITP P (h :: t)).1 = [] then [] :: FIELDS P (TL (SPLITP P (h :: t)).2)
    else if (SPLITP P (h :: t)).2 = [] then [(SPLITP P (h :: t)).1]
    else (SPLITP P (h :: t)).1 :: FIELDS P (TL (SPLITP P (h :: t)).2)
termination_by l => l.length
decreasing_by
  all_goals
    have := Aux.SPLITP_snd_le P (h :: t)
    have := Aux.TL_length_le (SPLITP P (h :: t)).2
    simp at *; omega

/-! numposrep -/

/- HOL4: numposrep$l2n: l2n b [] = 0 /\ l2n b (h::t) = h MOD b + b * l2n b t -/
def l2n (b : Nat) : List Nat → Nat
  | [] => 0
  | h :: t => h % b + b * l2n b t
/- HOL4: numposrep$n2l: n2l b n = if n < b \/ b < 2 then [n MOD b] else n MOD b :: n2l b (n DIV b) -/
def n2l (b n : Nat) : List Nat :=
  if h : n < b ∨ b < 2 then [n % b] else n % b :: n2l b (n / b)
termination_by n
decreasing_by
  apply Nat.div_lt_self <;> omega

/-! ASCIInumbers -/

/- HOL4: ASCIInumbers$s2n: s2n b f s = l2n b (MAP f (REVERSE s)) -/
def s2n (b : Nat) (f : char → Nat) (s : string) : Nat := l2n b (s.reverse.map f)
/- HOL4: ASCIInumbers$n2s: n2s b f n = REVERSE (MAP f (n2l b n)) -/
def n2s (b : Nat) (f : Nat → char) (n : Nat) : string := ((n2l b n).map f).reverse
/- HOL4: ASCIInumbers$HEX -/
def HEX (n : Nat) : char :=
  if n < 10 then CHR (48 + n) else if n < 16 then CHR (65 + (n - 10)) else CHR 0
/- HOL4: ASCIInumbers$UNHEX -/
def UNHEX (c : char) : Nat :=
  let n := ORD c
  if 48 ≤ n ∧ n ≤ 57 then n - 48 else
  if 97 ≤ n ∧ n ≤ 102 then 10 + n - 97 else
  if 65 ≤ n ∧ n ≤ 70 then 10 + n - 65 else 0
/- HOL4: ASCIInumbers$num_from_dec_string etc. -/
def num_from_bin_string (s : string) : Nat := s2n 2 UNHEX s
def num_from_oct_string (s : string) : Nat := s2n 8 UNHEX s
def num_from_dec_string (s : string) : Nat := s2n 10 UNHEX s
def num_from_hex_string (s : string) : Nat := s2n 16 UNHEX s
def num_to_bin_string (n : Nat) : string := n2s 2 HEX n
def num_to_oct_string (n : Nat) : string := n2s 8 HEX n
def num_to_dec_string (n : Nat) : string := n2s 10 HEX n
def num_to_hex_string (n : Nat) : string := n2s 16 HEX n
/- HOL4: ASCIInumbers$fromDecString / fromHexString -/
def fromDecString (s : string) : Option Nat :=
  if s ≠ [] ∧ EVERY isDigit s then some (num_from_dec_string s) else none
def fromHexString (s : string) : Option Nat :=
  if s ≠ [] ∧ EVERY isHexDigit s then some (num_from_hex_string s) else none

end HOL

end
