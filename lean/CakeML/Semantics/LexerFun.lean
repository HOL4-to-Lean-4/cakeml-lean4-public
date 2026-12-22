/-
  Translation of CakeML `semantics/lexer_funScript.sml` (milestone 1).
  Everything of HOL4 theory `lexer_fun` is in namespace `lexer_fun`.
  HOL4 string literals "..." are written `lit "..."`, character literals #"c" are `chr 'c'`.
  HOL4 patterns on character literals (e.g. `#"\\"::cs`) are written as `c :: cs` with tests
  `c = chr '\\'` in the same order (same first-match meaning).
-/
import CakeML.Prelude.Location
import CakeML.Semantics.Tokens
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace lexer_fun
open HOL location tokens mlstring

/- HOL4: Datatype:
  symbol = StringS string
         | CharS char
         | NumberS int
         | WordS num
         | LongS (string list) string (* ["Foo";"Bar"] "<" is Foo.Bar.< *)
         | FFIS string
         | OtherS string
         | ErrorS -/
inductive symbol where
  | StringS : string → symbol
  | CharS : char → symbol
  | NumberS : Int → symbol
  | WordS : Nat → symbol
  | LongS : List string → string → symbol
  | FFIS : string → symbol
  | OtherS : string → symbol
  | ErrorS : symbol
  deriving Inhabited

export symbol (StringS CharS NumberS WordS LongS FFIS OtherS ErrorS)

/- HOL4: Definition mkCharS_def:
  (mkCharS (StringS s) = if LENGTH s = 1 then CharS (HD s)
                         else ErrorS) /\
  (mkCharS _ = ErrorS) -/
def mkCharS : symbol → symbol
  | StringS s => if LENGTH s = 1 then CharS (HD s) else ErrorS
  | _ => ErrorS

/- HOL4: Definition read_while_def:
  (read_while P "" s = (IMPLODE (REVERSE s),"")) /\
  (read_while P (STRING c cs) s =
     if P c then read_while P cs (c :: s)
            else (IMPLODE (REVERSE s),STRING c cs)) -/
def read_while (P : char → Prop) : string → List char → string × string
  | [], s => (IMPLODE (REVERSE s), [])
  | c :: cs, s => if P c then read_while P cs (c :: s) else (IMPLODE (REVERSE s), c :: cs)

/- HOL4: Theorem read_while_thm:
   ∀cs s cs' s'.
       (read_while P cs s = (s',cs')) ⇒ STRLEN cs' <= STRLEN cs -/
theorem read_while_thm :
    ∀ (P : char → Prop), ∀ (cs : string) (s : List char) (cs' s' : string),
      read_while P cs s = (s', cs') → STRLEN cs' ≤ STRLEN cs := by
  intro P cs
  induction cs with
  | nil =>
    intro s cs' s' h
    simp only [read_while, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp
  | cons c cs ih =>
    intro s cs' s' h
    unfold read_while at h
    by_cases hp : P c
    · rw [if_pos hp] at h
      have := ih _ _ _ h
      simp only [STRLEN, List.length_cons] at *
      omega
    · rw [if_neg hp] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp

/- HOL4: Definition is_single_char_symbol_def:
  is_single_char_symbol c = MEM c "()[]{},;" -/
def is_single_char_symbol (c : char) : Prop := MEM c (lit "()[]{},;")

/- HOL4: Definition isSymbol_def:
  isSymbol c = MEM c (CHR 96 (* backquote *) :: "!%&$#+-⁄:<=>?@\\~^|*")
  (in this comment the character after "+-" is written as ⁄ because the source text would end
   the Lean comment; the source character is the slash) -/
def isSymbol (c : char) : Prop := MEM c (CHR 96 :: lit "!%&$#+-/:<=>?@\\~^|*")

/- HOL4: Definition next_loc_def:
  next_loc n (POSN r c) = POSN r (c+n) ∧
  next_loc n x = x -/
def next_loc (n : Nat) : locn → locn
  | POSN r c => POSN r (c + n)
  | x => x

/- HOL4: Definition next_line_def:
  next_line (POSN r c) = POSN (r+1) 0 ∧
  next_line x = x -/
def next_line : locn → locn
  | POSN r _ => POSN (r + 1) 0
  | x => x

/- HOL4: Definition read_char_as_3digits_def:
  read_char_as_3digits str =
  let ds = TAKE 3 str ;
      rest = DROP 3 str ;
  in
    if LENGTH ds < 3 then NONE
    else
      case FOLDL (λA d. case A of
                          NONE => NONE
                        | SOME A0 => if isDigit d then
                                       SOME (10 * A0 + (ORD d - 48))
                                     else NONE)
                 (SOME 0) ds of
        NONE => NONE
      | SOME ci =>
          if ci < 256 then SOME (CHR ci, rest)
          else NONE -/
def read_char_as_3digits (str : string) : Option (char × string) :=
  let ds := TAKE 3 str
  let rest := DROP 3 str
  if LENGTH ds < 3 then none
  else
    match FOLDL (fun (A : Option Nat) d => match A with
                    | none => none
                    | some A0 => if isDigit d then some (10 * A0 + (ORD d - 48)) else none)
                 (some 0) ds with
    | none => none
    | some ci => if ci < 256 then some (CHR ci, rest) else none

/- HOL4: Theorem read_char_as_3digits_reduces:
  ∀str0 c str.
    read_char_as_3digits str0 = SOME (c, str) ⇒
    LENGTH str0 = LENGTH str + 3 -/
theorem read_char_as_3digits_reduces :
    ∀ (str0 : string) (c : char) (str : string),
      read_char_as_3digits str0 = some (c, str) → LENGTH str0 = LENGTH str + 3 := by
  intro str0 c str h
  unfold read_char_as_3digits at h
  simp only at h
  split at h
  · simp at h
  · rename_i hlen
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        simp [LENGTH, TAKE] at hlen ⊢
        omega
      · simp at h

end lexer_fun

namespace Aux
open HOL lexer_fun
theorem read_while_snd_le (P : char → Prop) :
    ∀ (l acc : List char), (read_while P l acc).2.length ≤ l.length
  | [], acc => by simp [read_while]
  | c :: cs, acc => by
    unfold read_while
    by_cases h : P c
    · simp only [h, if_true]; have := read_while_snd_le P cs (c :: acc); simp; omega
    · simp [h]
theorem read_char_as_3digits_snd {l : List char} {c : char} {r : List char}
    (h : read_char_as_3digits l = some (c, r)) : r.length ≤ l.length := by
  unfold read_char_as_3digits at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h; obtain ⟨_, rfl⟩ := h; simp
      · simp at h
end Aux

namespace lexer_fun
open HOL location tokens mlstring

/- HOL4: Definition read_string_def:
  read_string str s (loc:locn) =
    if str = "" then (ErrorS, loc, "") else
    if HD str = #"\"" then (StringS s, loc, TL str) else
    if HD str = #"\n" then (ErrorS, next_line loc, TL str) else
    if HD str <> #"\\" then
      read_string (TL str) (s ++ [HD str]) (next_loc 1 loc)
    else
      case TL str of
      | #"\\"::cs => read_string cs (s ++ "\\") (next_loc 2 loc)
      | #"\""::cs => read_string cs (s ++ "\"") (next_loc 2 loc)
      | #"a"::cs => read_string cs (s ++ [CHR 7]) (next_loc 2 loc)
      | #"b"::cs => read_string cs (s ++ [CHR 8]) (next_loc 2 loc)
      | #"t"::cs => read_string cs (s ++ [CHR 9]) (next_loc 2 loc)
      | #"n"::cs => read_string cs (s ++ [CHR 10]) (next_loc 2 loc)
      | #"v"::cs => read_string cs (s ++ [CHR 11]) (next_loc 2 loc)
      | #"f"::cs => read_string cs (s ++ [CHR 12]) (next_loc 2 loc)
      | #"r"::cs => read_string cs (s ++ [CHR 13]) (next_loc 2 loc)
      | c::cs => if isDigit c then
                   case read_char_as_3digits (c::cs) of
                     NONE => (ErrorS, loc, c::cs)
                   | SOME (c, cs') => read_string cs' (s ++ [c])
                                                      (next_loc 4 loc)
                 else (ErrorS, loc, TL str)
      | _ => (ErrorS, loc, TL str) -/
def read_string (str s : string) (loc : locn) : symbol × locn × string :=
  if h0 : str = [] then (ErrorS, loc, []) else
  if HD str = chr '"' then (StringS s, loc, TL str) else
  if HD str = chr '\n' then (ErrorS, next_line loc, TL str) else
  if HD str ≠ chr '\\' then read_string (TL str) (s ++ [HD str]) (next_loc 1 loc)
  else
    match h1 : TL str with
    | c :: cs =>
      if c = chr '\\' then read_string cs (s ++ lit "\\") (next_loc 2 loc)
      else if c = chr '"' then read_string cs (s ++ lit "\"") (next_loc 2 loc)
      else if c = chr 'a' then read_string cs (s ++ [CHR 7]) (next_loc 2 loc)
      else if c = chr 'b' then read_string cs (s ++ [CHR 8]) (next_loc 2 loc)
      else if c = chr 't' then read_string cs (s ++ [CHR 9]) (next_loc 2 loc)
      else if c = chr 'n' then read_string cs (s ++ [CHR 10]) (next_loc 2 loc)
      else if c = chr 'v' then read_string cs (s ++ [CHR 11]) (next_loc 2 loc)
      else if c = chr 'f' then read_string cs (s ++ [CHR 12]) (next_loc 2 loc)
      else if c = chr 'r' then read_string cs (s ++ [CHR 13]) (next_loc 2 loc)
      else if isDigit c then
        match h2 : read_char_as_3digits (c :: cs) with
        | none => (ErrorS, loc, c :: cs)
        | some (c', cs') => read_string cs' (s ++ [c']) (next_loc 4 loc)
      else (ErrorS, loc, TL str)
    | _ => (ErrorS, loc, TL str)
termination_by str.length
decreasing_by
  all_goals
    have hl := Aux.TL_length_le str
    have hp : 0 < str.length := by cases str <;> simp_all
  · omega
  all_goals first
    | (have := congrArg List.length h1; simp at this; omega)
    | (have := congrArg List.length h1; have := Aux.read_char_as_3digits_snd h2; simp at *; omega)

theorem _root_.Aux.PD_read_string_snd_le (str s : List char) (loc : locn) :
    (read_string str s loc).2.2.length ≤ str.length := by
  fun_induction read_string str s loc
  all_goals (
    try have := Aux.PD_TL_eq_cons_length ‹_›
    try have := Aux.read_char_as_3digits_snd ‹_›
    try have := Aux.PD_ne_nil_length ‹_›
    simp_all [Aux.PD_length_TL]
    try omega)

/- HOL4: Theorem read_string_thm:
  ∀s t l l' x1 x2. (read_string s t l = (x1, l', x2)) ⇒
                   (LENGTH x2 <= LENGTH s + LENGTH t) -/
theorem read_string_thm :
    ∀ (s t : string) (l l' : locn) (x1 : symbol) (x2 : string),
      read_string s t l = (x1, l', x2) → LENGTH x2 ≤ LENGTH s + LENGTH t := by
  intro s t l l' x1 x2 h
  have key := Aux.PD_read_string_snd_le s t l
  rw [h] at key
  simp only [LENGTH] at *
  omega

/- HOL4: Definition skip_comment_def:
  (skip_comment "" d _ = NONE) /\
  (skip_comment [x] d _ = NONE) /\
  (skip_comment (x::y::xs) d loc =
    if [x;y] = "(*" then
      skip_comment xs (d+1:num) (next_loc 2 loc)
    else if [x;y] = "*)" then
      (if d = 0 then SOME (xs, next_loc 2 loc)
       else skip_comment xs (d-1) (next_loc 2 loc))
    else if ORD x = 10 then
      skip_comment (y::xs) d (next_line loc)
    else skip_comment (y::xs) d (next_loc 1 loc)) -/
def skip_comment : string → Nat → locn → Option (string × locn)
  | [], _, _ => none
  | [_], _, _ => none
  | x :: y :: xs, d, loc =>
    if [x, y] = lit "(*" then skip_comment xs (d + 1) (next_loc 2 loc)
    else if [x, y] = lit "*)" then
      (if d = 0 then some (xs, next_loc 2 loc) else skip_comment xs (d - 1) (next_loc 2 loc))
    else if ORD x = 10 then skip_comment (y :: xs) d (next_line loc)
    else skip_comment (y :: xs) d (next_loc 1 loc)
termination_by l => l.length

theorem _root_.Aux.PD_skip_comment_fst_lt : ∀ (l : List char) (d : Nat) (loc : location.locn)
    (r : List char) (loc' : location.locn), skip_comment l d loc = some (r, loc') → r.length < l.length
  | [], _, _, _, _, h => by simp [skip_comment] at h
  | [_], _, _, _, _, h => by simp [skip_comment] at h
  | x :: y :: xs, d, loc, r, loc', h => by
    unfold skip_comment at h
    split at h
    · have := Aux.PD_skip_comment_fst_lt xs _ _ r loc' h; simp; omega
    · split at h
      · split at h
        · simp at h; obtain ⟨rfl, _⟩ := h; simp only [List.length_cons]; omega
        · have := Aux.PD_skip_comment_fst_lt xs _ _ r loc' h; simp; omega
      · split at h
        · have := Aux.PD_skip_comment_fst_lt (y :: xs) _ _ r loc' h; simp at *; omega
        · have := Aux.PD_skip_comment_fst_lt (y :: xs) _ _ r loc' h; simp at *; omega
termination_by l => l.length

/- HOL4: Theorem skip_comment_thm:
   ∀xs d l l' str. (skip_comment xs d l = SOME (str, l')) ⇒ LENGTH str <= LENGTH xs -/
theorem skip_comment_thm :
    ∀ (xs : string) (d : Nat) (l l' : locn) (str : string),
      skip_comment xs d l = some (str, l') → LENGTH str ≤ LENGTH xs := by
  intro xs d l l' str h
  have := Aux.PD_skip_comment_fst_lt xs d l str l' h
  simp only [LENGTH]
  omega

/- HOL4: Definition read_FFIcall_def:
  (read_FFIcall "" acc loc = (ErrorS, loc, "")) ∧
  (read_FFIcall (c::s0) acc loc =
      if c = #")" then
        (FFIS (REVERSE acc), next_loc 2 loc, s0)
      else if c = #"\n" then (ErrorS, loc, s0)
      else if isSpace c then
        read_FFIcall s0 acc (next_loc 1 loc)
      else
        read_FFIcall s0 (c::acc) (next_loc 1 loc)) -/
def read_FFIcall : string → string → locn → symbol × locn × string
  | [], _, loc => (ErrorS, loc, [])
  | c :: s0, acc, loc =>
    if c = chr ')' then (FFIS (REVERSE acc), next_loc 2 loc, s0)
    else if c = chr '\n' then (ErrorS, loc, s0)
    else if isSpace c then read_FFIcall s0 acc (next_loc 1 loc)
    else read_FFIcall s0 (c :: acc) (next_loc 1 loc)

/- HOL4: Theorem read_FFIcall_reduces_input:
   ∀s0 a l0 t l s.
     read_FFIcall s0 a l0 = (t, l, s) ⇒ LENGTH s < LENGTH s0 + 1 -/
theorem read_FFIcall_reduces_input :
    ∀ (s0 a : string) (l0 : locn) (t : symbol) (l : locn) (s : string),
      read_FFIcall s0 a l0 = (t, l, s) → LENGTH s < LENGTH s0 + 1 := by
  intro s0 a l0 t l s h
  have key : (read_FFIcall s0 a l0).2.2.length ≤ s0.length := by
    fun_induction read_FFIcall s0 a l0 <;> simp_all <;> omega
  rw [h] at key
  simp only [LENGTH] at *
  omega

/- HOL4: Definition read_REPLcommand_def:
  (read_REPLcommand "" acc loc = (ErrorS, loc, "")) ∧
  (read_REPLcommand (c::s0) acc loc =
      if c = #"}" then
        (FFIS (REVERSE acc), loc with col updated_by (+) 2, s0)
      else if c = #"\n" then (ErrorS, loc, s0)
      else if isSpace c then
        read_REPLcommand s0 acc (loc with col updated_by (+) 1)
      else
        read_REPLcommand s0 (c::acc) (loc with col updated_by (+) 1)) -/
def read_REPLcommand : string → string → locn → symbol × locn × string
  | [], _, loc => (ErrorS, loc, [])
  | c :: s0, acc, loc =>
    if c = chr '}' then (FFIS (REVERSE acc), locn_colupdate (fun x => 2 + x) loc, s0)
    else if c = chr '\n' then (ErrorS, loc, s0)
    else if isSpace c then read_REPLcommand s0 acc (locn_colupdate (fun x => 1 + x) loc)
    else read_REPLcommand s0 (c :: acc) (locn_colupdate (fun x => 1 + x) loc)

/- HOL4: Theorem read_REPLcommand_reduces_input:
  ∀s0 a l0 t l s.
    read_REPLcommand s0 a l0 = (t, l, s) ⇒ LENGTH s < LENGTH s0 + 1 -/
theorem read_REPLcommand_reduces_input :
    ∀ (s0 a : string) (l0 : locn) (t : symbol) (l : locn) (s : string),
      read_REPLcommand s0 a l0 = (t, l, s) → LENGTH s < LENGTH s0 + 1 := by
  intro s0 a l0 t l s h
  have key : (read_REPLcommand s0 a l0).2.2.length ≤ s0.length := by
    fun_induction read_REPLcommand s0 a l0 <;> simp_all <;> omega
  rw [h] at key
  simp only [LENGTH] at *
  omega

/- HOL4: Definition isAlphaNumPrime_def:
  isAlphaNumPrime c <=> isAlphaNum c \/ (c = #"'") \/ (c = #"_") -/
def isAlphaNumPrime (c : char) : Prop := isAlphaNum c ∨ c = chr '\'' ∨ c = chr '_'

/- HOL4: Definition read_Ident_ret_def:
  read_Ident_ret acc n new_loc rest =
    if NULL acc then
      (OtherS n, new_loc, rest)
    else
      (LongS (REVERSE acc) n, new_loc, rest) -/
def read_Ident_ret {α β : Type} (acc : List string) (n : string) (new_loc : α) (rest : β) : symbol × α × β :=
  if NULL acc then (OtherS n, new_loc, rest) else (LongS (REVERSE acc) n, new_loc, rest)

/- HOL4: Definition read_Ident_def:
  read_Ident [] loc acc = (ErrorS, loc, []) ∧
  read_Ident (c::str) loc acc =
    if is_single_char_symbol c then (* single character tokens, i.e. delimiters *)
      if NULL acc then
        (OtherS [c], next_loc 1 loc, str)
      else
        (ErrorS, loc, str)
    else if isSymbol c then
      let (n,rest) = read_while isSymbol str [c] in
      let new_loc = next_loc (LENGTH n) loc in
        read_Ident_ret acc n new_loc rest
    else if isAlpha c then
      let (n,rest) = read_while isAlphaNumPrime str [c] in
      let new_loc = next_loc (LENGTH n) loc in
        case rest of
        | [] => read_Ident_ret acc n new_loc rest
        | c1::rest1 =>
          if c1 = #"." then read_Ident rest1 new_loc (n::acc)
          else read_Ident_ret acc n new_loc rest
    else (* input not recognised *)
      (ErrorS, loc, str) -/
def read_Ident : string → locn → List string → symbol × locn × string
  | [], loc, _ => (ErrorS, loc, [])
  | c :: str, loc, acc =>
    if is_single_char_symbol c then
      (if NULL acc then (OtherS [c], next_loc 1 loc, str) else (ErrorS, loc, str))
    else if isSymbol c then
      let p := read_while isSymbol str [c]
      let new_loc := next_loc (LENGTH p.1) loc
      read_Ident_ret acc p.1 new_loc p.2
    else if isAlpha c then
      let p := read_while isAlphaNumPrime str [c]
      let new_loc := next_loc (LENGTH p.1) loc
      match h : p.2 with
      | [] => read_Ident_ret acc p.1 new_loc p.2
      | c1 :: rest1 =>
        if c1 = chr '.' then read_Ident rest1 new_loc (p.1 :: acc)
        else read_Ident_ret acc p.1 new_loc p.2
    else (ErrorS, loc, str)
termination_by l => l.length
decreasing_by
  have h1 := Aux.read_while_snd_le isAlphaNumPrime str [c]
  have h2 := congrArg List.length h
  simp only [p] at h2
  simp at h2 ⊢
  omega

end lexer_fun

namespace Aux
open HOL location lexer_fun
theorem skip_comment_fst_lt : ∀ (l : List char) (d : Nat) (loc : location.locn) (r : List char) (loc' : location.locn),
    skip_comment l d loc = some (r, loc') → r.length < l.length
  | [], _, _, _, _, h => by simp [skip_comment] at h
  | [_], _, _, _, _, h => by simp [skip_comment] at h
  | x :: y :: xs, d, loc, r, loc', h => by
    unfold skip_comment at h
    split at h
    · have := skip_comment_fst_lt xs _ _ r loc' h; simp; omega
    · split at h
      · split at h
        · simp at h; obtain ⟨rfl, _⟩ := h; simp only [List.length_cons]; omega
        · have := skip_comment_fst_lt xs _ _ r loc' h; simp; omega
      · split at h
        · have := skip_comment_fst_lt (y :: xs) _ _ r loc' h; simp at *; omega
        · have := skip_comment_fst_lt (y :: xs) _ _ r loc' h; simp at *; omega
termination_by l => l.length
end Aux

namespace lexer_fun
open HOL location tokens mlstring

/- HOL4: Definition next_sym_def:
  (next_sym "" _ = NONE) /\
  (next_sym (c::str) loc =
     if c = #"\n" then (* skip new line *)
        next_sym str (next_line loc)
     else if isSpace c then (* skip blank space *)
       next_sym str (next_loc 1 loc)
     else if isDigit c then (* read number *)
       if str ≠ "" ∧ c = #"0" ∧ HD str = #"w" then
         if TL str = "" then SOME (ErrorS, Locs loc loc, "")
         else if isDigit (HD (TL str)) then
           let (n,rest) = read_while isDigit (TL str) [] in
             SOME (WordS (num_from_dec_string n),
                   Locs loc (next_loc (LENGTH n + 1) loc),
                   rest)
         else if HD(TL str) = #"x" then
           let (n,rest) = read_while isHexDigit (TL (TL str)) [] in
             SOME (WordS (num_from_hex_string n),
                   Locs loc (next_loc (LENGTH n + 2) loc),
                   rest)
         else SOME (ErrorS, Locs loc loc, TL str)
       else
         if str ≠ "" ∧ c = #"0" ∧ HD str = #"x" then
           let (n,rest) = read_while isHexDigit (TL str) [] in
             SOME (NumberS (& (num_from_hex_string n)),
                   Locs loc (next_loc (LENGTH n) loc),
                   rest)
         else
           let (n,rest) = read_while isDigit str [] in
             SOME (NumberS (&(num_from_dec_string (c::n))),
                   Locs loc (next_loc (LENGTH n) loc),
                   rest)
     else if c = #"~" /\ str <> "" /\ isDigit (HD str) then (* read negative number *)
       let (n,rest) = read_while isDigit str [] in
         SOME (NumberS (0- &(num_from_dec_string n)),
               Locs loc (next_loc (LENGTH n + 1) loc),
               rest)
     else if c = #"'" then (* read type variable *)
       let (n,rest) = read_while isAlphaNumPrime str [c] in
         SOME (OtherS n, Locs loc (next_loc (LENGTH n - 1) loc),
               rest)
     else if c = #"\"" then (* read string *)
       let (t, loc', rest) = read_string str "" (next_loc 1 loc) in
         SOME (t, Locs loc loc', rest)
     else if isPREFIX "*)" (c::str) then
       SOME (ErrorS, Locs loc (next_loc 2 loc), TL str)
     else if isPREFIX "#\"" (c::str) then
       let (t, loc', rest) = read_string (TL str) "" (next_loc 2 loc) in
         SOME (mkCharS t, Locs loc loc', rest)
     else if isPREFIX "#(" (c::str) then
       let (t, loc', rest) = read_FFIcall (TL str) "" (next_loc 2 loc) in
         SOME (t, Locs loc loc', rest)
     else if isPREFIX "(*" (c::str) then
       case skip_comment (TL str) 0 (next_loc 2 loc) of
       | NONE => SOME (ErrorS, Locs loc (next_loc 2 loc), "")
       | SOME (rest, loc') => next_sym rest loc'
     else if c = #"_" then SOME (OtherS "_", Locs loc loc, str)
     else
       let (tok,end_loc,rest) = read_Ident (c::str) loc [] in
         SOME (tok, Locs loc end_loc, rest)) -/
def next_sym : string → locn → Option (symbol × locs × string)
  | [], _ => none
  | c :: str, loc =>
    if c = chr '\n' then next_sym str (next_line loc)
    else if isSpace c then next_sym str (next_loc 1 loc)
    else if isDigit c then
      if str ≠ [] ∧ c = chr '0' ∧ HD str = chr 'w' then
        if TL str = [] then some (ErrorS, Locs loc loc, [])
        else if isDigit (HD (TL str)) then
          let p := read_while isDigit (TL str) []
          some (WordS (num_from_dec_string p.1), Locs loc (next_loc (LENGTH p.1 + 1) loc), p.2)
        else if HD (TL str) = chr 'x' then
          let p := read_while isHexDigit (TL (TL str)) []
          some (WordS (num_from_hex_string p.1), Locs loc (next_loc (LENGTH p.1 + 2) loc), p.2)
        else some (ErrorS, Locs loc loc, TL str)
      else
        if str ≠ [] ∧ c = chr '0' ∧ HD str = chr 'x' then
          let p := read_while isHexDigit (TL str) []
          some (NumberS ((num_from_hex_string p.1 : Nat) : Int), Locs loc (next_loc (LENGTH p.1) loc), p.2)
        else
          let p := read_while isDigit str []
          some (NumberS ((num_from_dec_string (c :: p.1) : Nat) : Int), Locs loc (next_loc (LENGTH p.1) loc), p.2)
    else if c = chr '~' ∧ str ≠ [] ∧ isDigit (HD str) then
      let p := read_while isDigit str []
      some (NumberS (0 - ((num_from_dec_string p.1 : Nat) : Int)), Locs loc (next_loc (LENGTH p.1 + 1) loc), p.2)
    else if c = chr '\'' then
      let p := read_while isAlphaNumPrime str [c]
      some (OtherS p.1, Locs loc (next_loc (LENGTH p.1 - 1) loc), p.2)
    else if c = chr '"' then
      let r := read_string str [] (next_loc 1 loc)
      some (r.1, Locs loc r.2.1, r.2.2)
    else if isPREFIX (lit "*)") (c :: str) then some (ErrorS, Locs loc (next_loc 2 loc), TL str)
    else if isPREFIX (lit "#\"") (c :: str) then
      let r := read_string (TL str) [] (next_loc 2 loc)
      some (mkCharS r.1, Locs loc r.2.1, r.2.2)
    else if isPREFIX (lit "#(") (c :: str) then
      let r := read_FFIcall (TL str) [] (next_loc 2 loc)
      some (r.1, Locs loc r.2.1, r.2.2)
    else if isPREFIX (lit "(*") (c :: str) then
      match h : skip_comment (TL str) 0 (next_loc 2 loc) with
      | none => some (ErrorS, Locs loc (next_loc 2 loc), [])
      | some (rest, loc') => next_sym rest loc'
    else if c = chr '_' then some (OtherS (lit "_"), Locs loc loc, str)
    else
      let r := read_Ident (c :: str) loc []
      some (r.1, Locs loc r.2.1, r.2.2)
termination_by l => l.length
decreasing_by
  · simp
  · simp
  · have h1 := Aux.skip_comment_fst_lt _ _ _ _ _ h
    have h2 := Aux.TL_length_le str
    simp; omega

/- HOL4: Theorem lem1[local]:
  ((let (x,y) = z a in f x y) = P a) = (let (x,y) = z a in (f x y = P a)) -/
theorem lem1 {α β γ δ : Type} :
    ∀ (z : α → β × γ) (a : α) (f : β → γ → δ) (P : α → δ),
      ((match z a with | (x, y) => f x y) = P a) ↔ (match z a with | (x, y) => f x y = P a) := by
  intro z a f P
  cases z a
  exact Iff.rfl

/- HOL4: Theorem lem2[local]:
  ((let (x,y) = z a in f x y) ⇒ P a) = (let (x,y) = z a in (f x y ⇒ P a)) -/
theorem lem2 {α β γ : Type} :
    ∀ (z : α → β × γ) (a : α) (f : β → γ → Prop) (P : α → Prop),
      ((match z a with | (x, y) => f x y) → P a) ↔ (match z a with | (x, y) => (f x y → P a)) := by
  intro z a f P
  cases z a
  exact Iff.rfl

/- HOL4: Theorem read_while_EMPTY[simp] (derived from read_while_def; saved statement):
  ∀P s. read_while P "" s = (IMPLODE (REVERSE s),"") -/
theorem read_while_EMPTY :
    ∀ (P : char → Prop) (s : List char), read_while P [] s = (IMPLODE (REVERSE s), []) := by
  intro P s; rfl

/- HOL4: Theorem NOT_NIL_EXISTS_CONS[local]:
  (n ≠ [] ⇔ ∃h t. n = h :: t) ∧
  (list_CASE n F P ⇔ ∃h t. n = h :: t ∧ P h t) -/
theorem NOT_NIL_EXISTS_CONS {α : Type} :
    ∀ (n : List α) (P : α → List α → Prop),
      (n ≠ [] ↔ ∃ h t, n = h :: t) ∧ (list_CASE n False P ↔ ∃ h t, n = h :: t ∧ P h t) := by
  intro n P
  cases n with
  | nil => simp [list_CASE]
  | cons h t =>
    simp only [list_CASE]
    refine ⟨by simp, ?_⟩
    constructor
    · intro hp; exact ⟨_, _, rfl, hp⟩
    · rintro ⟨_, _, he, hp⟩; injection he with h1 h2; subst h1; subst h2; exact hp

theorem _root_.Aux.PD_read_Ident_ret_snd (acc : List string) (n : string) (l : locn) (rest : string) :
    (read_Ident_ret acc n l rest).2.2 = rest := by
  unfold read_Ident_ret; split <;> rfl

theorem _root_.Aux.PD_read_Ident_snd_le : ∀ (l : List char) (loc : locn) (acc : List string),
    (read_Ident l loc acc).2.2.length ≤ l.length - 1
  | [], loc, acc => by simp [read_Ident]
  | c :: str, loc, acc => by
    have h1 := Aux.read_while_snd_le isSymbol str [c]
    have h2 := Aux.read_while_snd_le isAlphaNumPrime str [c]
    rw [read_Ident]
    split
    · split <;> simp
    · split
      · simp only [Aux.PD_read_Ident_ret_snd]; simp; omega
      · split
        · dsimp only
          split
          · simp only [Aux.PD_read_Ident_ret_snd]; simp; omega
          · rename_i c1 rest1 h
            have h3 := congrArg List.length h
            split
            · have := Aux.PD_read_Ident_snd_le rest1
                (next_loc (LENGTH (read_while isAlphaNumPrime str [c]).1) loc)
                ((read_while isAlphaNumPrime str [c]).1 :: acc)
              simp at h3 ⊢; omega
            · simp only [Aux.PD_read_Ident_ret_snd]; simp at h3 ⊢; omega
        · simp
termination_by l => l.length
decreasing_by
  simp at h3 ⊢; omega

/- HOL4: Theorem read_Ident_LESS:
  ∀xs l acc s loc rest.
    read_Ident xs l acc = (s,loc,rest) ⇒
    if xs = [] then rest = [] else LENGTH rest < LENGTH xs -/
theorem read_Ident_LESS :
    ∀ (xs : string) (l : locn) (acc : List string) (s : symbol) (loc : locn) (rest : string),
      read_Ident xs l acc = (s, loc, rest) → if xs = [] then rest = [] else LENGTH rest < LENGTH xs := by
  intro xs l acc s loc rest h
  cases xs with
  | nil =>
    simp only [read_Ident, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    simp
  | cons c str =>
    have := Aux.PD_read_Ident_snd_le (c :: str) l acc
    rw [h] at this
    simp only [reduceCtorEq, if_false, LENGTH, List.length_cons] at this ⊢
    omega

theorem _root_.Aux.PD_read_FFIcall_snd_le (l acc : List char) (loc : locn) :
    (read_FFIcall l acc loc).2.2.length ≤ l.length := by
  fun_induction read_FFIcall l acc loc <;> simp_all <;> omega

set_option linter.unusedSimpArgs false in
theorem _root_.Aux.PD_next_sym_lt : ∀ (l : List char) (loc : locn) (t : symbol) (ls : locs) (rest : List char),
    next_sym l loc = some (t, ls, rest) → rest.length < l.length
  | [], loc, t, ls, rest, h => by simp [next_sym] at h
  | c :: str, loc, t, ls, rest, h => by
    have a1 := Aux.read_while_snd_le isDigit (TL str) []
    have a2 := Aux.read_while_snd_le isHexDigit (TL (TL str)) []
    have a3 := Aux.read_while_snd_le isHexDigit (TL str) []
    have a4 := Aux.read_while_snd_le isDigit str []
    have a5 := Aux.read_while_snd_le isAlphaNumPrime str [c]
    have a6 := Aux.PD_read_string_snd_le str [] (next_loc 1 loc)
    have a7 := Aux.PD_read_string_snd_le (TL str) [] (next_loc 2 loc)
    have a8 := Aux.PD_read_FFIcall_snd_le (TL str) [] (next_loc 2 loc)
    have a9 := Aux.PD_read_Ident_snd_le (c :: str) loc []
    have t1 := Aux.PD_length_TL str
    have t2 := Aux.PD_length_TL (TL str)
    rw [next_sym] at h
    by_cases b1 : c = chr '\n'
    · rw [if_pos b1] at h; have := Aux.PD_next_sym_lt str _ t ls rest h; simp; omega
    rw [if_neg b1] at h
    by_cases b2 : isSpace c
    · rw [if_pos b2] at h; have := Aux.PD_next_sym_lt str _ t ls rest h; simp; omega
    rw [if_neg b2] at h
    by_cases b3 : isDigit c
    · rw [if_pos b3] at h
      by_cases b4 : str ≠ [] ∧ c = chr '0' ∧ HD str = chr 'w'
      · rw [if_pos b4] at h
        by_cases b5 : TL str = []
        · rw [if_pos b5] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
          simp only [List.length_cons, List.length_nil] at *; omega
        rw [if_neg b5] at h
        by_cases b6 : isDigit (HD (TL str))
        · rw [if_pos b6] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
          simp only [List.length_cons, List.length_nil] at *; omega
        rw [if_neg b6] at h
        by_cases b7 : HD (TL str) = chr 'x'
        · rw [if_pos b7] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
          simp only [List.length_cons, List.length_nil] at *; omega
        rw [if_neg b7] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
        simp only [List.length_cons, List.length_nil] at *; omega
      rw [if_neg b4] at h
      by_cases b8 : str ≠ [] ∧ c = chr '0' ∧ HD str = chr 'x'
      · rw [if_pos b8] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
        simp only [List.length_cons, List.length_nil] at *; omega
      rw [if_neg b8] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons, List.length_nil] at *; omega
    rw [if_neg b3] at h
    by_cases b9 : c = chr '~' ∧ str ≠ [] ∧ isDigit (HD str)
    · rw [if_pos b9] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons, List.length_nil] at *; omega
    rw [if_neg b9] at h
    by_cases b10 : c = chr '\''
    · rw [if_pos b10] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons, List.length_nil] at *; omega
    rw [if_neg b10] at h
    by_cases b11 : c = chr '"'
    · rw [if_pos b11] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons, List.length_nil] at *; omega
    rw [if_neg b11] at h
    by_cases b12 : isPREFIX (lit "*)") (c :: str)
    · rw [if_pos b12] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons, List.length_nil] at *; omega
    rw [if_neg b12] at h
    by_cases b13 : isPREFIX (lit "#\"") (c :: str)
    · rw [if_pos b13] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons, List.length_nil] at *; omega
    rw [if_neg b13] at h
    by_cases b14 : isPREFIX (lit "#(") (c :: str)
    · rw [if_pos b14] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons, List.length_nil] at *; omega
    rw [if_neg b14] at h
    by_cases b15 : isPREFIX (lit "(*") (c :: str)
    · rw [if_pos b15] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
        simp only [List.length_cons, List.length_nil] at *; omega
      · rename_i hsc
        have := Aux.skip_comment_fst_lt _ _ _ _ _ hsc
        have := Aux.PD_next_sym_lt _ _ t ls rest h
        simp at *; omega
    rw [if_neg b15] at h
    by_cases b16 : c = chr '_'
    · rw [if_pos b16] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons, List.length_nil] at *; omega
    rw [if_neg b16] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h
    simp only [List.length_cons, List.length_nil] at *; omega
termination_by l => l.length
decreasing_by
  all_goals first
    | (simp; done)
    | (have := Aux.skip_comment_fst_lt _ _ _ _ _ ‹_›; simp at *; omega)

/- HOL4: Theorem next_sym_LESS:
  ∀input l s l' rest.
    next_sym input l = SOME (s, l', rest) ⇒
    LENGTH rest < LENGTH input -/
theorem next_sym_LESS :
    ∀ (input : string) (l : locn) (s : symbol) (l' : locs) (rest : string),
      next_sym input l = some (s, l', rest) → LENGTH rest < LENGTH input :=
  Aux.PD_next_sym_lt

/- HOL4: Definition init_loc_def:
   init_loc = POSN 0 0 -/
def init_loc : locn := POSN 0 0

/- HOL4: Definition processIdent_def:
  processIdent s =
    case s of
       | "" => LexErrorT
       | c::s =>
           if isAlpha c then
             AlphaT (implode (c::s))
           else
             SymbolT (implode (c::s)) -/
def processIdent (s : string) : token :=
  match s with
  | [] => LexErrorT
  | c :: s => if isAlpha c then AlphaT (implode (c :: s)) else SymbolT (implode (c :: s))

/- HOL4: Definition get_token_def[nocompute]:
  get_token s =
    if s = "#" then HashT else if s = "(" then LparT else if s = ")" then RparT else
    if s = "*" then StarT else if s = "," then CommaT else if s = "->" then ArrowT else
    if s = "..." then DotsT else if s = ":" then ColonT else if s = ":>" then SealT else
    if s = ";" then SemicolonT else if s = "=" then EqualsT else if s = "=>" then DarrowT else
    if s = "[" then LbrackT else if s = "]" then RbrackT else if s = "_" then UnderbarT else
    if s = "{" then LbraceT else if s = "}" then RbraceT else if s = "|" then BarT else
    if s = "and" then AndT else if s = "andalso" then AndalsoT else if s = "as" then AsT else
    if s = "case" then CaseT else if s = "datatype" then DatatypeT else if s = "else" then ElseT else
    if s = "end" then EndT else if s = "eqtype" then EqtypeT else if s = "exception" then ExceptionT else
    if s = "fn" then FnT else if s = "fun" then FunT else if s = "handle" then HandleT else
    if s = "if" then IfT else if s = "in" then InT else if s = "include" then IncludeT else
    if s = "let" then LetT else if s = "local" then LocalT else if s = "of" then OfT else
    if s = "op" then OpT else if s = "open" then OpenT else if s = "orelse" then OrelseT else
    if s = "raise" then RaiseT else if s = "rec" then RecT else if s = "sharing" then SharingT else
    if s = "sig" then SigT else if s = "signature" then SignatureT else if s = "struct" then StructT else
    if s = "structure" then StructureT else if s = "then" then ThenT else if s = "type" then TypeT else
    if s = "val" then ValT else if s = "where" then WhereT else if s = "with" then WithT else
    if s = "withtype" then WithtypeT else
    if s <> "" /\ HD s = #"'" then TyvarT (implode s) else
    processIdent s -/
def get_token (s : string) : token :=
  if s = lit "#" then HashT else if s = lit "(" then LparT else if s = lit ")" then RparT else
  if s = lit "*" then StarT else if s = lit "," then CommaT else if s = lit "->" then ArrowT else
  if s = lit "..." then DotsT else if s = lit ":" then ColonT else if s = lit ":>" then SealT else
  if s = lit ";" then SemicolonT else if s = lit "=" then EqualsT else if s = lit "=>" then DarrowT else
  if s = lit "[" then LbrackT else if s = lit "]" then RbrackT else if s = lit "_" then UnderbarT else
  if s = lit "{" then LbraceT else if s = lit "}" then RbraceT else if s = lit "|" then BarT else
  if s = lit "and" then AndT else if s = lit "andalso" then AndalsoT else if s = lit "as" then AsT else
  if s = lit "case" then CaseT else if s = lit "datatype" then DatatypeT else if s = lit "else" then ElseT else
  if s = lit "end" then EndT else if s = lit "eqtype" then EqtypeT else if s = lit "exception" then ExceptionT else
  if s = lit "fn" then FnT else if s = lit "fun" then FunT else if s = lit "handle" then HandleT else
  if s = lit "if" then IfT else if s = lit "in" then InT else if s = lit "include" then IncludeT else
  if s = lit "let" then LetT else if s = lit "local" then LocalT else if s = lit "of" then OfT else
  if s = lit "op" then OpT else if s = lit "open" then OpenT else if s = lit "orelse" then OrelseT else
  if s = lit "raise" then RaiseT else if s = lit "rec" then RecT else if s = lit "sharing" then SharingT else
  if s = lit "sig" then SigT else if s = lit "signature" then SignatureT else if s = lit "struct" then StructT else
  if s = lit "structure" then StructureT else if s = lit "then" then ThenT else if s = lit "type" then TypeT else
  if s = lit "val" then ValT else if s = lit "where" then WhereT else if s = lit "with" then WithT else
  if s = lit "withtype" then WithtypeT else
  if s ≠ [] ∧ HD s = chr '\'' then TyvarT (implode s) else
  processIdent s

/- HOL4: Definition to_path_def:
  to_path [] = End ∧
  to_path (x::xs) = Mod x (to_path xs) -/
def to_path : List mlstring → path
  | [] => End
  | x :: xs => Mod x (to_path xs)

/- HOL4: Definition token_of_sym_def:
  token_of_sym s =
    case s of
    | ErrorS    => LexErrorT
    | StringS s => StringT (implode s)
    | CharS c => CharT c
    | NumberS i => IntT i
    | WordS n => WordT n
    | LongS xs s => LongidT (to_path (MAP implode xs)) (implode s)
    | FFIS s => FFIT (implode s)
    | OtherS s  => get_token s -/
def token_of_sym (s : symbol) : token :=
  match s with
  | ErrorS => LexErrorT
  | StringS s => StringT (implode s)
  | CharS c => CharT c
  | NumberS i => IntT i
  | WordS n => WordT n
  | LongS xs s => LongidT (to_path (MAP implode xs)) (implode s)
  | FFIS s => FFIT (implode s)
  | OtherS s => get_token s

/- HOL4: Definition next_token_def:
  next_token input loc =
    case next_sym input loc of
    | NONE => NONE
    | SOME (sym, locs, rest_of_input) =>
        SOME (token_of_sym sym, locs, rest_of_input) -/
def next_token (input : string) (loc : locn) : Option (token × locs × string) :=
  match next_sym input loc with
  | none => none
  | some (sym, ls, rest_of_input) => some (token_of_sym sym, ls, rest_of_input)

/- HOL4: Theorem next_token_LESS:
   ∀s l l' rest input. (next_token input l = SOME (s, l', rest)) ⇒
                   LENGTH rest < LENGTH input -/
theorem next_token_LESS :
    ∀ (s : token) (l : locn) (l' : locs) (rest input : string),
      next_token input l = some (s, l', rest) → LENGTH rest < LENGTH input := by
  intro s l l' rest input h
  unfold next_token at h
  split at h
  · simp at h
  · rename_i sym ls' r hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact next_sym_LESS _ _ _ _ _ hs

end lexer_fun

/-! Termination support for `lexer_fun_aux` and `split_top_level_semi`: the lexer consumes input. -/
namespace Aux
open HOL location lexer_fun

theorem length_TL {α : Type} (l : List α) : (TL l).length = l.length - 1 := by cases l <;> simp [TL]
theorem TL_eq_cons_length {α : Type} {l : List α} {c : α} {cs : List α} (h : TL l = c :: cs) :
    cs.length + 2 = l.length := by
  cases l <;> simp [TL] at h; subst h; simp
theorem ne_nil_length {α : Type} {l : List α} (h : ¬ l = []) : 0 < l.length := by
  cases l <;> simp_all

theorem read_string_snd_le (str s : List char) (loc : locn) :
    (read_string str s loc).2.2.length ≤ str.length := by
  fun_induction read_string str s loc
  all_goals (
    try have := TL_eq_cons_length ‹_›
    try have := Aux.read_char_as_3digits_snd ‹_›
    try have := ne_nil_length ‹_›
    simp_all [length_TL]
    try omega)

theorem read_FFIcall_snd_le (l acc : List char) (loc : locn) :
    (read_FFIcall l acc loc).2.2.length ≤ l.length := by
  fun_induction read_FFIcall l acc loc <;> simp_all <;> omega

theorem read_Ident_ret_snd (acc : List string) (n : string) (l : locn) (rest : string) :
    (read_Ident_ret acc n l rest).2.2 = rest := by
  unfold read_Ident_ret; split <;> rfl

theorem read_Ident_snd_le : ∀ (l : List char) (loc : locn) (acc : List string),
    (read_Ident l loc acc).2.2.length ≤ l.length - 1
  | [], loc, acc => by simp [read_Ident]
  | c :: str, loc, acc => by
    have h1 := read_while_snd_le isSymbol str [c]
    have h2 := read_while_snd_le isAlphaNumPrime str [c]
    rw [read_Ident]
    split
    · split <;> simp
    · split
      · simp only [read_Ident_ret_snd]; simp; omega
      · split
        · dsimp only
          split
          · simp only [read_Ident_ret_snd]; simp; omega
          · rename_i c1 rest1 h
            have h3 := congrArg List.length h
            split
            · have := read_Ident_snd_le rest1 (next_loc (LENGTH (read_while isAlphaNumPrime str [c]).1) loc)
                ((read_while isAlphaNumPrime str [c]).1 :: acc)
              simp at h3 ⊢; omega
            · simp only [read_Ident_ret_snd]; simp at h3 ⊢; omega
        · simp
termination_by l => l.length
decreasing_by
  simp at h3 ⊢; omega

set_option hygiene false in
macro "next_sym_leaf" : tactic => `(tactic| (
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  simp only [List.length_cons, List.length_nil] at *
  omega))

theorem next_sym_lt : ∀ (l : List char) (loc : locn) (t : symbol) (ls : locs) (rest : List char),
    next_sym l loc = some (t, ls, rest) → rest.length < l.length
  | [], loc, t, ls, rest, h => by simp [next_sym] at h
  | c :: str, loc, t, ls, rest, h => by
    have a1 := read_while_snd_le isDigit (TL str) []
    have a2 := read_while_snd_le isHexDigit (TL (TL str)) []
    have a3 := read_while_snd_le isHexDigit (TL str) []
    have a4 := read_while_snd_le isDigit str []
    have a5 := read_while_snd_le isAlphaNumPrime str [c]
    have a6 := read_string_snd_le str [] (next_loc 1 loc)
    have a7 := read_string_snd_le (TL str) [] (next_loc 2 loc)
    have a8 := read_FFIcall_snd_le (TL str) [] (next_loc 2 loc)
    have a9 := read_Ident_snd_le (c :: str) loc []
    have t1 := length_TL str
    have t2 := length_TL (TL str)
    rw [next_sym] at h
    by_cases b1 : c = chr '\n'
    · rw [if_pos b1] at h; have := next_sym_lt str _ t ls rest h; simp; omega
    rw [if_neg b1] at h
    by_cases b2 : isSpace c
    · rw [if_pos b2] at h; have := next_sym_lt str _ t ls rest h; simp; omega
    rw [if_neg b2] at h
    by_cases b3 : isDigit c
    · rw [if_pos b3] at h
      by_cases b4 : str ≠ [] ∧ c = chr '0' ∧ HD str = chr 'w'
      · rw [if_pos b4] at h
        by_cases b5 : TL str = []
        · rw [if_pos b5] at h; next_sym_leaf
        rw [if_neg b5] at h
        by_cases b6 : isDigit (HD (TL str))
        · rw [if_pos b6] at h; next_sym_leaf
        rw [if_neg b6] at h
        by_cases b7 : HD (TL str) = chr 'x'
        · rw [if_pos b7] at h; next_sym_leaf
        rw [if_neg b7] at h; next_sym_leaf
      rw [if_neg b4] at h
      by_cases b8 : str ≠ [] ∧ c = chr '0' ∧ HD str = chr 'x'
      · rw [if_pos b8] at h; next_sym_leaf
      rw [if_neg b8] at h; next_sym_leaf
    rw [if_neg b3] at h
    by_cases b9 : c = chr '~' ∧ str ≠ [] ∧ isDigit (HD str)
    · rw [if_pos b9] at h; next_sym_leaf
    rw [if_neg b9] at h
    by_cases b10 : c = chr '\''
    · rw [if_pos b10] at h; next_sym_leaf
    rw [if_neg b10] at h
    by_cases b11 : c = chr '"'
    · rw [if_pos b11] at h; next_sym_leaf
    rw [if_neg b11] at h
    by_cases b12 : isPREFIX (lit "*)") (c :: str)
    · rw [if_pos b12] at h; next_sym_leaf
    rw [if_neg b12] at h
    by_cases b13 : isPREFIX (lit "#\"") (c :: str)
    · rw [if_pos b13] at h; next_sym_leaf
    rw [if_neg b13] at h
    by_cases b14 : isPREFIX (lit "#(") (c :: str)
    · rw [if_pos b14] at h; next_sym_leaf
    rw [if_neg b14] at h
    by_cases b15 : isPREFIX (lit "(*") (c :: str)
    · rw [if_pos b15] at h
      split at h
      · next_sym_leaf
      · rename_i hsc
        have := skip_comment_fst_lt _ _ _ _ _ hsc
        have := next_sym_lt _ _ t ls rest h
        simp at *; omega
    rw [if_neg b15] at h
    by_cases b16 : c = chr '_'
    · rw [if_pos b16] at h; next_sym_leaf
    rw [if_neg b16] at h; next_sym_leaf
termination_by l => l.length
decreasing_by
  all_goals first
    | (simp; done)
    | (have := skip_comment_fst_lt _ _ _ _ _ ‹_›; simp at *; omega)

theorem next_token_lt {input : List char} {loc : locn} {t : tokens.token} {ls : locs} {rest : List char}
    (h : next_token input loc = some (t, ls, rest)) : rest.length < input.length := by
  unfold next_token at h
  split at h
  · simp at h
  · rename_i sym ls' r hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact next_sym_lt _ _ _ _ _ hs
end Aux

namespace lexer_fun
open HOL location tokens mlstring

/- HOL4: Definition lexer_fun_aux_def:
  lexer_fun_aux input loc =
    case next_token input loc of
    | NONE => []
    | SOME (token, Locs loc' loc'', rest_of_input) =>
        (token, Locs loc' loc'') ::
            lexer_fun_aux rest_of_input (next_loc 1 loc'') -/
def lexer_fun_aux (input : string) (loc : locn) : List (token × locs) :=
  match h : next_token input loc with
  | none => []
  | some (tok, Locs loc' loc'', rest_of_input) =>
    (tok, Locs loc' loc'') :: lexer_fun_aux rest_of_input (next_loc 1 loc'')
termination_by input.length
decreasing_by exact Aux.next_token_lt h

/- HOL4: Definition lexer_fun_def:
  lexer_fun input = lexer_fun_aux input init_loc -/
def lexer_fun (input : string) : List (token × locs) := lexer_fun_aux input init_loc

/- HOL4: Definition toplevel_semi_dex_def:
  (toplevel_semi_dex (i:num) (d:num) [] = NONE) /\
  (toplevel_semi_dex i d ((h,l)::t) =
    if h = SemicolonT /\ (d = 0) then SOME (i+1)
    else if h = LetT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = StructT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = SigT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = LparT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = EndT then toplevel_semi_dex (i + 1) (d - 1) t
    else if h = RparT then toplevel_semi_dex (i + 1) (d - 1) t
    else toplevel_semi_dex (i + 1) d t) -/
def toplevel_semi_dex {α : Type} : Nat → Nat → List (token × α) → Option Nat
  | _, _, [] => none
  | i, d, (h, _) :: t =>
    if h = SemicolonT ∧ d = 0 then some (i + 1)
    else if h = LetT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = StructT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = SigT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = LparT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = EndT then toplevel_semi_dex (i + 1) (d - 1) t
    else if h = RparT then toplevel_semi_dex (i + 1) (d - 1) t
    else toplevel_semi_dex (i + 1) d t

/- HOL4: Theorem toplevel_semi_dex_non0[local]:
  ∀i d toks j. (toplevel_semi_dex i d toks = SOME j) ⇒ 0 < j -/
theorem toplevel_semi_dex_non0 {α : Type} :
    ∀ (i d : Nat) (toks : List (token × α)) (j : Nat), toplevel_semi_dex i d toks = some j → 0 < j := by
  intro i d toks
  have key : ∀ j, toplevel_semi_dex i d toks = some j → i < j := by
    fun_induction toplevel_semi_dex i d toks <;> intro j hj <;> simp_all <;>
      (try (have := ‹∀ j, _ → _› j hj; omega)) <;> omega
  intro j hj
  have := key j hj
  omega

end lexer_fun

namespace Aux
open HOL location lexer_fun
theorem toplevel_semi_dex_bound {α : Type} (i d : Nat) (l : List (tokens.token × α)) :
    ∀ j, toplevel_semi_dex i d l = some j → i < j ∧ j ≤ i + l.length := by
  fun_induction toplevel_semi_dex i d l <;> intro j hj <;> simp_all <;>
    (try (have := ‹∀ j, _ → _ ∧ _› j hj; omega)) <;> omega
end Aux

namespace lexer_fun
open HOL location tokens mlstring

/- HOL4: Definition split_top_level_semi_def:
  (split_top_level_semi toks =
   case toplevel_semi_dex 0 0 toks of
   | NONE => []
   | SOME i =>
       TAKE i toks :: split_top_level_semi (DROP i toks)) -/
def split_top_level_semi {α : Type} (toks : List (token × α)) : List (List (token × α)) :=
  match h : toplevel_semi_dex 0 0 toks with
  | none => []
  | some i => TAKE i toks :: split_top_level_semi (DROP i toks)
termination_by toks.length
decreasing_by
  have := Aux.toplevel_semi_dex_bound 0 0 toks i h
  simp; omega

end lexer_fun

end
