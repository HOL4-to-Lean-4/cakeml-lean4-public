import CakeML.Misc.Misc
import CakeML.Semantics.Tokens
import CakeML.Semantics.LexerFun

noncomputable section
open Classical
namespace lexer_impl
open HOL location lexer_fun tokens

/- HOL4: Definition unhex_alt_def:
  unhex_alt x = (if isHexDigit x then UNHEX x else 0n)
End -/
def unhex_alt (x : char) := if isHexDigit x then UNHEX x else 0

/- HOL4: Definition num_from_dec_string_alt_def:
  num_from_dec_string_alt = s2n 10 unhex_alt
End -/
def num_from_dec_string_alt := s2n 10 unhex_alt

/- HOL4: Definition num_from_hex_string_alt_def:
  num_from_hex_string_alt = s2n 16 unhex_alt
End -/
def num_from_hex_string_alt := s2n 16 unhex_alt

/- HOL4: Definition next_sym_alt_def:
  (next_sym_alt "" _ = NONE) /\
  (next_sym_alt (c::str) loc =
     if c = #"\n" then (* skip new line *)
        next_sym_alt str (next_line loc)
     else if isSpace c then (* skip blank space *)
       next_sym_alt str (next_loc 1 loc)
     else if isDigit c then (* read number *)
       if str ≠ "" ∧ c = #"0" ∧ HD str = #"w" then
         if TL str = "" then SOME (ErrorS, Locs loc loc, "")
         else if isDigit (HD (TL str)) then
           let (n,rest) = read_while isDigit (TL str) [] in
             SOME (WordS (num_from_dec_string_alt n),
                   Locs loc (next_loc (LENGTH n + 1) loc),
                   rest)
         else if HD(TL str) = #"x" then
           let (n,rest) = read_while isHexDigit (TL (TL str)) [] in
             SOME (WordS (num_from_hex_string_alt n),
                   Locs loc (next_loc (LENGTH n + 2) loc),
                   rest)
         else SOME (ErrorS, Locs loc loc, TL str)
       else
         if str ≠ "" ∧ c = #"0" ∧ HD str = #"x" then
           let (n,rest) = read_while isHexDigit (TL str) [] in
             SOME (NumberS (& num_from_hex_string_alt n),
                   Locs loc (next_loc (LENGTH n) loc),
                   rest)
         else
           let (n,rest) = read_while isDigit str [] in
             SOME (NumberS (&(num_from_dec_string_alt (c::n))),
                   Locs loc (next_loc (LENGTH n) loc),
                   rest)
     else if c = #"~" /\ str <> "" /\ isDigit (HD str) then (* read negative number *)
       let (n,rest) = read_while isDigit str [] in
         SOME (NumberS (0- &(num_from_dec_string_alt n)),
               Locs loc (next_loc (LENGTH n + 1) loc),
               rest)
     else if c = #"'" then (* read type variable *)
       let (n,rest) = read_while isAlphaNumPrime str [c] in
         SOME (OtherS n,
               Locs loc (next_loc (LENGTH n - 1) loc),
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
       let (t, loc', rest) =
             read_FFIcall (TL str) "" (next_loc 2 loc)
       in
         SOME (t, Locs loc loc', rest)
     else if isPREFIX "(*" (c::str) then
       case skip_comment (TL str) (0:num) (next_loc 2 loc) of
       | NONE => SOME (ErrorS, Locs loc (next_loc 2 loc), "")
       | SOME (rest, loc') => next_sym_alt rest loc'
     else if c = #"_" then SOME (OtherS "_", Locs loc loc, str) else
       let (tok,end_loc,rest) = read_Ident (STRING c str) loc [] in
         SOME (tok,Locs loc end_loc,rest)) -/
def next_sym_alt : string → locn → Option (symbol × locs × string)
  | [], _ => none
  | c :: str, loc =>
    if c = chr '\n' then next_sym_alt str (next_line loc)
    else if isSpace c then next_sym_alt str (next_loc 1 loc)
    else if isDigit c then
      if str ≠ [] ∧ c = chr '0' ∧ HD str = chr 'w' then
        if TL str = [] then some (ErrorS, Locs loc loc, [])
        else if isDigit (HD (TL str)) then
          let (n, rest) := read_while isDigit (TL str) []
          some (WordS (num_from_dec_string_alt n), Locs loc (next_loc (n.length + 1) loc), rest)
        else if HD (TL str) = chr 'x' then
          let (n, rest) := read_while isHexDigit (TL (TL str)) []
          some (WordS (num_from_hex_string_alt n), Locs loc (next_loc (n.length + 2) loc), rest)
        else some (ErrorS, Locs loc loc, TL str)
      else if str ≠ [] ∧ c = chr '0' ∧ HD str = chr 'x' then
        let (n, rest) := read_while isHexDigit (TL str) []
        some (NumberS (num_from_hex_string_alt n), Locs loc (next_loc n.length loc), rest)
      else
        let (n, rest) := read_while isDigit str []
        some (NumberS (num_from_dec_string_alt (c :: n)), Locs loc (next_loc n.length loc), rest)
    else if c = chr '~' ∧ str ≠ [] ∧ isDigit (HD str) then
      let (n, rest) := read_while isDigit str []
      some (NumberS (0 - (num_from_dec_string_alt n : Int)), Locs loc (next_loc (n.length + 1) loc), rest)
    else if c = chr '\'' then
      let (n, rest) := read_while isAlphaNumPrime str [c]
      some (OtherS n, Locs loc (next_loc (n.length - 1) loc), rest)
    else if c = chr '"' then
      let (t, stop, rest) := read_string str [] (next_loc 1 loc)
      some (t, Locs loc stop, rest)
    else if isPREFIX (lit "*)") (c :: str) then some (ErrorS, Locs loc (next_loc 2 loc), TL str)
    else if isPREFIX (lit "#\"") (c :: str) then
      let (t, stop, rest) := read_string (TL str) [] (next_loc 2 loc)
      some (mkCharS t, Locs loc stop, rest)
    else if isPREFIX (lit "#(") (c :: str) then
      let (t, stop, rest) := read_FFIcall (TL str) [] (next_loc 2 loc)
      some (t, Locs loc stop, rest)
    else if isPREFIX (lit "(*") (c :: str) then
      match h : skip_comment (TL str) 0 (next_loc 2 loc) with
      | none => some (ErrorS, Locs loc (next_loc 2 loc), [])
      | some (rest, loc') => next_sym_alt rest loc'
    else if c = chr '_' then some (OtherS (lit "_"), Locs loc loc, str)
    else
      let (t, stop, rest) := read_Ident (c :: str) loc []
      some (t, Locs loc stop, rest)
termination_by input => input.length
decreasing_by
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_self _
  · have := Aux.skip_comment_fst_lt _ _ _ _ _ h
    have := Aux.TL_length_le str
    simp
    omega

/- HOL4: Definition lex_aux_def:
  lex_aux acc (d:num) input loc =
    case next_token input loc of
    | (* case: end of input *)
      NONE => NONE
    | (* case: token found *)
      SOME (token, Locs loc' loc'', rest) =>
        let new_acc = ((token, Locs loc' loc'')::acc) in
        let newloc = next_loc 1 loc'' in
          if token = SemicolonT /\ (d = 0) then SOME (REVERSE new_acc, newloc, rest)
          else
            if token = LetT then lex_aux new_acc (d + 1) rest newloc
            else if token = StructT then lex_aux new_acc (d + 1) rest newloc
            else if token = SigT then lex_aux new_acc (d + 1) rest newloc
            else if token = LparT then lex_aux new_acc (d + 1) rest newloc
            else if token = EndT then lex_aux new_acc (d - 1) rest newloc
            else if token = RparT then lex_aux new_acc (d - 1) rest newloc
            else lex_aux new_acc d rest newloc -/
def depth (t : token) (d : Nat) :=
  if t ∈ [LetT,StructT,SigT,LparT] then d+1 else if t ∈ [EndT,RparT] then d-1 else d
def lex_aux (acc : List (token × locs)) (d : Nat) (input : string) (l : locn) :
    Option (List (token × locs) × locn × string) :=
  match h : next_token input l with
  | none => none
  | some (t,.Locs a b,rest) =>
    let xs := (t,locs.Locs a b) :: acc
    let nl := next_loc 1 b
    if t = SemicolonT ∧ d = 0 then some (xs.reverse,nl,rest)
    else lex_aux xs (depth t d) rest nl
termination_by input.length
decreasing_by exact Aux.next_token_lt h

/- HOL4: Definition lex_until_toplevel_semicolon_def:
  lex_until_toplevel_semicolon input = lex_aux [] 0 input
End -/
def lex_until_toplevel_semicolon := lex_aux [] 0

/- HOL4: Definition lex_aux_alt_def:
  lex_aux_alt acc (d:num) input l =
    case next_sym input l of
    | (* case: end of input *)
      NONE => NONE
    | (* case: token found *)
      SOME (token, Locs loc' loc'', rest) =>
        let new_acc = ((token, Locs loc' loc'')::acc) in
        let newloc = next_loc 1 loc'' in
          if (token = OtherS ";") /\ (d = 0) then SOME (REVERSE new_acc, newloc, rest)
          else if MEM token [OtherS "let"; OtherS "struct";
                             OtherS "sig"; OtherS "("] then
            lex_aux_alt new_acc (d + 1) rest newloc
          else if MEM token [OtherS ")"; OtherS "end"] then
            lex_aux_alt new_acc (d - 1) rest newloc
          else lex_aux_alt new_acc d rest newloc -/
def lex_aux_alt (acc : List (symbol × locs)) (d : Nat) (input : string) (l : locn) :
    Option (List (symbol × locs) × locn × string) :=
  match h : next_sym input l with
  | none => none
  | some (t,.Locs a b,rest) =>
    let xs := (t,locs.Locs a b) :: acc
    let nl := next_loc 1 b
    if t = OtherS (HOL.lit ";") ∧ d = 0 then some (xs.reverse,nl,rest)
    else lex_aux_alt xs (if t ∈ ["let","struct","sig","("].map (OtherS ∘ HOL.lit) then d+1 else if t ∈ [")","end"].map (OtherS ∘ HOL.lit) then d-1 else d) rest nl
termination_by input.length
decreasing_by exact Aux.next_sym_lt _ _ _ _ _ h

/- HOL4: Definition lex_until_top_semicolon_alt_def:
  lex_until_top_semicolon_alt input = lex_aux_alt [] 0 input
End -/
def lex_until_top_semicolon_alt := lex_aux_alt [] 0

/- HOL4: Definition token_of_sym_loc_def:
  token_of_sym_loc (t, l) = (token_of_sym t, l)
End -/
def token_of_sym_loc {α : Type} (p : symbol × α) := (token_of_sym p.1,p.2)

namespace Aux
private theorem split_lt {acc d input l ts loc rest}
    (h : lex_aux acc d input l = some (ts,loc,rest)) : rest.length < input.length := by
  rw [lex_aux] at h
  split at h
  · contradiction
  · rename_i t a b xs hx
    have lt := _root_.Aux.next_token_lt hx
    dsimp only at h
    split at h
    · cases h
      exact lt
    · exact Nat.lt_trans (split_lt h) lt
termination_by input.length
end Aux

/- HOL4: Definition lex_impl_all_def:
  lex_impl_all input l =
    case lex_until_toplevel_semicolon input l of
      | NONE => []
      | SOME (t, loc, input') => t ::lex_impl_all input' loc -/
def lex_impl_all (input : string) (l : locn) : List (List (token × locs)) :=
  match h : lex_until_toplevel_semicolon input l with
  | none => []
  | some (t,loc,rest) => t :: lex_impl_all rest loc
termination_by input.length
decreasing_by exact Aux.split_lt h

/- HOL4: Definition lex_aux_tokens_def:
  lex_aux_tokens acc (d:num) input =
     case input of
       [] => NONE
     | (token, locs)::rest =>
         let new_acc = (token, locs)::acc in
           if token = SemicolonT /\ (d = 0) then
             SOME (REVERSE (new_acc),rest)
           else
             if token = LetT then
               lex_aux_tokens new_acc (d+1) rest
             else if token = StructT then
               lex_aux_tokens new_acc (d+1) rest
             else if token = SigT then
               lex_aux_tokens new_acc (d+1) rest
             else if token = LparT then
               lex_aux_tokens new_acc (d+1) rest
             else if token = EndT then
               lex_aux_tokens new_acc (d-1) rest
             else if token = RparT then
               lex_aux_tokens new_acc (d-1) rest
             else lex_aux_tokens new_acc d rest
End -/
def lex_aux_tokens {α : Type} (acc : List (token × α)) (d : Nat) :
    List (token × α) → Option (List (token × α) × List (token × α))
  | [] => none
  | (t,l)::rest =>
    let xs := (t,l)::acc
    if t = SemicolonT ∧ d = 0 then some (xs.reverse,rest)
    else lex_aux_tokens xs (depth t d) rest

/- HOL4: Definition lex_until_toplevel_semicolon_tokens_def:
  lex_until_toplevel_semicolon_tokens input = lex_aux_tokens [] 0 input
End -/
def lex_until_toplevel_semicolon_tokens {α : Type} := @lex_aux_tokens α [] 0

namespace Aux
private theorem split_tokens_lt {α : Type} {acc d input ts rest}
    (h : @lex_aux_tokens α acc d input = some (ts,rest)) : rest.length < input.length := by
  induction input generalizing acc d with
  | nil => contradiction
  | cons head xs ih =>
    obtain ⟨t,l⟩ := head
    rw [lex_aux_tokens] at h
    split at h
    · cases h
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih h)
end Aux

/- HOL4: Definition lex_impl_all_tokens_def:
  lex_impl_all_tokens input =
     case lex_until_toplevel_semicolon_tokens input of
       NONE => []
     | SOME (t,input) => t::lex_impl_all_tokens input -/
def lex_impl_all_tokens {α : Type} (input : List (token × α)) : List (List (token × α)) :=
  match h : lex_until_toplevel_semicolon_tokens input with
  | none => []
  | some (t,rest) => t :: lex_impl_all_tokens rest
termination_by input.length
decreasing_by exact Aux.split_tokens_lt h

/- HOL4: !s.
  get_token s =
    case s of
         [] => LexErrorT
       | [c] =>
           if c ≤ #";" then
             if c ≤ #")" then
               if c ≤ #"'" then
                 if c = #"#" then HashT else
                 if c = #"'" then TyvarT (implode s) else
                 SymbolT (implode s)
               else
                 if c = #"(" then LparT else
                 if c = #")" then RparT else
                 SymbolT (implode s)
             else
               if c ≤ #"," then
                 if c = #"*" then StarT else
                 if c = #"," then CommaT else
                 SymbolT (implode s)
               else
                 if c = #":" then ColonT else
                 if c = #";" then SemicolonT else
                 SymbolT (implode s)
           else
             if c ≤ #"]" then
               if c ≤ #"Z" then
                 if #"A" ≤ c ∧ c ≤ #"Z" then AlphaT (implode s) else
                 if c = #"=" then EqualsT else
                 SymbolT (implode s)
               else
                 if c = #"[" then LbrackT else
                 if c = #"]" then RbrackT else
                 SymbolT (implode s)
             else
               if c ≤ #"{" then
                 if c = #"_" then UnderbarT else
                 if #"a" ≤ c ∧ c ≤ #"z" then AlphaT (implode s) else
                 if c = #"{" then LbraceT else
                 SymbolT (implode s)
               else
                 if c = #"|" then BarT else
                 if c = #"}" then RbraceT else
                 SymbolT (implode s)
       | c::s' =>
           if c < #"a" then
             if c ≤ #"." then
               if c = #"'" then TyvarT (implode s) else
               if s = "->" then ArrowT else
               if s = "..." then DotsT else
               SymbolT (implode s)
             else
               if s = ":>" then SealT else
               if s = "=>" then DarrowT else
               if #"A" ≤ c ∧ c ≤ #"Z" then AlphaT (implode s) else
               SymbolT (implode s)
           else if c ≤ #"z" then
             if c ≤ #"i" then
               if c ≤ #"e" then
                 if c < #"e" then
                   if s = "and" then AndT else
                   if s = "andalso" then AndalsoT else
                   if s = "as" then AsT else
                   if s = "case" then CaseT else
                   if s = "datatype" then DatatypeT else
                   AlphaT (implode s)
                 else
                   if s = "else" then ElseT else
                   if s = "end" then EndT else
                   if s = "eqtype" then EqtypeT else
                   if s = "exception" then ExceptionT else
                   AlphaT (implode s)
               else
                 if c ≤ #"h" then
                   if s = "fn" then FnT else
                   if s = "fun" then FunT else
                   if s = "handle" then HandleT else
                   AlphaT (implode s)
                 else
                   if s = "if" then IfT else
                   if s = "in" then InT else
                   if s = "include" then IncludeT else
                   AlphaT (implode s)
             else
               if c ≤ #"r" then
                 if c = #"l" then
                   if s = "let" then LetT else
                   if s = "local" then LocalT else
                   AlphaT (implode s)
                 else if c = #"o" then
                   if s = "of" then OfT else
                   if s = "op" then OpT else
                   if s = "open" then OpenT else
                   if s = "orelse" then OrelseT else
                   AlphaT (implode s)
                 else
                   if s = "raise" then RaiseT else
                   if s = "rec" then RecT else
                   AlphaT (implode s)
               else
                 if c = #"s" then
                   if s = "sharing" then SharingT else
                   if s = "sig" then SigT else
                   if s = "signature" then SignatureT else
                   if s = "struct" then StructT else
                   if s = "structure" then StructureT else
                   AlphaT (implode s)
                 else if c < #"w" then
                   if s = "then" then ThenT else
                   if s = "type" then TypeT else
                   if s = "val" then ValT else
                   AlphaT (implode s)
                 else
                   if s = "where" then WhereT else
                   if s = "with" then WithT else
                   if s = "withtype" then WithtypeT else
                   AlphaT (implode s)
           else
             SymbolT (implode s) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
set_option linter.unusedSimpArgs false in
theorem get_token_eqn :
    ∀ s,
      get_token s =
        match s with
           | [] => LexErrorT
           | [c] =>
               if char_le c (HOL.chr ';') then
                 if char_le c (HOL.chr ')') then
                   if char_le c (HOL.chr '\'') then
                     if c = (HOL.chr '#') then HashT else
                     if c = (HOL.chr '\'') then TyvarT (mlstring.implode s) else
                     SymbolT (mlstring.implode s)
                   else
                     if c = (HOL.chr '(') then LparT else
                     if c = (HOL.chr ')') then RparT else
                     SymbolT (mlstring.implode s)
                 else
                   if char_le c (HOL.chr ',') then
                     if c = (HOL.chr '*') then StarT else
                     if c = (HOL.chr ',') then CommaT else
                     SymbolT (mlstring.implode s)
                   else
                     if c = (HOL.chr ':') then ColonT else
                     if c = (HOL.chr ';') then SemicolonT else
                     SymbolT (mlstring.implode s)
               else
                 if char_le c (HOL.chr ']') then
                   if char_le c (HOL.chr 'Z') then
                     if char_le (HOL.chr 'A') c ∧ char_le c (HOL.chr 'Z') then AlphaT (mlstring.implode s) else
                     if c = (HOL.chr '=') then EqualsT else
                     SymbolT (mlstring.implode s)
                   else
                     if c = (HOL.chr '[') then LbrackT else
                     if c = (HOL.chr ']') then RbrackT else
                     SymbolT (mlstring.implode s)
                 else
                   if char_le c (HOL.chr '{') then
                     if c = (HOL.chr '_') then UnderbarT else
                     if char_le (HOL.chr 'a') c ∧ char_le c (HOL.chr 'z') then AlphaT (mlstring.implode s) else
                     if c = (HOL.chr '{') then LbraceT else
                     SymbolT (mlstring.implode s)
                   else
                     if c = (HOL.chr '|') then BarT else
                     if c = (HOL.chr '}') then RbraceT else
                     SymbolT (mlstring.implode s)
           | c::s' =>
               if char_lt c (HOL.chr 'a') then
                 if char_le c (HOL.chr '.') then
                   if c = (HOL.chr '\'') then TyvarT (mlstring.implode s) else
                   if s = (HOL.lit "->") then ArrowT else
                   if s = (HOL.lit "...") then DotsT else
                   SymbolT (mlstring.implode s)
                 else
                   if s = (HOL.lit ":>") then SealT else
                   if s = (HOL.lit "=>") then DarrowT else
                   if char_le (HOL.chr 'A') c ∧ char_le c (HOL.chr 'Z') then AlphaT (mlstring.implode s) else
                   SymbolT (mlstring.implode s)
               else if char_le c (HOL.chr 'z') then
                 if char_le c (HOL.chr 'i') then
                   if char_le c (HOL.chr 'e') then
                     if char_lt c (HOL.chr 'e') then
                       if s = (HOL.lit "and") then AndT else
                       if s = (HOL.lit "andalso") then AndalsoT else
                       if s = (HOL.lit "as") then AsT else
                       if s = (HOL.lit "case") then CaseT else
                       if s = (HOL.lit "datatype") then DatatypeT else
                       AlphaT (mlstring.implode s)
                     else
                       if s = (HOL.lit "else") then ElseT else
                       if s = (HOL.lit "end") then EndT else
                       if s = (HOL.lit "eqtype") then EqtypeT else
                       if s = (HOL.lit "exception") then ExceptionT else
                       AlphaT (mlstring.implode s)
                   else
                     if char_le c (HOL.chr 'h') then
                       if s = (HOL.lit "fn") then FnT else
                       if s = (HOL.lit "fun") then FunT else
                       if s = (HOL.lit "handle") then HandleT else
                       AlphaT (mlstring.implode s)
                     else
                       if s = (HOL.lit "if") then IfT else
                       if s = (HOL.lit "in") then InT else
                       if s = (HOL.lit "include") then IncludeT else
                       AlphaT (mlstring.implode s)
                 else
                   if char_le c (HOL.chr 'r') then
                     if c = (HOL.chr 'l') then
                       if s = (HOL.lit "let") then LetT else
                       if s = (HOL.lit "local") then LocalT else
                       AlphaT (mlstring.implode s)
                     else if c = (HOL.chr 'o') then
                       if s = (HOL.lit "of") then OfT else
                       if s = (HOL.lit "op") then OpT else
                       if s = (HOL.lit "open") then OpenT else
                       if s = (HOL.lit "orelse") then OrelseT else
                       AlphaT (mlstring.implode s)
                     else
                       if s = (HOL.lit "raise") then RaiseT else
                       if s = (HOL.lit "rec") then RecT else
                       AlphaT (mlstring.implode s)
                   else
                     if c = (HOL.chr 's') then
                       if s = (HOL.lit "sharing") then SharingT else
                       if s = (HOL.lit "sig") then SigT else
                       if s = (HOL.lit "signature") then SignatureT else
                       if s = (HOL.lit "struct") then StructT else
                       if s = (HOL.lit "structure") then StructureT else
                       AlphaT (mlstring.implode s)
                     else if char_lt c (HOL.chr 'w') then
                       if s = (HOL.lit "then") then ThenT else
                       if s = (HOL.lit "type") then TypeT else
                       if s = (HOL.lit "val") then ValT else
                       AlphaT (mlstring.implode s)
                     else
                       if s = (HOL.lit "where") then WhereT else
                       if s = (HOL.lit "with") then WithT else
                       if s = (HOL.lit "withtype") then WithtypeT else
                       AlphaT (mlstring.implode s)
               else
                 SymbolT (mlstring.implode s) := by
  intro s
  have eqChar (c d : char) : c = d ↔ ORD c = ORD d := by
    cases c; cases d; simp [ORD, Fin.ext_iff]
  rcases s with _ | ⟨c, _ | ⟨d, ds⟩⟩
  · simp +decide [get_token, processIdent]
  all_goals
    simp [get_token, processIdent, isAlpha, isLower, isUpper, char_lt, char_le,
      show HOL.lit "#" = chr '#' :: HOL.lit "" from rfl,
      show HOL.lit "(" = chr '(' :: HOL.lit "" from rfl,
      show HOL.lit ")" = chr ')' :: HOL.lit "" from rfl,
      show HOL.lit "*" = chr '*' :: HOL.lit "" from rfl,
      show HOL.lit "," = chr ',' :: HOL.lit "" from rfl,
      show HOL.lit "->" = chr '-' :: chr '>' :: HOL.lit "" from rfl,
      show HOL.lit "..." = chr '.' :: chr '.' :: HOL.lit "." from rfl,
      show HOL.lit ":" = chr ':' :: HOL.lit "" from rfl,
      show HOL.lit ":>" = chr ':' :: chr '>' :: HOL.lit "" from rfl,
      show HOL.lit ";" = chr ';' :: HOL.lit "" from rfl,
      show HOL.lit "=" = chr '=' :: HOL.lit "" from rfl,
      show HOL.lit "=>" = chr '=' :: chr '>' :: HOL.lit "" from rfl,
      show HOL.lit "[" = chr '[' :: HOL.lit "" from rfl,
      show HOL.lit "]" = chr ']' :: HOL.lit "" from rfl,
      show HOL.lit "_" = chr '_' :: HOL.lit "" from rfl,
      show HOL.lit "{" = chr '{' :: HOL.lit "" from rfl,
      show HOL.lit "}" = chr '}' :: HOL.lit "" from rfl,
      show HOL.lit "|" = chr '|' :: HOL.lit "" from rfl,
      show HOL.lit "and" = chr 'a' :: chr 'n' :: HOL.lit "d" from rfl,
      show HOL.lit "andalso" = chr 'a' :: chr 'n' :: HOL.lit "dalso" from rfl,
      show HOL.lit "as" = chr 'a' :: chr 's' :: HOL.lit "" from rfl,
      show HOL.lit "case" = chr 'c' :: chr 'a' :: HOL.lit "se" from rfl,
      show HOL.lit "datatype" = chr 'd' :: chr 'a' :: HOL.lit "tatype" from rfl,
      show HOL.lit "else" = chr 'e' :: chr 'l' :: HOL.lit "se" from rfl,
      show HOL.lit "end" = chr 'e' :: chr 'n' :: HOL.lit "d" from rfl,
      show HOL.lit "eqtype" = chr 'e' :: chr 'q' :: HOL.lit "type" from rfl,
      show HOL.lit "exception" = chr 'e' :: chr 'x' :: HOL.lit "ception" from rfl,
      show HOL.lit "fn" = chr 'f' :: chr 'n' :: HOL.lit "" from rfl,
      show HOL.lit "fun" = chr 'f' :: chr 'u' :: HOL.lit "n" from rfl,
      show HOL.lit "handle" = chr 'h' :: chr 'a' :: HOL.lit "ndle" from rfl,
      show HOL.lit "if" = chr 'i' :: chr 'f' :: HOL.lit "" from rfl,
      show HOL.lit "in" = chr 'i' :: chr 'n' :: HOL.lit "" from rfl,
      show HOL.lit "include" = chr 'i' :: chr 'n' :: HOL.lit "clude" from rfl,
      show HOL.lit "let" = chr 'l' :: chr 'e' :: HOL.lit "t" from rfl,
      show HOL.lit "local" = chr 'l' :: chr 'o' :: HOL.lit "cal" from rfl,
      show HOL.lit "of" = chr 'o' :: chr 'f' :: HOL.lit "" from rfl,
      show HOL.lit "op" = chr 'o' :: chr 'p' :: HOL.lit "" from rfl,
      show HOL.lit "open" = chr 'o' :: chr 'p' :: HOL.lit "en" from rfl,
      show HOL.lit "orelse" = chr 'o' :: chr 'r' :: HOL.lit "else" from rfl,
      show HOL.lit "raise" = chr 'r' :: chr 'a' :: HOL.lit "ise" from rfl,
      show HOL.lit "rec" = chr 'r' :: chr 'e' :: HOL.lit "c" from rfl,
      show HOL.lit "sharing" = chr 's' :: chr 'h' :: HOL.lit "aring" from rfl,
      show HOL.lit "sig" = chr 's' :: chr 'i' :: HOL.lit "g" from rfl,
      show HOL.lit "signature" = chr 's' :: chr 'i' :: HOL.lit "gnature" from rfl,
      show HOL.lit "struct" = chr 's' :: chr 't' :: HOL.lit "ruct" from rfl,
      show HOL.lit "structure" = chr 's' :: chr 't' :: HOL.lit "ructure" from rfl,
      show HOL.lit "then" = chr 't' :: chr 'h' :: HOL.lit "en" from rfl,
      show HOL.lit "type" = chr 't' :: chr 'y' :: HOL.lit "pe" from rfl,
      show HOL.lit "val" = chr 'v' :: chr 'a' :: HOL.lit "l" from rfl,
      show HOL.lit "where" = chr 'w' :: chr 'h' :: HOL.lit "ere" from rfl,
      show HOL.lit "with" = chr 'w' :: chr 'i' :: HOL.lit "th" from rfl,
      show HOL.lit "withtype" = chr 'w' :: chr 'i' :: HOL.lit "thtype" from rfl,
      show HOL.lit "" = [] from rfl, HD, ne_eq, List.cons_ne_nil, List.cons.injEq, eqChar c,
      show ORD (chr '#') = 35 from rfl,
      show ORD (chr '(') = 40 from rfl,
      show ORD (chr ')') = 41 from rfl,
      show ORD (chr '*') = 42 from rfl,
      show ORD (chr ',') = 44 from rfl,
      show ORD (chr '-') = 45 from rfl,
      show ORD (chr '.') = 46 from rfl,
      show ORD (chr ':') = 58 from rfl,
      show ORD (chr ';') = 59 from rfl,
      show ORD (chr '=') = 61 from rfl,
      show ORD (chr '[') = 91 from rfl,
      show ORD (chr ']') = 93 from rfl,
      show ORD (chr '_') = 95 from rfl,
      show ORD (chr '{') = 123 from rfl,
      show ORD (chr '}') = 125 from rfl,
      show ORD (chr '|') = 124 from rfl,
      show ORD (chr 'a') = 97 from rfl,
      show ORD (chr 'c') = 99 from rfl,
      show ORD (chr 'd') = 100 from rfl,
      show ORD (chr 'e') = 101 from rfl,
      show ORD (chr 'f') = 102 from rfl,
      show ORD (chr 'h') = 104 from rfl,
      show ORD (chr 'i') = 105 from rfl,
      show ORD (chr 'l') = 108 from rfl,
      show ORD (chr 'o') = 111 from rfl,
      show ORD (chr 'r') = 114 from rfl,
      show ORD (chr 's') = 115 from rfl,
      show ORD (chr 't') = 116 from rfl,
      show ORD (chr 'v') = 118 from rfl,
      show ORD (chr 'w') = 119 from rfl,
      show ORD (chr '\'') = 39 from rfl,
      show ORD (chr 'A') = 65 from rfl,
      show ORD (chr 'Z') = 90 from rfl,
      show ORD (chr 'z') = 122 from rfl]
  · by_cases h39 : ORD c = 39
    · simp [h39]
    by_cases h35 : ORD c = 35
    · simp [h35]
    by_cases h40 : ORD c = 40
    · simp [h40]
    by_cases h41 : ORD c = 41
    · simp [h41]
    by_cases h42 : ORD c = 42
    · simp [h42]
    by_cases h44 : ORD c = 44
    · simp [h44]
    by_cases h58 : ORD c = 58
    · simp [h58]
    by_cases h59 : ORD c = 59
    · simp [h59]
    by_cases h61 : ORD c = 61
    · simp [h61]
    by_cases h91 : ORD c = 91
    · simp [h91]
    by_cases h93 : ORD c = 93
    · simp [h93]
    by_cases h95 : ORD c = 95
    · simp [h95]
    by_cases h123 : ORD c = 123
    · simp [h123]
    by_cases h125 : ORD c = 125
    · simp [h125]
    by_cases h124 : ORD c = 124
    · simp [h124]
    simp [h39, h35, h40, h41, h42, h44, h58, h59, h61, h91, h93, h95, h123, h125, h124]
    repeat' first | rfl | (exfalso; omega) | split
  · by_cases h39 : ORD c = 39
    · simp [h39]
    by_cases h45 : ORD c = 45
    · simp [h45]
    by_cases h46 : ORD c = 46
    · simp [h46]
    by_cases h58 : ORD c = 58
    · simp [h58]
    by_cases h61 : ORD c = 61
    · simp [h61]
    by_cases h97 : ORD c = 97
    · simp [h97]
    by_cases h99 : ORD c = 99
    · simp [h99]
    by_cases h100 : ORD c = 100
    · simp [h100]
    by_cases h101 : ORD c = 101
    · simp [h101]
    by_cases h102 : ORD c = 102
    · simp [h102]
    by_cases h104 : ORD c = 104
    · simp [h104]
    by_cases h105 : ORD c = 105
    · simp [h105]
    by_cases h108 : ORD c = 108
    · simp [h108]
    by_cases h111 : ORD c = 111
    · simp [h111]
    by_cases h114 : ORD c = 114
    · simp [h114]
    by_cases h115 : ORD c = 115
    · simp [h115]
    by_cases h116 : ORD c = 116
    · simp [h116]
    by_cases h118 : ORD c = 118
    · simp [h118]
    by_cases h119 : ORD c = 119
    · simp [h119]
    simp [h39, h45, h46, h58, h61, h97, h99, h100, h101, h102, h104, h105, h108, h111, h114, h115, h116, h118, h119]
    repeat' first | rfl | (exfalso; omega) | split

/- HOL4: EVERY isDigit x ⇒
  MAP UNHEX x = MAP unhex_alt x -/
theorem EVERY_isDigit_imp :
    ∀ x,
    EVERY isDigit x →
      MAP UNHEX x = MAP unhex_alt x := by
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons x xs ih =>
    intro h
    have hx : isHexDigit x := Or.inl h.1
    simp [MAP, ih h.2, unhex_alt, hx]

/- HOL4: ∀x. EVERY isDigit x ⇒
  toNum x = num_from_dec_string_alt x -/
theorem toNum_rw :
    ∀ x, EVERY isDigit x →
      num_from_dec_string x = num_from_dec_string_alt x := by
  intro xs h
  unfold num_from_dec_string num_from_dec_string_alt s2n
  rw [List.map_reverse, List.map_reverse, show xs.map UNHEX = xs.map unhex_alt from EVERY_isDigit_imp xs h]

/- HOL4: EVERY isHexDigit x ⇒
  MAP UNHEX x = MAP unhex_alt x -/
theorem EVERY_isHexDigit_imp :
    ∀ x,
    EVERY isHexDigit x →
      MAP UNHEX x = MAP unhex_alt x := by
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons x xs ih =>
    intro h
    have hx : isHexDigit x := h.1
    simp [MAP, ih h.2, unhex_alt, hx]

/- HOL4: ∀x. EVERY isHexDigit x ⇒
      num_from_hex_string x = num_from_hex_string_alt x -/
theorem num_from_hex_string_rw :
    ∀ x, EVERY isHexDigit x →
          num_from_hex_string x = num_from_hex_string_alt x := by
  intro xs h
  unfold num_from_hex_string num_from_hex_string_alt s2n
  rw [List.map_reverse, List.map_reverse, show xs.map UNHEX = xs.map unhex_alt from EVERY_isHexDigit_imp xs h]

/- HOL4: ∀ls P.
    EVERY P (IMPLODE ls) ⇔ EVERY P ls -/
theorem EVERY_IMPLODE :
    ∀ ls P,
        EVERY P (IMPLODE ls) ↔ EVERY P ls := by
  intro xs P
  induction xs <;> simp_all [EVERY, IMPLODE]

/- HOL4: ∀ls rest P x y.
    EVERY P rest ∧
    read_while P ls rest = (x,y) ⇒
    EVERY P x -/
theorem read_while_P_lem :
    ∀ ls rest P x y,
        EVERY P rest ∧
        read_while P ls rest = (x,y) →
        EVERY P x := by
  intro xs rest P x y
  have rev : ∀ xs, EVERY P xs → EVERY P (IMPLODE (REVERSE xs)) := by
    have he : ∀ xs, EVERY P xs ↔ ∀ x ∈ xs, P x := by
      intro xs
      induction xs <;> simp_all [EVERY]
    intro l h; rw [EVERY_IMPLODE]; simpa [he, REVERSE] using h
  induction xs generalizing rest with
  | nil =>
    rintro ⟨h,he⟩
    cases he
    exact rev _ h
  | cons c cs ih =>
    rintro ⟨h,he⟩
    rw [read_while] at he
    split at he
    · exact ih (c :: rest) ⟨⟨by assumption,h⟩,he⟩
    · cases he; exact rev _ h

/- HOL4: ∀ls P x y. read_while P ls "" = (x,y) ⇒ EVERY P x -/
theorem read_while_P :
    ∀ ls P x y, read_while P ls (HOL.lit "") = (x,y) → EVERY P x := by
  intro ls P x y h
  exact read_while_P_lem ls [] P x y ⟨by simp [EVERY], h⟩

/- HOL4: ∀x l. next_sym x l = next_sym_alt x l -/
set_option maxHeartbeats 1000000 in
theorem next_sym_eq :
    ∀ x l, next_sym x l = next_sym_alt x l := by
  intro x
  induction x using WellFounded.induction (_root_.measure (fun s : string => s.length)).wf with
  | h x ih =>
    intro l
    cases x with
    | nil => rw [next_sym, next_sym_alt]
    | cons c s =>
      have tail := ih s (Nat.lt_succ_self _)
      have dec (t : string) := read_while_P t isDigit (read_while isDigit t []).1 (read_while isDigit t []).2 rfl
      have hex (t : string) := read_while_P t isHexDigit (read_while isHexDigit t []).1 (read_while isHexDigit t []).2 rfl
      rw [next_sym, next_sym_alt]
      by_cases hd : isDigit c
      · simp only [tail, hd, if_true, toNum_rw _ (dec s), toNum_rw _ (dec (TL s)),
          toNum_rw (c :: _) ⟨hd, dec s⟩, num_from_hex_string_rw _ (hex (TL s)),
          num_from_hex_string_rw _ (hex (TL (TL s))), LENGTH]
      · simp only [tail, hd, if_false, toNum_rw _ (dec s), LENGTH]
        cases he : skip_comment (TL s) 0 (next_loc 2 l) with
        | none => rfl
        | some p =>
          rcases p with ⟨rest, loc⟩
          have lt : rest.length < (c :: s).length := by
            have := Aux.skip_comment_fst_lt _ _ _ _ _ he
            have := Aux.TL_length_le s
            simp; omega
          simp only [ih rest lt]

/- HOL4: !acc d input l.
      (lex_aux acc d input l = SOME (ts, l', rest)) ==>
      if acc = [] then LENGTH rest < LENGTH input
                  else LENGTH rest <= LENGTH input -/
theorem lex_aux_LESS :
    ∀ ts l' rest,
    ∀ acc d input l,
          (lex_aux acc d input l = some (ts, l', rest)) →
          if acc = [] then LENGTH rest < LENGTH input
                      else LENGTH rest ≤ LENGTH input := by
  intro ts l' rest acc d input l h
  have ht := Aux.split_lt h
  split
  · exact ht
  · exact Nat.le_of_lt ht

/- HOL4: (lex_until_toplevel_semicolon input l = SOME (ts, l', rest)) ==>
    LENGTH rest < LENGTH input -/
theorem lex_until_toplevel_semicolon_LESS :
    ∀ input l ts l' rest,
    (lex_until_toplevel_semicolon input l = some (ts, l', rest)) →
        LENGTH rest < LENGTH input := by
  intro xs l ts l' rest h
  simpa using lex_aux_LESS ts l' rest [] 0 xs l h

/- HOL4: !acc d input l.
      (lex_aux_alt acc d input l = SOME (ts, l', rest)) ==>
      if acc = [] then LENGTH rest < LENGTH input
                  else LENGTH rest <= LENGTH input -/
theorem lex_aux_alt_LESS :
    ∀ ts l' rest,
    ∀ acc d input l,
          (lex_aux_alt acc d input l = some (ts, l', rest)) →
          if acc = [] then LENGTH rest < LENGTH input
                      else LENGTH rest ≤ LENGTH input := by
  intro ts l' rest acc d input l h
  have H : ∀ n acc d (input : string) l, input.length ≤ n →
      lex_aux_alt acc d input l = some (ts,l',rest) → rest.length < input.length := by
    intro n
    induction n with
    | zero => intro acc d input l hn; simp at hn; subst input; rw [lex_aux_alt, next_sym]; simp
    | succ n ih =>
      intro acc d input l hn he
      rw [lex_aux_alt] at he
      split at he
      · contradiction
      · rename_i t a b xs hx
        have ht := _root_.Aux.next_sym_lt _ _ _ _ _ hx
        dsimp only at he
        split at he
        · cases he; exact ht
        · exact Nat.lt_trans (ih _ _ xs _ (by omega) he) ht
  have ht := H _ _ _ _ _ (Nat.le_refl _) h
  split
  · exact ht
  · exact Nat.le_of_lt ht

/- HOL4: (lex_until_top_semicolon_alt input l = SOME (ts, l', rest)) ==>
    LENGTH rest < LENGTH input -/
theorem lex_until_top_semicolon_alt_LESS :
    ∀ input l ts l' rest,
    (lex_until_top_semicolon_alt input l = some (ts, l', rest)) →
        LENGTH rest < LENGTH input := by
  intro xs l ts l' rest h
  simpa using lex_aux_alt_LESS ts l' rest [] 0 xs l h

/- HOL4: ((token_of_sym q = LetT) = (q = OtherS "let")) /\
  ((token_of_sym q = EndT) = (q = OtherS "end")) /\
  ((token_of_sym q = SigT) = (q = OtherS "sig")) /\
  ((token_of_sym q = StructT) = (q = OtherS "struct")) /\
  ((token_of_sym q = SemicolonT) = (q = OtherS ";")) /\
  ((token_of_sym q = RparT) = (q = OtherS ")")) /\
  ((token_of_sym q = LparT) = (q = OtherS "(")) -/
set_option maxHeartbeats 1400000 in
theorem token_of_sym_EQ_LEMMA :
    ∀ q,
    ((token_of_sym q = LetT) = (q = OtherS (HOL.lit "let"))) ∧
      ((token_of_sym q = EndT) = (q = OtherS (HOL.lit "end"))) ∧
      ((token_of_sym q = SigT) = (q = OtherS (HOL.lit "sig"))) ∧
      ((token_of_sym q = StructT) = (q = OtherS (HOL.lit "struct"))) ∧
      ((token_of_sym q = SemicolonT) = (q = OtherS (HOL.lit ";"))) ∧
      ((token_of_sym q = RparT) = (q = OtherS (HOL.lit ")"))) ∧
      ((token_of_sym q = LparT) = (q = OtherS (HOL.lit "("))) := by
  intro q
  cases q <;> simp [token_of_sym]
  rename_i s
  by_cases h0 : s = HOL.lit "let"
  · subst s; simp +decide [get_token]
  by_cases h1 : s = HOL.lit "end"
  · subst s; simp +decide [get_token]
  by_cases h2 : s = HOL.lit "sig"
  · subst s; simp +decide [get_token]
  by_cases h3 : s = HOL.lit "struct"
  · subst s; simp +decide [get_token]
  by_cases h4 : s = HOL.lit ";"
  · subst s; simp +decide [get_token]
  by_cases h5 : s = HOL.lit ")"
  · subst s; simp +decide [get_token]
  by_cases h6 : s = HOL.lit "("
  · subst s; simp +decide [get_token]
  simp only [h0,h1,h2,h3,h4,h5,h6,get_token,if_false]
  generalize hp : processIdent s = t
  have ht : (t ≠ LetT ∧ t ≠ EndT ∧ t ≠ SigT ∧ t ≠ StructT ∧
      t ≠ SemicolonT ∧ t ≠ RparT ∧ t ≠ LparT) := by
    subst t
    unfold processIdent
    split <;> simp <;> split <;> simp
  obtain ⟨a,b,c,d,e,f,g⟩ := ht
  have iteEq (p : Prop) [Decidable p] (x y z : token) :
      ((if p then x else y) = z) ↔ (p ∧ x = z ∨ ¬p ∧ y = z) := by
    split <;> simp_all
  simp [iteEq,a,b,c,d,e,f,g]

/- HOL4: case lex_until_top_semicolon_alt input l of
    | NONE => (lex_until_toplevel_semicolon input l = NONE)
    | SOME (ts,rest) =>
        (lex_until_toplevel_semicolon input l = SOME (MAP token_of_sym_loc ts,rest)) -/
theorem lex_until_top_semicolon_alt_thm :
    ∀ input l,
    match lex_until_top_semicolon_alt input l with
        | none => (lex_until_toplevel_semicolon input l = none)
        | some (ts,rest) =>
            (lex_until_toplevel_semicolon input l = some (MAP token_of_sym_loc ts,rest)) := by
  have aux : ∀ n (acc : List (symbol × locs)) d input l, (input : string).length ≤ n →
      lex_aux (acc.map token_of_sym_loc) d input l =
        (lex_aux_alt acc d input l).map (fun p => (p.1.map token_of_sym_loc, p.2)) := by
    intro n
    induction n with
    | zero =>
      intro acc d input l hn
      simp at hn
      subst input
      rw [lex_aux, lex_aux_alt]
      simp [next_token, next_sym]
    | succ n ih =>
      intro acc d input l hn
      rw [lex_aux_alt]
      split
      · have he : next_sym input l = none := by assumption
        have ht : next_token input l = none := by simp [next_token,he]
        rw [lex_aux]
        split <;> simp_all
      · rename_i t a b rest h
        have lt := _root_.Aux.next_sym_lt _ _ _ _ _ h
        obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := token_of_sym_EQ_LEMMA t
        have ht : next_token input l = some (token_of_sym t,locs.Locs a b,rest) := by
          simp [next_token,h]
        rw [lex_aux]
        split
        · rename_i he; rw [ht] at he; contradiction
        rename_i u i j xs he
        rw [ht] at he
        cases he
        simp only [h5, depth, List.mem_cons, List.not_mem_nil, or_false, h1,h2,h3,h4,h6,h7,
          List.map_cons, List.map_nil, Function.comp_apply]
        simp only [or_comm]
        split
        · simp [List.map_reverse, token_of_sym_loc]
        · exact ih ((t,locs.Locs a b)::acc) _ _ _ (by omega)
  intro input l
  unfold lex_until_top_semicolon_alt lex_until_toplevel_semicolon
  have he := aux _ [] 0 input l (Nat.le_refl _)
  cases h : lex_aux_alt [] 0 input l <;> simp [h, MAP] at he ⊢ <;> exact he

/- HOL4: !acc d input.
      (lex_aux_tokens acc d input = SOME (t,rest)) ==>
      (if acc = [] then LENGTH rest < LENGTH input
                   else LENGTH rest <= LENGTH input) -/
theorem lex_aux_tokens_LESS {α : Type} :
    ∀ t rest,
    ∀ acc d (input : List (token × α)),
          (lex_aux_tokens acc d input = some (t,rest)) →
          (if acc = [] then LENGTH rest < LENGTH input
                       else LENGTH rest ≤ LENGTH input) := by
  intro t rest acc d input h
  have ht := Aux.split_tokens_lt h
  split
  · exact ht
  · exact Nat.le_of_lt ht

/- HOL4: !input l acc d res1 res2.
      (lex_aux_tokens acc d (lexer_fun_aux input l) = res1) /\
      (lex_aux acc d input l = res2) ==>
      (case res2 of NONE => (res1 = NONE)
          | SOME (ts, l', rest) =>
              (res1 = SOME (ts, lexer_fun_aux rest l'))) -/
theorem lex_aux_tokens_thm_1 :
    ∀ input l acc d res1 res2,
          (lex_aux_tokens acc d (lexer_fun_aux input l) = res1) ∧
          (lex_aux acc d input l = res2) →
          (match res2 with
              | none => (res1 = none)
              | some (ts, l', rest) =>
                  (res1 = some (ts, lexer_fun_aux rest l'))) := by
  rintro input l acc d _ _ ⟨rfl,rfl⟩
  induction acc, d, input, l using lex_aux.induct <;>
    rw [lex_aux, lexer_fun_aux] <;>
    split <;> split <;> try grind [lex_aux_tokens]

/- HOL4: !input l. lex_impl_all input l =
            lex_impl_all_tokens (lexer_fun_aux input l) -/
theorem lex_aux_tokens_thm :
    ∀ input l acc d,
      match lex_aux acc d input l with
      | none => lex_aux_tokens acc d (lexer_fun_aux input l) = none
      | some (ts, l', rest) =>
          lex_aux_tokens acc d (lexer_fun_aux input l) =
            some (ts, lexer_fun_aux rest l') := by
  intro input l acc d
  exact lex_aux_tokens_thm_1 input l acc d _ _ ⟨rfl,rfl⟩

/- HOL4: !input l. lex_impl_all input l =
            lex_impl_all_tokens (lexer_fun_aux input l) -/
theorem lex_impl_all_tokens_thm :
    ∀ input l, lex_impl_all input l =
                lex_impl_all_tokens (lexer_fun_aux input l) := by
  intro input l
  induction input, l using lex_impl_all.induct with
  | case1 i l h =>
    have he := lex_aux_tokens_thm i l [] 0
    unfold lex_until_toplevel_semicolon at h
    rw [h] at he
    rw [lex_impl_all, lex_impl_all_tokens]
    unfold lex_until_toplevel_semicolon_tokens lex_until_toplevel_semicolon
    split <;> split <;> grind
  | case2 i l t loc rest h ih =>
    have he := lex_aux_tokens_thm i l [] 0
    unfold lex_until_toplevel_semicolon at h
    rw [h] at he
    rw [lex_impl_all, lex_impl_all_tokens]
    unfold lex_until_toplevel_semicolon_tokens lex_until_toplevel_semicolon
    split <;> split <;> grind

/- HOL4: !input d acc.
      case lex_aux_tokens acc d input of
        NONE => (toplevel_semi_dex (LENGTH acc) d input = NONE)
      | SOME (toks,rest) =>
          (toplevel_semi_dex (LENGTH acc) d input = SOME (LENGTH toks)) /\
          (REVERSE acc ++ input = toks ++ rest) -/
theorem lex_aux_tokens_thm_1_second {α : Type} :
    ∀ (input : List (token × α)) d acc,
          match lex_aux_tokens acc d input with
          | none => (toplevel_semi_dex (LENGTH acc) d input = none)
          | some (toks,rest) =>
              (toplevel_semi_dex (LENGTH acc) d input = some (LENGTH toks)) ∧
              (REVERSE acc ++ input = toks ++ rest) := by
  intro input
  induction input with
  | nil => intros; rfl
  | cons p xs ih =>
    rcases p with ⟨t,l⟩
    intro d acc
    rw [lex_aux_tokens, toplevel_semi_dex]
    by_cases ht : t = SemicolonT ∧ d = 0
    · simp [ht] <;> simp [LENGTH, REVERSE]
    · simp only [if_neg ht]
      have H := ih (depth t d) ((t,l)::acc)
      simp only [LENGTH, REVERSE, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at H ⊢
      unfold depth at *
      simp only [List.mem_cons, List.not_mem_nil, or_false] at H ⊢
      cases t <;> simp_all only [reduceCtorEq, or_self, or_true, true_or, ↓reduceIte, not_false_eq_true]

/- HOL4: !input. split_top_level_semi input = lex_impl_all_tokens input -/
theorem lex_aux_tokens_thm_second {α : Type} :
    ∀ (input : List (token × α)),
      match lex_aux_tokens [] 0 input with
      | none => toplevel_semi_dex 0 0 input = none
      | some (toks, rest) =>
          toplevel_semi_dex 0 0 input = some (LENGTH toks) ∧
          REVERSE [] ++ input = toks ++ rest := by
  intro input
  simpa [LENGTH, REVERSE] using lex_aux_tokens_thm_1_second input 0 []

/- HOL4: !input. split_top_level_semi input = lex_impl_all_tokens input -/
theorem split_top_level_semi_thm {α : Type} :
    ∀ (input : List (token × α)), split_top_level_semi input = lex_impl_all_tokens input := by
  intro input
  induction input using lex_impl_all_tokens.induct with
  | case1 xs h =>
    have H := lex_aux_tokens_thm_second xs
    unfold lex_until_toplevel_semicolon_tokens at h
    rw [h] at H
    rw [split_top_level_semi, lex_impl_all_tokens]
    unfold lex_until_toplevel_semicolon_tokens
    split <;> split <;> grind
  | case2 xs ts rest h ih =>
    have H := lex_aux_tokens_thm_second xs
    unfold lex_until_toplevel_semicolon_tokens at h
    rw [h] at H
    simp only [REVERSE, List.reverse_nil, List.nil_append] at H
    rw [split_top_level_semi, lex_impl_all_tokens]
    unfold lex_until_toplevel_semicolon_tokens
    split <;> split <;> try grind
    all_goals obtain ⟨hh,rfl⟩ := H; simp_all [TAKE,DROP,LENGTH]

/- HOL4: !input. split_top_level_semi (lexer_fun_aux input l) = lex_impl_all input l -/
theorem lexer_correct :
    ∀ l,
    ∀ input, split_top_level_semi (lexer_fun_aux input l) = lex_impl_all input l := by
  intro l input
  rw [split_top_level_semi_thm, lex_impl_all_tokens_thm]

end lexer_impl
