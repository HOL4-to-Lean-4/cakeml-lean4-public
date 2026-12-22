-- Translation of CakeML `basis/pure/mlsexpScript.sml` (milestone 7).
import CakeML.Basis.Pure.Mlstring
import CakeML.Misc.Misc
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.InferenceSizes
import CakeML.Prelude.SemanticsSizes

noncomputable section
open Classical
namespace mlsexp
open HOL mlstring misc

/- HOL4: Datatype:
  sexp = Atom mlstring | Expr (sexp list) -/
inductive sexp where
  | Atom : (mlstring) → sexp
  | Expr : (List (sexp)) → sexp
instance : Nonempty (sexp) := ⟨.Atom Classical.ofNonempty⟩
export sexp (Atom Expr)
/- HOL4: (∀a0 f f0. sexp_CASE (Atom a0) f f0 = f a0) ∧ ∀a0 f f0. sexp_CASE (Expr a0) f f0 = f0 a0 -/
def sexp_CASE {ρ : Type} : sexp → ((mlstring) → ρ) → ((List (sexp)) → ρ) → ρ
  | .Atom a0, f, f0 => f a0
  | .Expr a0, f, f0 => f0 a0
/- HOL4: sexp_CONS (no saved equation relates it to the public constructors) -/
private structure sexpLayer where
  pack : ((mlstring)) ⊕ ((List (sexp))) → sexp
private def sexpLayer.pick : sexpLayer := Classical.choice ⟨⟨fun _ => Classical.ofNonempty⟩⟩
def sexp_CONS : ((mlstring)) ⊕ ((List (sexp))) → sexp := sexpLayer.pick.pack

mutual
/- HOL4: (∀a0. sexp_size (Atom a0) = 1 + mlstring_size a0) ∧ ∀a0. sexp_size (Expr a0) = 1 + list_size sexp_size a0 -/
def sexp_size : sexp → Nat
  | .Atom a0 => 1 + mlstring_size a0
  | .Expr a0 => 1 + Aux.sexp_list_size a0
/- HOL4: list_size sexp_size (the instance used above) -/
def Aux.sexp_list_size : List sexp → Nat
  | [] => 0
  | x :: xs => 1 + (sexp_size x + Aux.sexp_list_size xs)
end

/- HOL4: Datatype:
  token = OPEN | CLOSE | SYMBOL mlstring -/
inductive token where
  | OPEN : token
  | CLOSE : token
  | SYMBOL : (mlstring) → token
instance : Nonempty (token) := ⟨.OPEN⟩
export token (OPEN CLOSE SYMBOL)
/- HOL4: (∀v v0 f. token_CASE OPEN v v0 f = v) ∧ (∀v v0 f. token_CASE CLOSE v v0 f = v0) ∧
  ∀a0 v v0 f. token_CASE (SYMBOL a0) v v0 f = f a0 -/
def token_CASE {ρ : Type} : token → (ρ) → (ρ) → ((mlstring) → ρ) → ρ
  | .OPEN, v, v0, f => v
  | .CLOSE, v, v0, f => v0
  | .SYMBOL a0, v, v0, f => f a0
/- HOL4: token_size OPEN = 0 ∧ token_size CLOSE = 0 ∧ ∀a0. token_size (SYMBOL a0) = 1 + mlstring_size a0 -/
def token_size  : token → Nat
  | .OPEN => 0
  | .CLOSE => 0
  | .SYMBOL a0 => 1 + (mlstring_size a0)
def Aux.token_from : Unit ⊕ Unit ⊕ ((mlstring)) → token
  | .inl () => .OPEN 
  | .inr (.inl ()) => .CLOSE 
  | .inr (.inr (x0)) => .SYMBOL x0
def Aux.token_to : token → Unit ⊕ Unit ⊕ ((mlstring))
  | .OPEN  => .inl ()
  | .CLOSE  => .inr (.inl ())
  | .SYMBOL x0 => .inr (.inr (x0))
/- HOL4: (∀a. token_ABS (token_REP a) = a) ∧ ∀r. (λx. T) r ⇔ token_REP (token_ABS r) = r -/
def Aux.token_bij : HOL.Aux.DatatypeBijection (Unit ⊕ Unit ⊕ ((mlstring))) token :=
  Classical.choice ⟨⟨Aux.token_from, Aux.token_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. token_ABS (token_REP a) = a) ∧ ∀r. (λx. T) r ⇔ token_REP (token_ABS r) = r -/
def token_ABS : Unit ⊕ Unit ⊕ ((mlstring)) → token := Aux.token_bij.abs
/- HOL4: (∀a. token_ABS (token_REP a) = a) ∧ ∀r. (λx. T) r ⇔ token_REP (token_ABS r) = r -/
def token_REP : token → Unit ⊕ Unit ⊕ ((mlstring)) := Aux.token_bij.rep
/- HOL4: token_CONS = token_ABS -/
def token_CONS : Unit ⊕ Unit ⊕ ((mlstring)) → token := token_ABS

/- HOL4: Definition read_string_aux_def:
  read_string_aux [] acc =
    INL («read_string_aux: unterminated string literal», []) ∧
  read_string_aux (c::rest) acc =
    if c = #"\"" then INR (implode (REVERSE acc), rest) else
    if c = #"\\" then
      (case rest of
       | [] => read_string_aux rest acc (* causes error: unterminated string *)
       | (e::rest) =>
           (if e = #"\\" then read_string_aux rest (#"\\"::acc) else
            if e = #"\"" then read_string_aux rest (#"\""::acc) else
            if e = #"0"  then read_string_aux rest (#"\000"::acc) else
            if e = #"n"  then read_string_aux rest (#"\n"::acc) else
            if e = #"r"  then read_string_aux rest (#"\r"::acc) else
            if e = #"t"  then read_string_aux rest (#"\t"::acc) else
              INL («read_string_aux: unrecognised escape», rest)))
    else
      read_string_aux rest (c::acc) -/
def read_string_aux : List char → List char → (mlstring × List char) ⊕ (mlstring × List char)
  | [], _ => .inl (mlit "read_string_aux: unterminated string literal", [])
  | c :: rest, acc =>
    if c = chr '"' then .inr (implode (REVERSE acc), rest)
    else if c = chr '\\' then
      match rest with
      | [] => read_string_aux [] acc
      | e :: rest =>
        if e = chr '\\' then read_string_aux rest (chr '\\' :: acc)
        else if e = chr '"' then read_string_aux rest (chr '"' :: acc)
        else if e = chr '0' then read_string_aux rest (CHR 0 :: acc)
        else if e = chr 'n' then read_string_aux rest (chr '\n' :: acc)
        else if e = chr 'r' then read_string_aux rest (chr '\r' :: acc)
        else if e = chr 't' then read_string_aux rest (chr '\t' :: acc)
        else .inl (mlit "read_string_aux: unrecognised escape", rest)
    else read_string_aux rest (c :: acc)
termination_by s => s.length

/- HOL4: Definition read_string_def:
  read_string (input: string) : (mlstring, mlstring) result =
    read_string_aux input [] -/
def read_string (input : List char) : (mlstring × List char) ⊕ (mlstring × List char) := read_string_aux input []

/- HOL4: ∀input acc.
    read_string_aux input acc = INR (s, rest) ⇒ LENGTH rest ≤ LENGTH input -/
theorem read_string_aux_length (s : mlstring) (rest : List char) :
    ∀ input acc, read_string_aux input acc = .inr (s, rest) → LENGTH rest ≤ LENGTH input := by
  intro input acc
  fun_induction read_string_aux input acc <;> simp only [LENGTH, List.length_cons] at * <;> grind

/- HOL4: read_string input = INR (s, rest) ⇒ LENGTH rest ≤ LENGTH input -/
theorem read_string_length (input : List char) (s : mlstring) (rest : List char) :
    read_string input = .inr (s, rest) → LENGTH rest ≤ LENGTH input := by
  exact read_string_aux_length _ _ _ _

/- HOL4: Definition read_symbol_def:
  read_symbol [] acc =
    (implode (REVERSE acc), []) ∧
  read_symbol (c::cs) acc =
    if c = #")" ∨ isSpace c then (implode (REVERSE acc), (c::cs))
    else read_symbol cs (c::acc) -/
def read_symbol : List char → List char → mlstring × List char
  | [], acc => (implode (REVERSE acc), [])
  | c :: cs, acc =>
    if c = chr ')' ∨ isSpace c then (implode (REVERSE acc), c :: cs) else read_symbol cs (c :: acc)

/- HOL4: ∀input acc.
    read_symbol input acc = (s, rest) ⇒ LENGTH rest ≤ LENGTH input -/
theorem read_symbol_length (s : mlstring) (rest : List char) :
    ∀ input acc, read_symbol input acc = (s, rest) → LENGTH rest ≤ LENGTH input := by
  intro input acc
  fun_induction read_symbol input acc <;> simp only [LENGTH, List.length_cons] at * <;> grind

theorem Aux.read_string_aux_le (k : Nat) : ∀ (input acc : List char) (s : mlstring) (rest : List char),
    input.length ≤ k → read_string_aux input acc = .inr (s, rest) → rest.length ≤ input.length := by
  induction k with
  | zero =>
    intro input acc s rest hk h
    cases input with
    | nil => rw [read_string_aux] at h; cases h
    | cons c t => simp at hk
  | succ k ih =>
    intro input acc s rest hk h
    cases input with
    | nil => rw [read_string_aux] at h; cases h
    | cons c t =>
      have hk : t.length ≤ k := by simpa using hk
      rw [read_string_aux.eq_def] at h
      dsimp only at h
      split at h
      · cases h; simp
      split at h
      · cases t with
        | nil => rw [read_string_aux] at h; cases h
        | cons e t =>
          have hk' : t.length ≤ k := by simp at hk; omega
          dsimp only at h
          repeat' split at h
          all_goals first
            | (cases h; done)
            | (have := ih _ _ _ _ hk' h; simp only [List.length_cons]; omega)
      · have := ih _ _ _ _ hk h
        simp only [List.length_cons]; omega

theorem Aux.read_symbol_le : ∀ (input acc : List char), (read_symbol input acc).2.length ≤ input.length
  | [], _ => by simp [read_symbol]
  | c :: cs, acc => by
    rw [read_symbol]
    split
    · simp
    · exact Nat.le_succ_of_le (Aux.read_symbol_le cs _)

/- HOL4: Definition lex_aux_def:
  lex_aux depth [] acc : (mlstring, token list) result =
    (if depth = 0:num then INR (acc, [])
     else INL («lex_aux: missing closing parenthesis», [])) ∧
  lex_aux depth (c::cs) acc =
    if isSpace c then lex_aux depth cs acc
    else if c = #"(" then lex_aux (depth + 1) cs (OPEN::acc)
    else if c = #")" then
      (if depth = 0 then INL («lex_aux: too many closing parenthesis», cs)
       else if depth = 1 then INR (CLOSE::acc, cs)
       else lex_aux (depth - 1) cs (CLOSE::acc))
    else if c = #"\"" then
      case read_string cs of
      | INL (msg, rest) => INL (msg, rest)
      | INR (s, rest) =>
          if depth = 0 then INR ([SYMBOL s], rest)
          else lex_aux depth rest ((SYMBOL s)::acc)
    else
      case read_symbol cs [c] of
      | (s, rest) =>
          if depth = 0 then INR ([SYMBOL s], rest)
          else lex_aux depth rest ((SYMBOL s)::acc) -/
def lex_aux (depth : Nat) (input : List char) (acc : List token) :
    (mlstring × List char) ⊕ (List token × List char) :=
  match input with
  | [] => if depth = 0 then .inr (acc, []) else .inl (mlit "lex_aux: missing closing parenthesis", [])
  | c :: cs =>
    if isSpace c then lex_aux depth cs acc
    else if c = chr '(' then lex_aux (depth + 1) cs (OPEN :: acc)
    else if c = chr ')' then
      if depth = 0 then .inl (mlit "lex_aux: too many closing parenthesis", cs)
      else if depth = 1 then .inr (CLOSE :: acc, cs)
      else lex_aux (depth - 1) cs (CLOSE :: acc)
    else if c = chr '"' then
      match h : read_string cs with
      | .inl (msg, rest) => .inl (msg, rest)
      | .inr (s, rest) =>
        if depth = 0 then .inr ([SYMBOL s], rest) else lex_aux depth rest (SYMBOL s :: acc)
    else
      match h : read_symbol cs [c] with
      | (s, rest) =>
        if depth = 0 then .inr ([SYMBOL s], rest) else lex_aux depth rest (SYMBOL s :: acc)
termination_by input.length
decreasing_by
  · simp
  · simp
  · simp
  · have := Aux.read_string_aux_le _ _ _ _ _ (Nat.le_refl _) h
    simp only [List.length_cons]; omega
  · have := Aux.read_symbol_le cs [c]
    rw [h] at this
    simp only [List.length_cons]; dsimp only at this; omega

/- HOL4: ∀depth input acc e rest.
    lex_aux depth input acc = INR (e,rest) ⇒ LENGTH rest ≤ LENGTH input -/
theorem lex_aux_length : ∀ depth input acc e rest,
    lex_aux depth input acc = .inr (e, rest) → LENGTH rest ≤ LENGTH input := by
  intro d input acc
  fun_induction lex_aux d input acc <;> intros <;>
    simp only [LENGTH, List.length_cons] at * <;>
    grind [→ read_symbol_length, → read_string_length]

/- HOL4: Definition lex_def:
  lex (input: string) : (mlstring, token list) result =
    lex_aux 0 input [] -/
def lex (input : List char) : (mlstring × List char) ⊕ (List token × List char) := lex_aux 0 input []

/- HOL4: ∀input x rest. lex input = INR (x,rest) ⇒ LENGTH rest < LENGTH input ∨ x = [] -/
theorem lex_IMP_LENGTH_LESS : ∀ input x rest,
    lex input = .inr (x, rest) → LENGTH rest < LENGTH input ∨ x = [] := by
  intro input x rest h
  unfold lex at h
  cases input with
  | nil => simp [lex_aux] at h; simp [← h.1]
  | cons c cs =>
    left
    rw [lex_aux] at h
    repeat' split at h
    all_goals simp only [LENGTH, List.length_cons]
    all_goals grind [→ lex_aux_length, → read_string_length, → read_symbol_length]

/- HOL4: lex " 1 2   3 " = INR ([SYMBOL «1»]," 2   3 ") ∧
  lex "\"\n \" 2" = INR ([SYMBOL «\n »]," 2") ∧
  lex " (1 2) 3 " = INR ([CLOSE; SYMBOL «2»; SYMBOL «1»; OPEN]," 3 ") ∧
  lex " (1 2) ) " = INR ([CLOSE; SYMBOL «2»; SYMBOL «1»; OPEN]," ) ") ∧
  lex " (1 2    " = INL («lex_aux: missing closing parenthesis», "") ∧
  lex " ) (1 2) " = INL («lex_aux: too many closing parenthesis», " (1 2) ") -/
theorem test_lex :
    lex (lit " 1 2   3 ") = .inr ([SYMBOL (mlit "1")], lit " 2   3 ") ∧
    lex (lit "\"\n \" 2") = .inr ([SYMBOL (mlit "\n ")], lit " 2") ∧
    lex (lit " (1 2) 3 ") = .inr ([CLOSE, SYMBOL (mlit "2"), SYMBOL (mlit "1"), OPEN], lit " 3 ") ∧
    lex (lit " (1 2) ) ") = .inr ([CLOSE, SYMBOL (mlit "2"), SYMBOL (mlit "1"), OPEN], lit " ) ") ∧
    lex (lit " (1 2    ") = .inl (mlit "lex_aux: missing closing parenthesis", lit "") ∧
    lex (lit " ) (1 2) ") = .inl (mlit "lex_aux: too many closing parenthesis", lit " (1 2) ") := by
  simp +decide [lex,lex_aux,read_string,read_string_aux,read_symbol,isSpace,
    show lit " 1 2   3 " = [chr ' ',chr '1',chr ' ',chr '2',chr ' ',chr ' ',chr ' ',chr '3',chr ' '] from rfl,
    show lit "\"\n \" 2" = [chr '"',chr '\n',chr ' ',chr '"',chr ' ',chr '2'] from rfl,
    show lit " (1 2) 3 " = [chr ' ',chr '(',chr '1',chr ' ',chr '2',chr ')',chr ' ',chr '3',chr ' '] from rfl,
    show lit " (1 2) ) " = [chr ' ',chr '(',chr '1',chr ' ',chr '2',chr ')',chr ' ',chr ')',chr ' '] from rfl,
    show lit " (1 2    " = [chr ' ',chr '(',chr '1',chr ' ',chr '2',chr ' ',chr ' ',chr ' ',chr ' '] from rfl,
    show lit " ) (1 2) " = [chr ' ',chr ')',chr ' ',chr '(',chr '1',chr ' ',chr '2',chr ')',chr ' '] from rfl]
  rw [read_string_aux.eq_def]
  simp +decide
  rw [read_string_aux.eq_def]
  simp +decide
  rw [read_string_aux.eq_def]
  simp +decide
  repeat' first | constructor | rfl

/- HOL4: Definition parse_aux_def:
  parse_aux [] xs s = xs ∧
  parse_aux (CLOSE::rest) xs s = parse_aux rest [] (xs::s) ∧
  parse_aux (OPEN::rest) xs s =
    (case s of
     | [] => parse_aux rest xs s
     | (y::ys) => parse_aux rest ((Expr xs)::y) ys) ∧
  parse_aux ((SYMBOL sy)::rest) xs s = parse_aux rest ((Atom sy)::xs) s -/
def parse_aux : List token → List sexp → List (List sexp) → List sexp
  | [], xs, _ => xs
  | .CLOSE :: rest, xs, s => parse_aux rest [] (xs :: s)
  | .OPEN :: rest, xs, s =>
    match s with
    | [] => parse_aux rest xs []
    | y :: ys => parse_aux rest (Expr xs :: y) ys
  | .SYMBOL sy :: rest, xs, s => parse_aux rest (Atom sy :: xs) s

/- HOL4: Definition parse_def:
  parse (input: string) : (mlstring, sexp) result =
    case lex input of
    | INL (msg, rest) => INL (msg, rest)
    | INR (rev_toks, rest) =>
        case parse_aux rev_toks [] [] of
        | [] => INL («parse: empty input», rest)
        | (v::_) => INR (v, rest) -/
def parse (input : List char) : (mlstring × List char) ⊕ (sexp × List char) :=
  match lex input with
  | .inl (msg, rest) => .inl (msg, rest)
  | .inr (rev_toks, rest) =>
    match parse_aux rev_toks [] [] with
    | [] => .inl (mlit "parse: empty input", rest)
    | v :: _ => .inr (v, rest)

/- HOL4: ∀input x rest. parse input = INR (x,rest) ⇒ LENGTH rest < LENGTH input -/
theorem parse_IMP_LENGTH_LESS : ∀ input x rest,
    parse input = .inr (x, rest) → LENGTH rest < LENGTH input := by
  intro input x rest h
  unfold parse at h
  split at h
  · contradiction
  next ts r e =>
    rcases lex_IMP_LENGTH_LESS _ _ _ e with h' | rfl
    · split at h <;> grind
    · simp [parse_aux] at h

/- HOL4: parse (#"\n" :: xs) = parse xs -/
theorem parse_space (xs : List char) : parse (chr '\n' :: xs) = parse xs := by
  unfold parse lex
  rw [lex_aux]
  simp only [if_pos (show isSpace (chr '\n') by unfold isSpace; decide)]

/- HOL4: parse " 1 2 3 " = INR (Atom «1»," 2 3 ") ∧
  parse "(1 2 3)" = INR (Expr [Atom «1»; Atom «2»; Atom «3»],"") ∧
  parse "(()) ()" = INR (Expr [Expr []]," ()") -/
theorem test_parse :
    parse (lit " 1 2 3 ") = .inr (Atom (mlit "1"), lit " 2 3 ") ∧
    parse (lit "(1 2 3)") = .inr (Expr [Atom (mlit "1"), Atom (mlit "2"), Atom (mlit "3")], lit "") ∧
    parse (lit "(()) ()") = .inr (Expr [Expr []], lit " ()") := by
  simp +decide [parse,parse_aux,lex,lex_aux,read_string,read_string_aux,read_symbol,isSpace,
    show lit " 1 2 3 " = [chr ' ',chr '1',chr ' ',chr '2',chr ' ',chr '3',chr ' '] from rfl,
    show lit "(1 2 3)" = [chr '(',chr '1',chr ' ',chr '2',chr ' ',chr '3',chr ')'] from rfl,
    show lit "(()) ()" = [chr '(',chr '(',chr ')',chr ')',chr ' ',chr '(',chr ')'] from rfl] <;> repeat' first | constructor | rfl

/- HOL4: Definition fromString_def:
  fromString (input: mlstring) : sexp option =
    case parse (explode input) of
    | INL _ => NONE
    | INR (se, _) => SOME se -/
def fromString (input : mlstring) : Option sexp :=
  match parse (explode input) with
  | .inl _ => none
  | .inr (se, _) => some se

/- HOL4: Datatype:
  str_tree = Str mlstring
           | Trees (str_tree list)
           | GrabLine str_tree -/
inductive str_tree where
  | Str : (mlstring) → str_tree
  | Trees : (List (str_tree)) → str_tree
  | GrabLine : (str_tree) → str_tree
instance : Nonempty (str_tree) := ⟨.Str Classical.ofNonempty⟩
export str_tree (Str Trees GrabLine)
/- HOL4: (∀a0 f f0 f1. str_tree_CASE (Str a0) f f0 f1 = f a0) ∧ (∀a0 f f0 f1. str_tree_CASE (Trees a0) f f0 f1 = f0 a0) ∧
  ∀a0 f f0 f1. str_tree_CASE (GrabLine a0) f f0 f1 = f1 a0 -/
def str_tree_CASE {ρ : Type} : str_tree → ((mlstring) → ρ) → ((List (str_tree)) → ρ) → ((str_tree) → ρ) → ρ
  | .Str a0, f, f0, f1 => f a0
  | .Trees a0, f, f0, f1 => f0 a0
  | .GrabLine a0, f, f0, f1 => f1 a0
/- HOL4: str_tree_CONS (no saved equation relates it to the public constructors) -/
private structure str_treeLayer where
  pack : ((mlstring)) ⊕ ((List (str_tree))) ⊕ ((str_tree)) → str_tree
private def str_treeLayer.pick : str_treeLayer := Classical.choice ⟨⟨fun _ => Classical.ofNonempty⟩⟩
def str_tree_CONS : ((mlstring)) ⊕ ((List (str_tree))) ⊕ ((str_tree)) → str_tree := str_treeLayer.pick.pack

mutual
/- HOL4: (∀a0. str_tree_size (Str a0) = 1 + mlstring_size a0) ∧
  (∀a0. str_tree_size (Trees a0) = 1 + list_size str_tree_size a0) ∧
  ∀a0. str_tree_size (GrabLine a0) = 1 + str_tree_size a0 -/
def str_tree_size : str_tree → Nat
  | .Str a0 => 1 + mlstring_size a0
  | .Trees a0 => 1 + Aux.str_tree_list_size a0
  | .GrabLine a0 => 1 + str_tree_size a0
/- HOL4: list_size str_tree_size (the instance used above) -/
def Aux.str_tree_list_size : List str_tree → Nat
  | [] => 0
  | x :: xs => 1 + (str_tree_size x + Aux.str_tree_list_size xs)
end

/- HOL4: Datatype:
  pretty = Parenthesis pretty
         | String mlstring
         | Append pretty bool pretty
         | Size num pretty -/
inductive pretty where
  | Parenthesis : (pretty) → pretty
  | String : (mlstring) → pretty
  | Append : (pretty) → (Prop) → (pretty) → pretty
  | Size : (Nat) → (pretty) → pretty
instance : Nonempty (pretty) := ⟨.String Classical.ofNonempty⟩
/- HOL4: (∀a0 f f0 f1 f2. pretty_CASE (Parenthesis a0) f f0 f1 f2 = f a0) ∧
  (∀a0 f f0 f1 f2. pretty_CASE (String a0) f f0 f1 f2 = f0 a0) ∧
  (∀a0 a1 a2 f f0 f1 f2. pretty_CASE (Append a0 a1 a2) f f0 f1 f2 = f1 a0 a1 a2) ∧
  ∀a0 a1 f f0 f1 f2. pretty_CASE (Size a0 a1) f f0 f1 f2 = f2 a0 a1 -/
def pretty_CASE {ρ : Type} : pretty → ((pretty) → ρ) → ((mlstring) → ρ) → ((pretty) → (Prop) → (pretty) → ρ) → ((Nat) → (pretty) → ρ) → ρ
  | .Parenthesis a0, f, f0, f1, f2 => f a0
  | .String a0, f, f0, f1, f2 => f0 a0
  | .Append a0 a1 a2, f, f0, f1, f2 => f1 a0 a1 a2
  | .Size a0 a1, f, f0, f1, f2 => f2 a0 a1
/- HOL4: (∀a0. pretty_size (Parenthesis a0) = 1 + pretty_size a0) ∧ (∀a0. pretty_size (String a0) = 1 + mlstring_size a0) ∧
  (∀a0 a1 a2. pretty_size (Append a0 a1 a2) = 1 + pretty_size a0 + bool_size a1 + pretty_size a2) ∧
  ∀a0 a1. pretty_size (Size a0 a1) = 1 + a0 + pretty_size a1 -/
def pretty_size  : pretty → Nat
  | .Parenthesis a0 => 1 + (pretty_size a0)
  | .String a0 => 1 + (mlstring_size a0)
  | .Append a0 a1 a2 => ((1 + (pretty_size a0)) + (bool_size a1)) + (pretty_size a2)
  | .Size a0 a1 => (1 + a0) + (pretty_size a1)
/- HOL4: pretty_CONS (no saved equation relates it to the public constructors) -/
private structure prettyLayer where
  pack : ((pretty)) ⊕ ((mlstring)) ⊕ ((pretty) × (Prop) × (pretty)) ⊕ ((Nat) × (pretty)) → pretty
private def prettyLayer.pick : prettyLayer := Classical.choice ⟨⟨fun _ => Classical.ofNonempty⟩⟩
def pretty_CONS : ((pretty)) ⊕ ((mlstring)) ⊕ ((pretty) × (Prop) × (pretty)) ⊕ ((Nat) × (pretty)) → pretty := prettyLayer.pick.pack

/- HOL4: Definition newlines_def:
  newlines [] = String «» ∧
  newlines [x] = x ∧
  newlines (x::xs) = Append x T (newlines xs) -/
def newlines : List pretty → pretty
  | [] => .String (mlit "")
  | [x] => x
  | x :: v2 :: v3 => .Append x True (newlines (v2 :: v3))

mutual
/- HOL4: ∀v. v2pretty v =
       case v of
         Str s => String s
       | Trees l => Parenthesis (newlines (vs2pretty l))
       | GrabLine w => Size 100000 (v2pretty w) -/
def v2pretty : str_tree → pretty
  | .Str s => .String s
  | .GrabLine w => .Size 100000 (v2pretty w)
  | .Trees l => .Parenthesis (newlines (vs2pretty l))
/- HOL4: ∀vs. vs2pretty vs = case vs of [] => [] | v::vs' => v2pretty v::vs2pretty vs' -/
def vs2pretty : List str_tree → List pretty
  | [] => []
  | v :: vs => v2pretty v :: vs2pretty vs
end

/- HOL4: Definition get_size_def:
  get_size (Size n x) = n ∧
  get_size (Append x _ y) = get_size x + get_size y + 1 ∧
  get_size (Parenthesis x) = get_size x + 2 ∧
  get_size _ = 0 -/
def get_size : pretty → Nat
  | .Size n _ => n
  | .Append x _ y => get_size x + get_size y + 1
  | .Parenthesis x => get_size x + 2
  | .String _ => 0

/- HOL4: Definition get_next_size_def:
  get_next_size (Size n x) = n ∧
  get_next_size (Append x _ y) = get_next_size x ∧
  get_next_size (Parenthesis x) = get_next_size x + 2 ∧
  get_next_size _ = 0 -/
def get_next_size : pretty → Nat
  | .Size n _ => n
  | .Append x _ _ => get_next_size x
  | .Parenthesis x => get_next_size x + 2
  | .String _ => 0

/- HOL4: (∀s. annotate (String s) = Size (strlen s) (String s)) ∧
  (∀b. annotate (Parenthesis b) = (let b = annotate b in Size (get_size b + 2) (Parenthesis b))) ∧
  (∀b1 n b2. annotate (Append b1 n b2) = (let b1 = annotate b1; b2 = annotate b2 in Append b1 n b2)) ∧
  ∀n b. annotate (Size n b) = Size n (annotate b) -/
def annotate : pretty → pretty
  | .String s => .Size (strlen s) (.String s)
  | .Parenthesis b => let b := annotate b; .Size (get_size b + 2) (.Parenthesis b)
  | .Append b1 n b2 => let b1 := annotate b1; let b2 := annotate b2; .Append b1 n b2
  | .Size n b => .Size n (annotate b)

/- HOL4: Definition remove_all_def:
  remove_all (Parenthesis v) = Parenthesis (remove_all v) ∧
  remove_all (String v1) = String v1 ∧
  remove_all (Append v2 _ v3) = Append (remove_all v2) F (remove_all v3) ∧
  remove_all (Size v4 v5) = remove_all v5 -/
def remove_all : pretty → pretty
  | .Parenthesis v => .Parenthesis (remove_all v)
  | .String v1 => .String v1
  | .Append v2 _ v3 => .Append (remove_all v2) False (remove_all v3)
  | .Size _ v5 => remove_all v5

/- HOL4: (∀i k n b. smart_remove i k (Size n b) = if k + n < 70 then remove_all b else smart_remove i k b) ∧
  (∀i k v. smart_remove i k (Parenthesis v) = Parenthesis (smart_remove (i + 1) (k + 1) v)) ∧
  (∀i k v1. smart_remove i k (String v1) = String v1) ∧
  ∀i k v2 b v3.
    smart_remove i k (Append v2 b v3) =
    (let
       n2 = get_size v2;
       n3 = get_next_size v3
     in
       if (k + n2) + n3 < 50 then Append (smart_remove i k v2) F (smart_remove i (k + n2) v3)
       else Append (smart_remove i k v2) T (smart_remove i i v3)) -/
def smart_remove : Nat → Nat → pretty → pretty
  | i, k, .Size n b => if k + n < 70 then remove_all b else smart_remove i k b
  | i, k, .Parenthesis v => .Parenthesis (smart_remove (i + 1) (k + 1) v)
  | _, _, .String v1 => .String v1
  | i, k, .Append v2 _ v3 =>
    let n2 := get_size v2
    let n3 := get_next_size v3
    if k + n2 + n3 < 50 then .Append (smart_remove i k v2) False (smart_remove i (k + n2) v3)
    else .Append (smart_remove i k v2) True (smart_remove i i v3)

/- HOL4: (∀indent n p s. flatten indent (Size n p) s = flatten indent p s) ∧
  (∀indent p s. flatten indent (Parenthesis p) s = «(»::flatten (concat [indent; «   »]) p («)»::s)) ∧
  (∀indent t s. flatten indent (String t) s = t::s) ∧
  ∀indent p1 b p2 s.
    flatten indent (Append p1 b p2) s = flatten indent p1 ((if b then indent else « »)::flatten indent p2 s) -/
def flatten : mlstring → pretty → List mlstring → List mlstring
  | indent, .Size _ p, s => flatten indent p s
  | indent, .Parenthesis p, s => mlit "(" :: flatten (concat [indent, mlit "   "]) p (mlit ")" :: s)
  | _, .String t, s => t :: s
  | indent, .Append p1 b p2, s => flatten indent p1 ((if b then indent else mlit " ") :: flatten indent p2 s)

/- HOL4: Definition str_tree_to_strs_def:
  str_tree_to_strs end v = flatten «\n» (smart_remove 0 0 (annotate (v2pretty v))) [end] -/
def str_tree_to_strs (e : mlstring) (v : str_tree) : List mlstring :=
  flatten (mlit "\n") (smart_remove 0 0 (annotate (v2pretty v))) [e]

/- HOL4: concat (str_tree_to_strs «»
                           (Trees [Str «hello»;
                                   Str «there»])) =
  «(hello there)» -/
theorem test1_str_tree_to_strs :
    concat (str_tree_to_strs (mlit "") (Trees [Str (mlit "hello"), Str (mlit "there")])) =
    mlit "(hello there)" := by
  simp [str_tree_to_strs, v2pretty, vs2pretty, newlines, annotate, smart_remove, flatten, remove_all, get_size, get_next_size]
  repeat' first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [flatten, if_true, if_false] | rfl

/- HOL4: concat (str_tree_to_strs «»
                           (Trees [Str «test»;
                                   GrabLine (Str «hi»);
                                   GrabLine (Str «there»)])) =
  «(test\n   hi\n   there)» -/
theorem test2_str_tree_to_strs :
    concat (str_tree_to_strs (mlit "")
      (Trees [Str (mlit "test"), GrabLine (Str (mlit "hi")), GrabLine (Str (mlit "there"))])) =
    mlit "(test\n   hi\n   there)" := by
  simp [str_tree_to_strs, v2pretty, vs2pretty, newlines, annotate, smart_remove, flatten, remove_all, get_size, get_next_size]
  repeat' first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [flatten, if_true, if_false] | rfl

/- HOL4: Definition is_safe_char_def:
  is_safe_char c ⇔ ~MEM c "()\"\000" ∧ ¬isSpace c -/
def is_safe_char (c : char) : Prop := ¬ MEM c [chr '(', chr ')', chr '"', CHR 0] ∧ ¬ isSpace c

/- HOL4: Definition str_every_def:
  str_every p n s =
    if n = 0 then T else
      p (strsub s (n-1)) ∧ str_every p (n-1:num) s -/
def str_every (p : char → Prop) : Nat → mlstring → Prop
  | 0, _ => True
  | n + 1, s => p (strsub s n) ∧ str_every p n s

/- HOL4: Definition make_str_safe_def:
  make_str_safe s =
    if s = «» then strlit "\"\"" else
    if str_every is_safe_char (strlen s) s then s else escape_str s -/
def make_str_safe (s : mlstring) : mlstring :=
  if s = mlit "" then mlit "\"\""
  else if str_every is_safe_char (strlen s) s then s else escape_str s

mutual
/- HOL4: (∀s. sexp2tree (Atom s) = Str (make_str_safe s)) ∧ (∀l. sexp2tree (Expr l) = Trees (sexp2trees l)) -/
def sexp2tree : sexp → str_tree
  | .Atom s => Str (make_str_safe s)
  | .Expr l => Trees (sexp2trees l)
/- HOL4: sexp2trees [] = [] ∧ ∀vs v. sexp2trees (v::vs) = sexp2tree v::sexp2trees vs -/
def sexp2trees : List sexp → List str_tree
  | [] => []
  | v :: vs => sexp2tree v :: sexp2trees vs
end

mutual
/- HOL4: (∀s. sexp_to_app_list (Atom s) = List [make_str_safe s]) ∧
  (∀l. sexp_to_app_list (Expr l) = Append (List [«(»]) (Append (sexps_to_app_list l) (List [«)»]))) -/
def sexp_to_app_list : sexp → app_list mlstring
  | .Atom s => .List [make_str_safe s]
  | .Expr l => .Append (.List [mlit "("]) (.Append (sexps_to_app_list l) (.List [mlit ")"]))
/- HOL4: sexps_to_app_list [] = List [] ∧
  ∀vs v.
    sexps_to_app_list (v::vs) =
    if NULL vs then sexp_to_app_list v else Append (sexp_to_app_list v) (Append (List [« »]) (sexps_to_app_list vs)) -/
def sexps_to_app_list : List sexp → app_list mlstring
  | [] => .List []
  | v :: vs =>
    if NULL vs then sexp_to_app_list v
    else .Append (sexp_to_app_list v) (.Append (.List [mlit " "]) (sexps_to_app_list vs))
end

/- HOL4: Definition sexp_to_string_def:
  sexp_to_string s = concat (append (sexp_to_app_list s)) -/
def sexp_to_string (s : sexp) : mlstring := concat (append (sexp_to_app_list s))

/- HOL4: Definition sexp_to_pretty_string_def:
  sexp_to_pretty_string s = concat (str_tree_to_strs «\n» (sexp2tree s)) -/
def sexp_to_pretty_string (s : sexp) : mlstring := concat (str_tree_to_strs (mlit "\n") (sexp2tree s))

mutual
/- HOL4: Definition to_tokens_def:
  to_tokens (Atom a)  = [SYMBOL a] ∧
  to_tokens (Expr xs) = [OPEN] ++ FLAT (MAP (λx. to_tokens x) xs) ++ [CLOSE] -/
def to_tokens : sexp → List token
  | .Atom a => [SYMBOL a]
  | .Expr xs => [OPEN] ++ Aux.to_tokens_flat xs ++ [CLOSE]
/- HOL4: FLAT (MAP (λx. to_tokens x) xs) (the instance used above) -/
def Aux.to_tokens_flat : List sexp → List token
  | [] => []
  | x :: xs => to_tokens x ++ Aux.to_tokens_flat xs
end

/- HOL4: ∀x xs s rest.
    parse_aux (REVERSE (to_tokens x) ++ rest) xs s =
    parse_aux rest (x::xs) s -/
theorem parse_aux_to_tokens_lemma : ∀ x xs s rest,
    parse_aux (REVERSE (to_tokens x) ++ rest) xs s = parse_aux rest (x :: xs) s := by
  intro x
  induction x using sexp.rec (motive_2 := fun l => ∀ xs s rest,
      parse_aux (REVERSE (Aux.to_tokens_flat l) ++ rest) xs s = parse_aux rest (l ++ xs) s) with
  | Atom => intros; rfl
  | Expr l ih =>
    intros
    simp [to_tokens, REVERSE, parse_aux, ih]
  | nil => intros; rfl
  | cons a l ia il =>
    intros
    simp [Aux.to_tokens_flat, REVERSE, ia, il]

/- HOL4: parse_aux (REVERSE (to_tokens x)) [] [] = [x] -/
theorem parse_aux_to_tokens_thm (x : sexp) : parse_aux (REVERSE (to_tokens x)) [] [] = [x] := by
  simpa [parse_aux] using parse_aux_to_tokens_lemma x [] [] []

/- HOL4: ∀P i m. str_every P i m ∧ i ≤ strlen m ⇒ ∀k. k < i ⇒ P $ EL k (explode m) -/
theorem str_every_thm : ∀ (P : char → Prop) (i : Nat) (m : mlstring),
    str_every P i m ∧ i ≤ strlen m → ∀ k, k < i → P (EL k (explode m)) := by
  intro P i m
  induction i with
  | zero => simp
  | succ i ih =>
    rintro ⟨⟨h,h'⟩,hi⟩ k hk
    by_cases e : k = i
    · subst k; cases m; rw [explode_implode]; exact h
    exact ih ⟨h', by omega⟩ _ (by omega)

/- HOL4: ∀t s acc.
    EVERY is_safe_char t ∧ (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ⇒
    read_symbol (t ++ s) acc = (implode (REVERSE acc ++ t), s) -/
theorem read_symbol_thm : ∀ t s acc : List char,
    EVERY is_safe_char t ∧ (s ≠ lit "" → isSpace (HD s) ∨ HD s = chr ')') →
    read_symbol (t ++ s) acc = (implode (REVERSE acc ++ t), s) := by
  intro t s
  induction t with
  | nil =>
    intro acc h
    cases s with
    | nil => simp [read_symbol]
    | cons c cs =>
      have e : isSpace c ∨ c = chr ')' := h.2 (by change c :: cs ≠ []; simp)
      simp [read_symbol, e.symm]
  | cons c t ih =>
    rintro acc ⟨⟨hc,ht⟩,hs⟩
    have hn : ¬(c = chr ')' ∨ isSpace c) := by simp [is_safe_char, MEM] at hc; grind
    simp only [List.cons_append, read_symbol, if_neg hn, ih _ ⟨ht,hs⟩]
    simp [REVERSE]

/- HOL4: ∀xs s acc.
    read_string_aux (STRCAT (STRCAT (CONCAT (MAP char_escaped xs)) "\"") s) acc =
    INR (implode (REVERSE acc ++ xs), s) -/
theorem read_string_aux_thm : ∀ xs s acc : List char,
    read_string_aux (STRCAT (STRCAT (CONCAT (MAP char_escaped xs)) (lit "\"")) s) acc =
    .inr (implode (REVERSE acc ++ xs), s) := by
  intro xs s acc
  induction xs generalizing acc with
  | nil =>
    change read_string_aux (chr '"' :: s) acc = _
    rw [read_string_aux.eq_def]
    simp
  | cons a xs ih =>
    have step := ih (a::acc)
    simp only [STRCAT,CONCAT,FLAT,MAP,List.map_cons,List.flatten_cons,List.append_assoc,REVERSE,
      List.reverse_cons,List.singleton_append] at step ⊢
    by_cases t : a = chr '\t' <;> first | subst a | skip
    all_goals try by_cases n : a = chr '\n' <;> first | subst a | skip
    all_goals try by_cases b : a = chr '\\' <;> first | subst a | skip
    all_goals try by_cases q : a = chr '"' <;> first | subst a | skip
    all_goals simp +decide [char_escaped,char_escape_seq,mlit,explode_implode, show lit "\\t" = [chr '\\',chr 't'] from rfl,
      show lit "\\n" = [chr '\\',chr 'n'] from rfl, show lit "\\\\" = [chr '\\',chr '\\'] from rfl,
      show lit "\\\"" = [chr '\\',chr '"'] from rfl, *]
    all_goals rw [read_string_aux.eq_def]; try simp +decide [*]

/- HOL4: ∀m s ts depth.
    (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧
    (depth = 0 ⇒ ts = []) ⇒
    lex_aux depth (STRCAT (case make_str_safe m of strlit x => x) s) ts =
    if depth = 0 then INR (SYMBOL m::ts,s)
    else lex_aux depth s (SYMBOL m::ts) -/
theorem lex_aux_make_str_safe : ∀ (m : mlstring) (s : List char) (ts : List token) (depth : Nat),
    (s ≠ lit "" → isSpace (HD s) ∨ HD s = chr ')') ∧ (depth = 0 → ts = []) →
    lex_aux depth (STRCAT (match make_str_safe m with | .implode x => x) s) ts =
    if depth = 0 then .inr (SYMBOL m :: ts, s) else lex_aux depth s (SYMBOL m :: ts) := by
  rintro ⟨l⟩ s ts d ⟨hs,ht⟩
  have quoted : lex_aux d (chr '"' :: (STRCAT (STRCAT (CONCAT (MAP char_escaped l)) (lit "\"")) s)) ts =
      if d = 0 then .inr (SYMBOL (implode l)::ts,s) else lex_aux d s (SYMBOL (implode l)::ts) := by
    have g := read_string_aux_thm l s []
    simp only [REVERSE,List.reverse_nil,List.nil_append] at g
    rw [lex_aux]
    simp +decide [isSpace,read_string,g]
    split <;> simp_all
  cases l with
  | nil =>
    simp [make_str_safe,mlit]
    exact quoted
  | cons c l =>
    unfold make_str_safe
    rw [if_neg (by change implode (c::l) ≠ implode []; simp)]
    by_cases safe : str_every is_safe_char (strlen (implode (c::l))) (implode (c::l))
    · rw [if_pos safe]
      have el := str_every_thm _ _ _ ⟨safe,Nat.le_refl _⟩
      rw [explode_implode] at el
      have all : ∀ t : List char, (∀ k, k < t.length → is_safe_char (EL k t)) → EVERY is_safe_char t := by
        intro t
        induction t with
        | nil => exact fun _ => trivial
        | cons a t ih =>
          intro h
          exact ⟨h 0 (by simp),ih fun k hk => h (k+1) (by simpa)⟩
      obtain ⟨hc,hl⟩ := all (c::l) el
      have g := read_symbol_thm l s [c] ⟨hl,hs⟩
      simp [REVERSE] at g
      simp [is_safe_char,MEM] at hc
      simp only [STRCAT,List.cons_append]
      rw [lex_aux]
      simp [hc.1.1,hc.1.2.1,hc.1.2.2.1,hc.2,g]
      split <;> simp_all
    · rw [if_neg safe]
      simp only [escape_str,explode_implode,STRCAT,List.append_assoc]
      simpa only [STRCAT,CONCAT,List.append_assoc] using quoted

/- HOL4: ∀x indent s. flatten indent x s = flatten indent x [] ++ s -/
theorem flatten_acc : ∀ x indent s, flatten indent x s = flatten indent x [] ++ s := by
  intro x
  induction x with
  | String => intros; rfl
  | Size _ _ ih => exact ih
  | Parenthesis p ih => intro i s; simp only [flatten, List.cons_append]; rw [ih _ (_ :: s), ih _ [_]]; simp
  | Append p b q ip iq =>
    intro i s
    simp only [flatten]
    rw [ip, ip i (_ :: flatten i q []), iq i s]
    simp

/- HOL4: ∀t rest ts depth.
    EVERY isSpace t ⇒
    lex_aux depth (t ++ rest) ts = lex_aux depth rest ts -/
theorem lex_aux_spaces : ∀ t rest ts depth,
    EVERY isSpace t → lex_aux depth (t ++ rest) ts = lex_aux depth rest ts := by
  intro t rest ts depth
  induction t with
  | nil => simp
  | cons c t ih =>
    rintro ⟨hc,ht⟩
    rw [List.cons_append, lex_aux, if_pos hc, ih ht]

end mlsexp

namespace Aux.M7PartD
open mlsexp HOL mlstring misc

theorem bothInd (P : sexp → Prop) (Q : List sexp → Prop)
    (a : ∀ s, P (Atom s)) (e : ∀ l, Q l → P (Expr l)) (z : Q [])
    (c : ∀ x l, P x → Q l → Q (x :: l)) : (∀ x, P x) ∧ (∀ l, Q l) := by
  have h : ∀ x, P x := sexp.rec (motive_2 := Q) a e z c
  refine ⟨h, ?_⟩
  intro l
  induction l with
  | nil => exact z
  | cons x l ih => exact c x l (h x) ih

def Reads (x : sexp) (w : List mlstring) : Prop :=
  ∀ s ts d, (s ≠ lit "" → isSpace (HD s) ∨ HD s = chr ')') ∧ (d = 0 → ts = []) →
    lex_aux d (explode (concat w) ++ s) ts =
      if d = 0 then .inr (REVERSE (to_tokens x) ++ ts, s)
      else lex_aux d s (REVERSE (to_tokens x) ++ ts)

def ReadsList (l : List sexp) (w : List mlstring) : Prop :=
  ∀ s ts d, (s ≠ lit "" → isSpace (HD s) ∨ HD s = chr ')') ∧ d ≠ 0 →
    lex_aux d (explode (concat w) ++ s) ts =
      lex_aux d s (REVERSE (FLAT (MAP to_tokens l)) ++ ts)

def Gap (i : mlstring) := i ≠ mlit "" ∧ EVERY isSpace (explode i)

theorem spaceGap : Gap (mlit " ") := by
  refine ⟨by simp +decide [mlit], ?_⟩
  rw [mlit, explode_implode]
  exact ⟨by unfold isSpace; decide, trivial⟩

theorem readsAtom (s) : Reads (Atom s) [make_str_safe s] := by
  intro r t d h
  rw [concat_sing]
  have g := lex_aux_make_str_safe s r t d h
  cases he : make_str_safe s with
  | implode l =>
    rw [he] at g
    rw [explode_implode]
    exact g

theorem readsNil : ReadsList [] [] := by
  intro s t d _
  rw [concat_nil, explode_implode]
  rfl

theorem readsSingle {x w} (h : Reads x w) : ReadsList [x] w := by
  rintro s t d ⟨hs, hd⟩
  simpa only [if_neg hd, MAP, FLAT, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil] using h s t d ⟨hs, fun e => (hd e).elim⟩

theorem readsCons {x l a b i} (ha : Reads x a) (hb : ReadsList l b) (hi : Gap i) :
    ReadsList (x :: l) (a ++ i :: b) := by
  rintro s t d ⟨hs, hd⟩
  have lead : isSpace (HD (explode i ++ (explode (concat b) ++ s))) := by
    obtain ⟨hn,hg⟩ := hi
    cases i with
    | implode cs =>
      rw [explode_implode] at hg ⊢
      cases cs with
      | nil => exact (hn rfl).elim
      | cons c cs => exact hg.1
  rw [concat_append, explode_strcat, concat_cons, explode_strcat, List.append_assoc,
    List.append_assoc, ha _ t d ⟨fun _ => Or.inl lead, fun e => (hd e).elim⟩, if_neg hd,
    lex_aux_spaces _ _ _ _ hi.2, hb _ _ _ ⟨hs,hd⟩]
  simp [REVERSE, FLAT, MAP]

theorem readsExpr {l w} (h : ReadsList l w) : Reads (Expr l) (mlit "(" :: (w ++ [mlit ")"])) := by
  intro s t d _
  have tok : mlsexp.Aux.to_tokens_flat l = FLAT (MAP to_tokens l) := by
    clear h
    induction l <;> simp [mlsexp.Aux.to_tokens_flat, FLAT, MAP, *]
  rw [concat_cons, explode_strcat, concat_append, explode_strcat, concat_sing,
    mlit, explode_implode, mlit, explode_implode (lit ")"), List.append_assoc, List.append_assoc]
  change lex_aux d (chr '(' :: (explode (concat w) ++ chr ')' :: s)) t = _
  rw [lex_aux, if_neg (by unfold isSpace; decide), if_pos rfl,
    h _ _ _ ⟨fun _ => Or.inr rfl, Nat.succ_ne_zero _⟩, lex_aux]
  simp +decide [isSpace, to_tokens, tok, REVERSE]

theorem compactReads :
    (∀ x, Reads x (append (sexp_to_app_list x))) ∧
    (∀ l, ReadsList l (append (sexps_to_app_list l))) := by
  apply bothInd
  · exact readsAtom
  · intro l ih
    rw [sexp_to_app_list, Aux.PD_concat_append_Append, Aux.PD_concat_append_Append]
    exact readsExpr ih
  · exact readsNil
  · intro x l hx hl
    rw [sexps_to_app_list]
    cases l with
    | nil => rw [if_pos (by simp [NULL])]; exact readsSingle hx
    | cons y ys =>
      rw [if_neg (by simp [NULL]), Aux.PD_concat_append_Append, Aux.PD_concat_append_Append]
      exact readsCons hx hl spaceGap

theorem moreGap {i} (hi : Gap i) : Gap (concat [i, mlit "   "]) := by
  have h : explode (concat [i, mlit "   "]) = explode i ++ [chr ' ',chr ' ',chr ' '] := by
    rw [concat_cons, concat_sing, explode_strcat, mlit, explode_implode]
    rfl
  constructor
  · intro e
    rw [e, mlit, explode_implode] at h
    have := congrArg List.length h
    simp [show lit "" = [] from rfl] at this
  · rw [h]
    have g := hi.2
    generalize explode i = l at g ⊢
    induction l with
    | nil =>
      have sp : isSpace (chr ' ') := by unfold isSpace; decide
      exact ⟨sp,sp,sp,trivial⟩
    | cons a l ih => exact ⟨g.1, ih g.2⟩

def Layout (P : List mlstring → Prop) (p : pretty) :=
  ∀ i, Gap i → ∀ m n, P (flatten i (smart_remove m n (annotate p)) []) ∧
    P (flatten i (remove_all (annotate p)) [])

theorem layoutString {P : List mlstring → Prop} {s} (h : P [s]) :
    Layout P (.String s) := by
  intro i hi m n
  simp only [annotate, smart_remove, remove_all]
  split <;> exact ⟨h,h⟩

theorem layoutPar {l p} (h : Layout (ReadsList l) p) :
    Layout (Reads (Expr l)) (.Parenthesis p) := by
  intro i hi m n
  obtain ⟨a,b⟩ := h _ (moreGap hi) (m+1) (n+1)
  simp only [annotate, smart_remove, remove_all]
  split <;> simp only [flatten] <;> constructor <;>
    rw [flatten_acc _ _ [_]] <;> apply readsExpr <;> assumption

theorem layoutAppend {x l p q} (hx : Layout (Reads x) p) (hl : Layout (ReadsList l) q) :
    Layout (ReadsList (x :: l)) (.Append p True q) := by
  intro i hi m n
  obtain ⟨a,b⟩ := hx i hi m n
  obtain ⟨c,d⟩ := hl i hi m (n + get_size (annotate p))
  have e := (hl i hi m m).1
  simp only [annotate, smart_remove, remove_all]
  constructor
  · split <;> simp only [flatten, if_false, if_true] <;> rw [flatten_acc _ _ (_ :: _)]
    · exact readsCons a c spaceGap
    · exact readsCons a e hi
  · simp only [flatten, if_false]
    rw [flatten_acc _ _ (_ :: _)]
    exact readsCons b d spaceGap

theorem prettyReads :
    (∀ x, Layout (Reads x) (v2pretty (sexp2tree x))) ∧
    (∀ l, Layout (ReadsList l) (newlines (vs2pretty (sexp2trees l)))) := by
  apply bothInd
  · intro s
    exact layoutString (readsAtom s)
  · intro l ih
    exact layoutPar ih
  · apply layoutString
    intro s t d _
    rw [concat_sing, mlit, explode_implode]
    rfl
  · intro x l hx hl
    cases l with
    | nil =>
      intro i hi m n
      obtain ⟨a,b⟩ := hx i hi m n
      exact ⟨readsSingle a, readsSingle b⟩
    | cons => exact layoutAppend hx hl

end Aux.M7PartD

namespace mlsexp
open HOL mlstring misc

/- HOL4: (∀x s ts depth m n indent.
     (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧
     (depth = 0 ⇒ ts = []) ∧
     indent ≠ «» ∧ EVERY isSpace (explode indent) ⇒
     lex_aux depth
             (STRCAT
              (explode
               (concat
                (flatten indent
                         (smart_remove m n (annotate (v2pretty (sexp2tree x))))
                         []))) s) ts =
     (if depth = 0 then INR (REVERSE (to_tokens x) ++ ts,s)
      else lex_aux depth s (REVERSE (to_tokens x) ++ ts)) ∧
     lex_aux depth
             (STRCAT
              (explode
               (concat
                (flatten indent
                         (remove_all (annotate (v2pretty (sexp2tree x))))
                         []))) s) ts =
     (if depth = 0 then INR (REVERSE (to_tokens x) ++ ts,s)
      else lex_aux depth s (REVERSE (to_tokens x) ++ ts))) ∧
  (∀xs s ts depth indent m n.
     (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧ depth ≠ 0 ∧
     indent ≠ «» ∧ EVERY isSpace (explode indent) ⇒
     lex_aux depth
             (STRCAT
              (explode
               (concat
                (flatten indent
                  (smart_remove m n (annotate (newlines (vs2pretty (sexp2trees xs)))))
                  []))) s) ts =
     (lex_aux depth s (REVERSE (FLAT (MAP to_tokens xs)) ++ ts)) ∧
     lex_aux depth
             (STRCAT
              (explode
               (concat
                (flatten indent
                  (remove_all (annotate (newlines (vs2pretty (sexp2trees xs)))))
                  []))) s) ts =
     (lex_aux depth s (REVERSE (FLAT (MAP to_tokens xs)) ++ ts))) -/
theorem lex_aux_sexp2tree :
    (∀ (x : sexp) (s : List char) (ts : List token) (depth m n : Nat) (indent : mlstring),
      (s ≠ lit "" → isSpace (HD s) ∨ HD s = chr ')') ∧
      (depth = 0 → ts = []) ∧
      indent ≠ mlit "" ∧ EVERY isSpace (explode indent) →
      lex_aux depth
        (STRCAT (explode (concat (flatten indent
          (smart_remove m n (annotate (v2pretty (sexp2tree x)))) []))) s) ts =
      (if depth = 0 then .inr (REVERSE (to_tokens x) ++ ts, s)
       else lex_aux depth s (REVERSE (to_tokens x) ++ ts)) ∧
      lex_aux depth
        (STRCAT (explode (concat (flatten indent
          (remove_all (annotate (v2pretty (sexp2tree x)))) []))) s) ts =
      (if depth = 0 then .inr (REVERSE (to_tokens x) ++ ts, s)
       else lex_aux depth s (REVERSE (to_tokens x) ++ ts))) ∧
    (∀ (xs : List sexp) (s : List char) (ts : List token) (depth : Nat) (indent : mlstring) (m n : Nat),
      (s ≠ lit "" → isSpace (HD s) ∨ HD s = chr ')') ∧ depth ≠ 0 ∧
      indent ≠ mlit "" ∧ EVERY isSpace (explode indent) →
      lex_aux depth
        (STRCAT (explode (concat (flatten indent
          (smart_remove m n (annotate (newlines (vs2pretty (sexp2trees xs))))) []))) s) ts =
      lex_aux depth s (REVERSE (FLAT (MAP to_tokens xs)) ++ ts) ∧
      lex_aux depth
        (STRCAT (explode (concat (flatten indent
          (remove_all (annotate (newlines (vs2pretty (sexp2trees xs))))) []))) s) ts =
      lex_aux depth s (REVERSE (FLAT (MAP to_tokens xs)) ++ ts)) := by
  constructor
  · rintro x s t d m n i ⟨hs,ht,hi⟩
    obtain ⟨a,b⟩ := Aux.M7PartD.prettyReads.1 x i hi m n
    exact ⟨a s t d ⟨hs,ht⟩, b s t d ⟨hs,ht⟩⟩
  · rintro l s t d i m n ⟨hs,hd,hi⟩
    obtain ⟨a,b⟩ := Aux.M7PartD.prettyReads.2 l i hi m n
    exact ⟨a s t d ⟨hs,hd⟩, b s t d ⟨hs,hd⟩⟩

/- HOL4: (∀x s ts depth.
     (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧
     (depth = 0 ⇒ ts = []) ⇒
     lex_aux depth (explode (concat (append (sexp_to_app_list x))) ++ s) ts =
     if depth = 0 then
       INR (REVERSE (to_tokens x) ++ ts, s)
     else
       lex_aux depth s (REVERSE (to_tokens x) ++ ts)) ∧
  (∀xs s ts depth.
     (s ≠ "" ⇒ isSpace (HD s) ∨ HD s = #")") ∧ depth ≠ 0 ⇒
     lex_aux depth (explode (concat (append (sexps_to_app_list xs))) ++ s) ts =
     lex_aux depth s (REVERSE (FLAT (MAP (λx. to_tokens x) xs)) ++ ts)) -/
theorem lex_aux_sexp_to_list :
    (∀ (x : sexp) (s : List char) (ts : List token) (depth : Nat),
      (s ≠ lit "" → isSpace (HD s) ∨ HD s = chr ')') ∧ (depth = 0 → ts = []) →
      lex_aux depth (explode (concat (append (sexp_to_app_list x))) ++ s) ts =
      if depth = 0 then .inr (REVERSE (to_tokens x) ++ ts, s)
      else lex_aux depth s (REVERSE (to_tokens x) ++ ts)) ∧
    (∀ (xs : List sexp) (s : List char) (ts : List token) (depth : Nat),
      (s ≠ lit "" → isSpace (HD s) ∨ HD s = chr ')') ∧ depth ≠ 0 →
      lex_aux depth (explode (concat (append (sexps_to_app_list xs))) ++ s) ts =
      lex_aux depth s (REVERSE (FLAT (MAP (fun x => to_tokens x) xs)) ++ ts)) := by
  exact Aux.M7PartD.compactReads

/- HOL4: ∀s x.
    (s ≠ "" ⇒ isSpace (HD s)) ⇒
    parse (explode (sexp_to_string x) ++ s) = INR (x, s) -/
theorem parse_sexp_to_string : ∀ (s : List char) (x : sexp),
    (s ≠ lit "" → isSpace (HD s)) →
    parse (explode (sexp_to_string x) ++ s) = .inr (x, s) := by
  intro s x h
  have e := lex_aux_sexp_to_list.1 x s [] 0 ⟨fun p => Or.inl (h p), fun _ => rfl⟩
  simp only [if_true, List.append_nil] at e
  simp [parse, lex, sexp_to_string, e, parse_aux_to_tokens_thm]

/- HOL4: ∀s x.
    parse (explode (sexp_to_pretty_string x) ++ s) = INR (x, "\n" ++ s) -/
theorem parse_sexp_to_pretty_string : ∀ (s : List char) (x : sexp),
    parse (explode (sexp_to_pretty_string x) ++ s) = .inr (x, lit "\n" ++ s) := by
  intro s x
  have ws : isSpace (chr '\n') := by unfold isSpace; decide
  have e := (lex_aux_sexp2tree.1 x (lit "\n" ++ s) [] 0 0 0 (mlit "\n")
    ⟨fun _ => Or.inl ws,fun _ => rfl,by simp +decide [mlit],
      by rw [mlit,explode_implode]; exact ⟨ws,trivial⟩⟩).1
  simp only [STRCAT,if_true,List.append_nil] at e
  unfold parse lex sexp_to_pretty_string str_tree_to_strs
  rw [flatten_acc,concat_append,concat_sing,explode_strcat,List.append_assoc,
    mlit,explode_implode]
  simp only [mlit,explode_implode] at e ⊢
  have proj : ∀ a : mlstring, explode a = (match a with | .implode l => l) := by
    intro a; cases a; rw [explode_implode]
  rw [proj] at e
  rw [e]
  simp only [parse_aux_to_tokens_thm]

/- HOL4: fromString (sexp_to_string x) = SOME x -/
theorem fromString_sexp_to_string (x : sexp) : fromString (sexp_to_string x) = some x := by
  have h := parse_sexp_to_string [] x (by simp [lit])
  simp [fromString, List.append_nil] at h ⊢
  rw [h]

/- HOL4: fromString (sexp_to_pretty_string x) = SOME x -/
theorem fromString_sexp_to_pretty_string (x : sexp) :
    fromString (sexp_to_pretty_string x) = some x := by
  have h := parse_sexp_to_pretty_string [] x
  simp [fromString] at h ⊢
  rw [h]

end mlsexp

