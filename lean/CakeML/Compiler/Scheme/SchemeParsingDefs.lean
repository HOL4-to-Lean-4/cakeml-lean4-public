import CakeML.Prelude.M23Library
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Scheme.SchemeValuesDefs
import CakeML.Compiler.Scheme.SchemeAstDefs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_parsing
open HOL
open mlstring (implode mlstring)
open scheme_ast (exp prim)
open scheme_values (head v)

/- HOL4: (∀f. mapM f [] = INR []) ∧ ∀f x xs. mapM f (x::xs) = do e <- f x; es <- mapM f xs; INR (e::es) od -/
def mapM {α β γ : Type} : (γ → α ⊕ β) → List γ → α ⊕ List β
  | f, [] => Sum.inr []
  | f, x :: xs =>
    match f x with
    | .inl l => Sum.inl l
    | .inr r =>
      (fun e =>
          match mapM f xs with
          | .inl l => Sum.inl l
          | .inr r => (fun es => Sum.inr (e :: es)) r)
        r

/- HOL4: (delimits_next "" ⇔ T) ∧ ∀c cs. delimits_next (STRING c cs) ⇔ MEM c " \t\n()#;" -/
def delimits_next : List char → Prop
  | [] => True
  | c :: cs => MEM c (lit " \t\n()#;")

/- HOL4: read_bool (STRING #"#" (STRING c cs)) =
  (if delimits_next cs then if MEM c "tT" then SOME (T,cs) else if MEM c "fF" then SOME (F,cs) else NONE else NONE) ∧
  read_bool "" = NONE ∧ read_bool "#" = NONE ∧
  read_bool (STRING v4 v1) =
  if v4 = #"#" then
    case v1 of
      "" => NONE
    | STRING c cs =>
      if delimits_next cs then if MEM c "tT" then SOME (T,cs) else if MEM c "fF" then SOME (F,cs) else NONE else NONE
  else NONE -/
def read_bool : List char → Option (Prop × List char)
  | [] => none
  | v4 :: v1 =>
    if v4 = CHR 35 then
      match v1 with
      | [] => none
      | c :: cs =>
        if delimits_next cs then
          if MEM c (lit "tT") then some (True, cs)
          else if MEM c (lit "fF") then some (False, cs) else none
        else none
    else none

/- HOL4: ∀l h f x acc c cs.
    read_num l h f x acc (STRING c cs) =
    if ORD l ≤ ORD c ∧ ORD c ≤ ORD h then
      (let newacc = f * acc + (ORD c − x) in if delimits_next cs then SOME (newacc,cs) else read_num l h f x newacc cs)
    else NONE -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque read_num_unspecified : char → char → Nat → Nat → Nat → List char → Option (Nat × List char)
def read_num : char → char → Nat → Nat → Nat → List char → Option (Nat × List char)
  | l, h, f, x, acc, c :: cs =>
    if ORD l ≤ ORD c ∧ ORD c ≤ ORD h then
      let newacc := f * acc + (ORD c - x);
      if delimits_next cs then some (newacc, cs) else read_num l h f x newacc cs
    else none
  | x1, x2, x3, x4, x5, x6 => read_num_unspecified x1 x2 x3 x4 x5 x6

/- HOL4: ∀c cs.
    read_word (STRING c cs) =
    if delimits_next cs then SOME (STRING c "",cs)
    else case read_word cs of NONE => NONE | SOME (ws,cs') => SOME (STRING c ws,cs') -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque read_word_unspecified : List char → Option (List char × List char)
def read_word : List char → Option (List char × List char)
  | c :: cs =>
    if delimits_next cs then some ([c], cs)
    else
      match read_word cs with
      | none => none
      | some v =>
        match v with
        | (ws, cs') => some (c :: ws, cs')
  | x1 => read_word_unspecified x1

/- HOL4: end_line "" = "" ∧ ∀c cs. end_line (STRING c cs) = if c = #"\n" then cs else end_line cs -/
def end_line : List char → List char
  | [] => []
  | c :: cs => if c = CHR 10 then cs else end_line cs

inductive token where
  | OPEN
  | CLOSE
  | DOT
  | NUM (_ : Nat)
  | QUOTE (_ : Nat)
  | PLUS
  | MINUS
  | TIMES
  | BOOL (_ : Prop)
  | WORD (_ : List char)
  deriving Inhabited

/- HOL4: (∀acc. lex "" acc = INR acc) ∧
  ∀cs c acc.
    lex (STRING c cs) acc =
    if MEM c " \t\n" then lex cs acc
    else if c = #";" then lex (end_line cs) acc
    else if c = #"." then lex cs (DOT::acc)
    else if c = #"(" then lex cs (OPEN::acc)
    else if c = #")" then lex cs (CLOSE::acc)
    else if c = #"+" then lex cs (PLUS::acc)
    else if c = #"-" then lex cs (MINUS::acc)
    else if c = #"*" then lex cs (TIMES::acc)
    else
      case read_bool (STRING c cs) of
        NONE =>
          (case read_num #"0" #"9" 10 (ORD #"0") 0 (STRING c cs) of
             NONE =>
               (case read_word (STRING c cs) of
                  NONE => INL (STRCAT "Failed to parse at character " (STRING c ""))
                | SOME (w,rest) => lex rest (WORD w::acc))
           | SOME (n,rest) => lex rest (NUM n::acc))
      | SOME (b,rest) => lex rest (BOOL b::acc) -/
theorem Aux.end_line_le (s : List char) : (end_line s).length ≤ s.length := by
  induction s with
  | nil => simp [end_line]
  | cons c cs ih => unfold end_line; split <;> simp <;> omega
theorem Aux.read_bool_lt {s : List char} {b : Prop} {r : List char} (h : read_bool s = some (b, r)) : r.length < s.length := by
  unfold read_bool at h; (repeat' split at h) <;> cases h <;> (try subst_vars) <;> simp <;> omega
theorem Aux.read_num_lt (l h : char) (f x : Nat) (cs : List char) : ∀ (acc : Nat) (c : char) (n : Nat) (r : List char), read_num l h f x acc (c :: cs) = some (n, r) → r.length < (c :: cs).length := by
  induction cs with
  | nil =>
    intro acc c n r e; unfold read_num at e; dsimp only at e
    (repeat' split at e) <;> first | (cases e; simp; done) | (cases e; done) | (exact absurd (show delimits_next [] by unfold delimits_next; trivial) (by assumption))
  | cons d ds ih =>
    intro acc c n r e; unfold read_num at e; dsimp only at e
    (repeat' split at e) <;> first | (cases e; simp; done) | (cases e; done) | (have := ih _ _ _ _ e; simp at this ⊢; omega)
theorem Aux.read_word_lt (cs : List char) : ∀ (c : char) (w r : List char), read_word (c :: cs) = some (w, r) → r.length < (c :: cs).length := by
  induction cs with
  | nil =>
    intro c w r e; unfold read_word at e
    rw [if_pos (show delimits_next [] by unfold delimits_next; trivial)] at e; cases e; simp
  | cons d ds ih =>
    intro c w r e; unfold read_word at e
    split at e
    · cases e; simp
    · split at e
      · cases e
      · rename_i v hv
        obtain ⟨ws, cs'⟩ := v
        cases e; have := ih _ _ _ hv; simp at this ⊢; omega
@[wf_preprocess] theorem Aux.om_bool {γ : Type} (x : Option (Prop × List char)) (a : γ) (g : Prop × List char → γ) :
    (match x with | none => a | some v => g v) = (match h : x with | none => a | some v => g v) := by cases x <;> rfl
@[wf_preprocess] theorem Aux.om_num {γ : Type} (x : Option (Nat × List char)) (a : γ) (g : Nat × List char → γ) :
    (match x with | none => a | some v => g v) = (match h : x with | none => a | some v => g v) := by cases x <;> rfl
@[wf_preprocess] theorem Aux.om_word {γ : Type} (x : Option (List char × List char)) (a : γ) (g : List char × List char → γ) :
    (match x with | none => a | some v => g v) = (match h : x with | none => a | some v => g v) := by cases x <;> rfl
@[wf_preprocess] theorem Aux.pm_bool {γ : Type} (v : Prop × List char) (f : Prop → List char → γ) : (match v with | (a, b) => f a b) = f v.1 v.2 := rfl
@[wf_preprocess] theorem Aux.pm_num {γ : Type} (v : Nat × List char) (f : Nat → List char → γ) : (match v with | (a, b) => f a b) = f v.1 v.2 := rfl
@[wf_preprocess] theorem Aux.pm_word {γ : Type} (v : List char × List char) (f : List char → List char → γ) : (match v with | (a, b) => f a b) = f v.1 v.2 := rfl
def lex : List char → List token → List char ⊕ List token
  | [], acc => Sum.inr acc
  | c :: cs, acc =>
    if MEM c (lit " \t\n") then lex cs acc
    else
      if c = CHR 59 then lex (end_line cs) acc
      else
        if c = CHR 46 then lex cs (token.DOT :: acc)
        else
          if c = CHR 40 then lex cs (token.OPEN :: acc)
          else
            if c = CHR 41 then lex cs (token.CLOSE :: acc)
            else
              if c = CHR 43 then lex cs (token.PLUS :: acc)
              else
                if c = CHR 45 then lex cs (token.MINUS :: acc)
                else
                  if c = CHR 42 then lex cs (token.TIMES :: acc)
                  else
                    match read_bool (c :: cs) with
                    | none =>
                      (match read_num (CHR 48) (CHR 57) 10 (ORD (CHR 48)) 0 (c :: cs) with
                      | none =>
                        (match read_word (c :: cs) with
                        | none => Sum.inl (APPEND (lit "Failed to parse at character ") [c])
                        | some v =>
                          match v with
                          | (w, rest) => lex rest (token.WORD w :: acc))
                      | some v1 =>
                        match v1 with
                        | (n, rest) => lex rest (token.NUM n :: acc))
                    | some v2 =>
                      match v2 with
                      | (b, rest) => lex rest (token.BOOL b :: acc)
  termination_by s _ => s.length
  decreasing_by
    all_goals
      first
        | exact Nat.lt_succ_self _
        | exact Nat.lt_succ_of_le (Aux.end_line_le _)
        | exact Aux.read_bool_lt (b := (Prod.fst _)) (by assumption)
        | exact Aux.read_bool_lt (by assumption)
        | exact Aux.read_num_lt _ _ _ _ _ _ _ _ _ (by assumption)
        | exact Aux.read_word_lt _ _ _ _ (by assumption)

/- HOL4: ∀input. lexer input = lex input [] -/
def lexer (input : List char) : List char ⊕ List token := lex input []

/- HOL4: (∀x. parse [] x [] = INR x) ∧ (∀x v7 v6. parse [] x (v6::v7) = INL "Too many close brackets") ∧
  (∀x s rest. parse (CLOSE::rest) x s = parse rest Nil (x::s)) ∧
  (∀x s rest. parse (OPEN::rest) x s = case s of [] => INL "Too many open brackets" | y::ys => parse rest (Pair x y) ys) ∧
  (∀x s rest n. parse (NUM n::rest) x s = parse rest (Pair (Num (&n)) x) s) ∧
  (∀x s rest b. parse (BOOL b::rest) x s = parse rest (Pair (Bool b) x) s) ∧
  (∀x w s rest. parse (WORD w::rest) x s = parse rest (Pair (Word w) x) s) ∧
  (∀x s rest. parse (PLUS::rest) x s = parse rest (Pair (Word "+") x) s) ∧
  (∀x s rest. parse (MINUS::rest) x s = parse rest (Pair (Word "-") x) s) ∧
  (∀x s rest. parse (TIMES::rest) x s = parse rest (Pair (Word "*") x) s) ∧
  ∀x s rest. parse (DOT::rest) x s = parse rest (head x) s -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque parse_unspecified : List token → v → List v → List char ⊕ v
def parse : List token → v → List v → List char ⊕ v
  | [], x, [] => Sum.inr x
  | [], x, v6 :: v7 => Sum.inl (lit "Too many close brackets")
  | token.CLOSE :: rest, x, s => parse rest v.Nil (x :: s)
  | token.OPEN :: rest, x, s =>
    match s with
    | [] => Sum.inl (lit "Too many open brackets")
    | y :: ys => parse rest (v.Pair x y) ys
  | token.NUM n :: rest, x, s => parse rest (v.Pair (v.Num (int_of_num n)) x) s
  | token.BOOL b :: rest, x, s => parse rest (v.Pair (v.Bool b) x) s
  | token.WORD w :: rest, x, s => parse rest (v.Pair (v.Word w) x) s
  | token.PLUS :: rest, x, s => parse rest (v.Pair (v.Word (lit "+")) x) s
  | token.MINUS :: rest, x, s => parse rest (v.Pair (v.Word (lit "-")) x) s
  | token.TIMES :: rest, x, s => parse rest (v.Pair (v.Word (lit "*")) x) s
  | token.DOT :: rest, x, s => parse rest (head x) s
  | x1, x2, x3 => parse_unspecified x1 x2 x3

/- HOL4: pair_to_list Nil = SOME [] ∧
  (∀y x. pair_to_list (Pair x y) = case pair_to_list y of NONE => NONE | SOME xs => SOME (x::xs)) ∧
  (∀v3. pair_to_list (Num v3) = NONE) ∧ (∀v4. pair_to_list (Bool v4) = NONE) ∧ ∀v5. pair_to_list (Word v5) = NONE -/
def pair_to_list : v → Option (List v)
  | v.Nil => some []
  | v.Pair x y =>
    match pair_to_list y with
    | none => none
    | some xs => some (x :: xs)
  | v.Num v3 => none
  | v.Bool v4 => none
  | v.Word v5 => none

/- HOL4: (∀ps. cons_formals ps Nil = INR (REVERSE ps,NONE)) ∧
  (∀w ps. cons_formals ps (Word w) = INR (REVERSE ps,SOME (implode w))) ∧
  (∀y x ps. cons_formals ps (Pair (Word x) y) = cons_formals (implode x::ps) y) ∧
  (∀v3 v13 v12 ps. cons_formals ps (Pair (Pair v12 v13) v3) = INL "Invalid lambda formals") ∧
  (∀v3 v14 ps. cons_formals ps (Pair (Num v14) v3) = INL "Invalid lambda formals") ∧
  (∀v3 v15 ps. cons_formals ps (Pair (Bool v15) v3) = INL "Invalid lambda formals") ∧
  (∀v3 ps. cons_formals ps (Pair Nil v3) = INL "Invalid lambda formals") ∧
  (∀v4 ps. cons_formals ps (Num v4) = INL "Invalid lambda formals") ∧
  ∀v5 ps. cons_formals ps (Bool v5) = INL "Invalid lambda formals" -/
def cons_formals : List mlstring → v → List char ⊕ List mlstring × Option mlstring
  | ps, v.Nil => Sum.inr (REVERSE ps, none)
  | ps, v.Word w => Sum.inr (REVERSE ps, some (implode w))
  | ps, v.Pair (v.Word x) y => cons_formals (implode x :: ps) y
  | ps, v.Pair (v.Pair v12 v13) v3 => Sum.inl (lit "Invalid lambda formals")
  | ps, v.Pair (v.Num v14) v3 => Sum.inl (lit "Invalid lambda formals")
  | ps, v.Pair (v.Bool v15) v3 => Sum.inl (lit "Invalid lambda formals")
  | ps, v.Pair v.Nil v3 => Sum.inl (lit "Invalid lambda formals")
  | ps, v.Num v4 => Sum.inl (lit "Invalid lambda formals")
  | ps, v.Bool v5 => Sum.inl (lit "Invalid lambda formals")

/- HOL4: (∀n. cons_ast (Num n) = INR (Lit (LitNum n))) ∧ (∀b. cons_ast (Bool b) = INR (Lit (LitBool b))) ∧
  (∀w. cons_ast (Word w) =
       if w = "+" then INR (Lit (LitPrim SAdd))
       else if w = "-" then INR (Lit (LitPrim SMinus))
       else if w = "*" then INR (Lit (LitPrim SMul))
       else if w = "eqv?" then INR (Lit (LitPrim SEqv))
       else if w = "call/cc" then INR (Lit (LitPrim CallCC))
       else if w = "cons" then INR (Lit (LitPrim Cons))
       else if w = "car" then INR (Lit (LitPrim Car))
       else if w = "cdr" then INR (Lit (LitPrim Cdr))
       else if w = "null?" then INR (Lit (LitPrim IsNull))
       else if w = "pair?" then INR (Lit (LitPrim IsPair))
       else INR (Ident (implode w))) ∧ cons_ast Nil = INL "Empty S expression" ∧
  (∀y x.
     cons_ast (Pair x y) =
     case pair_to_list y of
       NONE => INL "Invalid S expression"
     | SOME ys =>
       case x of
         Pair v8 v13 =>
           (case cons_ast (Pair v8 v13) of
              INL l => INL l
            | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Num v16 =>
         (case cons_ast (Num v16) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Bool v18 =>
         (case cons_ast (Bool v18) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word "" =>
         (case cons_ast (Word "") of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 "") =>
         (case cons_ast (Word (STRING v24 "")) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word "if" =>
         (case ys of
            [] => INL "Wrong number of expressions in if statement"
          | [c] => INL "Wrong number of expressions in if statement"
          | [c; t] => INL "Wrong number of expressions in if statement"
          | [c; t; f] =>
            (case cons_ast c of
               INL l => INL l
             | INR r =>
               case cons_ast t of
                 INL l => INL l
               | INR r' => case cons_ast f of INL l => INL l | INR r'' => INR (Cond r r' r''))
          | c::t::f::v14::v15 => INL "Wrong number of expressions in if statement")
       | Word (STRING v37 "f") =>
         (case cons_ast (Word (STRING v37 "f")) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v34 "")) =>
         (case cons_ast (Word (STRING v24 (STRING v34 ""))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 ""))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 "")))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word "set!" =>
         (case ys of
            [] => INL "Invalid set expression"
          | Pair v9 v10::v3 => INL "Invalid set expression"
          | Num v11::v3 => INL "Invalid set expression"
          | Bool v12::v3 => INL "Invalid set expression"
          | [Word w] => INL "Invalid set expression"
          | [Word w; y'] => (case cons_ast y' of INL l => INL l | INR r => INR (Set (implode w) r))
          | Word w::y'::v20::v21 => INL "Invalid set expression"
          | Nil::v3 => INL "Invalid set expression")
       | Word (STRING v57 "et!") =>
         (case cons_ast (Word (STRING v57 "et!")) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v54 "t!")) =>
         (case cons_ast (Word (STRING v24 (STRING v54 "t!"))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v51 "!"))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v51 "!")))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v48 "")))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v48 ""))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word "begin" =>
         if NULL ys then INL "Wrong number of expressions to begin"
         else
           (case cons_ast_list (FRONT ys) of
              INL l => INL l
            | INR r => case cons_ast (LAST ys) of INL l => INL l | INR r' => INR (Begin r r'))
       | Word (STRING v76 "egin") =>
         (case cons_ast (Word (STRING v76 "egin")) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v73 "gin")) =>
         (case cons_ast (Word (STRING v24 (STRING v73 "gin"))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v70 "in"))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v70 "in")))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v67 "n")))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v67 "n"))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v64 ""))))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v64 "")))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word "lambda" =>
         (case ys of
            [] => INL "Wrong number of expressions in lambda statement"
          | [xs] => INL "Wrong number of expressions in lambda statement"
          | [xs; y'] =>
            (case cons_formals [] xs of
               INL l => INL l
             | INR r => case cons_ast y' of INL l => INL l | INR r' => INR (Lambda (FST r) (SND r) r'))
          | xs::y'::v10::v11 => INL "Wrong number of expressions in lambda statement")
       | Word (STRING v99 "ambda") =>
         (case cons_ast (Word (STRING v99 "ambda")) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v96 "mbda")) =>
         (case cons_ast (Word (STRING v24 (STRING v96 "mbda"))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v93 "bda"))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v93 "bda")))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v90 "da")))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v90 "da"))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v87 "a"))))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v87 "a")))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word "letrec" =>
         (case ys of
            [] => INL "Wrong number of expressions in letrec statement"
          | [xs] => INL "Wrong number of expressions in letrec statement"
          | [xs; y'] =>
            (case pair_to_list xs of
               NONE => INL "Invalid S expression"
             | SOME xs' =>
               case cons_ast_bindings xs' of
                 INL l => INL l
               | INR r => case cons_ast y' of INL l => INL l | INR r' => INR (Letrec r r'))
          | xs::y'::v10::v11 => INL "Wrong number of expressions in letrec statement")
       | Word (STRING v114 "etrec") =>
         (case cons_ast (Word (STRING v114 "etrec")) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v111 "trec")) =>
         (case cons_ast (Word (STRING v24 (STRING v111 "trec"))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v108 "rec"))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v108 "rec")))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v105 "ec")))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v105 "ec"))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v102 "c"))))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v102 "c")))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v46 (STRING v83 "")))))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v46 (STRING v83 ""))))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word "letrec*" =>
         (case ys of
            [] => INL "Wrong number of expressions in letrec statement"
          | [xs] => INL "Wrong number of expressions in letrec statement"
          | [xs; y'] =>
            (case pair_to_list xs of
               NONE => INL "Invalid S expression"
             | SOME xs' =>
               case cons_ast_bindings xs' of
                 INL l => INL l
               | INR r => case cons_ast y' of INL l => INL l | INR r' => INR (Letrecstar r r'))
          | xs::y'::v10::v11 => INL "Wrong number of expressions in letrec statement")
       | Word (STRING v139 "etrec*") =>
         (case cons_ast (Word (STRING v139 "etrec*")) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v136 "trec*")) =>
         (case cons_ast (Word (STRING v24 (STRING v136 "trec*"))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v133 "rec*"))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v133 "rec*")))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v130 "ec*")))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v130 "ec*"))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v127 "c*"))))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v127 "c*")))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v46 (STRING v124 "*")))))) =>
         (case cons_ast (Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v46 (STRING v124 "*"))))))) of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v46 (STRING v62 (STRING v121 ""))))))) =>
         (case
            cons_ast
              (Word (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v46 (STRING v62 (STRING v121 ""))))))))
          of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Word
         (STRING v24 (STRING v28 (STRING v32 (STRING v42 (STRING v46 (STRING v62 (STRING v81 (STRING v119 v120)))))))) =>
         (case
            cons_ast
              (Word
                 (STRING v24
                    (STRING v28 (STRING v32 (STRING v42 (STRING v46 (STRING v62 (STRING v81 (STRING v119 v120)))))))))
          of
            INL l => INL l
          | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r'))
       | Nil =>
         case cons_ast Nil of
           INL l => INL l
         | INR r => case cons_ast_list ys of INL l => INL l | INR r' => INR (Apply r r')) ∧ cons_ast_list [] = INR [] ∧
  (∀xs x.
     cons_ast_list (x::xs) =
     case cons_ast x of INL l => INL l | INR r => case cons_ast_list xs of INL l => INL l | INR r' => INR (r::r')) ∧
  cons_ast_bindings [] = INR [] ∧
  ∀xs x.
    cons_ast_bindings (x::xs) =
    case pair_to_list x of
      NONE => INL "Invalid S expression"
    | SOME [] => INL "Invalid letrec binding"
    | SOME (Pair v9 v10::v3) => INL "Invalid letrec binding"
    | SOME (Num v11::v3) => INL "Invalid letrec binding"
    | SOME (Bool v12::v3) => INL "Invalid letrec binding"
    | SOME [Word w] => INL "Invalid letrec binding"
    | SOME [Word w; b] =>
      (case cons_ast b of
         INL l => INL l
       | INR r => case cons_ast_bindings xs of INL l => INL l | INR r' => INR ((implode w,r)::r'))
    | SOME (Word w::b::v20::v21) => INL "Invalid letrec binding"
    | SOME (Nil::v3) => INL "Invalid letrec binding" -/
def Aux.vsize : v → Nat
  | .Pair a b => Aux.vsize a + Aux.vsize b + 2
  | _ => 1
def Aux.lsize : List v → Nat
  | [] => 0
  | x :: xs => Aux.vsize x + 1 + Aux.lsize xs
theorem Aux.vsize_pos (x : v) : 0 < Aux.vsize x := by cases x <;> simp [Aux.vsize]
theorem Aux.ptl_le : ∀ (y : v) (l : List v), pair_to_list y = some l → Aux.lsize l ≤ Aux.vsize y
  | .Nil, l, h => by simp [pair_to_list] at h; subst h; simp [Aux.lsize]
  | .Pair a b, l, h => by
    unfold pair_to_list at h
    split at h
    · cases h
    · rename_i xs hx
      cases h; have := Aux.ptl_le b xs hx; simp only [Aux.lsize, Aux.vsize]; omega
  | .Num _, l, h => by simp [pair_to_list] at h
  | .Bool _, l, h => by simp [pair_to_list] at h
  | .Word _, l, h => by simp [pair_to_list] at h
theorem Aux.front_le : ∀ l : List v, Aux.lsize (FRONT l) ≤ Aux.lsize l
  | [] => by simp [FRONT]
  | [_] => by simp [FRONT, Aux.lsize]
  | a :: b :: t => by
    have := Aux.front_le (b :: t); simp only [FRONT, Aux.lsize] at *; omega
theorem Aux.last_lt : ∀ l : List v, ¬NULL l → Aux.vsize (LAST l) < Aux.lsize l
  | [], h => absurd (by simp [NULL]) h
  | [a], _ => by simp [LAST, Aux.lsize]
  | a :: b :: t, _ => by
    have := Aux.last_lt (b :: t) (by simp [NULL]); simp only [LAST, Aux.lsize] at *; omega
@[wf_preprocess] theorem Aux.om_list {γ : Type} (x : Option (List v)) (a : γ) (g : List v → γ) :
    (match x with | none => a | some l => g l) = (match h : x with | none => a | some l => g l) := by cases x <;> rfl
@[wf_preprocess] theorem Aux.lm_v {γ : Type} (l : List v) (a : γ) (g : v → List v → γ) :
    (match l with | [] => a | x :: xs => g x xs) = (match h : l with | [] => a | x :: xs => g x xs) := by cases l <;> rfl
mutual
def cons_ast : v → List char ⊕ exp
  | v.Num n => Sum.inr (exp.Lit (scheme_ast.lit.LitNum n))
  | v.Bool b => Sum.inr (exp.Lit (scheme_ast.lit.LitBool b))
  | v.Word w =>
    if w = lit "+" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.SAdd))
    else
      if w = lit "-" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.SMinus))
      else
        if w = lit "*" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.SMul))
        else
          if w = lit "eqv?" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.SEqv))
          else
            if w = lit "call/cc" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.CallCC))
            else
              if w = lit "cons" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.Cons))
              else
                if w = lit "car" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.Car))
                else
                  if w = lit "cdr" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.Cdr))
                  else
                    if w = lit "null?" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.IsNull))
                    else
                      if w = lit "pair?" then Sum.inr (exp.Lit (scheme_ast.lit.LitPrim prim.IsPair))
                      else Sum.inr (exp.Ident (implode w))
  | v.Nil => Sum.inl (lit "Empty S expression")
  | v.Pair x y =>
    match pair_to_list y with
    | none => Sum.inl (lit "Invalid S expression")
    | some ys =>
      match x with
      | .Pair v8 v13 =>
        (match cons_ast (v.Pair v8 v13) with
        | .inl l => Sum.inl l
        | .inr r =>
          match cons_ast_list ys with
          | .inl l => Sum.inl l
          | .inr r' => Sum.inr (exp.Apply r r'))
      | .Num v16 =>
        (match cons_ast (v.Num v16) with
        | .inl l => Sum.inl l
        | .inr r =>
          match cons_ast_list ys with
          | .inl l => Sum.inl l
          | .inr r' => Sum.inr (exp.Apply r r'))
      | .Bool v18 =>
        (match cons_ast (v.Bool v18) with
        | .inl l => Sum.inl l
        | .inr r =>
          match cons_ast_list ys with
          | .inl l => Sum.inl l
          | .inr r' => Sum.inr (exp.Apply r r'))
      | .Word v19 =>
        (match v19 with
        | [] =>
          (match cons_ast (v.Word []) with
          | .inl l => Sum.inl l
          | .inr r =>
            match cons_ast_list ys with
            | .inl l => Sum.inl l
            | .inr r' => Sum.inr (exp.Apply r r'))
        | v24 :: v25 =>
          match v25 with
          | [] =>
            (match cons_ast (v.Word [v24]) with
            | .inl l => Sum.inl l
            | .inr r =>
              match cons_ast_list ys with
              | .inl l => Sum.inl l
              | .inr r' => Sum.inr (exp.Apply r r'))
          | v28 :: v29 =>
            match v29 with
            | [] =>
              (if v28 = CHR 102 then
                if v24 = CHR 105 then
                  match ys with
                  | [] => Sum.inl (lit "Wrong number of expressions in if statement")
                  | c :: v3 =>
                    match v3 with
                    | [] => Sum.inl (lit "Wrong number of expressions in if statement")
                    | t :: v7 =>
                      match v7 with
                      | [] => Sum.inl (lit "Wrong number of expressions in if statement")
                      | f :: v11 =>
                        match v11 with
                        | [] =>
                          (match cons_ast c with
                          | .inl l => Sum.inl l
                          | .inr r =>
                            match cons_ast t with
                            | .inl l => Sum.inl l
                            | .inr r' =>
                              match cons_ast f with
                              | .inl l => Sum.inl l
                              | .inr r'' => Sum.inr (exp.Cond r r' r''))
                        | _ :: _ => Sum.inl (lit "Wrong number of expressions in if statement")
                else
                  match cons_ast (v.Word (v24 :: lit "f")) with
                  | .inl l => Sum.inl l
                  | .inr r =>
                    match cons_ast_list ys with
                    | .inl l => Sum.inl l
                    | .inr r' => Sum.inr (exp.Apply r r')
              else
                match cons_ast (v.Word [v24, v28]) with
                | .inl l => Sum.inl l
                | .inr r =>
                  match cons_ast_list ys with
                  | .inl l => Sum.inl l
                  | .inr r' => Sum.inr (exp.Apply r r'))
            | v32 :: v33 =>
              match v33 with
              | [] =>
                (match cons_ast (v.Word [v24, v28, v32]) with
                | .inl l => Sum.inl l
                | .inr r =>
                  match cons_ast_list ys with
                  | .inl l => Sum.inl l
                  | .inr r' => Sum.inr (exp.Apply r r'))
              | v42 :: v43 =>
                match v43 with
                | [] =>
                  (if v42 = CHR 33 then
                    if v32 = CHR 116 then
                      if v28 = CHR 101 then
                        if v24 = CHR 115 then
                          match ys with
                          | [] => Sum.inl (lit "Invalid set expression")
                          | v2 :: v3 =>
                            match v2 with
                            | .Word w =>
                              (match v3 with
                              | [] => Sum.inl (lit "Invalid set expression")
                              | y' :: v17 =>
                                match v17 with
                                | [] =>
                                  (match cons_ast y' with
                                  | .inl l => Sum.inl l
                                  | .inr r => Sum.inr (exp.Set (implode w) r))
                                | _ :: _ => Sum.inl (lit "Invalid set expression"))
                            | _ => Sum.inl (lit "Invalid set expression")
                        else
                          match cons_ast (v.Word (v24 :: lit "et!")) with
                          | .inl l => Sum.inl l
                          | .inr r =>
                            match cons_ast_list ys with
                            | .inl l => Sum.inl l
                            | .inr r' => Sum.inr (exp.Apply r r')
                      else
                        match cons_ast (v.Word (v24 :: v28 :: lit "t!")) with
                        | .inl l => Sum.inl l
                        | .inr r =>
                          match cons_ast_list ys with
                          | .inl l => Sum.inl l
                          | .inr r' => Sum.inr (exp.Apply r r')
                    else
                      match cons_ast (v.Word (v24 :: v28 :: v32 :: lit "!")) with
                      | .inl l => Sum.inl l
                      | .inr r =>
                        match cons_ast_list ys with
                        | .inl l => Sum.inl l
                        | .inr r' => Sum.inr (exp.Apply r r')
                  else
                    match cons_ast (v.Word [v24, v28, v32, v42]) with
                    | .inl l => Sum.inl l
                    | .inr r =>
                      match cons_ast_list ys with
                      | .inl l => Sum.inl l
                      | .inr r' => Sum.inr (exp.Apply r r'))
                | v46 :: v47 =>
                  match v47 with
                  | [] =>
                    (if v46 = CHR 110 then
                      if v42 = CHR 105 then
                        if v32 = CHR 103 then
                          if v28 = CHR 101 then
                            if v24 = CHR 98 then
                              if NULL ys then Sum.inl (lit "Wrong number of expressions to begin")
                              else
                                match cons_ast_list (FRONT ys) with
                                | .inl l => Sum.inl l
                                | .inr r =>
                                  match cons_ast (LAST ys) with
                                  | .inl l => Sum.inl l
                                  | .inr r' => Sum.inr (exp.Begin r r')
                            else
                              match cons_ast (v.Word (v24 :: lit "egin")) with
                              | .inl l => Sum.inl l
                              | .inr r =>
                                match cons_ast_list ys with
                                | .inl l => Sum.inl l
                                | .inr r' => Sum.inr (exp.Apply r r')
                          else
                            match cons_ast (v.Word (v24 :: v28 :: lit "gin")) with
                            | .inl l => Sum.inl l
                            | .inr r =>
                              match cons_ast_list ys with
                              | .inl l => Sum.inl l
                              | .inr r' => Sum.inr (exp.Apply r r')
                        else
                          match cons_ast (v.Word (v24 :: v28 :: v32 :: lit "in")) with
                          | .inl l => Sum.inl l
                          | .inr r =>
                            match cons_ast_list ys with
                            | .inl l => Sum.inl l
                            | .inr r' => Sum.inr (exp.Apply r r')
                      else
                        match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: lit "n")) with
                        | .inl l => Sum.inl l
                        | .inr r =>
                          match cons_ast_list ys with
                          | .inl l => Sum.inl l
                          | .inr r' => Sum.inr (exp.Apply r r')
                    else
                      match cons_ast (v.Word [v24, v28, v32, v42, v46]) with
                      | .inl l => Sum.inl l
                      | .inr r =>
                        match cons_ast_list ys with
                        | .inl l => Sum.inl l
                        | .inr r' => Sum.inr (exp.Apply r r'))
                  | v62 :: v63 =>
                    match v63 with
                    | [] =>
                      (if v62 = CHR 97 then
                        if v46 = CHR 100 then
                          if v42 = CHR 98 then
                            if v32 = CHR 109 then
                              if v28 = CHR 97 then
                                if v24 = CHR 108 then
                                  match ys with
                                  | [] => Sum.inl (lit "Wrong number of expressions in lambda statement")
                                  | xs :: v3 =>
                                    match v3 with
                                    | [] => Sum.inl (lit "Wrong number of expressions in lambda statement")
                                    | y' :: v7 =>
                                      match v7 with
                                      | [] =>
                                        (match cons_formals [] xs with
                                        | .inl l => Sum.inl l
                                        | .inr r =>
                                          match cons_ast y' with
                                          | .inl l => Sum.inl l
                                          | .inr r' => Sum.inr (exp.Lambda (Prod.fst r) (Prod.snd r) r'))
                                      | _ :: _ => Sum.inl (lit "Wrong number of expressions in lambda statement")
                                else
                                  match cons_ast (v.Word (v24 :: lit "ambda")) with
                                  | .inl l => Sum.inl l
                                  | .inr r =>
                                    match cons_ast_list ys with
                                    | .inl l => Sum.inl l
                                    | .inr r' => Sum.inr (exp.Apply r r')
                              else
                                match cons_ast (v.Word (v24 :: v28 :: lit "mbda")) with
                                | .inl l => Sum.inl l
                                | .inr r =>
                                  match cons_ast_list ys with
                                  | .inl l => Sum.inl l
                                  | .inr r' => Sum.inr (exp.Apply r r')
                            else
                              match cons_ast (v.Word (v24 :: v28 :: v32 :: lit "bda")) with
                              | .inl l => Sum.inl l
                              | .inr r =>
                                match cons_ast_list ys with
                                | .inl l => Sum.inl l
                                | .inr r' => Sum.inr (exp.Apply r r')
                          else
                            match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: lit "da")) with
                            | .inl l => Sum.inl l
                            | .inr r =>
                              match cons_ast_list ys with
                              | .inl l => Sum.inl l
                              | .inr r' => Sum.inr (exp.Apply r r')
                        else
                          match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: v46 :: lit "a")) with
                          | .inl l => Sum.inl l
                          | .inr r =>
                            match cons_ast_list ys with
                            | .inl l => Sum.inl l
                            | .inr r' => Sum.inr (exp.Apply r r')
                      else
                        if v62 = CHR 99 then
                          if v46 = CHR 101 then
                            if v42 = CHR 114 then
                              if v32 = CHR 116 then
                                if v28 = CHR 101 then
                                  if v24 = CHR 108 then
                                    match ys with
                                    | [] => Sum.inl (lit "Wrong number of expressions in letrec statement")
                                    | xs :: v3 =>
                                      match v3 with
                                      | [] => Sum.inl (lit "Wrong number of expressions in letrec statement")
                                      | y' :: v7 =>
                                        match v7 with
                                        | [] =>
                                          (match pair_to_list xs with
                                          | none => Sum.inl (lit "Invalid S expression")
                                          | some xs' =>
                                            match cons_ast_bindings xs' with
                                            | .inl l => Sum.inl l
                                            | .inr r =>
                                              match cons_ast y' with
                                              | .inl l => Sum.inl l
                                              | .inr r' => Sum.inr (exp.Letrec r r'))
                                        | _ :: _ => Sum.inl (lit "Wrong number of expressions in letrec statement")
                                  else
                                    match cons_ast (v.Word (v24 :: lit "etrec")) with
                                    | .inl l => Sum.inl l
                                    | .inr r =>
                                      match cons_ast_list ys with
                                      | .inl l => Sum.inl l
                                      | .inr r' => Sum.inr (exp.Apply r r')
                                else
                                  match cons_ast (v.Word (v24 :: v28 :: lit "trec")) with
                                  | .inl l => Sum.inl l
                                  | .inr r =>
                                    match cons_ast_list ys with
                                    | .inl l => Sum.inl l
                                    | .inr r' => Sum.inr (exp.Apply r r')
                              else
                                match cons_ast (v.Word (v24 :: v28 :: v32 :: lit "rec")) with
                                | .inl l => Sum.inl l
                                | .inr r =>
                                  match cons_ast_list ys with
                                  | .inl l => Sum.inl l
                                  | .inr r' => Sum.inr (exp.Apply r r')
                            else
                              match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: lit "ec")) with
                              | .inl l => Sum.inl l
                              | .inr r =>
                                match cons_ast_list ys with
                                | .inl l => Sum.inl l
                                | .inr r' => Sum.inr (exp.Apply r r')
                          else
                            match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: v46 :: lit "c")) with
                            | .inl l => Sum.inl l
                            | .inr r =>
                              match cons_ast_list ys with
                              | .inl l => Sum.inl l
                              | .inr r' => Sum.inr (exp.Apply r r')
                        else
                          match cons_ast (v.Word [v24, v28, v32, v42, v46, v62]) with
                          | .inl l => Sum.inl l
                          | .inr r =>
                            match cons_ast_list ys with
                            | .inl l => Sum.inl l
                            | .inr r' => Sum.inr (exp.Apply r r'))
                    | v81 :: v82 =>
                      match v82 with
                      | [] =>
                        (if v81 = CHR 42 then
                          if v62 = CHR 99 then
                            if v46 = CHR 101 then
                              if v42 = CHR 114 then
                                if v32 = CHR 116 then
                                  if v28 = CHR 101 then
                                    if v24 = CHR 108 then
                                      match ys with
                                      | [] => Sum.inl (lit "Wrong number of expressions in letrec statement")
                                      | xs :: v3 =>
                                        match v3 with
                                        | [] => Sum.inl (lit "Wrong number of expressions in letrec statement")
                                        | y' :: v7 =>
                                          match v7 with
                                          | [] =>
                                            (match pair_to_list xs with
                                            | none => Sum.inl (lit "Invalid S expression")
                                            | some xs' =>
                                              match cons_ast_bindings xs' with
                                              | .inl l => Sum.inl l
                                              | .inr r =>
                                                match cons_ast y' with
                                                | .inl l => Sum.inl l
                                                | .inr r' => Sum.inr (exp.Letrecstar r r'))
                                          | _ :: _ => Sum.inl (lit "Wrong number of expressions in letrec statement")
                                    else
                                      match cons_ast (v.Word (v24 :: lit "etrec*")) with
                                      | .inl l => Sum.inl l
                                      | .inr r =>
                                        match cons_ast_list ys with
                                        | .inl l => Sum.inl l
                                        | .inr r' => Sum.inr (exp.Apply r r')
                                  else
                                    match cons_ast (v.Word (v24 :: v28 :: lit "trec*")) with
                                    | .inl l => Sum.inl l
                                    | .inr r =>
                                      match cons_ast_list ys with
                                      | .inl l => Sum.inl l
                                      | .inr r' => Sum.inr (exp.Apply r r')
                                else
                                  match cons_ast (v.Word (v24 :: v28 :: v32 :: lit "rec*")) with
                                  | .inl l => Sum.inl l
                                  | .inr r =>
                                    match cons_ast_list ys with
                                    | .inl l => Sum.inl l
                                    | .inr r' => Sum.inr (exp.Apply r r')
                              else
                                match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: lit "ec*")) with
                                | .inl l => Sum.inl l
                                | .inr r =>
                                  match cons_ast_list ys with
                                  | .inl l => Sum.inl l
                                  | .inr r' => Sum.inr (exp.Apply r r')
                            else
                              match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: v46 :: lit "c*")) with
                              | .inl l => Sum.inl l
                              | .inr r =>
                                match cons_ast_list ys with
                                | .inl l => Sum.inl l
                                | .inr r' => Sum.inr (exp.Apply r r')
                          else
                            match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: v46 :: v62 :: lit "*")) with
                            | .inl l => Sum.inl l
                            | .inr r =>
                              match cons_ast_list ys with
                              | .inl l => Sum.inl l
                              | .inr r' => Sum.inr (exp.Apply r r')
                        else
                          match cons_ast (v.Word [v24, v28, v32, v42, v46, v62, v81]) with
                          | .inl l => Sum.inl l
                          | .inr r =>
                            match cons_ast_list ys with
                            | .inl l => Sum.inl l
                            | .inr r' => Sum.inr (exp.Apply r r'))
                      | v119 :: v120 =>
                        match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: v46 :: v62 :: v81 :: v119 :: v120)) with
                        | .inl l => Sum.inl l
                        | .inr r =>
                          match cons_ast_list ys with
                          | .inl l => Sum.inl l
                          | .inr r' => Sum.inr (exp.Apply r r'))
      | .Nil =>
        match cons_ast v.Nil with
        | .inl l => Sum.inl l
        | .inr r =>
          match cons_ast_list ys with
          | .inl l => Sum.inl l
          | .inr r' => Sum.inr (exp.Apply r r')
  termination_by x => Aux.vsize x
  decreasing_by
    all_goals
      subst_vars
      try have := Aux.last_lt _ (by assumption)
      try have := Aux.front_le ‹List v›
      repeat (have := Aux.ptl_le _ _ (by assumption); revert ‹pair_to_list _ = some _›)
      intros
      simp only [Aux.vsize, Aux.lsize] at *
      omega
def cons_ast_list : List v → List char ⊕ List exp
  | [] => Sum.inr []
  | x :: xs =>
    match cons_ast x with
    | .inl l => Sum.inl l
    | .inr r =>
      match cons_ast_list xs with
      | .inl l => Sum.inl l
      | .inr r' => Sum.inr (r :: r')
  termination_by l => Aux.lsize l
  decreasing_by
    all_goals
      subst_vars
      try have := Aux.last_lt _ (by assumption)
      try have := Aux.front_le ‹List v›
      repeat (have := Aux.ptl_le _ _ (by assumption); revert ‹pair_to_list _ = some _›)
      intros
      simp only [Aux.vsize, Aux.lsize] at *
      omega
def cons_ast_bindings : List v → List char ⊕ List (mlstring × exp)
  | [] => Sum.inr []
  | x :: xs =>
    match pair_to_list x with
    | none => Sum.inl (lit "Invalid S expression")
    | some v =>
      match v with
      | [] => Sum.inl (lit "Invalid letrec binding")
      | v2 :: v3 =>
        match v2 with
        | .Word w =>
          (match v3 with
          | [] => Sum.inl (lit "Invalid letrec binding")
          | b :: v17 =>
            match v17 with
            | [] =>
              (match cons_ast b with
              | .inl l => Sum.inl l
              | .inr r =>
                match cons_ast_bindings xs with
                | .inl l => Sum.inl l
                | .inr r' => Sum.inr ((implode w, r) :: r'))
            | _ :: _ => Sum.inl (lit "Invalid letrec binding"))
        | _ => Sum.inl (lit "Invalid letrec binding")
  termination_by l => Aux.lsize l
  decreasing_by
    all_goals
      subst_vars
      try have := Aux.last_lt _ (by assumption)
      try have := Aux.front_le ‹List v›
      repeat (have := Aux.ptl_le _ _ (by assumption); revert ‹pair_to_list _ = some _›)
      intros
      simp only [Aux.vsize, Aux.lsize] at *
      omega
end

/- HOL4: ∀s. parse_to_ast s = do lxs <- lexer s; e <- parse lxs Nil []; cons_ast (head e) od -/
def parse_to_ast (s : List char) : List char ⊕ exp :=
  match lexer s with
  | .inl l => Sum.inl l
  | .inr r =>
    (fun lxs =>
        match parse lxs v.Nil [] with
        | .inl l => Sum.inl l
        | .inr r => (fun e => cons_ast (head e)) r)
      r

end scheme_parsing
