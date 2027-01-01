import CakeML.Compiler.Scheme.Translation.Generated.SchemeCompilerProg7
import CakeML.Compiler.Scheme.SchemeParsing
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Aux.M16PartZ.Syntax
/-! Facts for the proofs about the code of the Scheme front end: when the side conditions hold, sizes, and equality of values.
HOL4 states a side condition for each function that has no value for some arguments. Most of them hold always, which is proved here once. -/
set_option linter.all false
set_option maxHeartbeats 4000000
open scheme_parsing in
open HOL in
/-- a part of a value is smaller than the value (as in the definitions of the side conditions) -/
macro "cons_size" : tactic => `(tactic| first
    | (subst_vars; simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize]; omega)
    | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
       subst_vars
       simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
       omega)
    | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
       subst_vars
       refine Nat.lt_of_le_of_lt (scheme_parsing.Aux.front_le _) ?_
       simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
       omega)
    | (have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some _›
       have h3 := scheme_parsing.Aux.last_lt _ ‹¬NULL _›
       subst_vars
       simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
       omega)
    | (refine Nat.lt_of_le_of_lt (scheme_parsing.Aux.ptl_le _ _ (by assumption)) ?_
       subst_vars
       have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some (_ :: _)›
       simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
       omega)
    | (subst_vars
       have h1 := scheme_parsing.Aux.ptl_le _ _ ‹pair_to_list _ = some (_ :: _)›
       simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at h1 ⊢
       omega)
    | grind [scheme_parsing.Aux.ptl_le, scheme_parsing.Aux.front_le, scheme_parsing.Aux.last_lt, scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize])
noncomputable section
namespace scheme_compilerProg
open HOL scheme_parsing scheme_values
open ml_translator (PRECONDITION)
theorem delimits_nil : delimits_next [] := by unfold delimits_next; trivial
theorem ne_of_not_delimits {cs : List char} (h : ¬delimits_next cs) : cs ≠ [] := fun e => h (e ▸ delimits_nil)

theorem read_word_side_cons : ∀ (cs : List char) (c : char), read_word_side (c :: cs)
  | [], c => by unfold read_word_side; exact ⟨⟨_, _, rfl⟩, fun a b => ⟨(by simp), fun e h => absurd (by cases e; exact delimits_nil) h⟩⟩
  | d :: ds, c => by
    unfold read_word_side
    exact ⟨⟨_, _, rfl⟩, fun a b => ⟨(by simp), fun e h => ⟨trivial, by cases e; exact read_word_side_cons ds d⟩⟩⟩
theorem read_word_side_step {cs : List char} (h : ¬delimits_next cs) : PRECONDITION (read_word_side cs) := by
  cases cs with
  | nil => exact absurd delimits_nil h
  | cons c cs => exact read_word_side_cons cs c
theorem read_word_side_nil (h : PRECONDITION (read_word_side [])) : False := by
  unfold PRECONDITION read_word_side at h; obtain ⟨⟨_, _, h⟩, _⟩ := h; cases h

theorem read_num_side_cons (l h : char) (f x : Nat) (hx : x ≤ ORD l) : ∀ (cs : List char) (acc : Nat) (c : char), read_num_side l h f x acc (c :: cs)
  | [], acc, c => by
    unfold read_num_side
    exact ⟨⟨_, _, rfl⟩, fun a b => ⟨(by simp), fun e r => ⟨fun q => absurd (by cases e; exact delimits_nil) q, Nat.le_trans hx r.1⟩⟩⟩
  | d :: ds, acc, c => by
    unfold read_num_side
    exact ⟨⟨_, _, rfl⟩, fun a b => ⟨(by simp), fun e r => ⟨fun q => ⟨trivial, by cases e; exact read_num_side_cons l h f x hx ds _ d⟩, Nat.le_trans hx r.1⟩⟩⟩
theorem read_num_side_nil {l h : char} {f x acc : Nat} (H : PRECONDITION (read_num_side l h f x acc [])) : False := by
  unfold PRECONDITION read_num_side at H; obtain ⟨⟨_, _, h⟩, _⟩ := H; cases h
theorem read_num_side_step {l h c : char} {f x acc : Nat} {cs : List char} (H : PRECONDITION (read_num_side l h f x acc (c :: cs)))
    (r : ORD l ≤ ORD c ∧ ORD c ≤ ORD h) (q : ¬delimits_next cs) : PRECONDITION (read_num_side l h f x (f * acc + (ORD c - x)) cs) := by
  unfold PRECONDITION read_num_side at H; exact (((H.2 c cs).2 rfl r).1 q).2
theorem read_num_side_le {l h c : char} {f x acc : Nat} {cs : List char} (H : PRECONDITION (read_num_side l h f x acc (c :: cs)))
    (r : ORD l ≤ ORD c ∧ ORD c ≤ ORD h) : x ≤ ORD c := by
  unfold PRECONDITION read_num_side at H; exact ((H.2 c cs).2 rfl r).2
theorem read_num_side_digits (c : char) (cs : List char) : PRECONDITION (read_num_side (CHR 48) (CHR 57) 10 48 0 (c :: cs)) :=
  read_num_side_cons _ _ _ _ (by decide) cs 0 c

theorem lex_side_all (n : Nat) : ∀ (a : List char) (acc : List token), a.length < n → lex_side a acc := by
  induction n with
  | zero => intro a acc h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro a acc hn
    unfold lex_side
    intro c cs e; subst e
    simp only [List.length_cons] at hn
    have e1 := Aux.end_line_le cs
    refine ⟨fun _ => ⟨trivial, ih _ _ (by omega)⟩, fun _ => ⟨fun _ => ⟨trivial, ih _ _ (by omega)⟩, fun _ => ⟨fun _ => ⟨trivial, ih _ _ (by omega)⟩, fun _ =>
      ⟨fun _ => ⟨trivial, ih _ _ (by omega)⟩, fun _ => ⟨fun _ => ⟨trivial, ih _ _ (by omega)⟩, fun _ => ⟨fun _ => ⟨trivial, ih _ _ (by omega)⟩, fun _ =>
      ⟨fun _ => ⟨trivial, ih _ _ (by omega)⟩, fun _ => ⟨fun _ => ⟨trivial, ih _ _ (by omega)⟩, fun _ => fun v => ⟨fun _ => fun w => ⟨read_num_side_digits c cs, fun _ => fun u =>
        ⟨read_word_side_cons cs c, fun h1 a b h2 => ⟨trivial, ih _ _ ?_⟩⟩, fun h1 a b h2 => ⟨trivial, ih _ _ ?_⟩⟩, fun h1 a b h2 => ⟨trivial, ih _ _ ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · subst h2; have := Aux.read_word_lt _ _ _ _ h1; simp at this; omega
    · subst h2; have := Aux.read_num_lt _ _ _ _ _ _ _ _ _ h1; simp at this; omega
    · subst h2; have := Aux.read_bool_lt h1; simp at this; omega
theorem lex_side_ok (a : List char) (acc : List token) : PRECONDITION (lex_side a acc) := lex_side_all _ a acc (Nat.lt_succ_self _)

/-! `parse` has no value for the token `QUOTE` only. The other steps of its side condition: -/
variable {ts : List token} {a y : v} {s : List v} {n : Nat} {b : Prop} {w : List char}
theorem parse_1_side_open (H : PRECONDITION (parse_1_side (token.OPEN :: ts) a (y :: s))) : PRECONDITION (parse_1_side ts (.Pair a y) s) := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl 0 0 True []; exact (h.1 rfl _ _ rfl).2
theorem parse_1_side_close (H : PRECONDITION (parse_1_side (token.CLOSE :: ts) a (s))) : PRECONDITION (parse_1_side ts (.Nil) (a :: s)) := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl 0 0 True []; exact (h.2.1 rfl).2
theorem parse_1_side_dot (H : PRECONDITION (parse_1_side (token.DOT :: ts) a (s))) : PRECONDITION (parse_1_side ts (head a) s) := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl 0 0 True []; exact (h.2.2.1 rfl).2
theorem parse_1_side_num (H : PRECONDITION (parse_1_side (token.NUM n :: ts) a (s))) : PRECONDITION (parse_1_side ts (.Pair (.Num (int_of_num n)) a) s) := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl n 0 True []; exact (h.2.2.2.1 rfl).2
theorem parse_1_side_plus (H : PRECONDITION (parse_1_side (token.PLUS :: ts) a (s))) : PRECONDITION (parse_1_side ts (.Pair (.Word (lit "+")) a) s) := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl 0 0 True []; exact (h.2.2.2.2.2.1 rfl).2
theorem parse_1_side_minus (H : PRECONDITION (parse_1_side (token.MINUS :: ts) a (s))) : PRECONDITION (parse_1_side ts (.Pair (.Word (lit "-")) a) s) := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl 0 0 True []; exact (h.2.2.2.2.2.2.1 rfl).2
theorem parse_1_side_times (H : PRECONDITION (parse_1_side (token.TIMES :: ts) a (s))) : PRECONDITION (parse_1_side ts (.Pair (.Word (lit "*")) a) s) := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl 0 0 True []; exact (h.2.2.2.2.2.2.2.1 rfl).2
theorem parse_1_side_bool (H : PRECONDITION (parse_1_side (token.BOOL b :: ts) a (s))) : PRECONDITION (parse_1_side ts (.Pair (.Bool b) a) s) := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl 0 0 b []; exact (h.2.2.2.2.2.2.2.2.1 rfl).2
theorem parse_1_side_word (H : PRECONDITION (parse_1_side (token.WORD w :: ts) a (s))) : PRECONDITION (parse_1_side ts (.Pair (.Word w) a) s) := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl 0 0 True w; exact (h.2.2.2.2.2.2.2.2.2 rfl).2
theorem parse_1_side_quote (H : PRECONDITION (parse_1_side (token.QUOTE n :: ts) a s)) : False := by
  unfold PRECONDITION parse_1_side at H; have h := H.2 _ _ rfl 0 n True []; exact h.2.2.2.2.1 rfl

open Aux in
theorem cons_ast_side_all (n : Nat) : (∀ x, vsize x < n → cons_ast_side x) ∧ (∀ l, lsize l < n → cons_ast_list_side l) ∧ (∀ l, lsize l < n → cons_ast_bindings_side l) := by
  induction n with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro x hm; unfold cons_ast_side
      (repeat' first | exact trivial | intro _ | apply And.intro)
      all_goals first | (refine i1 _ (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hm))) | (refine i2 _ (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hm))) | (refine i3 _ (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hm))) | skip
      all_goals clear i1 i2 i3 hm
      all_goals try (cons_size; done)
      all_goals trace_state
    · intro x hm; unfold cons_ast_list_side
      (repeat' first | exact trivial | intro _ | apply And.intro)
      all_goals first | (refine i1 _ (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hm))) | (refine i2 _ (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hm)))
      all_goals (subst_vars; simp only [vsize, lsize]; omega)
    · intro x hm; unfold cons_ast_bindings_side
      (repeat' first | exact trivial | intro _ | apply And.intro)
      all_goals first | (refine i1 _ (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hm))) | (refine i3 _ (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hm)))
      all_goals cons_size
theorem cons_ast_side_ok (x : v) : PRECONDITION (cons_ast_side x) := (cons_ast_side_all _).1 x (Nat.lt_succ_self _)
theorem cons_ast_list_side_ok (x : List v) : PRECONDITION (cons_ast_list_side x) := (cons_ast_side_all _).2.1 x (Nat.lt_succ_self _)
theorem cons_ast_bindings_side_ok (x : List v) : PRECONDITION (cons_ast_bindings_side x) := (cons_ast_side_all _).2.2 x (Nat.lt_succ_self _)

/-! Sizes for the translation to continuation-passing style: `Letrecstar bs e` becomes `Begin (MAP Set bs) e`, which is as large. -/
def cpsW : scheme_ast.exp → Nat
  | .Letrecstar b e => 2 * sizeOf (scheme_ast.exp.Letrecstar b e) + 1
  | e => 2 * sizeOf e
theorem cpsW_le (e : scheme_ast.exp) : cpsW e ≤ 2 * sizeOf e + 1 := by unfold cpsW; split <;> omega
theorem size_sets (bs : List (mlstring.mlstring × scheme_ast.exp)) : sizeOf (HOL.MAP (fun (x, y) => scheme_ast.exp.Set x y) bs) = sizeOf bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih => obtain ⟨x, e⟩ := a; simp only [HOL.MAP, List.map] at *; simp [ih]
theorem size_snd {α β : Type} [SizeOf α] [SizeOf β] (l : List (α × β)) : sizeOf (HOL.MAP Prod.snd l) ≤ sizeOf l := by
  induction l with
  | nil => simp [HOL.MAP]
  | cons a l ih => obtain ⟨x, y⟩ := a; simp only [HOL.MAP, List.map] at *; simp; omega

open Classical mlstring in
open scheme_ast (exp prim) in
open scheme_values (head v) in
/-- one step of `cons_ast`, with the ends of words written as lists of characters, as the code has them; its pair with a recursive call makes Lean
keep an equation for the function, and only the second part of the pair counts -/
def cons_ast_steps : v → List char ⊕ exp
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
    (cons_ast_steps x,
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
                  match cons_ast (v.Word (v24 :: CHR 102 :: [])) with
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
                          match cons_ast (v.Word (v24 :: CHR 101 :: CHR 116 :: CHR 33 :: [])) with
                          | .inl l => Sum.inl l
                          | .inr r =>
                            match cons_ast_list ys with
                            | .inl l => Sum.inl l
                            | .inr r' => Sum.inr (exp.Apply r r')
                      else
                        match cons_ast (v.Word (v24 :: v28 :: CHR 116 :: CHR 33 :: [])) with
                        | .inl l => Sum.inl l
                        | .inr r =>
                          match cons_ast_list ys with
                          | .inl l => Sum.inl l
                          | .inr r' => Sum.inr (exp.Apply r r')
                    else
                      match cons_ast (v.Word (v24 :: v28 :: v32 :: CHR 33 :: [])) with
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
                              match cons_ast (v.Word (v24 :: CHR 101 :: CHR 103 :: CHR 105 :: CHR 110 :: [])) with
                              | .inl l => Sum.inl l
                              | .inr r =>
                                match cons_ast_list ys with
                                | .inl l => Sum.inl l
                                | .inr r' => Sum.inr (exp.Apply r r')
                          else
                            match cons_ast (v.Word (v24 :: v28 :: CHR 103 :: CHR 105 :: CHR 110 :: [])) with
                            | .inl l => Sum.inl l
                            | .inr r =>
                              match cons_ast_list ys with
                              | .inl l => Sum.inl l
                              | .inr r' => Sum.inr (exp.Apply r r')
                        else
                          match cons_ast (v.Word (v24 :: v28 :: v32 :: CHR 105 :: CHR 110 :: [])) with
                          | .inl l => Sum.inl l
                          | .inr r =>
                            match cons_ast_list ys with
                            | .inl l => Sum.inl l
                            | .inr r' => Sum.inr (exp.Apply r r')
                      else
                        match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: CHR 110 :: [])) with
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
                                  match cons_ast (v.Word (v24 :: CHR 97 :: CHR 109 :: CHR 98 :: CHR 100 :: CHR 97 :: [])) with
                                  | .inl l => Sum.inl l
                                  | .inr r =>
                                    match cons_ast_list ys with
                                    | .inl l => Sum.inl l
                                    | .inr r' => Sum.inr (exp.Apply r r')
                              else
                                match cons_ast (v.Word (v24 :: v28 :: CHR 109 :: CHR 98 :: CHR 100 :: CHR 97 :: [])) with
                                | .inl l => Sum.inl l
                                | .inr r =>
                                  match cons_ast_list ys with
                                  | .inl l => Sum.inl l
                                  | .inr r' => Sum.inr (exp.Apply r r')
                            else
                              match cons_ast (v.Word (v24 :: v28 :: v32 :: CHR 98 :: CHR 100 :: CHR 97 :: [])) with
                              | .inl l => Sum.inl l
                              | .inr r =>
                                match cons_ast_list ys with
                                | .inl l => Sum.inl l
                                | .inr r' => Sum.inr (exp.Apply r r')
                          else
                            match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: CHR 100 :: CHR 97 :: [])) with
                            | .inl l => Sum.inl l
                            | .inr r =>
                              match cons_ast_list ys with
                              | .inl l => Sum.inl l
                              | .inr r' => Sum.inr (exp.Apply r r')
                        else
                          match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: v46 :: CHR 97 :: [])) with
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
                                    match cons_ast (v.Word (v24 :: CHR 101 :: CHR 116 :: CHR 114 :: CHR 101 :: CHR 99 :: [])) with
                                    | .inl l => Sum.inl l
                                    | .inr r =>
                                      match cons_ast_list ys with
                                      | .inl l => Sum.inl l
                                      | .inr r' => Sum.inr (exp.Apply r r')
                                else
                                  match cons_ast (v.Word (v24 :: v28 :: CHR 116 :: CHR 114 :: CHR 101 :: CHR 99 :: [])) with
                                  | .inl l => Sum.inl l
                                  | .inr r =>
                                    match cons_ast_list ys with
                                    | .inl l => Sum.inl l
                                    | .inr r' => Sum.inr (exp.Apply r r')
                              else
                                match cons_ast (v.Word (v24 :: v28 :: v32 :: CHR 114 :: CHR 101 :: CHR 99 :: [])) with
                                | .inl l => Sum.inl l
                                | .inr r =>
                                  match cons_ast_list ys with
                                  | .inl l => Sum.inl l
                                  | .inr r' => Sum.inr (exp.Apply r r')
                            else
                              match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: CHR 101 :: CHR 99 :: [])) with
                              | .inl l => Sum.inl l
                              | .inr r =>
                                match cons_ast_list ys with
                                | .inl l => Sum.inl l
                                | .inr r' => Sum.inr (exp.Apply r r')
                          else
                            match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: v46 :: CHR 99 :: [])) with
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
                                      match cons_ast (v.Word (v24 :: CHR 101 :: CHR 116 :: CHR 114 :: CHR 101 :: CHR 99 :: CHR 42 :: [])) with
                                      | .inl l => Sum.inl l
                                      | .inr r =>
                                        match cons_ast_list ys with
                                        | .inl l => Sum.inl l
                                        | .inr r' => Sum.inr (exp.Apply r r')
                                  else
                                    match cons_ast (v.Word (v24 :: v28 :: CHR 116 :: CHR 114 :: CHR 101 :: CHR 99 :: CHR 42 :: [])) with
                                    | .inl l => Sum.inl l
                                    | .inr r =>
                                      match cons_ast_list ys with
                                      | .inl l => Sum.inl l
                                      | .inr r' => Sum.inr (exp.Apply r r')
                                else
                                  match cons_ast (v.Word (v24 :: v28 :: v32 :: CHR 114 :: CHR 101 :: CHR 99 :: CHR 42 :: [])) with
                                  | .inl l => Sum.inl l
                                  | .inr r =>
                                    match cons_ast_list ys with
                                    | .inl l => Sum.inl l
                                    | .inr r' => Sum.inr (exp.Apply r r')
                              else
                                match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: CHR 101 :: CHR 99 :: CHR 42 :: [])) with
                                | .inl l => Sum.inl l
                                | .inr r =>
                                  match cons_ast_list ys with
                                  | .inl l => Sum.inl l
                                  | .inr r' => Sum.inr (exp.Apply r r')
                            else
                              match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: v46 :: CHR 99 :: CHR 42 :: [])) with
                              | .inl l => Sum.inl l
                              | .inr r =>
                                match cons_ast_list ys with
                                | .inl l => Sum.inl l
                                | .inr r' => Sum.inr (exp.Apply r r')
                          else
                            match cons_ast (v.Word (v24 :: v28 :: v32 :: v42 :: v46 :: v62 :: CHR 42 :: [])) with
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
          | .inr r' => Sum.inr (exp.Apply r r')).2
  termination_by x => scheme_parsing.Aux.vsize x
  decreasing_by
    all_goals
      subst_vars
      simp only [scheme_parsing.Aux.vsize, scheme_parsing.Aux.lsize] at *
      omega
theorem cons_ast_steps_eq : cons_ast = cons_ast_steps := by
  funext x
  rw [scheme_parsing.cons_ast.eq_def, cons_ast_steps.eq_def]
  with_unfolding_all rfl

/-! Two values are equal when their representations are, as `FRONT` and `LAST` need it. -/
open Aux.M16PartZ ml_translator semanticPrimitives
open mlstring (implode)
def VAL_v : scheme_values.v → semanticPrimitives.v
  | .Pair a b => Conv (some (TypeStamp (implode (lit "Pair")) 42 0)) [VAL_v a, VAL_v b]
  | .Num n => Conv (some (TypeStamp (implode (lit "Num_1")) 42 1)) [INT_v n]
  | .Bool p => Conv (some (TypeStamp (implode (lit "Bool_1")) 42 2)) [BOOL_v p]
  | .Word w => Conv (some (TypeStamp (implode (lit "Word_1")) 42 3)) [LIST_v CHAR_v w]
  | .Nil => Conv (some (TypeStamp (implode (lit "Nil_1")) 42 4)) []
theorem goodBOOL (x : Prop) : Good BOOL_v ml_translator.BOOL x := by
  constructor
  · intro u; rfl
  · by_cases h : x <;> simp [BOOL_v, Boolv, no_closures, h]
  · intro y; by_cases h : x <;> by_cases k : y <;> simp [BOOL_v, Boolv, no_closures, types_match, types_match_list, ctor_same_type, same_type, h, k]
theorem goodVAL (x : scheme_values.v) : Good VAL_v SCHEME_VALUES_V_TYPE x := by
  cases x
  case' Pair x0 x1 =>
    have h0 := (goodVAL x0).rules
    have h1 := (goodVAL x1).rules
  case' Num x0 =>
    have h0 := (goodINT x0).rules
  case' Bool x0 =>
    have h0 := (goodBOOL x0).rules
  case' Word x0 =>
    have h0 := (goodList goodCHAR x0).rules
  all_goals
    constructor
    · simp [VAL_v, SCHEME_VALUES_V_TYPE, *]
    · simp [VAL_v, no_closures, *]
    · intro y; cases y <;> simp [VAL_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x
theorem size_unzip {α β : Type} [SizeOf α] [SizeOf β] : ∀ {l : List (α × β)} {a b}, UNZIP l = (a, b) → sizeOf b ≤ sizeOf l
  | [], a, b, h => by cases h; simp
  | (x, y) :: l, a, b, h => by cases h; have := size_unzip (l := l) rfl; simp; omega
theorem nonnil {α : Type} {l : List α} (h : ¬NULL l) : PRECONDITION (l ≠ []) := fun e => h (e ▸ by simp [NULL])
theorem lexer_side_ok (a : List char) : PRECONDITION (lexer_side a) := lex_side_ok a []
/-- `LIST_TO_SET` as the code computes it -/
def setL {α : Type} : List α → α → Prop
  | [], _ => False
  | x :: l, a => a = x ∨ setL l a
theorem setL_eq {α : Type} : (LIST_TO_SET : List α → α → Prop) = setL := by
  funext l a
  induction l with
  | nil => simp [LIST_TO_SET, setL]
  | cons x l ih => simp only [setL, ← ih]; simp [LIST_TO_SET]
theorem equality_VAL : EqualityType SCHEME_VALUES_V_TYPE := equality goodVAL
end scheme_compilerProg
