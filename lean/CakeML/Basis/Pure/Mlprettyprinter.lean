import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlvector
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace mlprettyprinter
open HOL mlstring misc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Datatype: pp_data = PP_Data bool (mlstring app_list) -/
inductive pp_data where
  | PP_Data : Prop → app_list mlstring → pp_data
  deriving Nonempty
export pp_data (PP_Data)
/- HOL4: ∀s. pp_token s = PP_Data F (List [s]) -/
def pp_token (s : mlstring) := PP_Data False (.List [s])
/- HOL4: pp_fun = pp_token «<fun>» -/
def pp_fun := pp_token (mlit "<fun>")
/- HOL4: ∀s. pp_unprintable s = PP_Data F (List [«<val of unprintable type »; s; «>»]) -/
def pp_unprintable (s : mlstring) := PP_Data False (.List [mlit "<val of unprintable type ",s,mlit ">"])
/- HOL4: ∀e. pp_exn e = pp_token «<exn>» -/
def pp_exn (_ : α) := pp_token (mlit "<exn>")
/- HOL4: (∀c. app_intersperse c [] = Nil) ∧ (∀x c. app_intersperse c [x] = x) ∧
  ∀zs y x c. app_intersperse c (x::y::zs) = Append (Append x (List [c])) (app_intersperse c (y::zs)) -/
def app_intersperse (c : α) : List (app_list α) → app_list α
  | [] => .Nil
  | [x] => x
  | x::y::zs => .Append (.Append x (.List [c])) (app_intersperse c (y::zs))
/- HOL4: ∀v0 xs. pp_contents (PP_Data v0 xs) = xs -/
def pp_contents : pp_data → app_list mlstring
  | .PP_Data _ xs => xs
/- HOL4: ∀pp. pp_no_parens pp = PP_Data F (pp_contents pp) -/
def pp_no_parens (p : pp_data) := PP_Data False (pp_contents p)
/- HOL4: ∀l xs r. app_list_wrap l xs r = Append (List [l]) (Append xs (List [r])) -/
def app_list_wrap (l : α) (xs : app_list α) (r : α) := app_list.Append (.List [l]) (.Append xs (.List [r]))
/- HOL4: pp_paren_contents (PP_Data F xs) = xs ∧ pp_paren_contents (PP_Data T xs) = app_list_wrap «(» xs «)» -/
def pp_paren_contents : pp_data → app_list mlstring
  | .PP_Data b xs => if b then app_list_wrap (mlit "(") xs (mlit ")") else xs
/- HOL4: ∀pps. pp_paren_tuple pps = PP_Data F (app_list_wrap «(» (app_intersperse «, » (MAP pp_contents pps)) «)») -/
def pp_paren_tuple (xs : List pp_data) := PP_Data False (app_list_wrap (mlit "(") (app_intersperse (mlit ", ") (xs.map pp_contents)) (mlit ")"))
/- HOL4: ∀xs. pp_spaced_block xs = PP_Data (LENGTH xs > 1) (app_intersperse « » (MAP pp_paren_contents xs)) -/
def pp_spaced_block (xs : List pp_data) := PP_Data (xs.length > 1) (app_intersperse (mlit " ") (xs.map pp_paren_contents))
/- HOL4: ∀nm xs. pp_app_block nm xs = pp_spaced_block (pp_token nm::xs) -/
def pp_app_block (n : mlstring) (xs : List pp_data) := pp_spaced_block (pp_token n :: xs)
/- HOL4: ∀nm pp_f v ty.
    pp_val_eq nm pp_f v ty =
    PP_Data F (Append (List [«val »; nm; « = »]) (Append (pp_contents (pp_f v)) (List [«: »; ty; «\n»]))) -/
def pp_val_eq (n : mlstring) (f : α → pp_data) (x : α) (t : mlstring) :=
  PP_Data False (.Append (.List [mlit "val ",n,mlit " = "]) (.Append (pp_contents (f x)) (.List [mlit ": ",t,mlit "\n"])))
/- HOL4: ∀nm ty. pp_val_hidden_type nm ty = PP_Data F (List [«val »; nm; « <not printable> : »; ty; «\n»]) -/
def pp_val_hidden_type (n t : mlstring) := PP_Data False (.List [mlit "val ",n,mlit " <not printable> : ",t,mlit "\n"])
/- HOL4: ∀s. pp_failure_message s = PP_Data F (List [«<failure: »; s; «>\n»]) -/
def pp_failure_message (s : mlstring) := PP_Data False (.List [mlit "<failure: ",s,mlit ">\n"])
/- HOL4: ∀f xs. pp_list f xs = PP_Data F (app_list_wrap «[» (app_intersperse «; » (MAP (λx. pp_contents (f x)) xs)) «]») -/
def pp_list (f : α → pp_data) (xs : List α) := PP_Data False (app_list_wrap (mlit "[") (app_intersperse (mlit "; ") (xs.map fun x => pp_contents (f x))) (mlit "]"))
/- HOL4: ∀u. pp_unit u = pp_token «()» -/
def pp_unit (_ : α) := pp_token (mlit "()")
/- HOL4: ∀s i.
    escape_str_app_list i s =
    case str_findi (λc. IS_SOME (char_escape_seq c)) i s of
      NONE => List [substring s i (strlen s − i)]
    | SOME j =>
      Append (List [substring s i (j − i); case char_escape_seq (strsub s j) of NONE => «» | SOME s => s])
        (escape_str_app_list (j + 1) s) -/
def escape_str_app_list (i : Nat) (s : mlstring) : app_list mlstring :=
  match str_findi (fun c => IS_SOME (char_escape_seq c)) i s with
  | none => .List [substring s i (strlen s - i)]
  | some j =>
    if i ≤ j ∧ j < strlen s then
      .Append (.List [substring s i (j-i), (char_escape_seq (strsub s j)).getD (mlit "")]) (escape_str_app_list (j+1) s)
    else .Nil
termination_by strlen s - i
decreasing_by omega
/- HOL4: ∀s. pp_string s = PP_Data F (app_list_wrap «\"» (escape_str_app_list 0 s) «\"») -/
def pp_string (s : mlstring) := PP_Data False (app_list_wrap (mlit "\"") (escape_str_app_list 0 s) (mlit "\""))
/- HOL4: ∀b. pp_bool b = PP_Data F (List [if b then «True» else «False»]) -/
def pp_bool (b : Prop) := pp_token (if b then mlit "True" else mlit "False")
/- HOL4: (∀f xs. pp_app_list f (List xs) = pp_app_block «List» [pp_list f xs]) ∧ (∀f. pp_app_list f Nil = pp_token «Nil») ∧
  ∀f x y. pp_app_list f (Append x y) = pp_app_block «Append» [pp_app_list f x; pp_app_list f y] -/
def pp_app_list (f : α → pp_data) : app_list α → pp_data
  | .List xs => pp_app_block (mlit "List") [pp_list f xs]
  | .Nil => pp_token (mlit "Nil")
  | .Append x y => pp_app_block (mlit "Append") [pp_app_list f x,pp_app_list f y]
/- HOL4: ∀b d. pp_pp_data (PP_Data b d) = pp_app_block «PP_Data» [pp_bool b; pp_app_list pp_string d] -/
def pp_pp_data : pp_data → pp_data
  | .PP_Data b d => pp_app_block (mlit "PP_Data") [pp_bool b,pp_app_list pp_string d]
/- HOL4: ∀c. pp_char c = PP_Data F (List [«#\"»; case char_escape_seq c of NONE => implode (STRING c "") | SOME s => s; «\"»]) -/
def pp_char (c : char) := PP_Data False (.List [mlit "#\"", (char_escape_seq c).getD (implode [c]),mlit "\""])
/- HOL4: ∀i. pp_int i = pp_token (toString i) -/
def pp_int (i : Int) := pp_token (mlint.toString i)
/- HOL4: ∀w. pp_word8 w = pp_app_block «Word8.fromInt» [pp_int (w2i w)] -/
def pp_word8 (w : word8) := pp_app_block (mlit "Word8.fromInt") [pp_int (w2i w)]
/- HOL4: ∀w. pp_word64 w = pp_app_block «Word64.fromInt» [pp_int (w2i w)] -/
def pp_word64 (w : word64) := pp_app_block (mlit "Word64.fromInt") [pp_int (w2i w)]
/- HOL4: ∀f arr. pp_array f arr = pp_token «<array>» -/
def pp_array (_ : α) (_ : β) := pp_token (mlit "<array>")
/- HOL4: ∀f r. pp_ref f r = pp_token «<ref>» -/
def pp_ref (_ : α) (_ : β) := pp_token (mlit "<ref>")
/- HOL4: ∀arr. pp_word8array arr = pp_token «<w8array>» -/
def pp_word8array (_ : α) := pp_token (mlit "<w8array>")
/- HOL4: ∀f v. pp_vector f v = pp_app_block «Vector.fromList» [pp_list f (toList v)] -/
def pp_vector (f : α → pp_data) (v : regexp_compiler.vector α) := pp_app_block (mlit "Vector.fromList") [pp_list f (mlvector.toList v)]
/- HOL4: Datatype: default_type = Default_Type -/
inductive default_type where
  | Default_Type
  deriving Nonempty
export default_type (Default_Type)
/- HOL4: ∀v. pp_default_type v = pp_token «<val of default type: this should be impossible>» -/
def pp_default_type (_ : default_type) := pp_token (mlit "<val of default type: this should be impossible>")
/- HOL4: ∀n d. fromRat (n,d) = if d = 1 then List [toString n] else List [toString n; «/»; toString (&d)] -/
def fromRat (p : Int × Nat) := app_list.List (if p.2 = 1 then [mlint.toString p.1] else [mlint.toString p.1,mlit "/",mlint.toString p.2])
/- HOL4: ∀f opt. fromOption f opt = case opt of NONE => List [«NONE»] | SOME x => Append (List [«SOME »]) (f x) -/
def fromOption (f : α → app_list mlstring) : Option α → app_list mlstring
  | none => .List [mlit "NONE"]
  | some x => .Append (.List [mlit "SOME "]) (f x)
/- HOL4: ∀a0 a1 f. pp_data_CASE (PP_Data a0 a1) f = f a0 a1 -/
def pp_data_CASE {ρ : Type} (z : pp_data) (h0 : (Prop) → (app_list mlstring) → ρ) : ρ :=
  match z with
  | .PP_Data x0 x1 => h0 x0 x1
/- HOL4: ∀a0 a1. pp_data_size (PP_Data a0 a1) = 1 + (bool_size a0 + app_list_size mlstring_size a1) -/
/- HOL4: ∀a0 a1. pp_data_size (PP_Data a0 a1) = 1 + (bool_size a0 + app_list_size mlstring_size a1) -/
def pp_data_size : pp_data → Nat
  | .PP_Data x0 x1 => 1 + (bool_size x0 + app_list_size mlstring_size x1)
/- HOL4: (∀a. pp_data_ABS (pp_data_REP a) = a) ∧ ∀r. (λx. T) r ⇔ pp_data_REP (pp_data_ABS r) = r -/
private structure pp_dataBij where
  abs : ((Prop) × (app_list mlstring)) → pp_data
  rep : pp_data → ((Prop) × (app_list mlstring))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def pp_dataFrom : ((Prop) × (app_list mlstring)) → pp_data
  | (x0,x1) => .PP_Data x0 x1
private def pp_dataTo : pp_data → ((Prop) × (app_list mlstring))
  | .PP_Data x0 x1 => (x0,x1)
private def pp_dataChoice : pp_dataBij  :=
  Classical.choice ⟨⟨pp_dataFrom, pp_dataTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. pp_data_ABS (pp_data_REP a) = a) ∧ ∀r. (λx. T) r ⇔ pp_data_REP (pp_data_ABS r) = r -/
def pp_data_ABS := (pp_dataChoice ).abs
/- HOL4: (∀a. pp_data_ABS (pp_data_REP a) = a) ∧ ∀r. (λx. T) r ⇔ pp_data_REP (pp_data_ABS r) = r -/
def pp_data_REP := (pp_dataChoice ).rep
/- HOL4: pp_data_CONS = pp_data_ABS -/
/- HOL4: pp_data_CONS = pp_data_ABS -/
def pp_data_CONS := (pp_dataChoice ).abs
/- HOL4: ∀v0. (case Default_Type of Default_Type => v0) = v0 -/
/- HOL4: ∀x v0. (case x of Default_Type => v0) = (λm. v0) (default_type2num x) -/
def default_type_CASE {ρ : Type} (z : default_type) (h0 : ρ) : ρ :=
  match z with
  | .Default_Type  => h0 
/- HOL4: ∀x. default_type_size x = 0 -/
/- HOL4: ∀x. default_type_size x = 0 -/
def default_type_size : default_type → Nat
  | .Default_Type  => 0
/- HOL4: ∀a. a = Default_Type -/
def default_type2num (_ : default_type) : Nat := 0
/- HOL4: ∀a. a = Default_Type -/
def num2default_type (_ : Nat) : default_type := .Default_Type

/- HOL4: !P i s. P = IS_SOME o char_escape_seq ==>
  FLAT (MAP char_escaped (DROP i (explode s))) =
  case str_findi P i s of
    NONE => DROP i (explode s)
  | SOME j => TAKE (j - i) (DROP i (explode s))
    ++ (case char_escape_seq (strsub s j) of NONE => "" | SOME s => explode s)
    ++ FLAT (MAP char_escaped (DROP (j + 1) (explode s))) -/
theorem findi_map_escape : ∀ P i s, P = IS_SOME ∘ char_escape_seq →
    FLAT (MAP char_escaped (DROP i (explode s))) =
      match str_findi P i s with
      | none => DROP i (explode s)
      | some j => TAKE (j - i) (DROP i (explode s)) ++
          (match char_escape_seq (strsub s j) with
           | none => []
           | some t => explode t) ++
          FLAT (MAP char_escaped (DROP (j + 1) (explode s))) := by
  rintro _ i s rfl
  induction d : strlen s - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    rw [str_findi]
    by_cases hi : i < strlen s
    · rw [dif_pos hi, Aux.PD_drop_explode s i hi]
      simp only [MAP, List.map_cons, FLAT, Function.comp_apply]
      by_cases h : IS_SOME (char_escape_seq (strsub s i))
      · rw [if_pos h]
        cases he : char_escape_seq (strsub s i) <;> simp [he,IS_SOME] at h
        simp [char_escaped,he,TAKE]
      · rw [if_neg h]
        have he : char_escape_seq (strsub s i) = none := by
          cases e : char_escape_seq (strsub s i) <;> simp [IS_SOME,e] at *
        simp only [char_escaped, he, List.singleton_append]
        have recEq := ih (strlen s - (i+1)) (by omega) (i+1) rfl
        cases hf : str_findi (IS_SOME ∘ char_escape_seq) (i+1) s with
        | none =>
          rw [hf] at recEq
          exact congrArg (List.cons _) recEq
        | some j =>
          have hj := str_findi_range _ _ _ _ hf
          rw [hf] at recEq
          simp only [show j-i = j-(i+1)+1 by omega, TAKE, List.take_succ_cons, List.cons_append]
          exact congrArg (List.cons _) recEq
    · rw [dif_neg hi, Aux.PD_drop_explode_nil s i (by omega)]
      rfl

/- HOL4: !i s. concat (append (escape_str_app_list i s)) =
  implode (FLAT (MAP char_escaped (DROP i (explode s)))) -/
theorem escape_str_app_list_thm : ∀ i s, concat (misc.append (escape_str_app_list i s)) =
    implode (FLAT (MAP char_escaped (DROP i (explode s)))) := by
  intro i s
  induction d : strlen s - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    rw [escape_str_app_list, findi_map_escape (IS_SOME ∘ char_escape_seq) i s rfl]
    change (concat (misc.append (match str_findi (IS_SOME ∘ char_escape_seq) i s with
      | none => .List [substring s i (strlen s - i)]
      | some j => if i ≤ j ∧ j < strlen s then
          .Append (.List [substring s i (j-i), (char_escape_seq (strsub s j)).getD (mlit "")])
            (escape_str_app_list (j+1) s)
        else .Nil)) = _)
    cases hf : str_findi (IS_SOME ∘ char_escape_seq) i s with
    | none =>
      cases s
      simp [misc.append, append_aux, concat_sing, Aux.PD_substring_eq, explode_implode,
        strlen, LENGTH, DROP, List.take_of_length_le]
    | some j =>
      have hj := str_findi_range _ _ _ _ hf
      simp only [if_pos hj, Aux.PD_concat_append_Append, concat_append,
        ih (strlen s - (j+1)) (by omega) (j+1) rfl, strcat_thm, explode_implode]
      cases s
      cases he : char_escape_seq (strsub _ j) <;>
        simp [misc.append, append_aux, concat_thm, MAP, FLAT, Aux.PD_substring_eq,
          explode_implode, mlit, TAKE, DROP, HOL.lit, List.append_assoc]

/- HOL4: concat (append (pp_contents (pp_string s))) = escape_str s -/
theorem pp_string_thm (s : mlstring) :
    concat (misc.append (pp_contents (pp_string s))) = escape_str s := by
  simp only [pp_contents, pp_string, app_list_wrap, Aux.PD_concat_append_Append,
    concat_append, escape_str_app_list_thm, strcat_thm, explode_implode]
  simp [misc.append, append_aux, concat_sing, mlit, explode_implode, escape_str, DROP, List.append_assoc]

/- HOL4: concat (append (pp_contents (pp_char c))) = escape_char c -/
theorem pp_char_thm (c : char) :
    concat (misc.append (pp_contents (pp_char c))) = escape_char c := by
  cases he : char_escape_seq c <;>
    simp [pp_char, pp_contents, misc.append, append_aux, concat_thm, mlit,
      explode_implode, FLAT, MAP, escape_char, char_escaped, he, List.append_assoc]

end mlprettyprinter
