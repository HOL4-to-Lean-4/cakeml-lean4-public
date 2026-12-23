/-
  Auxiliary (part B of the saved certificates): certificates of the pretty printer functions.
-/
import CakeML.Aux.MCUPartB.Rules
import CakeML.Aux.MCUPartB.Curry
import CakeML.Aux.M7PartE.SexpCerts
import CakeML.Basis.PrettyPrinterProg

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL mlstring misc «namespace» semanticPrimitives ml_prog std_prelude mlprettyprinter PrettyPrinterProg
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {α β : Type} {env : sem_env v} {a b : ast.exp}

/-! constructors -/

theorem ppConE {p : Prop} {l : app_list mlstring}
    (h : getName env.c (Short (mlit "Pp_data")) = some (2, TypeStamp (mlit "Pp_data") 6 0))
    (ha : ml_translator.Eval env a (BOOL p)) (hb : ml_translator.Eval env b (APP_LIST_TYPE STRING_TYPE l)) :
    ml_translator.Eval env (ast.Con (some (Short (mlit "Pp_data"))) [a, b]) (PP_DATA_TYPE (PP_Data p l)) :=
  con2 h ha hb fun u w hu hw => ⟨u, w, rfl, hu, hw⟩

theorem ppListE {A : α → v → Prop} {l : List α}
    (h : getName env.c (Short (mlit "List")) = some (1, TypeStamp (mlit "List") 5 0))
    (ha : ml_translator.Eval env a (LIST_TYPE A l)) :
    ml_translator.Eval env (ast.Con (some (Short (mlit "List"))) [a]) (APP_LIST_TYPE A (.List l)) :=
  con1 h ha fun u hu => ⟨u, rfl, hu⟩

theorem ppAppendE {A : α → v → Prop} {l r : app_list α}
    (h : getName env.c (Short (mlit "Append")) = some (2, TypeStamp (mlit "Append") 5 1))
    (ha : ml_translator.Eval env a (APP_LIST_TYPE A l)) (hb : ml_translator.Eval env b (APP_LIST_TYPE A r)) :
    ml_translator.Eval env (ast.Con (some (Short (mlit "Append"))) [a, b]) (APP_LIST_TYPE A (.Append l r)) :=
  con2 h ha hb fun u w hu hw => ⟨u, w, rfl, hu, hw⟩

theorem ppNilE {A : α → v → Prop}
    (h : getName env.c (Short (mlit "Nil")) = some (0, TypeStamp (mlit "Nil") 5 2)) :
    ml_translator.Eval env (ast.Con (some (Short (mlit "Nil"))) []) (APP_LIST_TYPE A .Nil) := con0 h rfl

macro_rules | `(tactic| cert_con) => `(tactic| apply ppConE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply ppListE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply ppAppendE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply ppNilE rfl)

/-! functions of the string and vector modules -/

theorem ap_findi (P : char → Prop) (s : mlstring) (i : Nat) :
    Ap (Arrow CHAR BOOL P) (Ap (NUM i) (Ap (STRING_TYPE s) (OPTION_TYPE NUM (str_findi P i s))))
      StringProg.str_findi_v := by
  induction d : strlen s - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    have ih : i < strlen s → _ := fun h => ih (strlen s - (i + 1)) (by omega) (i + 1) rfl
    rw [str_findi]
    unfold StringProg.str_findi_v at ih ⊢
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    refine ditE (numLt (varE rfl h2) (strlenE (varE rfl h3))) (fun h => ?_) (fun _ => noneE rfl)
    refine iteE (apE (varE rfl (arr1 h1)) (strsubE (varE rfl h3) (varE rfl h2) h))
      (fun _ => someE rfl (varE rfl h2)) fun _ => ?_
    exact apE (apE (apE (varE rfl (ih h)) (varE rfl h1)) (numAdd (varE rfl h2) (litNum 1 (by decide))))
      (varE rfl h3)

theorem c_char_escape_seq : Arrow CHAR (OPTION_TYPE STRING_TYPE) char_escape_seq StringProg.char_escape_seq_v :=
  clA fun _ _ h =>
    iteE (charEq (varE rfl h) (charE _)) (fun _ => someE rfl (strE _)) fun _ =>
    iteE (charEq (varE rfl h) (charE _)) (fun _ => someE rfl (strE _)) fun _ =>
    iteE (charEq (varE rfl h) (charE _)) (fun _ => someE rfl (strE _)) fun _ =>
    iteE (charEq (varE rfl h) (charE _)) (fun _ => someE rfl (strE _)) fun _ => noneE rfl

theorem el_drop [Nonempty α] : ∀ (n : Nat) (l : List α), n < l.length → EL n l :: l.drop (n + 1) = l.drop n
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | n + 1, _ :: l, h => el_drop n l (Nat.lt_of_succ_lt_succ h)

theorem ap_tolist_aux [Nonempty α] (A : α → v → Prop) (l : List α) (n : Nat) :
    Ap (VECTOR_TYPE A (.Vector l)) (Ap (NUM n) (LIST_TYPE A (l.drop n))) VectorProg.tolist_aux_v := by
  induction d : l.length - n using Nat.strongRecOn generalizing n with
  | ind d ih =>
    have ih : n < l.length → _ := fun h => ih (l.length - (n + 1)) (by omega) (n + 1) rfl
    unfold VectorProg.tolist_aux_v at ih ⊢
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    refine ifE (p := l.length ≤ n) (numLe (Eval_length _ _ () A () (.Vector l) (varE rfl h1)) (varE rfl h2))
      (fun h => congrE (nilE rfl) (List.drop_of_length_le h).symm) (fun h => ?_)
    have h : n < l.length := Nat.lt_of_not_le h
    refine congrE (consE rfl (Eval_sub _ _ _ A n (.Vector l) (varE rfl h1) (varE rfl h2) h)
      (apE (apE (varE rfl (ih h)) (varE rfl h1)) (numAdd (varE rfl h2) (litNum 1 (by decide))))) ?_
    exact el_drop n l h

theorem c_toList [Nonempty α] (A : α → v → Prop) :
    Arrow (VECTOR_TYPE A) (LIST_TYPE A) mlvector.toList VectorProg.tolist_v := by
  refine clA fun w u h => ?_
  cases w with
  | Vector l => exact apE (apE (varE rfl (ap_tolist_aux A l 0)) (varE rfl h)) (litNum 0 (by decide))

theorem w2i64E {w : word64} (h : ml_translator.Eval env a (WORD w)) :
    ml_translator.Eval env (ast.Let (some (mlit "x")) (ast.App (ast.FromTo (ast.WordT ast.W64) ast.IntT) [a])
      (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT)
          [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 9223372036854775808)]) (ast.Var (Short (mlit "x")))
        (ast.App (ast.Arith ast.Sub ast.IntT)
          [ast.Var (Short (mlit "x")), ast.Lit (ast.IntLit 18446744073709551616)]))) (INT (w2i w)) := by
  have := Eval_w2i env a w h
  rw [if_neg (by rw [Aux.dimindex_64]; decide), if_pos Aux.dimindex_64, Aux.dimindex_64] at this
  exact this

/-! the first group of functions -/

theorem ap_intersperse (A : α → v → Prop) (c : α) : ∀ l,
    Ap (A c) (Ap (LIST_TYPE (APP_LIST_TYPE A) l) (APP_LIST_TYPE A (app_intersperse c l))) app_intersperse_v
  | [] => by
    unfold app_intersperse_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (ppNilE rfl)
  | [x] => by
    unfold app_intersperse_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    obtain rfl : w2 = _ := g2
    exact matV rfl rfl (matV rfl rfl (varE rfl g1))
  | x :: y :: l => by
    have ih := ap_intersperse A c (y :: l)
    unfold app_intersperse_v at ih ⊢
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, w3, w4, rfl, g3, g4⟩ := h2
    exact matV rfl rfl (matV rfl rfl (ppAppendE rfl
      (ppAppendE rfl (varE rfl g1) (ppListE rfl (consE rfl (varE rfl h1) (nilE rfl))))
      (apE (apE (varE rfl ih) (varE rfl h1)) (consE rfl (varE rfl g3) (varE rfl g4)))))

theorem c_intersperse [Nonempty α] (A : α → v → Prop) :
    Arrow A (Arrow (LIST_TYPE (APP_LIST_TYPE A)) (APP_LIST_TYPE A)) app_intersperse app_intersperse_v :=
  toArr2 (ap_intersperse A)

theorem c_list_wrap (A : α → v → Prop) :
    Arrow A (Arrow (APP_LIST_TYPE A) (Arrow A (APP_LIST_TYPE A))) app_list_wrap app_list_wrap_v :=
  clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 =>
    ppAppendE rfl (ppListE rfl (consE rfl (varE rfl h1) (nilE rfl)))
      (ppAppendE rfl (varE rfl h2) (ppListE rfl (consE rfl (varE rfl h3) (nilE rfl))))

/-- `app_list_wrap` with two literals -/
theorem wrapE {l r : mlstring} {t : app_list mlstring}
    (h : getName env.v (Short (mlit "app_list_wrap")) = some app_list_wrap_v)
    (ha : ml_translator.Eval env a (APP_LIST_TYPE STRING_TYPE t)) :
    ml_translator.Eval env (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp
      [ast.Var (Short (mlit "app_list_wrap")), ast.Lit (ast.StrLit l)], a], ast.Lit (ast.StrLit r)])
      (APP_LIST_TYPE STRING_TYPE (app_list_wrap l t r)) :=
  apE (apE (apE (varE h (arr3 (c_list_wrap STRING_TYPE))) (strE _)) ha) (strE _)

theorem c_paren_contents :
    Arrow PP_DATA_TYPE (APP_LIST_TYPE STRING_TYPE) pp_paren_contents pp_paren_contents_v := by
  refine clA fun p u h => ?_
  cases p with
  | PP_Data p l =>
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h
    exact matV rfl rfl (iteE (varE rfl g1) (fun _ => wrapE rfl (varE rfl g2)) (fun _ => varE rfl g2))

theorem getWrite (n : mlstring) (u : v) : getName (write n u env).v (Short n) = some u := by
  rw [getName_eq]
  exact (nsLookup_nsBind_compute n u env.v n n (Short n)).1.trans (if_pos rfl)

/-- the search for the next character to escape -/
theorem findiE {s : mlstring} {i : Nat}
    (h1 : getName env.v (Long (mlit "String") (Short (mlit "findi"))) = some StringProg.str_findi_v)
    (h2 : ∀ u, getName (write (mlit "v1") u env).v (Long (mlit "Option") (Short (mlit "isSome"))) =
      some OptionProg.is_some_v)
    (h3 : ∀ u, getName (write (mlit "v1") u env).v (Long (mlit "String") (Short (mlit "char_escape_seq"))) =
      some StringProg.char_escape_seq_v)
    (ha : ml_translator.Eval env a (NUM i)) (hb : ml_translator.Eval env b (STRING_TYPE s)) :
    ml_translator.Eval env (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp
      [ast.Var (Long (mlit "String") (Short (mlit "findi"))),
        ast.Fun (mlit "v1") (ast.App ast.Opapp [ast.Var (Long (mlit "Option") (Short (mlit "isSome"))),
          ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "char_escape_seq"))),
            ast.Var (Short (mlit "v1"))]])], a], b])
      (OPTION_TYPE NUM (str_findi (fun c => IS_SOME (char_escape_seq c)) i s)) := by
  refine apE (apE (apE (varE h1 (ap_findi _ s i)) (funA fun c u h => ?_)) ha) hb
  refine congrE (T := BOOL) (apE (varE (h2 u) (arr1 (x := char_escape_seq c) (is_some_cert STRING_TYPE)))
    (apE (varE (h3 u) (arr1 c_char_escape_seq)) (varE (getWrite _ u) h))) ?_
  cases char_escape_seq c <;> simp [IS_SOME]

theorem ap_escape_str(s : mlstring) (i : Nat) (hi : i ≤ strlen s) :
    Ap (NUM i) (Ap (STRING_TYPE s) (APP_LIST_TYPE STRING_TYPE (escape_str_app_list i s)))
      escape_str_app_list_v := by
  induction d : strlen s - i using Nat.strongRecOn generalizing i with
  | ind d ih =>
    have ih : ∀ j, i ≤ j → j < strlen s → _ :=
      fun j h1 h2 => ih (strlen s - (j + 1)) (by omega) (j + 1) (by omega) rfl
    rw [escape_str_app_list]
    unfold escape_str_app_list_v at ih ⊢
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    cases he : str_findi (fun c => IS_SOME (char_escape_seq c)) i s with
    | none =>
      exact optNone he rfl rfl (findiE rfl (fun _ => rfl) (fun _ => rfl) (varE rfl h1) (varE rfl h2)) (ppListE rfl (consE rfl
        (substrE (varE rfl h2) (varE rfl h1) (numSub hi (strlenE (varE rfl h2)) (varE rfl h1)) (by omega))
        (nilE rfl)))
    | some j =>
      obtain ⟨hj1, hj2⟩ := str_findi_range _ _ _ _ he
      dsimp only
      rw [if_pos ⟨hj1, hj2⟩]
      refine optSome he rfl rfl (findiE rfl (fun _ => rfl) (fun _ => rfl) (varE rfl h1) (varE rfl h2))
        fun u3 h3 => ?_
      refine ppAppendE rfl (ppListE rfl (consE rfl
        (substrE (varE rfl h2) (varE rfl h1) (numSub hj1 (varE rfl h3) (varE rfl h1)) (by omega))
        (consE rfl ?_ (nilE rfl))))
        (apE (apE (varE rfl (ih j hj1 hj2)) (numAdd (varE rfl h3) (litNum 1 (by decide)))) (varE rfl h2))
      cases hq : char_escape_seq (strsub s j) with
      | none =>
        exact optNone hq rfl rfl (apE (varE rfl (arr1 (x := strsub s j) c_char_escape_seq))
          (strsubE (varE rfl h2) (varE rfl h3) hj2)) (strE _)
      | some t =>
        exact optSome hq rfl rfl (apE (varE rfl (arr1 (x := strsub s j) c_char_escape_seq))
          (strsubE (varE rfl h2) (varE rfl h3) hj2)) fun u4 h4 => varE rfl h4

theorem c_contents : Arrow PP_DATA_TYPE (APP_LIST_TYPE STRING_TYPE) pp_contents pp_contents_v := by
  refine clA fun p u h => ?_
  cases p with
  | PP_Data p l =>
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h
    exact matV rfl rfl (varE rfl g2)

theorem c_no_parens : Arrow PP_DATA_TYPE PP_DATA_TYPE pp_no_parens pp_no_parens_v :=
  clA fun _ _ h => ppConE rfl falseE (apE (varE rfl (arr1 c_contents)) (varE rfl h))

theorem c_token : Arrow STRING_TYPE PP_DATA_TYPE pp_token pp_token_v :=
  clA fun _ _ h => ppConE rfl falseE (ppListE rfl (consE rfl (varE rfl h) (nilE rfl)))

theorem c_paren_tuple : Arrow (LIST_TYPE PP_DATA_TYPE) PP_DATA_TYPE pp_paren_tuple pp_paren_tuple_v :=
  clA fun l _ h => ppConE rfl falseE (wrapE rfl
    (apE (apE (varE rfl (ap_intersperse STRING_TYPE _ _)) (strE _))
      (apE (apE (varE rfl (map_cert pp_contents l)) (varE rfl c_contents)) (varE rfl h))))

theorem c_spaced_block : Arrow (LIST_TYPE PP_DATA_TYPE) PP_DATA_TYPE pp_spaced_block pp_spaced_block_v :=
  clA fun l _ h => ppConE rfl (numGt (apE (varE rfl (arr1 c_List_length)) (varE rfl h)) (litNum 1 (by decide)))
    (apE (apE (varE rfl (ap_intersperse STRING_TYPE _ _)) (strE _))
      (apE (apE (varE rfl (map_cert pp_paren_contents l)) (varE rfl c_paren_contents)) (varE rfl h)))

theorem c_app_block :
    Arrow STRING_TYPE (Arrow (LIST_TYPE PP_DATA_TYPE) PP_DATA_TYPE) pp_app_block pp_app_block_v :=
  clA fun n _ h1 => funA fun l _ h2 => apE (varE rfl (arr1 (x := pp_token n :: l) c_spaced_block))
    (consE rfl (apE (varE rfl (arr1 c_token)) (varE rfl h1)) (varE rfl h2))

theorem c_val_eq (A : α → v → Prop) :
    Arrow STRING_TYPE (Arrow (Arrow A PP_DATA_TYPE) (Arrow A (Arrow STRING_TYPE PP_DATA_TYPE)))
      pp_val_eq pp_val_eq_v_0 :=
  clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => funA fun _ _ h4 =>
    ppConE rfl falseE (ppAppendE rfl
      (ppListE rfl (consE rfl (strE _) (consE rfl (varE rfl h1) (consE rfl (strE _) (nilE rfl)))))
      (ppAppendE rfl (apE (varE rfl (arr1 c_contents)) (apE (varE rfl (arr1 h2)) (varE rfl h3)))
        (ppListE rfl (consE rfl (strE _) (consE rfl (varE rfl h4) (consE rfl (strE _) (nilE rfl)))))))

theorem c_val_hidden_type :
    Arrow STRING_TYPE (Arrow STRING_TYPE PP_DATA_TYPE) pp_val_hidden_type pp_val_hidden_type_v :=
  clA fun _ _ h1 => funA fun _ _ h2 => ppConE rfl falseE (ppListE rfl (consE rfl (strE _)
    (consE rfl (varE rfl h1) (consE rfl (strE _) (consE rfl (varE rfl h2) (consE rfl (strE _) (nilE rfl)))))))

theorem c_failure_message : Arrow STRING_TYPE PP_DATA_TYPE pp_failure_message pp_failure_message_v :=
  clA fun _ _ h => ppConE rfl falseE (ppListE rfl (consE rfl (strE _)
    (consE rfl (varE rfl h) (consE rfl (strE _) (nilE rfl)))))

theorem c_unprintable : Arrow STRING_TYPE PP_DATA_TYPE pp_unprintable pp_unprintable_v :=
  clA fun _ _ h => ppConE rfl falseE (ppListE rfl (consE rfl (strE _)
    (consE rfl (varE rfl h) (consE rfl (strE _) (nilE rfl)))))

theorem c_pp_list (A : α → v → Prop) :
    Arrow (Arrow A PP_DATA_TYPE) (Arrow (LIST_TYPE A) PP_DATA_TYPE) pp_list pp_list_v :=
  clA fun f _ h1 => funA fun l _ h2 => ppConE rfl falseE (wrapE rfl
    (apE (apE (varE rfl (ap_intersperse STRING_TYPE _ _)) (strE _))
      (apE (apE (varE rfl (map_cert (A := A) (fun x => pp_contents (f x)) l))
        (funA fun _ _ h => apE (varE rfl (arr1 c_contents)) (apE (varE rfl (arr1 h1)) (varE rfl h))))
        (varE rfl h2))))

theorem c_pp_bool : Arrow BOOL PP_DATA_TYPE pp_bool pp_bool_v :=
  clA fun _ _ h => ppConE rfl falseE (ppListE rfl (consE rfl
    (iteE (varE rfl h) (fun _ => strE _) (fun _ => strE _)) (nilE rfl)))

theorem c_pp_char : Arrow CHAR PP_DATA_TYPE pp_char pp_char_v := by
  refine clA fun c u h => ?_
  refine ppConE rfl falseE (ppListE rfl (consE rfl (strE _) (consE rfl ?_ (consE rfl (strE _) (nilE rfl)))))
  cases hq : char_escape_seq c with
  | none =>
    exact optNone hq rfl rfl (apE (varE rfl (arr1 c_char_escape_seq)) (varE rfl h))
      (implodeE (consE rfl (varE rfl h) (nilE rfl)))
  | some t =>
    exact optSome hq rfl rfl (apE (varE rfl (arr1 c_char_escape_seq)) (varE rfl h)) fun u4 h4 => varE rfl h4

theorem c_pp_string : Arrow STRING_TYPE PP_DATA_TYPE pp_string pp_string_v :=
  clA fun s _ h => ppConE rfl falseE (wrapE rfl
    (apE (apE (varE rfl (ap_escape_str s 0 (Nat.zero_le _))) (litNum 0 (by decide))) (varE rfl h)))

/-- `app_block` with a literal name, called by its short name -/
theorem blockE {n : mlstring} {l : List pp_data} {f : «namespace».id mlstring mlstring}
    (h : getName env.v f = some pp_app_block_v)
    (ha : ml_translator.Eval env a (LIST_TYPE PP_DATA_TYPE l)) :
    ml_translator.Eval env (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var f, ast.Lit (ast.StrLit n)], a])
      (PP_DATA_TYPE (pp_app_block n l)) :=
  apE (apE (varE h (arr2 c_app_block)) (strE _)) ha

/-- `token` with a literal -/
theorem tokenE {n : mlstring} {f : «namespace».id mlstring mlstring} (h : getName env.v f = some pp_token_v) :
    ml_translator.Eval env (ast.App ast.Opapp [ast.Var f, ast.Lit (ast.StrLit n)])
      (PP_DATA_TYPE (pp_token n)) :=
  apE (varE h (arr1 c_token)) (strE _)

theorem ap_pp_app_list (A : α → v → Prop) (f : α → pp_data) : ∀ l,
    Ap (Arrow A PP_DATA_TYPE f) (Ap (APP_LIST_TYPE A l) (PP_DATA_TYPE (pp_app_list f l))) pp_app_list_v
  | .List l => by
    unfold pp_app_list_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w, rfl, g⟩ := h2
    exact matV rfl rfl (blockE rfl (consE rfl
      (apE (apE (varE rfl (arr2 (c_pp_list A))) (varE rfl h1)) (varE rfl g)) (nilE rfl)))
  | .Append l r => by
    have ih1 := ap_pp_app_list A f l
    have ih2 := ap_pp_app_list A f r
    unfold pp_app_list_v at ih1 ih2 ⊢
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (blockE rfl (consE rfl (apE (apE (varE rfl ih1) (varE rfl h1)) (varE rfl g1))
      (consE rfl (apE (apE (varE rfl ih2) (varE rfl h1)) (varE rfl g2)) (nilE rfl))))
  | .Nil => by
    unfold pp_app_list_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (tokenE rfl)

theorem c_pp_app_list (A : α → v → Prop) :
    Arrow (Arrow A PP_DATA_TYPE) (Arrow (APP_LIST_TYPE A) PP_DATA_TYPE) pp_app_list pp_app_list_v :=
  toArr2 (ap_pp_app_list A)

theorem c_pp_pp_data : Arrow PP_DATA_TYPE PP_DATA_TYPE pp_pp_data pp_pp_data_v := by
  refine clA fun p u h => ?_
  cases p with
  | PP_Data p l =>
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h
    exact matV rfl rfl (blockE rfl (consE rfl (apE (varE rfl (arr1 c_pp_bool)) (varE rfl g1))
      (consE rfl (apE (apE (varE rfl (ap_pp_app_list STRING_TYPE pp_string l)) (varE rfl c_pp_string))
        (varE rfl g2)) (nilE rfl))))

theorem c_pp_vector [Nonempty α] (A : α → v → Prop) :
    Arrow (Arrow A PP_DATA_TYPE) (Arrow (VECTOR_TYPE A) PP_DATA_TYPE) pp_vector pp_vector_v :=
  clA fun _ _ h1 => funA fun _ _ h2 => blockE rfl (consE rfl
    (apE (apE (varE rfl (arr2 (c_pp_list A))) (varE rfl h1))
      (apE (varE rfl (arr1 (c_toList A))) (varE rfl h2))) (nilE rfl))

/-- the wrapper of a function, called by a name -/
theorem renE {A : α → v → Prop} {B : β → v → Prop} {f : α → β} {w : v} {env : sem_env v}
    {n : «namespace».id mlstring mlstring} (h : Arrow A B f w)
    (hn : ∀ u, getName (write (mlit "v1_x_") u env).v n = some w) :
    Arrow A B f (Closure env (mlit "v1_x_") (ast.App ast.Opapp [ast.Var n, ast.Var (Short (mlit "v1_x_"))])) :=
  clA fun _ u hu => apE (varE (hn u) (arr1 h)) (varE (getWrite _ u) hu)

theorem c_pp_int : Arrow INT PP_DATA_TYPE pp_int pp_int_v :=
  clA fun i _ h => apE (varE rfl (arr1 (x := mlint.toString i) c_token))
    (apE (varE rfl (arr1 c_Int_toString)) (varE rfl h))

theorem c_pp_word8 : Arrow (WORD (α := Fin 8)) PP_DATA_TYPE pp_word8 pp_word8_v :=
  clA fun _ _ h => blockE rfl (consE rfl (apE (varE rfl (arr1 c_pp_int)) (w2iE (varE rfl h))) (nilE rfl))

theorem c_pp_word64 : Arrow (WORD (α := Fin 64)) PP_DATA_TYPE pp_word64 pp_word64_v :=
  clA fun _ _ h => blockE rfl (consE rfl (apE (varE rfl (arr1 c_pp_int)) (w2i64E (varE rfl h))) (nilE rfl))

end Aux.MCUPartB
end
