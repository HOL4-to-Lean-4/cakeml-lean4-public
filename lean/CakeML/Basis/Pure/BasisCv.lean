-- Translation of CakeML `basis/pure/basis_cvScript.sml` (milestone 7).
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlsexp
import CakeML.Misc.Misc
import CakeML.Prelude.Cv
import CakeML.Aux.M7PartC.Trie
import CakeML.Prelude.RichList

noncomputable section
open Classical
namespace basis_cv
open HOL mlstring misc mlsexp
open _root_.Aux.M7PartC
open mlint (toChar exp_for_dec_enc)
set_option maxHeartbeats 1000000

/-! ### Encoders and decoders -/

/- HOL4: from_mlstring_mlstring_mlstring (implode v0) = cv$Pair (cv$Num 0) (from_list from_char v0) -/
def from_mlstring_mlstring_mlstring : mlstring → cv
  | .implode v0 => cv.Pair (cv.Num 0) (from_list from_char v0)
/- HOL4: ∀v. to_mlstring_mlstring v = implode (to_list to_char (cv_snd v)) -/
def to_mlstring_mlstring (v : cv) : mlstring :=
  implode (to_list to_char (cv_snd v))
/- HOL4: ∀f m. from_mlstring_fmap f m = from_string_fmap f (MAP_KEYS explode m) -/
def from_mlstring_fmap{α : Type} [Nonempty α] (f : α → cv) (m : fmap mlstring α) : cv :=
  from_string_fmap f (MAP_KEYS explode m)
/- HOL4: ∀t v. to_mlstring_fmap t v = MAP_KEYS implode (to_string_fmap t v) -/
def to_mlstring_fmap{α : Type} [Nonempty α] (t : cv → α) (v : cv) : fmap mlstring α :=
  MAP_KEYS implode (to_string_fmap t v)

mutual
/- HOL4: from_mlsexp_mlsexp_str_tree (Str v0) = cv$Pair (cv$Num 0) (from_mlstring_mlstring_mlstring v0) ∧
  from_mlsexp_mlsexp_str_tree (Trees v0) = cv$Pair (cv$Num 1) (from_list from_mlsexp_mlsexp_str_tree v0) ∧
  from_mlsexp_mlsexp_str_tree (GrabLine v0) = cv$Pair (cv$Num 2) (from_mlsexp_mlsexp_str_tree v0) -/
def from_mlsexp_mlsexp_str_tree : str_tree → cv
  | .Str v0 => cv.Pair (cv.Num 0) (from_mlstring_mlstring_mlstring v0)
  | .Trees v0 => cv.Pair (cv.Num 1) (from_mlsexp_mlsexp_str_tree___1 v0)
  | .GrabLine v0 => cv.Pair (cv.Num 2) (from_mlsexp_mlsexp_str_tree v0)
/- HOL4: ∀x. from_mlsexp_mlsexp_str_tree___1 x = from_mlsexp_mlsexp_str_tree_UNION (INR x) -/
def from_mlsexp_mlsexp_str_tree___1 : List str_tree → cv
  | [] => cv.Num 0
  | v0 :: v1 => cv.Pair (from_mlsexp_mlsexp_str_tree v0) (from_mlsexp_mlsexp_str_tree___1 v1)
end
/- HOL4: ∀x. from_mlsexp_mlsexp_str_tree x = from_mlsexp_mlsexp_str_tree_UNION (INL x) -/
/- HOL4: ∀x. from_mlsexp_mlsexp_str_tree___1 x = from_mlsexp_mlsexp_str_tree_UNION (INR x) -/
def from_mlsexp_mlsexp_str_tree_UNION : str_tree ⊕ List str_tree → cv
  | .inl x => from_mlsexp_mlsexp_str_tree x
  | .inr x => from_mlsexp_mlsexp_str_tree___1 x

mutual
/- HOL4: to_mlsexp_str_tree v =
  if cv_has_shape [SOME 1] v then Trees (to_list to_mlsexp_str_tree (cv_snd v))
  else if cv_has_shape [SOME 2] v then GrabLine (to_mlsexp_str_tree (cv_snd v))
  else Str (to_mlstring_mlstring (cv_snd v)) -/
def to_mlsexp_str_tree (v : cv) : str_tree :=
  if _h : cv_has_shape [some 1] v then Trees (to_mlsexp_str_tree___1 (cv_snd v)) else if _h : cv_has_shape [some 2] v then GrabLine (to_mlsexp_str_tree (cv_snd v)) else Str (to_mlstring_mlstring (cv_snd v))
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x. to_mlsexp_str_tree___1 x = OUTR (to_mlsexp_str_tree_UNION (INR x)) -/
def to_mlsexp_str_tree___1 (v : cv) : List str_tree :=
  if _h : cv_has_shape [none] v then to_mlsexp_str_tree (cv_fst v) :: to_mlsexp_str_tree___1 (cv_snd v) else []
termination_by sizeOf v
decreasing_by all_goals cv_smaller
end
/- HOL4: ∀x. to_mlsexp_str_tree x = OUTL (to_mlsexp_str_tree_UNION (INL x)) -/
/- HOL4: ∀x. to_mlsexp_str_tree___1 x = OUTR (to_mlsexp_str_tree_UNION (INR x)) -/
def to_mlsexp_str_tree_UNION : cv ⊕ cv → str_tree ⊕ List str_tree
  | .inl x => .inl (to_mlsexp_str_tree x)
  | .inr x => .inr (to_mlsexp_str_tree___1 x)

/- HOL4: from_mlsexp_mlsexp_pretty (Parenthesis v0) = cv$Pair (cv$Num 0) (from_mlsexp_mlsexp_pretty v0) ∧
  from_mlsexp_mlsexp_pretty (String v0) = cv$Pair (cv$Num 1) (from_mlstring_mlstring_mlstring v0) ∧
  from_mlsexp_mlsexp_pretty (Append v0 v1 v2) =
  cv$Pair (cv$Num 2) (cv$Pair (from_mlsexp_mlsexp_pretty v0) (cv$Pair (b2c v1) (from_mlsexp_mlsexp_pretty v2))) ∧
  from_mlsexp_mlsexp_pretty (Size v0 v1) = cv$Pair (cv$Num 3) (cv$Pair (cv$Num v0) (from_mlsexp_mlsexp_pretty v1)) -/
def from_mlsexp_mlsexp_pretty : pretty → cv
  | .Parenthesis v0 => cv.Pair (cv.Num 0) (from_mlsexp_mlsexp_pretty v0)
  | .String v0 => cv.Pair (cv.Num 1) (from_mlstring_mlstring_mlstring v0)
  | .Append v0 v1 v2 => cv.Pair (cv.Num 2) (cv.Pair (from_mlsexp_mlsexp_pretty v0) (cv.Pair (b2c v1) (from_mlsexp_mlsexp_pretty v2)))
  | .Size v0 v1 => cv.Pair (cv.Num 3) (cv.Pair (cv.Num v0) (from_mlsexp_mlsexp_pretty v1))
/- HOL4: to_mlsexp_pretty v =
  if cv_has_shape [SOME 0] v then Parenthesis (to_mlsexp_pretty (cv_snd v))
  else if cv_has_shape [SOME 2; NONE; NONE] v then
    Append (to_mlsexp_pretty (cv_fst (cv_snd v))) (cv$c2b (cv_fst (cv_snd (cv_snd v))))
      (to_mlsexp_pretty (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 3; NONE] v then Size (cv$c2n (cv_fst (cv_snd v))) (to_mlsexp_pretty (cv_snd (cv_snd v)))
  else String (to_mlstring_mlstring (cv_snd v)) -/
def to_mlsexp_pretty (v : cv) : pretty :=
  if _h : cv_has_shape [some 0] v then pretty.Parenthesis (to_mlsexp_pretty (cv_snd v)) else if _h : cv_has_shape [some 2, none, none] v then pretty.Append (to_mlsexp_pretty (cv_fst (cv_snd v))) (c2b (cv_fst (cv_snd (cv_snd v)))) (to_mlsexp_pretty (cv_snd (cv_snd (cv_snd v)))) else if _h : cv_has_shape [some 3, none] v then pretty.Size (c2n (cv_fst (cv_snd v))) (to_mlsexp_pretty (cv_snd (cv_snd v))) else pretty.String (to_mlstring_mlstring (cv_snd v))
termination_by sizeOf v
decreasing_by all_goals cv_smaller

/- HOL4: from_misc_misc_app_list f0 (List v0) = cv$Pair (cv$Num 0) (from_list f0 v0) ∧
  from_misc_misc_app_list f0 (Append v0 v1) =
  cv$Pair (cv$Num 1) (cv$Pair (from_misc_misc_app_list f0 v0) (from_misc_misc_app_list f0 v1)) ∧
  from_misc_misc_app_list f0 Nil = cv$Num 2 -/
def from_misc_misc_app_list {α : Type} (f0 : α → cv) : app_list α → cv
  | .List v0 => cv.Pair (cv.Num 0) (from_list f0 v0)
  | .Append v0 v1 => cv.Pair (cv.Num 1) (cv.Pair (from_misc_misc_app_list f0 v0) (from_misc_misc_app_list f0 v1))
  | .Nil => cv.Num 2
/- HOL4: to_misc_app_list t0 v =
  if cv_has_shape [SOME 1; NONE] v then
    Append (to_misc_app_list t0 (cv_fst (cv_snd v))) (to_misc_app_list t0 (cv_snd (cv_snd v)))
  else if cv_has_shape [NONE] v then List (to_list t0 (cv_snd v))
  else Nil -/
def to_misc_app_list{α : Type} (t0 : cv → α) (v : cv) : app_list α :=
  if _h : cv_has_shape [some 1, none] v then app_list.Append (to_misc_app_list t0 (cv_fst (cv_snd v))) (to_misc_app_list t0 (cv_snd (cv_snd v))) else if _h : cv_has_shape [none] v then app_list.List (to_list t0 (cv_snd v)) else app_list.Nil
termination_by sizeOf v
decreasing_by all_goals cv_smaller
/- HOL4: ∀x x0. to_misc_app_list x x0 = to_misc_app_list_tupled (x,x0) -/
def to_misc_app_list_tupled {α : Type} (x : (cv → α) × cv) : app_list α := to_misc_app_list x.1 x.2

/-! ### Preconditions -/

/- HOL4: ∀v n. (∀v0. v = implode v0 ⇒ n < STRLEN v0) ⇒ strsub_pre v n -/
inductive strsub_pre : mlstring → Nat → Prop
  | rule : ∀ v n, (∀ v0, v = implode v0 → n < STRLEN v0) → strsub_pre v n

/- HOL4: ∀digit. (digit < 10 ⇒ ORD #"0" + digit < 256) ∧ (¬(digit < 10) ⇒ ORD #"A" + digit < 266) ⇒ mlint_toChar_pre digit -/
inductive mlint_toChar_pre : Nat → Prop
  | rule : ∀ digit, (digit < 10 → ORD (chr '0') + digit < 256) ∧ (¬ digit < 10 → ORD (chr 'A') + digit < 266) →
      mlint_toChar_pre digit

/- HOL4: ∀i v k acc.
    (v = 0 ⇒ mlint_num_to_chars_pre (i DIV 100000000) exp_for_dec_enc (i MOD 100000000 + k) acc) ∧
    (∀n. v = SUC n ⇒
         (k < 10 ∧ i = 0 ⇒ mlint_toChar_pre k) ∧
         ((i = 0 ⇒ ¬(k < 10)) ⇒
          mlint_toChar_pre (k MOD 10) ∧ mlint_num_to_chars_pre i n (k DIV 10) (STRING (toChar (k MOD 10)) acc))) ⇒
    mlint_num_to_chars_pre i v k acc -/
inductive mlint_num_to_chars_pre : Nat → Nat → Nat → string → Prop
  | rule : ∀ i v k acc,
      (v = 0 → mlint_num_to_chars_pre (i / 100000000) exp_for_dec_enc (i % 100000000 + k) acc) →
      (∀ n, v = n + 1 → k < 10 ∧ i = 0 → mlint_toChar_pre k) →
      (∀ n, v = n + 1 → (i = 0 → ¬ k < 10) → mlint_toChar_pre (k % 10)) →
      (∀ n, v = n + 1 → (i = 0 → ¬ k < 10) →
        mlint_num_to_chars_pre i n (k / 10) (toChar (k % 10) :: acc)) →
      mlint_num_to_chars_pre i v k acc

/-! ### Translated functions -/

/- HOL4: ∀x_v. MAP_lam_mlstring_CASE_lam x_v = MAP (λv0. case v0 of implode v1 => v1) x_v -/
def MAP_lam_mlstring_CASE_lam (x_v : List mlstring) : List string :=
  List.map (fun v0 => match v0 with | implode v1 => v1) x_v
/- HOL4: ∀cv_x_v.
    cv_MAP_lam_mlstring_CASE_lam cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_snd (cv_fst cv_x_v)) (cv$Num 0))
         (cv_MAP_lam_mlstring_CASE_lam (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_mlstring_CASE_lam (cv_x_v : cv) : cv :=
  if _h : c2b (cv_ispair cv_x_v) then cv.Pair (if _h : c2b (cv_ispair (cv_fst cv_x_v)) then cv_snd (cv_fst cv_x_v) else cv.Num 0) (cv_MAP_lam_mlstring_CASE_lam (cv_snd cv_x_v)) else cv.Num 0
termination_by sizeOf cv_x_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_v.
    cv_sptree_fromAList cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_insert (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)) (cv_sptree_fromAList (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 0) -/
def cv_sptree_fromAList (cv_v : cv) : cv :=
  if _h : c2b (cv_ispair cv_v) then if _h : c2b (cv_ispair (cv_fst cv_v)) then cv_insert (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)) (cv_sptree_fromAList (cv_snd cv_v)) else cv.Num 0 else cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_v.
    cv_rich_list_MAX_LIST cv_v =
    cv_if (cv_ispair cv_v) (cv_max (cv_fst cv_v) (cv_rich_list_MAX_LIST (cv_snd cv_v))) (cv$Num 0) -/
def cv_rich_list_MAX_LIST (cv_v : cv) : cv :=
  if _h : c2b (cv_ispair cv_v) then cv_max (cv_fst cv_v) (cv_rich_list_MAX_LIST (cv_snd cv_v)) else cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_v cv_n. cv_mlstring_strsub cv_v cv_n = cv_if (cv_ispair cv_v) (cv_EL cv_n (cv_snd cv_v)) (cv$Num 0) -/
def cv_mlstring_strsub (cv_v : cv) (cv_n : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_EL cv_n (cv_snd cv_v)) (cv.Num 0)
/- HOL4: ∀cv_v. cv_mlstring_strlen cv_v = cv_if (cv_ispair cv_v) (cv_LENGTH (cv_snd cv_v)) (cv$Num 0) -/
def cv_mlstring_strlen (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_LENGTH (cv_snd cv_v)) (cv.Num 0)
/- HOL4: ∀cv_v. cv_mlstring_explode cv_v = cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0) -/
def cv_mlstring_explode (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)
/- HOL4: ∀cv_s1 cv_s2.
    cv_mlstring_strcat cv_s1 cv_s2 =
    cv$Pair (cv$Num 0) (cv_APPEND (cv_mlstring_explode cv_s1) (cv_mlstring_explode cv_s2)) -/
def cv_mlstring_strcat (cv_s1 : cv) (cv_s2 : cv) : cv :=
  cv.Pair (cv.Num 0) (cv_APPEND (cv_mlstring_explode cv_s1) (cv_mlstring_explode cv_s2))
/- HOL4: ∀cv_l. cv_mlstring_concat cv_l = cv$Pair (cv$Num 0) (cv_FLAT (cv_MAP_lam_mlstring_CASE_lam cv_l)) -/
def cv_mlstring_concat (cv_l : cv) : cv :=
  cv.Pair (cv.Num 0) (cv_FLAT (cv_MAP_lam_mlstring_CASE_lam cv_l))
/- HOL4: ∀cv_c. cv_mlstring_chr_to_str cv_c = cv$Pair (cv$Num 0) (cv$Pair cv_c (cv$Num 0)) -/
def cv_mlstring_chr_to_str (cv_c : cv) : cv :=
  cv.Pair (cv.Num 0) (cv.Pair cv_c (cv.Num 0))
/- HOL4: ∀cv_digit.
    cv_mlint_toChar cv_digit =
    cv_if (cv_lt cv_digit (cv$Num 10)) (cv_add (cv$Num 48) cv_digit) (cv_sub (cv_add (cv$Num 65) cv_digit) (cv$Num 10)) -/
def cv_mlint_toChar (cv_digit : cv) : cv :=
  cv_if (cv_lt cv_digit (cv.Num 10)) (cv_add (cv.Num 48) cv_digit) (cv_sub (cv_add (cv.Num 65) cv_digit) (cv.Num 10))

theorem Aux.c2b_Num (n : Nat) : c2b (cv.Num n) ↔ n ≠ 0 := by
  constructor
  · rintro ⟨k, hk⟩; cases hk; omega
  · intro h; exact ⟨n - 1, by congr; omega⟩
def Aux.digits_i : cv → Nat
  | .Num n => 2 * n
  | .Pair _ _ => 1
def Aux.digits_k : cv → Nat
  | .Num n => n
  | .Pair _ _ => 1
def Aux.digits_vk (i v k : cv) : Nat :=
  if i = cv.Num 0 then 2 * Aux.digits_k k + (if c2n v = 0 then 1 else 0) else c2n v
theorem Aux.digits_step {i v k : cv} (h : c2b (cv_lt (cv.Num 0) v))
    (h2 : ¬ c2b (if _h : c2b (cv_lt k (cv.Num 10)) then cv_eq i (cv.Num 0) else cv.Num 0)) :
    Aux.digits_vk i (cv_sub v (cv.Num 1)) (cv_div k (cv.Num 10)) < Aux.digits_vk i v k := by
  cases v with
  | Pair a b => simp [cv_lt, Aux.c2b_Num] at h
  | Num m =>
    have hm : 0 < m := by
      by_cases hm : 0 < m
      · exact hm
      · simp [cv_lt, hm, Aux.c2b_Num] at h
    by_cases hi : i = cv.Num 0
    · subst hi
      cases k with
      | Num n =>
        have hn : ¬ n < 10 := by
          intro hn
          apply h2
          simp [cv_lt, hn, cv_eq, b2c, Aux.c2b_Num]
        simp only [Aux.digits_vk, Aux.digits_k, cv_div, cv_sub, c2n]
        simp only [if_true]
        split <;> split <;> omega
      | Pair a b =>
        simp only [Aux.digits_vk, Aux.digits_k, cv_div, cv_sub, c2n]
        simp only [if_true]
        split <;> split <;> omega
    · simp only [Aux.digits_vk, if_neg hi, cv_sub, c2n]; omega
theorem Aux.digits_restart {i v k : cv} (h : ¬ c2b (cv_lt (cv.Num 0) v)) :
    Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)
      (Aux.digits_i (cv_div i (cv.Num 100000000)),
        Aux.digits_vk (cv_div i (cv.Num 100000000)) (cv.Num 8) (cv_add (cv_mod i (cv.Num 100000000)) k))
      (Aux.digits_i i, Aux.digits_vk i v k) := by
  have hv : c2n v = 0 := by
    cases v with
    | Pair a b => rfl
    | Num m =>
      by_cases hm : 0 < m
      · exact absurd ((Aux.c2b_Num _).2 (by simp [hm])) h
      · simp only [c2n]; omega
  cases i with
  | Pair a b => apply Prod.Lex.left; simp [Aux.digits_i, cv_div, c2n]
  | Num n =>
    by_cases hn : n = 0
    · subst hn
      have e : cv_div (cv.Num 0) (cv.Num 100000000) = cv.Num 0 := by simp [cv_div, c2n]
      rw [e]
      apply Prod.Lex.right
      simp only [Aux.digits_vk, if_true, hv]
      cases k <;> simp [Aux.digits_k, cv_add, cv_mod, c2n]
    · apply Prod.Lex.left
      simp only [Aux.digits_i, cv_div, c2n]
      have : n / 100000000 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      omega

/- HOL4: ∀cv_i cv_v cv_k cv_acc.
    cv_mlint_num_to_chars cv_i cv_v cv_k cv_acc =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (let
         cv0 = cv_sub cv_v (cv$Num 1)
       in
         cv_if (cv_if (cv_lt cv_k (cv$Num 10)) (cv_eq cv_i (cv$Num 0)) (cv$Num 0))
           (cv$Pair (cv_mlint_toChar cv_k) cv_acc)
           (cv_mlint_num_to_chars cv_i cv0 (cv_div cv_k (cv$Num 10))
              (cv$Pair (cv_mlint_toChar (cv_mod cv_k (cv$Num 10))) cv_acc)))
      (cv_mlint_num_to_chars (cv_div cv_i (cv$Num 100000000)) (cv$Num 8) (cv_add (cv_mod cv_i (cv$Num 100000000)) cv_k)
         cv_acc) -/
def cv_mlint_num_to_chars (cv_i : cv) (cv_v : cv) (cv_k : cv) (cv_acc : cv) : cv :=
  if _h : c2b (cv_lt (cv.Num 0) cv_v) then let cv0 := cv_sub cv_v (cv.Num 1); if _h : c2b (if _h : c2b (cv_lt cv_k (cv.Num 10)) then cv_eq cv_i (cv.Num 0) else cv.Num 0) then cv.Pair (cv_mlint_toChar cv_k) cv_acc else cv_mlint_num_to_chars cv_i cv0 (cv_div cv_k (cv.Num 10)) (cv.Pair (cv_mlint_toChar (cv_mod cv_k (cv.Num 10))) cv_acc) else cv_mlint_num_to_chars (cv_div cv_i (cv.Num 100000000)) (cv.Num 8) (cv_add (cv_mod cv_i (cv.Num 100000000)) cv_k) cv_acc
termination_by (Aux.digits_i cv_i, Aux.digits_vk cv_i cv_v cv_k)
decreasing_by
  · apply Prod.Lex.right
    exact Aux.digits_step (by assumption) (by assumption)
  · exact Aux.digits_restart (by assumption)
/- HOL4: ∀cv_i.
    cv_mlint_toString cv_i =
    cv_if (cv_if (cv_int_lt cv_i (cv$Num 0)) (cv$Num 0) (cv$Num 1))
      (cv$Pair (cv$Num 0) (cv_mlint_num_to_chars (cv_abs cv_i) (cv$Num 0) (cv$Num 0) (cv$Num 0)))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 126) (cv_mlint_num_to_chars (cv_abs cv_i) (cv$Num 0) (cv$Num 0) (cv$Num 0)))) -/
def cv_mlint_toString (cv_i : cv) : cv :=
  cv_if (cv_if (cv_int_lt cv_i (cv.Num 0)) (cv.Num 0) (cv.Num 1)) (cv.Pair (cv.Num 0) (cv_mlint_num_to_chars (cv_abs cv_i) (cv.Num 0) (cv.Num 0) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 126) (cv_mlint_num_to_chars (cv_abs cv_i) (cv.Num 0) (cv.Num 0) (cv.Num 0))))
/- HOL4: ∀cv_n. cv_mlint_num_to_str cv_n = cv_mlint_toString cv_n -/
def cv_mlint_num_to_str (cv_n : cv) : cv :=
  cv_mlint_toString cv_n

/- HOL4: ∀cv_m cv_k. cv_misc_tlookup cv_m cv_k = (let cv0 = cv_lookup cv_k cv_m in cv_if (cv_ispair cv0) (cv_snd cv0) cv_k) -/
def cv_misc_tlookup (cv_m : cv) (cv_k : cv) : cv :=
  let cv0 := cv_lookup cv_k cv_m; cv_if (cv_ispair cv0) (cv_snd cv0) cv_k
/- HOL4: ∀cv_v0 cv_v.
    cv_misc_SmartAppend cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv0)))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))
                           (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv0))))))
                  (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0))))))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv0)))
                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0)))))))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv0))) (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv0))))))
                  (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv0))))) (cv_snd cv0)) (cv$Num 0)) -/
def cv_misc_SmartAppend (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v; cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_fst cv0)) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv0))) (cv_if (cv_ispair (cv_snd cv0)) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0))))) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv0)))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst cv0))) (cv_snd (cv_snd (cv_fst cv0)))))) (cv_if (cv_ispair (cv_snd cv0)) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv0))) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv0))) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv0)))))) (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv0))))) (cv_snd cv0)) (cv.Num 0)
/- HOL4: ∀cv_x cv_y cv_z.
    cv_misc_max3 cv_x cv_y cv_z =
    cv_if (cv_lt cv_y cv_x) (cv_if (cv_lt cv_x cv_z) cv_z cv_x) (cv_if (cv_lt cv_y cv_z) cv_z cv_y) -/
def cv_misc_max3 (cv_x : cv) (cv_y : cv) (cv_z : cv) : cv :=
  cv_if (cv_lt cv_y cv_x) (cv_if (cv_lt cv_x cv_z) cv_z cv_x) (cv_if (cv_lt cv_y cv_z) cv_z cv_y)
/- HOL4: ∀cv_v cv_aux.
    cv_misc_append_aux cv_v cv_aux =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_misc_append_aux (cv_fst (cv_snd cv_v)) (cv_misc_append_aux (cv_snd (cv_snd cv_v)) cv_aux))
         (cv_APPEND (cv_snd cv_v) cv_aux)) cv_aux -/
def cv_misc_append_aux (cv_v : cv) (cv_aux : cv) : cv :=
  if _h : c2b (cv_ispair cv_v) then if _h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then cv_misc_append_aux (cv_fst (cv_snd cv_v)) (cv_misc_append_aux (cv_snd (cv_snd cv_v)) cv_aux) else cv_APPEND (cv_snd cv_v) cv_aux else cv_aux
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_l. cv_misc_append cv_l = cv_misc_append_aux cv_l (cv$Num 0) -/
def cv_misc_append (cv_l : cv) : cv :=
  cv_misc_append_aux cv_l (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_mlsexp_newlines cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv_fst cv_v)
               (cv$Pair (cv$Num 1) (cv_mlsexp_newlines (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
         (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_mlsexp_newlines (cv_v : cv) : cv :=
  if _h : c2b (cv_ispair cv_v) then if _h : c2b (cv_ispair (cv_snd cv_v)) then cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv_v) (cv.Pair (cv.Num 1) (cv_mlsexp_newlines (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))) else cv_fst cv_v else cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))
termination_by sizeOf cv_v
decreasing_by exact HOL.Aux.cv_rebuild_lt (by assumption) (by assumption)
mutual
/- HOL4: (∀cv_v.
     cv_mlsexp_v2pretty cv_v =
     cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 100000) (cv_mlsexp_v2pretty (cv_snd cv_v))))
          (cv$Pair (cv$Num 0) (cv_mlsexp_newlines (cv_mlsexp_vs2pretty (cv_snd cv_v)))))
       (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0))) ∧
  ∀cv_vs.
    cv_mlsexp_vs2pretty cv_vs =
    cv_if (cv_ispair cv_vs) (cv$Pair (cv_mlsexp_v2pretty (cv_fst cv_vs)) (cv_mlsexp_vs2pretty (cv_snd cv_vs)))
      (cv$Num 0) -/
def cv_mlsexp_v2pretty (cv_v : cv) : cv :=
  if _h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then if _h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then cv.Pair (cv.Num 3) (cv.Pair (cv.Num 100000) (cv_mlsexp_v2pretty (cv_snd cv_v))) else cv.Pair (cv.Num 0) (cv_mlsexp_newlines (cv_mlsexp_vs2pretty (cv_snd cv_v))) else if _h : c2b (cv_ispair cv_v) then cv.Pair (cv.Num 1) (cv_snd cv_v) else cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: (∀cv_v.
     cv_mlsexp_v2pretty cv_v =
     cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 100000) (cv_mlsexp_v2pretty (cv_snd cv_v))))
          (cv$Pair (cv$Num 0) (cv_mlsexp_newlines (cv_mlsexp_vs2pretty (cv_snd cv_v)))))
       (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0))) ∧
  ∀cv_vs.
    cv_mlsexp_vs2pretty cv_vs =
    cv_if (cv_ispair cv_vs) (cv$Pair (cv_mlsexp_v2pretty (cv_fst cv_vs)) (cv_mlsexp_vs2pretty (cv_snd cv_vs)))
      (cv$Num 0) -/
def cv_mlsexp_vs2pretty (cv_vs : cv) : cv :=
  if _h : c2b (cv_ispair cv_vs) then cv.Pair (cv_mlsexp_v2pretty (cv_fst cv_vs)) (cv_mlsexp_vs2pretty (cv_snd cv_vs)) else cv.Num 0
termination_by sizeOf cv_vs
decreasing_by all_goals cv_smaller
end
/- HOL4: ∀cv_v.
    cv_mlsexp_get_size cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_fst (cv_snd cv_v))
         (cv_add
            (cv_add (cv_mlsexp_get_size (cv_fst (cv_snd cv_v))) (cv_mlsexp_get_size (cv_snd (cv_snd (cv_snd cv_v)))))
            (cv$Num 1)))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_ispair cv_v) (cv_add (cv_mlsexp_get_size (cv_snd cv_v)) (cv$Num 2)) (cv$Num 0))) -/
def cv_mlsexp_get_size (cv_v : cv) : cv :=
  if _h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then if _h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then cv_fst (cv_snd cv_v) else cv_add (cv_add (cv_mlsexp_get_size (cv_fst (cv_snd cv_v))) (cv_mlsexp_get_size (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 1) else if _h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then cv.Num 0 else if _h : c2b (cv_ispair cv_v) then cv_add (cv_mlsexp_get_size (cv_snd cv_v)) (cv.Num 2) else cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_v.
    cv_mlsexp_get_next_size cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_fst (cv_snd cv_v)) (cv_mlsexp_get_next_size (cv_fst (cv_snd cv_v))))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_ispair cv_v) (cv_add (cv_mlsexp_get_next_size (cv_snd cv_v)) (cv$Num 2)) (cv$Num 0))) -/
def cv_mlsexp_get_next_size (cv_v : cv) : cv :=
  if _h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then if _h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then cv_fst (cv_snd cv_v) else cv_mlsexp_get_next_size (cv_fst (cv_snd cv_v)) else if _h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then cv.Num 0 else if _h : c2b (cv_ispair cv_v) then cv_add (cv_mlsexp_get_next_size (cv_snd cv_v)) (cv.Num 2) else cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_v.
    cv_mlsexp_annotate cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_mlsexp_annotate (cv_snd (cv_snd cv_v)))))
         (let
            cv0 = cv_mlsexp_annotate (cv_fst (cv_snd cv_v));
            cv1 = cv_mlsexp_annotate (cv_snd (cv_snd (cv_snd cv_v)))
          in
            cv$Pair (cv$Num 2) (cv$Pair cv0 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) cv1))))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv$Pair (cv$Num 3) (cv$Pair (cv_mlstring_strlen (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v))))
         (cv_if (cv_ispair cv_v)
            (let
               cv0 = cv_mlsexp_annotate (cv_snd cv_v)
             in
               cv$Pair (cv$Num 3) (cv$Pair (cv_add (cv_mlsexp_get_size cv0) (cv$Num 2)) (cv$Pair (cv$Num 0) cv0)))
            (cv$Num 0))) -/
def cv_mlsexp_annotate (cv_v : cv) : cv :=
  if _h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then if _h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_mlsexp_annotate (cv_snd (cv_snd cv_v)))) else let cv0 := cv_mlsexp_annotate (cv_fst (cv_snd cv_v)); let cv1 := cv_mlsexp_annotate (cv_snd (cv_snd (cv_snd cv_v))); cv.Pair (cv.Num 2) (cv.Pair cv0 (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) cv1)) else if _h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then cv.Pair (cv.Num 3) (cv.Pair (cv_mlstring_strlen (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v))) else if _h : c2b (cv_ispair cv_v) then let cv0 := cv_mlsexp_annotate (cv_snd cv_v); cv.Pair (cv.Num 3) (cv.Pair (cv_add (cv_mlsexp_get_size cv0) (cv.Num 2)) (cv.Pair (cv.Num 0) cv0)) else cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_v.
    cv_mlsexp_remove_all cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_mlsexp_remove_all (cv_snd (cv_snd cv_v)))
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv_mlsexp_remove_all (cv_fst (cv_snd cv_v)))
               (cv$Pair (cv$Num 0) (cv_mlsexp_remove_all (cv_snd (cv_snd (cv_snd cv_v))))))))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v))
         (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_mlsexp_remove_all (cv_snd cv_v))) (cv$Num 0))) -/
def cv_mlsexp_remove_all (cv_v : cv) : cv :=
  if _h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then if _h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then cv_mlsexp_remove_all (cv_snd (cv_snd cv_v)) else cv.Pair (cv.Num 2) (cv.Pair (cv_mlsexp_remove_all (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 0) (cv_mlsexp_remove_all (cv_snd (cv_snd (cv_snd cv_v)))))) else if _h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then cv.Pair (cv.Num 1) (cv_snd cv_v) else if _h : c2b (cv_ispair cv_v) then cv.Pair (cv.Num 0) (cv_mlsexp_remove_all (cv_snd cv_v)) else cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_v cv_k cv_i.
    cv_mlsexp_smart_remove cv_i cv_k cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv_add cv_k (cv_fst (cv_snd cv_v))) (cv$Num 70)) (cv_mlsexp_remove_all (cv_snd (cv_snd cv_v)))
            (cv_mlsexp_smart_remove cv_i cv_k (cv_snd (cv_snd cv_v))))
         (let
            cv0 = cv_mlsexp_get_size (cv_fst (cv_snd cv_v));
            cv1 = cv_mlsexp_get_next_size (cv_snd (cv_snd (cv_snd cv_v)))
          in
            cv_if (cv_lt (cv_add (cv_add cv_k cv0) cv1) (cv$Num 50))
              (cv$Pair (cv$Num 2)
                 (cv$Pair (cv_mlsexp_smart_remove cv_i cv_k (cv_fst (cv_snd cv_v)))
                    (cv$Pair (cv$Num 0) (cv_mlsexp_smart_remove cv_i (cv_add cv_k cv0) (cv_snd (cv_snd (cv_snd cv_v)))))))
              (cv$Pair (cv$Num 2)
                 (cv$Pair (cv_mlsexp_smart_remove cv_i cv_k (cv_fst (cv_snd cv_v)))
                    (cv$Pair (cv$Num 1) (cv_mlsexp_smart_remove cv_i cv_i (cv_snd (cv_snd (cv_snd cv_v)))))))))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v))
         (cv_if (cv_ispair cv_v)
            (cv$Pair (cv$Num 0) (cv_mlsexp_smart_remove (cv_add cv_i (cv$Num 1)) (cv_add cv_k (cv$Num 1)) (cv_snd cv_v)))
            (cv$Num 0))) -/
def cv_mlsexp_smart_remove (cv_i : cv) (cv_k : cv) (cv_v : cv) : cv :=
  if _h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then if _h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then if _h : c2b (cv_lt (cv_add cv_k (cv_fst (cv_snd cv_v))) (cv.Num 70)) then cv_mlsexp_remove_all (cv_snd (cv_snd cv_v)) else cv_mlsexp_smart_remove cv_i cv_k (cv_snd (cv_snd cv_v)) else let cv0 := cv_mlsexp_get_size (cv_fst (cv_snd cv_v)); let cv1 := cv_mlsexp_get_next_size (cv_snd (cv_snd (cv_snd cv_v))); if _h : c2b (cv_lt (cv_add (cv_add cv_k cv0) cv1) (cv.Num 50)) then cv.Pair (cv.Num 2) (cv.Pair (cv_mlsexp_smart_remove cv_i cv_k (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 0) (cv_mlsexp_smart_remove cv_i (cv_add cv_k cv0) (cv_snd (cv_snd (cv_snd cv_v)))))) else cv.Pair (cv.Num 2) (cv.Pair (cv_mlsexp_smart_remove cv_i cv_k (cv_fst (cv_snd cv_v))) (cv.Pair (cv.Num 1) (cv_mlsexp_smart_remove cv_i cv_i (cv_snd (cv_snd (cv_snd cv_v)))))) else if _h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then cv.Pair (cv.Num 1) (cv_snd cv_v) else if _h : c2b (cv_ispair cv_v) then cv.Pair (cv.Num 0) (cv_mlsexp_smart_remove (cv_add cv_i (cv.Num 1)) (cv_add cv_k (cv.Num 1)) (cv_snd cv_v)) else cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_v cv_s cv_indent.
    cv_mlsexp_flatten cv_indent cv_v cv_s =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv_mlsexp_flatten cv_indent (cv_snd (cv_snd cv_v)) cv_s)
         (cv_mlsexp_flatten cv_indent (cv_fst (cv_snd cv_v))
            (cv$Pair
               (cv_if (cv_fst (cv_snd (cv_snd cv_v))) cv_indent (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 32) (cv$Num 0))))
               (cv_mlsexp_flatten cv_indent (cv_snd (cv_snd (cv_snd cv_v))) cv_s))))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv_snd cv_v) cv_s)
         (cv_if (cv_ispair cv_v)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 40) (cv$Num 0)))
               (cv_mlsexp_flatten
                  (cv_mlstring_concat
                     (cv$Pair cv_indent
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 32) (cv$Num 0))))) (cv$Num 0))))
                  (cv_snd cv_v) (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 41) (cv$Num 0))) cv_s))) (cv$Num 0))) -/
def cv_mlsexp_flatten (cv_indent : cv) (cv_v : cv) (cv_s : cv) : cv :=
  if _h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then if _h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then cv_mlsexp_flatten cv_indent (cv_snd (cv_snd cv_v)) cv_s else cv_mlsexp_flatten cv_indent (cv_fst (cv_snd cv_v)) (cv.Pair (if _h : c2b (cv_fst (cv_snd (cv_snd cv_v))) then cv_indent else cv.Pair (cv.Num 0) (cv.Pair (cv.Num 32) (cv.Num 0))) (cv_mlsexp_flatten cv_indent (cv_snd (cv_snd (cv_snd cv_v))) cv_s)) else if _h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then cv.Pair (cv_snd cv_v) cv_s else if _h : c2b (cv_ispair cv_v) then cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 40) (cv.Num 0))) (cv_mlsexp_flatten (cv_mlstring_concat (cv.Pair cv_indent (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 32) (cv.Num 0))))) (cv.Num 0)))) (cv_snd cv_v) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 41) (cv.Num 0))) cv_s)) else cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller
/- HOL4: ∀cv_end cv_v.
    cv_mlsexp_str_tree_to_strs cv_end cv_v =
    cv_mlsexp_flatten (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 10) (cv$Num 0)))
      (cv_mlsexp_smart_remove (cv$Num 0) (cv$Num 0) (cv_mlsexp_annotate (cv_mlsexp_v2pretty cv_v)))
      (cv$Pair cv_end (cv$Num 0)) -/
def cv_mlsexp_str_tree_to_strs (cv_end : cv) (cv_v : cv) : cv :=
  cv_mlsexp_flatten (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 10) (cv.Num 0))) (cv_mlsexp_smart_remove (cv.Num 0) (cv.Num 0) (cv_mlsexp_annotate (cv_mlsexp_v2pretty cv_v))) (cv.Pair cv_end (cv.Num 0))

/-! ### Theorems -/

section SpecificationTheorems
set_option autoImplicit false
variable {α β : Type}

/- HOL4: (∀x. MEM x [] ⇔ F) ∧ ∀x h t. MEM x (h::t) ⇔ x = h ∨ MEM x t -/
theorem list_mem :
    (∀ x : α, MEM x [] ↔ False) ∧ ∀ (x h : α) (t : List α), MEM x (h :: t) ↔ x = h ∨ MEM x t := by
  simp [MEM]

/- HOL4: ∀v n. strsub_pre v n ⇔ n < strlen v -/
theorem strsub_pre_thm : ∀ v n, strsub_pre v n ↔ n < strlen v := by
  rintro ⟨xs⟩ n
  constructor
  · intro h
    cases h with
    | rule h => exact h xs rfl
  · intro h
    apply strsub_pre.rule
    intro s e
    cases e
    exact h

/- HOL4: n < 16 ⇒ mlint_toChar_pre n -/
theorem IMP_toChar_pre (n : Nat) : n < 16 → mlint_toChar_pre n := by
  intro hn
  apply mlint_toChar_pre.rule
  have e : ORD (chr '0') = 48 := by decide
  have f : ORD (chr 'A') = 65 := by decide
  omega

/- HOL4: ∀a0 a1 a2 a3. mlint_num_to_chars_pre a0 a1 a2 a3 -/
theorem num_to_chars_pre : ∀ a0 a1 a2 a3, mlint_num_to_chars_pre a0 a1 a2 a3 := by
  suffices ∀ i : Nat, ∀ m : Nat, ∀ v k acc,
      (if i = 0 then 2 * k + (if v = 0 then 1 else 0) else v) ≤ m →
      mlint_num_to_chars_pre i v k acc from fun i v k acc => this i _ v k acc (Nat.le_refl _)
  intro i
  induction i using Nat.strongRecOn with
  | ind i outer =>
      intro m
      induction m using Nat.strongRecOn with
      | ind m inner =>
        intro v k acc le
        apply mlint_num_to_chars_pre.rule
        · rintro rfl
          by_cases hi : i = 0
          · subst i
            apply inner (2 * k) (by simp at le; omega)
            simp [exp_for_dec_enc]
          · exact outer _ (Nat.div_lt_self (Nat.pos_of_ne_zero hi) (by decide)) _ _ _ _ (Nat.le_refl _)
        · intro n _ h
          exact IMP_toChar_pre _ (by omega)
        · intro n _ _
          exact IMP_toChar_pre _ (by omega)
        · rintro n rfl h
          apply inner (m - 1)
          · by_cases e : i = 0 <;> simp [e] at le <;> omega
          · by_cases e : i = 0 <;> by_cases en : n = 0 <;> simp [e, en] at le ⊢ <;> omega

/- HOL4: Num (ABS i) = Num i -/
theorem Num_ABS (i : Int) : Num (ABS i) = Num i := by
  unfold Num
  congr 1
  funext n
  apply propext
  unfold ABS
  grind

/- HOL4: FLOOKUP (MAP_KEYS explode m) s = FLOOKUP m (implode s) -/
theorem FLOOKUP_MAP_KEYS_explode [Nonempty α] (m : fmap mlstring α) (s : string) :
    FLOOKUP (MAP_KEYS explode m) s = FLOOKUP m (implode s) := by
  have inj : Function.Injective explode := by
    rintro ⟨a⟩ ⟨b⟩ h; exact congrArg implode ((explode_thm a).symm.trans (h.trans (explode_thm b)))
  have hi : INJ explode (FDOM m) UNIV := ⟨fun _ _ => trivial, fun _ _ _ _ => fun e => inj e⟩
  let k := implode s
  have inv : explode k = s := explode_thm s
  simp only [FLOOKUP, MAP_KEYS, if_pos hi]
  split
  · rename_i h
    obtain ⟨t, ht, hm⟩ := h
    have e := Classical.epsilon_spec (p := fun z => FDOM m z ∧ explode z = s) ⟨t, hm, ht.symm⟩
    rw [inj (e.2.trans inv.symm)]
    have d := e.1
    rw [inj (e.2.trans inv.symm)] at d
    change some (FAPPLY m k) = m.look k
    unfold FAPPLY
    unfold FDOM at d
    cases eq : m.look k <;> simp [eq] at *
  · rename_i h
    change none = m.look k
    cases eq : m.look k with
    | none => rfl
    | some v => exact False.elim (h ⟨_, inv.symm, by simp [FDOM, eq]⟩)

/- HOL4: FLOOKUP (MAP_KEYS implode m) k = FLOOKUP m (explode k) -/
theorem FLOOKUP_MAP_KEYS_implode [Nonempty α] (m : fmap string α) (k : mlstring) :
    FLOOKUP (MAP_KEYS implode m) k = FLOOKUP m (explode k) := by
  have inj : Function.Injective implode := by
    intro a b h; cases h; rfl
  have hi : INJ implode (FDOM m) UNIV := ⟨fun _ _ => trivial, fun _ _ _ _ => fun e => inj e⟩
  cases k with
  | implode s =>
    rw [show explode (implode s) = s from explode_thm s]
    have inv : implode s = implode s := rfl
    simp only [FLOOKUP, MAP_KEYS, if_pos hi]
    split
    · rename_i h
      obtain ⟨t, ht, hm⟩ := h
      have e := Classical.epsilon_spec (p := fun z => FDOM m z ∧ implode z = implode s) ⟨t, hm, ht.symm⟩
      rw [inj (e.2.trans inv.symm)]
      have d := e.1
      rw [inj (e.2.trans inv.symm)] at d
      change some (FAPPLY m s) = m.look s
      unfold FAPPLY
      unfold FDOM at d
      cases eq : m.look s <;> simp [eq] at *
    · rename_i h
      change none = m.look s
      cases eq : m.look s with
      | none => rfl
      | some v => exact False.elim (h ⟨_, inv.symm, by simp [FDOM, eq]⟩)

/- HOL4: from_to (f:'a -> cv) t ⇒
  from_to (from_mlstring_fmap f) (to_mlstring_fmap t) -/
theorem from_to_mlstring_fmap [Nonempty α] (f : α → cv) (t : cv → α) :
    from_to f t → from_to (from_mlstring_fmap f) (to_mlstring_fmap t) := by
  intro h m
  unfold from_mlstring_fmap to_mlstring_fmap
  rw [roundTrie f t h]
  apply mapExt
  rintro ⟨s⟩
  rw [FLOOKUP_MAP_KEYS_implode,explode_thm,FLOOKUP_MAP_KEYS_explode]

/- HOL4: from_mlstring_fmap f FEMPTY = cv$Num 0 -/
theorem cv_rep_mlstring_FEMPTY [Nonempty α] (f : α → cv) :
    from_mlstring_fmap f FEMPTY = cv.Num 0 := by
  have dom : FDOM (MAP_KEYS explode (FEMPTY : fmap mlstring α)) = EMPTY := by
    funext s
    simp [FDOM, MAP_KEYS, FEMPTY, IMAGE, EMPTY]
  unfold from_mlstring_fmap from_string_fmap fmap_to_alist
  rw [dom, SET_TO_LIST, if_pos FINITE.empty]
  cases CARD (EMPTY : set string) <;> simp [_root_.Aux.SET_TO_LIST_fuel, st_sets, from_str_trie]

/- HOL4: from_option f (FLOOKUP m k) =
  cv_st_get (from_mlstring_fmap f m)
    (cv_mlstring_explode (from_mlstring_mlstring_mlstring k)) -/
theorem cv_rep_mlstring_FLOOKUP [Nonempty α] (f : α → cv) (m : fmap mlstring α) (k : mlstring) :
    from_option f (FLOOKUP m k) =
      cv_st_get (from_mlstring_fmap f m) (cv_mlstring_explode (from_mlstring_mlstring_mlstring k)) := by
  cases k with
  | implode s =>
    have e : cv_mlstring_explode (from_mlstring_mlstring_mlstring (implode s)) =
        from_list from_char s := by simp [cv_mlstring_explode,from_mlstring_mlstring_mlstring,cv_if,cv_ispair,c2b,cv_snd]
    rw [e]
    change _ = cv_st_get (from_str_trie f (trie (MAP_KEYS explode m))) _
    rw [cvGet f _ s (show ordered (trie (MAP_KEYS explode m)) 0 from orderedSets _),trieKey,FLOOKUP_MAP_KEYS_explode]

/- HOL4: b2c (k ∈ FDOM m) =
  cv_ispair (cv_st_get (from_mlstring_fmap (f:'a -> cv) m)
               (cv_mlstring_explode (from_mlstring_mlstring_mlstring k))) -/
theorem cv_rep_mlstring_IN_FDOM [Nonempty α] (f : α → cv) (m : fmap mlstring α) (k : mlstring) :
    b2c (FDOM m k) =
      cv_ispair (cv_st_get (from_mlstring_fmap f m)
        (cv_mlstring_explode (from_mlstring_mlstring_mlstring k))) := by
  rw [← cv_rep_mlstring_FLOOKUP]
  unfold FDOM FLOOKUP
  cases m.look k <;> simp [from_option, cv_ispair, b2c]

/- HOL4: from_mlstring_fmap f (m |+ (k,v)) =
  cv_st_set (from_mlstring_fmap f m)
    (cv_mlstring_explode (from_mlstring_mlstring_mlstring k)) (f v) -/
theorem cv_rep_mlstring_FUPDATE [Nonempty α] (f : α → cv) (m : fmap mlstring α) (k : mlstring) (v : α) :
    from_mlstring_fmap f (FUPDATE m (k, v)) =
      cv_st_set (from_mlstring_fmap f m) (cv_mlstring_explode (from_mlstring_mlstring_mlstring k)) (f v) := by
  cases k with
  | implode s =>
    have e : cv_mlstring_explode (from_mlstring_mlstring_mlstring (implode s)) =
        from_list from_char s := by simp [cv_mlstring_explode,from_mlstring_mlstring_mlstring,cv_if,cv_ispair,c2b,cv_snd]
    rw [e]
    change from_str_trie f (trie (MAP_KEYS explode (FUPDATE m (implode s,v)))) =
      cv_st_set (from_str_trie f (trie (MAP_KEYS explode m))) _ (f v)
    rw [cvSet]
    apply congrArg (from_str_trie f)
    have ht := orderedTrie (MAP_KEYS explode m)
    apply trieExt (orderedTrie _) (orderedSet _ _ _ 0 ht (by simp)).2
    intro k
    rw [trieKey,FLOOKUP_MAP_KEYS_explode,setKey _ _ _ _ ht,trieKey,FLOOKUP_MAP_KEYS_explode]
    simp [FLOOKUP,FUPDATE]

/- HOL4: from_mlstring_fmap f (m \\ k) =
  cv_st_del (from_mlstring_fmap f m)
    (cv_mlstring_explode (from_mlstring_mlstring_mlstring k)) -/
theorem cv_rep_mlstring_DOMSUB [Nonempty α] (f : α → cv) (m : fmap mlstring α) (k : mlstring) :
    from_mlstring_fmap f (fdomsub m k) =
      cv_st_del (from_mlstring_fmap f m) (cv_mlstring_explode (from_mlstring_mlstring_mlstring k)) := by
  cases k with
  | implode s =>
    have e : cv_mlstring_explode (from_mlstring_mlstring_mlstring (implode s)) =
        from_list from_char s := by simp [cv_mlstring_explode,from_mlstring_mlstring_mlstring,cv_if,cv_ispair,c2b,cv_snd]
    rw [e]
    change from_str_trie f (trie (MAP_KEYS explode (fdomsub m (implode s)))) =
      cv_st_del (from_str_trie f (trie (MAP_KEYS explode m))) _
    rw [cvDel]
    apply congrArg (from_str_trie f)
    have ht := orderedTrie (MAP_KEYS explode m)
    apply trieExt (orderedTrie _) (delSpec _ s ht).1
    intro k
    rw [trieKey,FLOOKUP_MAP_KEYS_explode,(delSpec _ s ht).2,trieKey,FLOOKUP_MAP_KEYS_explode]
    simp [FLOOKUP,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY]

/- HOL4: from_mlstring_fmap f (FUNION m1 m2) =
  cv_st_union (from_mlstring_fmap f m1) (from_mlstring_fmap f m2) -/
theorem cv_rep_mlstring_FUNION [Nonempty α] (f : α → cv) (m1 m2 : fmap mlstring α) :
    from_mlstring_fmap f (FUNION m1 m2) =
      cv_st_union (from_mlstring_fmap f m1) (from_mlstring_fmap f m2) := by
  change from_str_trie f (trie (MAP_KEYS explode (FUNION m1 m2))) =
    cv_st_union (from_str_trie f (trie (MAP_KEYS explode m1))) (from_str_trie f (trie (MAP_KEYS explode m2)))
  rw [cvUnion]
  apply congrArg (from_str_trie f)
  obtain ⟨ho,he⟩ := unionSpec _ _ (orderedTrie (MAP_KEYS explode m1)) (orderedTrie (MAP_KEYS explode m2))
  apply trieExt (orderedTrie _) ho
  intro k
  simp only [he,trieKey,FLOOKUP_MAP_KEYS_explode]
  simp only [FLOOKUP,FUNION]
  cases m1.look (implode k) <;> simp

/- HOL4: from_mlstring_fmap f (FINTER m1 m2) =
  cv_st_inter (from_mlstring_fmap f m1) (from_mlstring_fmap (g:'b -> cv) m2) -/
theorem cv_rep_mlstring_FINTER [Nonempty α] [Nonempty β] (f : α → cv) (g : β → cv)
    (m1 : fmap mlstring α) (m2 : fmap mlstring β) :
    from_mlstring_fmap f (FINTER m1 m2) =
      cv_st_inter (from_mlstring_fmap f m1) (from_mlstring_fmap g m2) := by
  change from_str_trie f (trie (MAP_KEYS explode (FINTER m1 m2))) =
    cv_st_inter (from_str_trie f (trie (MAP_KEYS explode m1))) (from_str_trie g (trie (MAP_KEYS explode m2)))
  rw [cvInter]
  apply congrArg (from_str_trie f)
  obtain ⟨ho,he⟩ := interSpec _ _ (orderedTrie (MAP_KEYS explode m1)) (orderedTrie (MAP_KEYS explode m2))
  apply trieExt (orderedTrie _) ho
  intro k
  simp only [he,trieKey,FLOOKUP_MAP_KEYS_explode]
  simp only [FLOOKUP,FINTER,DRESTRICT,FDOM]
  split <;> simp_all only [if_pos,if_neg]

/- HOL4: cv$Num (FCARD m) = cv_st_card (from_mlstring_fmap (f:'a -> cv) m) -/
theorem cv_rep_mlstring_FCARD [Nonempty α] (f : α → cv) (m : fmap mlstring α) :
    cv.Num (FCARD m) = cv_st_card (from_mlstring_fmap f m) := by
  let t := trie (MAP_KEYS explode m)
  have ht : ordered t 0 := orderedSets _
  change cv.Num (CARD (FDOM m)) = cv_st_card (from_str_trie f t)
  rw [cardFlat]
  have nd : ((st_flat t).map Prod.fst |>.map implode).Nodup :=
    List.Pairwise.map _ (fun _ _ h e => h (mlstring.implode.inj e)) (flatKeys ht)
  have hm : ∀ k, FDOM m k ↔ k ∈ ((st_flat t).map Prod.fst).map implode := by
    rintro ⟨s⟩
    have eq : atKey t s = m.look (implode s) := (trieKey _ _).trans (FLOOKUP_MAP_KEYS_explode _ _)
    simp [FDOM,List.mem_map,flatKey ht,eq,Option.isSome_iff_exists]
  simpa using congrArg cv.Num (listCard _ nd hm).2

end SpecificationTheorems

end basis_cv

