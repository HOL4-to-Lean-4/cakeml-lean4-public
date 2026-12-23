/-
  Auxiliary (part B of the saved certificates): the `cv` translations of the basis functions agree with the functions.
-/
import CakeML.Aux.MCUPartB.CvBasics

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL mlstring misc mlsexp basis_cv
open mlint (toChar num_to_chars exp_for_dec_enc)
set_option maxHeartbeats 1000000

abbrev fS := from_mlstring_mlstring_mlstring
abbrev fP := from_mlsexp_mlsexp_pretty
abbrev fT := from_mlsexp_mlsexp_str_tree

theorem fT_list (l : List str_tree) : from_mlsexp_mlsexp_str_tree___1 l = from_list fT l := by
  induction l with
  | nil => rw [from_mlsexp_mlsexp_str_tree___1, from_list]
  | cons x l ih => rw [from_mlsexp_mlsexp_str_tree___1, from_list, ih]

theorem k_fromAList {α : Type} (f : α → cv) (v : List (Nat × α)) :
    from_sptree_sptree_spt f (sptree.fromAList v) = cv_sptree_fromAList (from_list (from_pair cv.Num f) v) := by
  induction v with
  | nil => rw [cv_sptree_fromAList, from_list]; cvs; rfl
  | cons p v ih =>
    obtain ⟨k, a⟩ := p
    rw [cv_sptree_fromAList, from_list, from_pair]; cvs
    rw [← ih, cvInsert]; rfl

theorem k_MAX_LIST (v : List Nat) : cv.Num (MAX_LIST v) = cv_rich_list_MAX_LIST (from_list cv.Num v) := by
  induction v with
  | nil => rw [cv_rich_list_MAX_LIST, from_list]; cvs; rfl
  | cons k v ih =>
    rw [cv_rich_list_MAX_LIST, from_list]; cvs
    rw [← ih, cv_max]; cvs
    rw [MAX_LIST, MAX]; split <;> rfl

theorem k_strsub (v : mlstring) (n : Nat) (h : strsub_pre v n) :
    from_char (strsub v n) = cv_mlstring_strsub (fS v) (cv.Num n) := by
  obtain ⟨s⟩ := v
  have hn : n < s.length := (strsub_pre_thm _ _).mp h
  unfold cv_mlstring_strsub fS from_mlstring_mlstring_mlstring
  cvs
  exact (cvEl from_char n s hn).symm

theorem k_strlen (v : mlstring) : cv.Num (strlen v) = cv_mlstring_strlen (fS v) := by
  obtain ⟨s⟩ := v
  unfold cv_mlstring_strlen fS from_mlstring_mlstring_mlstring
  cvs
  rw [cv_LENGTH, cvLen]; rfl

theorem k_explode (v : mlstring) : from_list from_char (explode v) = cv_mlstring_explode (fS v) := by
  obtain ⟨s⟩ := v
  unfold cv_mlstring_explode fS from_mlstring_mlstring_mlstring
  cvs
  rw [explode_thm s]

theorem k_strcat (s t : mlstring) : fS (mlstring.strcat s t) = cv_mlstring_strcat (fS s) (fS t) := by
  unfold cv_mlstring_strcat
  rw [← k_explode, ← k_explode, cvAppend, strcat_thm]; rfl

theorem k_MAP (l : List mlstring) :
    from_list (from_list from_char) (MAP_lam_mlstring_CASE_lam l) = cv_MAP_lam_mlstring_CASE_lam (from_list fS l) := by
  induction l with
  | nil => rw [cv_MAP_lam_mlstring_CASE_lam, from_list]; cvs; rfl
  | cons s l ih =>
    obtain ⟨s⟩ := s
    rw [cv_MAP_lam_mlstring_CASE_lam, from_list, fS, from_mlstring_mlstring_mlstring]; cvs
    rw [← ih]; rfl

theorem k_concat (l : List mlstring) : fS (mlstring.concat l) = cv_mlstring_concat (from_list fS l) := by
  unfold cv_mlstring_concat
  rw [← k_MAP, cvFlat]; rfl

theorem k_newlines : ∀ v : List pretty, fP (newlines v) = cv_mlsexp_newlines (from_list fP v)
  | [] => by rw [cv_mlsexp_newlines, from_list]; cvs; rfl
  | [x] => by rw [cv_mlsexp_newlines, from_list, from_list]; cvs; rfl
  | x :: y :: l => by
    rw [cv_mlsexp_newlines, from_list, from_list]; cvs
    have := k_newlines (y :: l)
    rw [from_list] at this
    rw [← this, newlines]
    simp only [fP, from_mlsexp_mlsexp_pretty, b2c, if_true]

mutual
theorem k_v2pretty : ∀ v : str_tree, fP (v2pretty v) = cv_mlsexp_v2pretty (fT v)
  | .Str s => by rw [cv_mlsexp_v2pretty, fT, from_mlsexp_mlsexp_str_tree]; cvs; rw [v2pretty]; rfl
  | .GrabLine w => by
    rw [cv_mlsexp_v2pretty, fT, from_mlsexp_mlsexp_str_tree]; cvs
    have h := k_v2pretty w
    rw [fT] at h
    rw [← h, v2pretty]; rfl
  | .Trees l => by
    rw [cv_mlsexp_v2pretty, fT, from_mlsexp_mlsexp_str_tree, fT_list]; cvs
    rw [← k_vs2pretty l, ← k_newlines, v2pretty]; rfl
theorem k_vs2pretty : ∀ vs : List str_tree, from_list fP (vs2pretty vs) = cv_mlsexp_vs2pretty (from_list fT vs)
  | [] => by rw [cv_mlsexp_vs2pretty, from_list]; cvs; rw [vs2pretty]; rfl
  | v :: vs => by
    rw [cv_mlsexp_vs2pretty, from_list]; cvs
    rw [← k_v2pretty v, ← k_vs2pretty vs, vs2pretty]; rfl
end

/-- comparisons of literals -/
macro "lits" : tactic => `(tactic| try simp only [show (1:Nat) < 2 from by decide, show (1:Nat) < 3 from by decide,
  show (2:Nat) < 3 from by decide, show (0:Nat) < 2 from by decide, show (0:Nat) < 3 from by decide,
  show ¬ (1:Nat) < 0 from by decide, show ¬ (2:Nat) < 1 from by decide, show ¬ (2:Nat) < 0 from by decide,
  show (0:Nat) < 1 from by decide, if_true, if_false])

theorem k_get_size (v : pretty) : cv.Num (get_size v) = cv_mlsexp_get_size (fP v) := by
  induction v with
  | Parenthesis v ih =>
    rw [cv_mlsexp_get_size, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ih]; rfl
  | String s => rw [cv_mlsexp_get_size, fP, from_mlsexp_mlsexp_pretty]; cvs; try lits
                rfl
  | Append x b y ihx ihy =>
    rw [cv_mlsexp_get_size, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ihx, ← ihy]; rfl
  | Size n x ih => rw [cv_mlsexp_get_size, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rfl

theorem k_get_next_size (v : pretty) : cv.Num (get_next_size v) = cv_mlsexp_get_next_size (fP v) := by
  induction v with
  | Parenthesis v ih =>
    rw [cv_mlsexp_get_next_size, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ih]; rfl
  | String s => rw [cv_mlsexp_get_next_size, fP, from_mlsexp_mlsexp_pretty]; cvs; try lits
                rfl
  | Append x b y ihx ihy =>
    rw [cv_mlsexp_get_next_size, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ihx]; rfl
  | Size n x ih => rw [cv_mlsexp_get_next_size, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rfl

theorem k_annotate (v : pretty) : fP (annotate v) = cv_mlsexp_annotate (fP v) := by
  induction v with
  | Parenthesis v ih =>
    rw [cv_mlsexp_annotate, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ih, ← k_get_size]; rfl
  | String s =>
    rw [cv_mlsexp_annotate, fP, from_mlsexp_mlsexp_pretty]; cvs; (try lits); rw [← k_strlen]; rfl
  | Append x b y ihx ihy =>
    rw [cv_mlsexp_annotate, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ihx, ← ihy]; rfl
  | Size n x ih => rw [cv_mlsexp_annotate, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ih]; rfl

theorem k_remove_all (v : pretty) : fP (remove_all v) = cv_mlsexp_remove_all (fP v) := by
  induction v with
  | Parenthesis v ih =>
    rw [cv_mlsexp_remove_all, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ih]; rfl
  | String s =>
    rw [cv_mlsexp_remove_all, fP, from_mlsexp_mlsexp_pretty]; cvs; (try lits); rfl
  | Append x b y ihx ihy =>
    rw [cv_mlsexp_remove_all, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ihx, ← ihy, remove_all]
    simp only [fP, from_mlsexp_mlsexp_pretty, b2c, if_false]
  | Size n x ih => rw [cv_mlsexp_remove_all, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ih]; rfl

theorem k_smart_remove (v : pretty) : ∀ i k : Nat,
    fP (smart_remove i k v) = cv_mlsexp_smart_remove (cv.Num i) (cv.Num k) (fP v) := by
  induction v with
  | Parenthesis v ih =>
    intro i k
    rw [cv_mlsexp_smart_remove, fP, from_mlsexp_mlsexp_pretty]; cvs; lits; rw [← ih]; rfl
  | String s =>
    intro i k
    rw [cv_mlsexp_smart_remove, fP, from_mlsexp_mlsexp_pretty]; cvs; (try lits); rfl
  | Append x b y ihx ihy =>
    intro i k
    rw [cv_mlsexp_smart_remove, fP, from_mlsexp_mlsexp_pretty]; cvs; lits
    rw [← k_get_size, ← k_get_next_size]; cvs
    rw [← ihx, ← ihy, ← ihy, smart_remove]
    split <;> simp only [fP, from_mlsexp_mlsexp_pretty, b2c, if_false, if_true]
  | Size n x ih =>
    intro i k
    rw [cv_mlsexp_smart_remove, fP, from_mlsexp_mlsexp_pretty]; cvs; lits
    rw [← ih, ← k_remove_all, smart_remove]
    split <;> rfl

theorem k_flatten (v : pretty) : ∀ (ind : mlstring) (s : List mlstring),
    from_list fS (flatten ind v s) = cv_mlsexp_flatten (fS ind) (fP v) (from_list fS s) := by
  induction v with
  | Parenthesis v ih =>
    intro ind s
    rw [cv_mlsexp_flatten, fP, from_mlsexp_mlsexp_pretty]; cvs; lits
    have h1 := k_concat [ind, mlit "   "]
    have h2 := ih (mlstring.concat [ind, mlit "   "]) (mlit ")" :: s)
    rw [h1] at h2
    rw [flatten]
    show cv.Pair (fS (mlit "(")) _ = _
    rw [h2]; rfl
  | String t =>
    intro ind s
    rw [cv_mlsexp_flatten, fP, from_mlsexp_mlsexp_pretty]; cvs; (try lits); rfl
  | Append x b y ihx ihy =>
    intro ind s
    rw [cv_mlsexp_flatten, fP, from_mlsexp_mlsexp_pretty]; cvs; lits
    rw [flatten, ihx, from_list, ihy]
    congr 2
    split <;> rfl
  | Size n x ih =>
    intro ind s
    rw [cv_mlsexp_flatten, fP, from_mlsexp_mlsexp_pretty]; cvs; lits
    rw [← ih]; rfl

theorem k_to_strs (e : mlstring) (v : str_tree) :
    from_list fS (str_tree_to_strs e v) = cv_mlsexp_str_tree_to_strs (fS e) (fT v) := by
  unfold cv_mlsexp_str_tree_to_strs str_tree_to_strs
  rw [← k_v2pretty, ← k_annotate, ← k_smart_remove, k_flatten]; rfl

theorem k_toString (i : Int) : fS (mlint.toString i) = cv_mlint_toString (from_int i) := by
  have d := fun n => cvDigits n 0 0 [] (num_to_chars_pre _ _ _ _)
  unfold cv_mlint_toString from_int mlint.toString mlint.int_to_string
  rw [num_natAbs]
  by_cases h : i < 0
  · rw [if_pos h, if_neg (by omega)]
    unfold cv_int_lt cv_abs
    cvs
    show cv.Pair _ (cv.Pair (from_char (chr '~')) (from_list from_char _)) = _
    rw [d, if_pos (show ¬(1:Nat) = 0 by decide), if_neg (by rw [cN]; decide)]; rfl
  · rw [if_neg h, if_pos (by omega)]
    unfold cv_int_lt cv_abs
    cvs
    show cv.Pair _ (from_list from_char _) = _
    rw [d]; rfl

theorem k_num_to_str (n : Nat) : fS (mlint.num_to_str n) = cv_mlint_num_to_str (cv.Num n) := by
  have h := k_toString n
  rw [from_int, if_neg (by omega), num_natAbs] at h
  exact h

theorem k_tlookup (m : spt Nat) (k : Nat) :
    cv.Num (tlookup m k) = cv_misc_tlookup (from_sptree_sptree_spt cv.Num m) (cv.Num k) := by
  unfold cv_misc_tlookup tlookup
  rw [cvLookup]
  cases sptree.lookup k m <;> simp only [from_option] <;> cvs

theorem k_append_aux {α : Type} (f : α → cv) (v : app_list α) : ∀ aux : List α,
    from_list f (append_aux v aux) = cv_misc_append_aux (from_misc_misc_app_list f v) (from_list f aux) := by
  induction v with
  | List l =>
    intro aux
    rw [cv_misc_append_aux, from_misc_misc_app_list]; cvs; (try lits); rw [cvAppend]; rfl
  | Append x y ihx ihy =>
    intro aux
    rw [cv_misc_append_aux, from_misc_misc_app_list]; cvs; lits; rw [← ihy, ← ihx]; rfl
  | Nil => intro aux; rw [cv_misc_append_aux, from_misc_misc_app_list]; cvs; rfl

theorem k_SmartAppend {α : Type} (f : α → cv) (x y : app_list α) :
    from_misc_misc_app_list f (SmartAppend x y) =
    cv_misc_SmartAppend (from_misc_misc_app_list f x) (from_misc_misc_app_list f y) := by
  unfold cv_misc_SmartAppend
  cases x <;> cases y <;> simp only [from_misc_misc_app_list, SmartAppend] <;> cvs <;> (try lits)

theorem k_max3 (x y z : Nat) : cv.Num (max3 x y z) = cv_misc_max3 (cv.Num x) (cv.Num y) (cv.Num z) := by
  unfold cv_misc_max3 max3
  cvs
  simp only [GT.gt]
  split <;> split <;> rfl

end Aux.MCUPartB
