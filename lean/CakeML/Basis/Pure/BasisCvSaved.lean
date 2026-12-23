import CakeML.Basis.Pure.BasisCv
import CakeML.Aux.MCUPartB.CvCerts

open Classical
noncomputable section

namespace basis_cv

open HOL mlstring misc mlsexp
open mlint (toChar num_to_chars exp_for_dec_enc)

/- HOL4: ⊢ from_sptree_sptree_spt f_a (fromAList v) = cv_sptree_fromAList (from_list (from_pair cv$Num f_a) v) -/
theorem cv_sptree_fromAList_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : List (Nat × α)) :
    from_sptree_sptree_spt f_a (sptree.fromAList v) = cv_sptree_fromAList (from_list (from_pair cv.Num f_a) v) := by
  exact _root_.Aux.MCUPartB.k_fromAList f_a v

/- HOL4: ⊢ cv$Num (MAX_LIST v) = cv_rich_list_MAX_LIST (from_list cv$Num v) -/
theorem cv_rich_list_MAX_LIST_thm (v : List Nat) :
    cv.Num (MAX_LIST v) = cv_rich_list_MAX_LIST (from_list cv.Num v) := by
  exact _root_.Aux.MCUPartB.k_MAX_LIST v

/- HOL4: ⊢ strsub_pre v n ⇒ from_char (strsub v n) = cv_mlstring_strsub (from_mlstring_mlstring_mlstring v) (cv$Num n) -/
theorem cv_mlstring_strsub_thm (v : mlstring) (n : Nat) :
    strsub_pre v n → from_char (strsub v n) = cv_mlstring_strsub (from_mlstring_mlstring_mlstring v) (cv.Num n) := by
  exact _root_.Aux.MCUPartB.k_strsub v n

/- HOL4: ⊢ cv$Num (strlen v) = cv_mlstring_strlen (from_mlstring_mlstring_mlstring v) -/
theorem cv_mlstring_strlen_thm (v : mlstring) :
    cv.Num (strlen v) = cv_mlstring_strlen (from_mlstring_mlstring_mlstring v) := by
  exact _root_.Aux.MCUPartB.k_strlen v

/- HOL4: ⊢ from_mlstring_mlstring_mlstring (s1 ^ s2) =
cv_mlstring_strcat (from_mlstring_mlstring_mlstring s1) (from_mlstring_mlstring_mlstring s2) -/
theorem cv_mlstring_strcat_thm (s1 s2 : mlstring) :
    from_mlstring_mlstring_mlstring (mlstring.strcat s1 s2) =
    cv_mlstring_strcat (from_mlstring_mlstring_mlstring s1) (from_mlstring_mlstring_mlstring s2) := by
  exact _root_.Aux.MCUPartB.k_strcat s1 s2

/- HOL4: ⊢ from_list from_char (explode v) = cv_mlstring_explode (from_mlstring_mlstring_mlstring v) -/
theorem cv_mlstring_explode_thm (v : mlstring) :
    from_list from_char (explode v) = cv_mlstring_explode (from_mlstring_mlstring_mlstring v) := by
  exact _root_.Aux.MCUPartB.k_explode v

/- HOL4: ⊢ from_mlstring_mlstring_mlstring (concat l) = cv_mlstring_concat (from_list from_mlstring_mlstring_mlstring l) -/
theorem cv_mlstring_concat_thm (l : List mlstring) :
    from_mlstring_mlstring_mlstring (mlstring.concat l) = cv_mlstring_concat (from_list from_mlstring_mlstring_mlstring l) := by
  exact _root_.Aux.MCUPartB.k_concat l

/- HOL4: ⊢ from_mlstring_mlstring_mlstring (toString c) = cv_mlstring_chr_to_str (from_char c) -/
theorem cv_mlstring_chr_to_str_thm (c : char) :
    from_mlstring_mlstring_mlstring (mlstring.chr_to_str c) = cv_mlstring_chr_to_str (from_char c) := by rfl

/- HOL4: ⊢ from_mlsexp_mlsexp_pretty (v2pretty v) = cv_mlsexp_v2pretty (from_mlsexp_mlsexp_str_tree v) ∧
from_list from_mlsexp_mlsexp_pretty (vs2pretty vs) = cv_mlsexp_vs2pretty (from_list from_mlsexp_mlsexp_str_tree vs) -/
theorem cv_mlsexp_v2pretty_thm (v : str_tree) (vs : List str_tree) :
    from_mlsexp_mlsexp_pretty (v2pretty v) = cv_mlsexp_v2pretty (from_mlsexp_mlsexp_str_tree v) ∧
    from_list from_mlsexp_mlsexp_pretty (vs2pretty vs) = cv_mlsexp_vs2pretty (from_list from_mlsexp_mlsexp_str_tree vs) := by
  exact ⟨_root_.Aux.MCUPartB.k_v2pretty v, _root_.Aux.MCUPartB.k_vs2pretty vs⟩

/- HOL4: ⊢ from_list from_mlstring_mlstring_mlstring (str_tree_to_strs end v) =
cv_mlsexp_str_tree_to_strs (from_mlstring_mlstring_mlstring end) (from_mlsexp_mlsexp_str_tree v) -/
theorem cv_mlsexp_str_tree_to_strs_thm («end» : mlstring) (v : str_tree) :
    from_list from_mlstring_mlstring_mlstring (str_tree_to_strs «end» v) =
    cv_mlsexp_str_tree_to_strs (from_mlstring_mlstring_mlstring «end») (from_mlsexp_mlsexp_str_tree v) := by
  exact _root_.Aux.MCUPartB.k_to_strs «end» v

/- HOL4: ⊢ from_mlsexp_mlsexp_pretty (smart_remove i k v) =
cv_mlsexp_smart_remove (cv$Num i) (cv$Num k) (from_mlsexp_mlsexp_pretty v) -/
theorem cv_mlsexp_smart_remove_thm (i k : Nat) (v : pretty) :
    from_mlsexp_mlsexp_pretty (smart_remove i k v) =
    cv_mlsexp_smart_remove (cv.Num i) (cv.Num k) (from_mlsexp_mlsexp_pretty v) := by
  exact _root_.Aux.MCUPartB.k_smart_remove v i k

/- HOL4: ⊢ from_mlsexp_mlsexp_pretty (remove_all v) = cv_mlsexp_remove_all (from_mlsexp_mlsexp_pretty v) -/
theorem cv_mlsexp_remove_all_thm (v : pretty) :
    from_mlsexp_mlsexp_pretty (remove_all v) = cv_mlsexp_remove_all (from_mlsexp_mlsexp_pretty v) := by
  exact _root_.Aux.MCUPartB.k_remove_all v

/- HOL4: ⊢ from_mlsexp_mlsexp_pretty (newlines v) = cv_mlsexp_newlines (from_list from_mlsexp_mlsexp_pretty v) -/
theorem cv_mlsexp_newlines_thm (v : List pretty) :
    from_mlsexp_mlsexp_pretty (newlines v) = cv_mlsexp_newlines (from_list from_mlsexp_mlsexp_pretty v) := by
  exact _root_.Aux.MCUPartB.k_newlines v

/- HOL4: ⊢ cv$Num (get_size v) = cv_mlsexp_get_size (from_mlsexp_mlsexp_pretty v) -/
theorem cv_mlsexp_get_size_thm (v : pretty) :
    cv.Num (get_size v) = cv_mlsexp_get_size (from_mlsexp_mlsexp_pretty v) := by
  exact _root_.Aux.MCUPartB.k_get_size v

/- HOL4: ⊢ cv$Num (get_next_size v) = cv_mlsexp_get_next_size (from_mlsexp_mlsexp_pretty v) -/
theorem cv_mlsexp_get_next_size_thm (v : pretty) :
    cv.Num (get_next_size v) = cv_mlsexp_get_next_size (from_mlsexp_mlsexp_pretty v) := by
  exact _root_.Aux.MCUPartB.k_get_next_size v

/- HOL4: ⊢ from_list from_mlstring_mlstring_mlstring (flatten indent v s) =
cv_mlsexp_flatten (from_mlstring_mlstring_mlstring indent) (from_mlsexp_mlsexp_pretty v)
  (from_list from_mlstring_mlstring_mlstring s) -/
theorem cv_mlsexp_flatten_thm (indent : mlstring) (v : pretty) (s : List mlstring) :
    from_list from_mlstring_mlstring_mlstring (flatten indent v s) =
    cv_mlsexp_flatten (from_mlstring_mlstring_mlstring indent) (from_mlsexp_mlsexp_pretty v)
      (from_list from_mlstring_mlstring_mlstring s) := by
  exact _root_.Aux.MCUPartB.k_flatten v indent s

/- HOL4: ⊢ from_mlsexp_mlsexp_pretty (annotate v) = cv_mlsexp_annotate (from_mlsexp_mlsexp_pretty v) -/
theorem cv_mlsexp_annotate_thm (v : pretty) :
    from_mlsexp_mlsexp_pretty (annotate v) = cv_mlsexp_annotate (from_mlsexp_mlsexp_pretty v) := by
  exact _root_.Aux.MCUPartB.k_annotate v

/- HOL4: ⊢ from_mlstring_mlstring_mlstring (toString i) = cv_mlint_toString (from_int i) -/
theorem cv_mlint_toString_thm (i : Int) :
    from_mlstring_mlstring_mlstring (mlint.toString i) = cv_mlint_toString (from_int i) := by
  exact _root_.Aux.MCUPartB.k_toString i

/- HOL4: ⊢ mlint_toChar_pre digit ⇒ from_char (toChar digit) = cv_mlint_toChar (cv$Num digit) -/
theorem cv_mlint_toChar_thm (digit : Nat) :
    mlint_toChar_pre digit → from_char (toChar digit) = cv_mlint_toChar (cv.Num digit) := by
  exact _root_.Aux.MCUPartB.k_toChar digit

/- HOL4: ⊢ from_mlstring_mlstring_mlstring (toString n) = cv_mlint_num_to_str (cv$Num n) -/
theorem cv_mlint_num_to_str_thm (n : Nat) :
    from_mlstring_mlstring_mlstring (mlint.num_to_str n) = cv_mlint_num_to_str (cv.Num n) := by
  exact _root_.Aux.MCUPartB.k_num_to_str n

/- HOL4: ⊢ mlint_num_to_chars_pre i v k acc ⇒
from_list from_char (num_to_chars i v k acc) =
cv_mlint_num_to_chars (cv$Num i) (cv$Num v) (cv$Num k) (from_list from_char acc) -/
theorem cv_mlint_num_to_chars_thm (i v k : Nat) (acc : HOL.string) :
    mlint_num_to_chars_pre i v k acc →
    from_list from_char (num_to_chars i v k acc) =
    cv_mlint_num_to_chars (cv.Num i) (cv.Num v) (cv.Num k) (from_list from_char acc) := by
  exact _root_.Aux.MCUPartB.cvDigits i v k acc

/- HOL4: ⊢ cv$Num (tlookup m k) = cv_misc_tlookup (from_sptree_sptree_spt cv$Num m) (cv$Num k) -/
theorem cv_misc_tlookup_thm (m : spt Nat) (k : Nat) :
    cv.Num (tlookup m k) = cv_misc_tlookup (from_sptree_sptree_spt cv.Num m) (cv.Num k) := by
  exact _root_.Aux.MCUPartB.k_tlookup m k

/- HOL4: ⊢ from_misc_misc_app_list f_a (SmartAppend v0 v) =
cv_misc_SmartAppend (from_misc_misc_app_list f_a v0) (from_misc_misc_app_list f_a v) -/
theorem cv_misc_SmartAppend_thm {α : Type} [Nonempty α] (f_a : α → cv) (v0 v : app_list α) :
    from_misc_misc_app_list f_a (SmartAppend v0 v) =
    cv_misc_SmartAppend (from_misc_misc_app_list f_a v0) (from_misc_misc_app_list f_a v) := by
  exact _root_.Aux.MCUPartB.k_SmartAppend f_a v0 v

/- HOL4: ⊢ cv$Num (max3 x y z) = cv_misc_max3 (cv$Num x) (cv$Num y) (cv$Num z) -/
theorem cv_misc_max3_thm (x y z : Nat) :
    cv.Num (max3 x y z) = cv_misc_max3 (cv.Num x) (cv.Num y) (cv.Num z) := by
  exact _root_.Aux.MCUPartB.k_max3 x y z

/- HOL4: ⊢ from_list f_a (append l) = cv_misc_append (from_misc_misc_app_list f_a l) -/
theorem cv_misc_append_thm {α : Type} [Nonempty α] (f_a : α → cv) (l : app_list α) :
    from_list f_a (misc.append l) = cv_misc_append (from_misc_misc_app_list f_a l) := by
  exact _root_.Aux.MCUPartB.k_append_aux f_a l []

/- HOL4: ⊢ from_list f_a (append_aux v aux) = cv_misc_append_aux (from_misc_misc_app_list f_a v) (from_list f_a aux) -/
theorem cv_misc_append_aux_thm {α : Type} [Nonempty α] (f_a : α → cv) (v : app_list α) (aux : List α) :
    from_list f_a (append_aux v aux) = cv_misc_append_aux (from_misc_misc_app_list f_a v) (from_list f_a aux) := by
  exact _root_.Aux.MCUPartB.k_append_aux f_a v aux

/- HOL4: ⊢ from_list (from_list from_char) (MAP_lam_mlstring_CASE_lam x_v) =
cv_MAP_lam_mlstring_CASE_lam (from_list from_mlstring_mlstring_mlstring x_v) -/
theorem cv_MAP_lam_mlstring_CASE_lam_thm (x_v : List mlstring) :
    from_list (from_list from_char) (MAP_lam_mlstring_CASE_lam x_v) =
    cv_MAP_lam_mlstring_CASE_lam (from_list from_mlstring_mlstring_mlstring x_v) := by
  exact _root_.Aux.MCUPartB.k_MAP x_v

/- HOL4: ⊢ cv$Num exp_for_dec_enc = cv$Num 8 -/
theorem cv_exp_for_dec_enc_thm :
    cv.Num exp_for_dec_enc = cv.Num 8 := by rfl

end basis_cv
