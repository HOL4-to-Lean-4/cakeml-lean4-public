import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.ResultMonadDefs
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors mlstring misc toto mllist alignment alist arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort
hol4_simps mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def
set_option hol4.v2 true

namespace result_monad
set_option autoImplicit false
open HOL
open mlstring (mlstring)

/- HOL4: ∀f xs ys. result_mmap f xs = INR ys ⇒ LENGTH ys = LENGTH xs -/
theorem result_mmap_len {α β : Type} [Nonempty α] [Nonempty β] (f : α → mlstring ⊕ β) (xs : List α) (ys : List β) :
    result_mmap f xs = Sum.inr ys → LENGTH ys = LENGTH xs := by
  hol4 ⟨f xs ys⟩ (Induct_on xs
  \\ rpt strip_tac
  \\ gvs [result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ res_tac)

/- HOL4: ∀xs ys. result_mmap f xs = INR ys ∧ MEM y ys ⇒ ∃x. f x = INR y ∧ MEM x xs -/
theorem mem_result_mmap_rl {α β : Type} [Nonempty α] [Nonempty β] (f : α → mlstring ⊕ β) (y : β) (xs : List α) (ys : List β) :
    result_mmap f xs = Sum.inr ys ∧ MEM y ys → ∃ x, f x = Sum.inr y ∧ MEM x xs := by
  hol4 ⟨xs ys⟩ (Induct
  \\ rpt strip_tac
  \\ gvs [result_mmap_def, oneline bind_def, AllCaseEqs, List.mem_cons]
  \\ res_tac
  \\ metis_tac [])

/- HOL4: ∀xs ys. result_mmap f xs = INR ys ∧ MEM x xs ⇒ ∃y. f x = INR y ∧ MEM y ys -/
theorem mem_result_mmap_lr {α β : Type} [Nonempty α] [Nonempty β] (f : α → mlstring ⊕ β) (x : α) (xs : List α) (ys : List β) :
    result_mmap f xs = Sum.inr ys ∧ MEM x xs → ∃ y, f x = Sum.inr y ∧ MEM y ys := by
  hol4 ⟨xs ys⟩ (Induct
  \\ rpt strip_tac
  \\ gvs [result_mmap_def, oneline bind_def, AllCaseEqs])

/- HOL4: ∀f xs ys zs. result_mmap2 f xs ys = INR zs ⇒ LENGTH zs = LENGTH ys ∧ LENGTH ys = LENGTH xs -/
theorem result_mmap2_len {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f : α → β → mlstring ⊕ γ) (xs : List α) (ys : List β) (zs : List γ) :
    result_mmap2 f xs ys = Sum.inr zs → LENGTH zs = LENGTH ys ∧ LENGTH ys = LENGTH xs := by
  hol4 ⟨f xs ys zs⟩ (Induct_on xs
  \\ Cases_on ys
  \\ gvs [result_mmap2_def, oneline bind_def, AllCaseEqs]
  \\ rpt strip_tac
  \\ res_tac
  \\ Cases_on zs
  \\ gvs [])

end result_monad
