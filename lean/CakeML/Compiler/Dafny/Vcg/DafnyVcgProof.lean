import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.ResultMonad
import CakeML.Compiler.Dafny.Vcg.DafnyVcg
import CakeML.Compiler.Dafny.Vcg.DafnyWpCalc
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts
import CakeML.Hol4.Lists

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors result_monad dafny_vcg dafny_wp_calc mlint mlstring dafny_ast integer topological_sort dafny_misc dafny_semanticPrimitives dafnyProps dafny_evaluate dafny_evaluateProps dafny_eval_rel mlvector toto gcd misc mllist alist regexp_compiler alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort
hol4_simps mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def mlvector.toList_11 mlvector.toList_fromList dafny_eval_rel.eval_true_true dafny_eval_rel.conj_empty dafny_eval_rel.value_same_type_same_value dafnyProps.with_same_locals dafnyProps.with_same_clock dafnyProps.declare_local_clock dafnyProps.restore_caller_clock dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def dafny_ast.member_name_def dafny_ast.get_param_names_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def mlint.fromString_int_to_string mlint.fromString_toString mlint.fromNatString_toString dafny_wp_calc.False_thm dafny_wp_calc.conditions_hold_sing_conj dafny_wp_calc.eval_true_False dafny_wp_calc.locals_rel_same dafny_wp_calc.get_loc_def dafny_vcg.dest_met_def
set_option hol4.v2 true
set_option hol4.v3 true
attribute [-simp] List.mem_map List.map_inj_left List.map_map

namespace dafny_vcgProof
set_option autoImplicit false
open HOL
open dafny_ast (exp lhs_exp rhs_exp statement type)
open dafny_vcg (dest_ExpRhs dest_VarLhs find_assigned_in find_met freevars_aux_list freevars_list gen_ds_vars get_VarLhss list_disjoint list_subset mets_vcg stmt_vcg wrap_Old_list)
open dafny_wp_calc (assigned_in freevars freevars_aux met met_spec proved_methods stmt_wp wrap_Old)
open mlstring (mlstring)
open result_monad (result_mmap)

/- HOL4: ∀lhss vars. result_mmap dest_VarLhs lhss = INR vars ⇒ lhss = MAP VarLhs vars -/
theorem result_mmap_dest_VarLhs (lhss : List lhs_exp) (vars : List mlstring) :
    result_mmap dest_VarLhs lhss = Sum.inr vars → lhss = MAP lhs_exp.VarLhs vars := by
  hol4 ⟨lhss vars⟩ (Induct
  \\ simp_ [result_mmap_def, oneline bind_def]
  \\ Cases
  \\ simp_ [dest_VarLhs_def]
  \\ Cases
  \\ simp_ [AllCaseEqs])

/- HOL4: ∀lhss vars. result_mmap dest_ExpRhs lhss = INR vars ⇒ lhss = MAP ExpRhs vars -/
theorem result_mmap_dest_ExpRhs (lhss : List rhs_exp) (vars : List exp) :
    result_mmap dest_ExpRhs lhss = Sum.inr vars → lhss = MAP rhs_exp.ExpRhs vars := by
  hol4 ⟨lhss vars⟩ (Induct
  \\ simp_ [result_mmap_def, oneline bind_def]
  \\ Cases
  \\ simp_ [dest_ExpRhs_def]
  \\ Cases
  \\ simp_ [AllCaseEqs])

/- HOL4: ∀methods name method. find_met name methods = INR method ⇒ ∃spec body. method = Method name spec body ∧ MEM method methods -/
theorem find_met_inr (methods : List met) (name : mlstring) (method : met) :
    find_met name methods = Sum.inr method →
      ∃ spec body, method = met.Method name spec body ∧ MEM method methods := by
  hol4 ⟨methods name method⟩ (Induct
  \\ simp_ [find_met_def]
  \\ Cases
  \\ simp_ [find_met_def]
  \\ rpt gen_tac
  \\ CASE_TAC
  \\ simp_ []
  \\ strip_tac
  \\ gvs []
  \\ first_x_assum drule
  \\ rpt strip_tac
  \\ simp_ [])

/- HOL4: helper -/
theorem MEM_FLAT_MAP {α β : Type} (x : β) (f : α → List β) (l : List α) :
    (x ∈ FLAT (MAP f l)) = ∃ a, a ∈ l ∧ x ∈ f a := by
  induction l <;> simp [FLAT, MAP, *]

/- HOL4: helper -/
theorem BIGUNION_MAP {α β : Type} (f : α → HOL.set β) (l : List α) :
    BIGUNION (LIST_TO_SET (MAP f l)) = fun x => ∃ a, a ∈ l ∧ f a x := by
  funext x; simp [BIGUNION, LIST_TO_SET, List.mem_map]
  exact ⟨fun ⟨_, ⟨a, h, e⟩, k⟩ => ⟨a, h, e ▸ k⟩, fun ⟨a, h, k⟩ => ⟨_, ⟨a, h, rfl⟩, k⟩⟩

/- HOL4: helper -/
theorem MEM_FILTER_prop {α : Type} (P : α → Prop) (l : List α) (x : α) : (x ∈ FILTER P l) = (P x ∧ x ∈ l) := by
  induction l with
  | nil => simp [FILTER]
  | cons h t ih => by_cases hp : P h <;> simp [FILTER, hp, ih] <;> grind

/- HOL4: ∀e. (set ## set) (freevars_aux_list e) = freevars_aux e -/
theorem freevars_aux_list_eq (e : exp) :
    PAIR_MAP LIST_TO_SET LIST_TO_SET (freevars_aux_list e) = freevars_aux e := by
  hol4 ⟨e⟩ (recInduct freevars_aux_list_ind
  \\ rw_ [freevars_aux_def, freevars_aux_list_def]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ simp_ [LIST_TO_SET_FILTER, MAP_MAP_o, o_DEF, BIGUNION_MAP]
  \\ fs [Prod.ext_iff]
  \\ fs [EXTENSION]
  \\ simp_ [MEM_FLAT_MAP, IN, UNION, DIFF, List.mem_append, MEM_FILTER_prop, List.mem_map]
  \\ metis_tac [])

/- HOL4: ∀e. set (freevars_list e) = freevars e -/
theorem freevars_list_eq (e : exp) : LIST_TO_SET (freevars_list e) = freevars e := by
  hol4 ⟨e⟩ (rw_ [freevars_list_def, freevars_def, GSYM freevars_aux_list_eq]
  \\ simp_ [PAIR_MAP])

/- HOL4: list_disjoint xs ys ⇔ DISJOINT (set xs) (set ys) -/
theorem LIST_TO_SET_DISJOINT {α : Type} [Nonempty α] (xs : List α) (ys : List α) :
    list_disjoint xs ys = DISJOINT (LIST_TO_SET xs) (LIST_TO_SET ys) := by
  hol4 ⟨⟩ (simp_ [list_disjoint, list_inter, FILTER_EQ_NIL, EVERY_MEM]
  \\ fs [DISJOINT_DEF, EXTENSION]
  \\ metis_tac [])

/- HOL4: list_subset xs ys ⇔ set xs ⊆ set ys -/
theorem LIST_TO_SET_SUBSET {α : Type} [Nonempty α] (xs : List α) (ys : List α) :
    list_subset xs ys = SUBSET (LIST_TO_SET xs) (LIST_TO_SET ys) := by
  hol4 ⟨⟩ (simp_ [list_subset, EVERY_MEM, SUBSET_DEF])

/- HOL4: ∀ds. ALL_DISTINCT (gen_ds_vars ds) -/
theorem ALL_DISTINCT_gen_ds_vars {α : Type} [Nonempty α] (ds : List α) : ALL_DISTINCT (gen_ds_vars ds) := by
  hol4 ⟨ds⟩ (simp_ [ALL_DISTINCT_GENLIST, gen_ds_vars_def, num_to_str_11])

/- HOL4: ∀ds. LENGTH (gen_ds_vars ds) = LENGTH ds -/
theorem LENGTH_gen_ds_vars {α : Type} [Nonempty α] (ds : List α) : LENGTH (gen_ds_vars ds) = LENGTH ds := by
  hol4 ⟨ds⟩ (simp_ [gen_ds_vars_def])

/- HOL4: set xs x ⇔ MEM x xs -/
theorem LIST_TO_SET_MEM {α : Type} [Nonempty α] (xs : List α) (x : α) :
    LIST_TO_SET xs x = MEM x xs := by
  hol4 ⟨⟩ (Induct_on xs
  \\ gvs [])

/- HOL4: MEM v (get_VarLhss lhss) ⇔ MEM (VarLhs v) lhss -/
theorem MEM_get_VarLhss (v : mlstring) (lhss : List lhs_exp) :
    MEM v (get_VarLhss lhss) = MEM (lhs_exp.VarLhs v) lhss := by
  hol4 ⟨⟩ (Induct_on lhss
  \\ gvs [get_VarLhss_def]
  \\ Cases
  \\ gvs [])

/- HOL4: set (find_assigned_in stmt) = assigned_in stmt -/
theorem set_find_assigned_in (stmt : statement) : LIST_TO_SET (find_assigned_in stmt) = assigned_in stmt := by
  hol4 ⟨⟩ (Induct_on stmt
  \\ gvs [EXTENSION]
  \\ rpt strip_tac
  \\ gvs [find_assigned_in_def, assigned_in_def, LIST_TO_SET_MEM, MEM_get_VarLhss]
  \\ simp_ [GSYM LIST_TO_SET_IN, LIST_TO_SET_FILTER, IN_INTER]
  \\ simp_ [IN])

/- HOL4: helper -/
theorem assert_eq_INR (p : Prop) [Decidable p] (m : mlstring) (x : Unit) : (dafny_vcg.assert p m = Sum.inr x) = p := by
  unfold dafny_vcg.assert; split <;> simp_all

/- HOL4: helper -/
theorem dest_AssignArray_eq_INR (ass : List (lhs_exp × rhs_exp)) (a : mlstring) (i r : dafny_ast.exp) :
    dafny_vcg.dest_AssignArray ass = Sum.inr (a, i, r) → ass = [(lhs_exp.ArrSelLhs (exp.Var a) i, rhs_exp.ExpRhs r)] := by
  unfold dafny_vcg.dest_AssignArray; split <;> simp_all

/- HOL4: helper -/
theorem APPEND_CONS_mid {α : Type} (a c d e : List α) (b : α) :
    a ++ b :: c ++ d ++ e = APPEND (APPEND (APPEND (APPEND a [b]) c) d) e := by
  simp [APPEND]

/- HOL4: ∀m stmt post ens decs mods ls res.
    stmt_vcg m stmt post ens decs mods ls = INR res ⇒ stmt_wp (set m) res stmt post ens decs mods ls -/
theorem stmt_vcg_correct (m : List met) (stmt : statement) (post : List exp) (ens : List exp) (decs : Nat × List exp) (mods : List mlstring) (ls : List (mlstring × type)) (res : List exp) :
    stmt_vcg m stmt post ens decs mods ls = Sum.inr res → stmt_wp (LIST_TO_SET m) res stmt post ens decs mods ls := by
  hol4 ⟨m stmt post ens decs mods ls res⟩ (recInduct stmt_vcg_ind
  \\ rpt strip_tac
  >~ [(Skip)]
  >- (gvs [stmt_vcg_def]
      \\ irule stmt_wp.rule1)
  >~ [(Assert)]
  >- (gvs [stmt_vcg_def]
      \\ irule stmt_wp.rule2)
  >~ [(Print)]
  >- (gvs [stmt_vcg_def, assert_def]
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ irule stmt_wp.rule3
      \\ simp_ [])
  >~ [(Return)]
  >- (gvs [stmt_vcg_def]
      \\ irule stmt_wp.rule4)
  >~ [(dest_ArrayAlloc s₁ = none)]
  >- (gvs [stmt_vcg_def]
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ irule stmt_wp.rule5
      \\ qexists_tac (x)
      \\ res_tac
      \\ simp_ [])
  >~ [(statement.Then s₁ s₂)]
  >- (gvs [stmt_vcg_def]
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ gvs [oneline dest_ArrayAlloc_def, AllCaseEqs]
      \\ irule stmt_wp.rule10
      \\ fs [assert_eq_INR]
      \\ qexists_tac (False)
      \\ simp_ [])
  >~ [(If)]
  >- (gvs [stmt_vcg_def]
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ irule stmt_wp.rule6
      \\ simp_ [])
  >~ [(Dec)]
  >- (gvs [stmt_vcg_def, assert_def]
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ irule stmt_wp.rule7
      \\ gvs [IN, GSYM freevars_list_eq, LIST_TO_SET_app])
  >~ [(¬is_AssignArray ass)]
  >- (gvs [stmt_vcg_def, assert_def]
      \\ gvs [UNZIP_MAP]
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ irule stmt_wp.rule8
      \\ imp_res_tac result_mmap_len
      \\ simp_ []
      \\ (drule result_mmap_dest_VarLhs
          \\ disch_then assume_tac)
      \\ simp_ []
      \\ (drule result_mmap_dest_ExpRhs
          \\ disch_then assume_tac)
      \\ simp_ []
      \\ gvs [LIST_TO_SET_SUBSET, LIST_TO_SET_DISJOINT]
      \\ fs [DISJOINT_DEF, EVERY_MEM, EXTENSION]
      \\ metis_tac [])
  >~ [(is_AssignArray ass)]
  >- (gvs [stmt_vcg_def, assert_def]
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ imp_res_tac dest_AssignArray_eq_INR
      \\ gvs []
      \\ irule stmt_wp.rule9
      \\ simp_ []
      \\ qexists_tac (True)
      \\ simp_ [])
  >~ [(While)]
  >- (gvs [stmt_vcg_def, assert_def]
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ once_rewrite_tac [APPEND_CONS_mid]
      \\ irule stmt_wp.rule11
      \\ gvs [LIST_TO_SET_SUBSET, set_find_assigned_in, LIST_TO_SET_DISJOINT]
      \\ qexistsl_tac [True, x', gen_ds_vars ds]
      \\ simp_ [ALL_DISTINCT_gen_ds_vars, LENGTH_gen_ds_vars]
      \\ gvs [LIST_TO_SET_DISJOINT, freevars_list_eq]
      \\ fs [DISJOINT_DEF])
  >~ [(MetCall)]
  >- (gvs [stmt_vcg_def, assert_def]
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ drule find_met_inr
      \\ rpt strip_tac
      \\ gvs []
      \\ gvs [oneline bind_def, AllCaseEqs]
      \\ (drule result_mmap_dest_VarLhs
          \\ disch_then assume_tac)
      \\ simp_ []
      \\ irule stmt_wp.rule12
      \\ gvs [LIST_TO_SET_SUBSET, LIST_TO_SET_DISJOINT, freevars_list_eq]
      \\ conj_tac
      >- (simp_ [IN, LIST_TO_SET_app]
          \\ metis_tac [])
      \\ simp_ []
      \\ conj_tac
      >- (fs [DISJOINT_DEF, EVERY_MEM, EXTENSION]
          \\ metis_tac [])
      \\ qexists_tac (True)
      \\ fs [LIST_TO_SET_SUBSET, freevars_list_eq]))

/- HOL4: (∀e. MEM e args ⇒ wrap_Old_list vs e = wrap_Old (set vs) e) ⇒ MAP (wrap_Old_list vs) args = MAP (wrap_Old (set vs)) args -/
theorem mem_wrap_Old_list_eq (args : List exp) (vs : List mlstring) :
    (∀ (e : exp), MEM e args → wrap_Old_list vs e = wrap_Old (LIST_TO_SET vs) e) →
      MAP (wrap_Old_list vs) args = MAP (wrap_Old (LIST_TO_SET vs)) args := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ simp_ [MAP_MAP_o, o_DEF]
  \\ irule MAP_CONG
  \\ gvs [])

/- HOL4: ∀vs e. wrap_Old_list vs e = wrap_Old (set vs) e -/
theorem wrap_Old_list_eq_aux (vs : List mlstring) (e : exp) :
    wrap_Old_list vs e = wrap_Old (LIST_TO_SET vs) e := by
  hol4 ⟨vs e⟩ (recInduct wrap_Old_list_ind
  \\ rw_ [wrap_Old_list_def, wrap_Old_def, LIST_TO_SET_FILTER]
  >~ [(DIFF sss ttt)]
  >- (hol_have (DIFF (LIST_TO_SET vs) (LIST_TO_SET (MAP Prod.fst binds)) = INTER (fun x => ¬MEM x (MAP Prod.fst binds)) (LIST_TO_SET vs)) by_
        (simp_ [EXTENSION, IN, DIFF, INTER]
         \\ metis_tac [])
      \\ conj_tac
      >- (irule MAP_CONG
          \\ rw_ []
          \\ rpt (pairarg_tac
                  \\ gvs [])
          \\ res_tac)
      \\ fs [List.map_attach_eq_pmap, List.pmap_eq_map])
  >~ [(DELETE (LIST_TO_SET vs) vn)]
  >- (hol_have (DELETE (LIST_TO_SET vs) vn = INTER (fun x => ¬x = vn) (LIST_TO_SET vs)) by_
        (simp_ [EXTENSION, IN, DELETE, INTER]
         \\ metis_tac [])
      \\ gvs [])
  \\ irule MAP_CONG
  \\ gvs [])

/- HOL4: ∀vs. wrap_Old_list vs = wrap_Old (set vs) -/
theorem wrap_Old_list_eq (vs : List mlstring) : wrap_Old_list vs = wrap_Old (LIST_TO_SET vs) := by
  hol4 ⟨vs⟩ (simp_ [FUN_EQ_THM, wrap_Old_list_eq_aux])

/- HOL4: ∀xs x f ys. MEM x xs ∧ result_mmap f xs = INR ys ⇒ ∃y. f x = INR y ∧ MEM y ys -/
theorem mem_result_mmap_inr {α β : Type} [Nonempty α] [Nonempty β] (xs : List α) (x : α) (f : α → mlstring ⊕ β) (ys : List β) :
    MEM x xs ∧ result_mmap f xs = Sum.inr ys → ∃ y, f x = Sum.inr y ∧ MEM y ys := by
  hol4 ⟨xs x f ys⟩ (Induct
  \\ gvs []
  \\ rpt strip_tac
  \\ gvs [result_mmap_def, oneline bind_def, AllCaseEqs]
  \\ first_x_assum drule_all
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ∀mets vcs. mets_vcg mets = INR vcs ∧ EVERY (λ(vs,p). forall vs p) vcs ⇒ proved_methods (set mets) -/
theorem mets_vcg_correct (mets : List met) (vcs : List (List (mlstring × type) × exp)) :
    mets_vcg mets = Sum.inr vcs ∧ EVERY (fun (vs, p) => dafny_wp_calc.forall vs p) vcs → proved_methods (LIST_TO_SET mets) := by
  hol4 ⟨mets vcs⟩ (rpt strip_tac
  \\ gvs [mets_vcg_def, proved_methods_def]
  \\ rpt strip_tac
  \\ drule_all mem_result_mmap_inr
  \\ strip_tac
  \\ gvs [met_vcg_def, oneline bind_def, AllCaseEqs, AllCaseEqs]
  \\ drule stmt_vcg_correct
  \\ gvs []
  \\ simp_ [wrap_Old_list_eq]
  \\ disch_then irule_at
  \\ gvs [EVERY_MEM]
  \\ simp_ [GSYM freevars_list_eq]
  \\ res_tac
  \\ fs [])

end dafny_vcgProof
