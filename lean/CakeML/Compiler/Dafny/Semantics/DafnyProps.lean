import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors dafny_semanticPrimitives alist mlstring dafny_ast misc toto mllist alignment arithmetic blast bitstring bag byte combin container list pred_set finite_map rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort
hol4_simps mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def dafny_ast.member_name_def dafny_ast.get_param_names_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def dafny_semanticPrimitives.value_same_type_def dafny_semanticPrimitives.value_has_type_def dafny_semanticPrimitives.lit_to_val_def
set_option hol4.v2 true

namespace dafnyProps
set_option autoImplicit false
open HOL
open dafny_ast (exp member_decl program statement type)
open dafny_semanticPrimitives (alloc_array declare_local get_member get_member_aux pop_locals push_local push_locals restore_caller set_up_call state update_array update_local value)
open mlstring (mlstring)

/- HOL4: s with locals := s.locals = s -/
theorem with_same_locals (s : state) : { s with locals := state.locals s } = s := by
  hol4 ⟨⟩ (gvs [state_component_equality])

/- HOL4: s with clock := s.clock = s -/
theorem with_same_clock (s : state) : { s with clock := state.clock s } = s := by
  hol4 ⟨⟩ (gvs [state_component_equality])

/- HOL4: (declare_local s n).clock = s.clock -/
theorem declare_local_clock (s : state) (n : mlstring) : state.clock (declare_local s n) = state.clock s := by
  hol4 ⟨⟩ (gvs [declare_local_def])
attribute [hol_ss] declare_local_clock

/- HOL4: (restore_caller cur prev).clock = cur.clock -/
theorem restore_caller_clock (cur : state) (prev : state) :
    state.clock (restore_caller cur prev) = state.clock cur := by
  hol4 ⟨⟩ (gvs [restore_caller_def])
attribute [hol_ss] restore_caller_clock

/- HOL4: get_member_aux name members = SOME member ⇒ MEM member members -/
theorem get_member_aux_some_mem (name : mlstring) (members : List member_decl) (member : member_decl) :
    get_member_aux name members = some member → MEM member members := by
  hol4 ⟨⟩ (Induct_on members
  >- (simp_ [get_member_aux_def])
  \\ gen_tac
  \\ simp_ [get_member_aux_def]
  \\ CASE_TAC
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: get_member n p = SOME (Method n' ins reqs ens rds decrs outs mods body) ⇒ n' = n -/
theorem get_member_some_met_name (n : mlstring) (p : program) (n' : mlstring) (ins : List (mlstring × type)) (reqs : List exp) (ens : List exp) (rds : List exp) (decrs : List exp) (outs : List (mlstring × type)) (mods : List exp) (body : statement) :
    get_member n p = some (member_decl.Method n' ins reqs ens rds decrs outs mods body) → n' = n := by
  hol4 ⟨⟩ (namedCases_on (p) ["members"]
  \\ Induct_on members
  \\ gvs [get_member_def, get_member_aux_def]
  \\ qx_gen_tac member
  \\ rpt strip_tac
  \\ namedCases_on (member) ["mem_n _ _ _ _ _ _ _ _", "mem_n _ _ _ _ _ _"]
  \\ Cases_on (mem_n = n)
  \\ gvs [])

/- HOL4: get_member n p = SOME (Function n' ins res_t reqs rds decrs body) ⇒ n' = n -/
theorem get_member_some_fun_name (n : mlstring) (p : program) (n' : mlstring) (ins : List (mlstring × type)) (res_t : type) (reqs : List exp) (rds : List exp) (decrs : List exp) (body : exp) :
    get_member n p = some (member_decl.Function n' ins res_t reqs rds decrs body) → n' = n := by
  hol4 ⟨⟩ (namedCases_on (p) ["members"]
  \\ Induct_on members
  \\ gvs [get_member_def, get_member_aux_def]
  \\ qx_gen_tac member
  \\ rpt strip_tac
  \\ namedCases_on (member) ["mem_n _ _ _ _ _ _ _ _", "mem_n _ _ _ _ _ _"]
  \\ Cases_on (mem_n = n)
  \\ gvs [])

/- HOL4: SND x = z ⇔ ∃y. x = (y,z) -/
theorem snd_tuple {α β : Type} [Nonempty α] [Nonempty β] (x : β × α) (z : α) :
    (Prod.snd x = z) = ∃ y, x = (y, z) := by
  hol4 ⟨⟩ (Cases_on x
  \\ gvs [])

/- HOL4: push_locals s ((n,v)::ZIP (ns,vs)) = push_locals (push_local s n v) (ZIP (ns,vs)) -/
theorem push_locals_cons (s : state) (n : mlstring) (v : value) (ns : List mlstring) (vs : List value) :
    push_locals s ((n, v) :: ZIP (ns, vs)) = push_locals (push_local s n v) (ZIP (ns, vs)) := by
  hol4 ⟨⟩ (gvs [push_locals_def, push_local_def]
  \\ fs [GSYM APPEND_ASSOC, APPEND])

/- HOL4: ∀binds s s'. LENGTH (push_locals s binds).locals = LENGTH s.locals + LENGTH binds -/
theorem push_locals_len {α : Type} [Nonempty α] (binds : List (mlstring × value)) (s : state) (s' : α) :
    LENGTH (state.locals (push_locals s binds)) = LENGTH (state.locals s) + LENGTH binds := by
  hol4 ⟨binds s s'⟩ (Induct
  \\ gvs [push_locals_def])

/- HOL4: ∀n ys s. LENGTH ys = n ⇒ DROP n (push_locals s ys).locals = s.locals -/
theorem drop_push_locals (n : Nat) (ys : List (mlstring × value)) (s : state) :
    LENGTH ys = n → DROP n (state.locals (push_locals s ys)) = state.locals s := by
  hol4 ⟨n ys s⟩ (Induct
  \\ rpt strip_tac
  \\ gvs [push_locals_def, DROP_APPEND])

/- HOL4: s.locals ≠ [] ⇒ ∃s'. pop_locals 1 s = SOME s' -/
theorem pop_local_some (s : state) : ¬state.locals s = [] → ∃ s', pop_locals 1 s = some s' := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ Cases_on (s.locals)
  \\ gvs [safe_drop_def, pop_locals_def])

/- HOL4: set_up_call st in_ns in_vs outs = SOME st₁ ⇒ st₁.clock = st.clock -/
theorem set_up_call_clock_eq (st : state) (in_ns : List mlstring) (in_vs : List value) (outs : List mlstring) (st₁ : state) :
    set_up_call st in_ns in_vs outs = some st₁ → state.clock st₁ = state.clock st := by
  hol4 ⟨⟩ (gvs [set_up_call_def, safe_zip_def, state_component_equality, AllCaseEqs])

/- HOL4: set_up_call st in_ns in_vs outs = SOME st₁ ⇒
  set_up_call (st with clock := ck) in_ns in_vs outs = SOME (st₁ with clock := ck) -/
theorem set_up_call_some_with_clock (st : state) (in_ns : List mlstring) (in_vs : List value) (outs : List mlstring) (st₁ : state) (ck : Nat) :
    set_up_call st in_ns in_vs outs = some st₁ →
      set_up_call { st with clock := ck } in_ns in_vs outs = some { st₁ with clock := ck } := by
  hol4 ⟨⟩ (gvs [set_up_call_def, safe_zip_def, AllCaseEqs])

/- HOL4: set_up_call st in_ns in_vs outs = NONE ⇒ set_up_call (st with clock := ck) in_ns in_vs outs = NONE -/
theorem set_up_call_none_with_clock (st : state) (in_ns : List mlstring) (in_vs : List value) (outs : List mlstring) (ck : Nat) :
    set_up_call st in_ns in_vs outs = none → set_up_call { st with clock := ck } in_ns in_vs outs = none := by
  hol4 ⟨⟩ (gvs [set_up_call_def, AllCaseEqs])

/- HOL4: declare_local (s with clock := ck) n = declare_local s n with clock := ck -/
theorem declare_local_with_clock (ck : Nat) (s : state) (n : mlstring) :
    declare_local { s with clock := ck } n = { declare_local s n with clock := ck } := by
  hol4 ⟨⟩ (gvs [declare_local_def])

/- HOL4: pop_locals n s = SOME s' ⇒ pop_locals n (s with clock := ck) = SOME (s' with clock := ck) -/
theorem pop_locals_some_clock (n : Nat) (s : state) (s' : state) (ck : Nat) :
    pop_locals n s = some s' → pop_locals n { s with clock := ck } = some { s' with clock := ck } := by
  hol4 ⟨⟩ (gvs [pop_locals_def, state_component_equality, AllCaseEqs])

/- HOL4: pop_locals n s = SOME s' ⇒ s'.clock = s.clock -/
theorem pop_locals_clock_eq (n : Nat) (s : state) (s' : state) :
    pop_locals n s = some s' → state.clock s' = state.clock s := by
  hol4 ⟨⟩ (gvs [pop_locals_def, state_component_equality, AllCaseEqs])

/- HOL4: update_local s var val = SOME s' ⇒ update_local (s with clock := ck) var val = SOME (s' with clock := ck) -/
theorem update_local_some_with_clock (s : state) (var : mlstring) (val : value) (s' : state) (ck : Nat) :
    update_local s var val = some s' → update_local { s with clock := ck } var val = some { s' with clock := ck } := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_local_def, AllCaseEqs])

/- HOL4: update_local s var val = SOME s' ⇒ s'.clock = s.clock -/
theorem update_local_some_clock_eq (s : state) (var : mlstring) (val : value) (s' : state) :
    update_local s var val = some s' → state.clock s' = state.clock s := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_local_def, AllCaseEqs])

/- HOL4: update_local s var val = NONE ⇒ update_local (s with clock := ck) var val = NONE -/
theorem update_local_none_with_clock (s : state) (var : mlstring) (val : value) (ck : Nat) :
    update_local s var val = none → update_local { s with clock := ck } var val = none := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_local_def, AllCaseEqs])

/- HOL4: alloc_array s len init ty = NONE ⇒ alloc_array (s with clock := ck) len init ty = NONE -/
theorem alloc_array_none_with_clock (s : state) (len : value) (init : value) (ty : type) (ck : Nat) :
    alloc_array s len init ty = none → alloc_array { s with clock := ck } len init ty = none := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [alloc_array_def, AllCaseEqs])

/- HOL4: alloc_array s len init ty = SOME (s',arr) ⇒
  alloc_array (s with clock := ck) len init ty = SOME (s' with clock := ck,arr) -/
theorem alloc_array_some_with_clock (s : state) (len : value) (init : value) (ty : type) (s' : state) (arr : value) (ck : Nat) :
    alloc_array s len init ty = some (s', arr) →
      alloc_array { s with clock := ck } len init ty = some ({ s' with clock := ck }, arr) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [alloc_array_def, AllCaseEqs])

/- HOL4: alloc_array s len init ty = SOME (s',arr) ⇒ s'.clock = s.clock -/
theorem alloc_array_some_clock_eq (s : state) (len : value) (init : value) (ty : type) (s' : state) (arr : value) :
    alloc_array s len init ty = some (s', arr) → state.clock s' = state.clock s := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [alloc_array_def, AllCaseEqs])

/- HOL4: update_array s arr idx val = NONE ⇒ update_array (s with clock := ck) arr idx val = NONE -/
theorem update_array_none_with_clock (s : state) (arr : value) (idx : value) (val : value) (ck : Nat) :
    update_array s arr idx val = none → update_array { s with clock := ck } arr idx val = none := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_array_def, AllCaseEqs])

/- HOL4: update_array s arr idx val = SOME s' ⇒ update_array (s with clock := ck) arr idx val = SOME (s' with clock := ck) -/
theorem update_array_some_with_clock (s : state) (arr : value) (idx : value) (val : value) (s' : state) (ck : Nat) :
    update_array s arr idx val = some s' → update_array { s with clock := ck } arr idx val = some { s' with clock := ck } := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_array_def, AllCaseEqs])

/- HOL4: update_array s arr idx val = SOME s' ⇒ s'.clock = s.clock -/
theorem update_array_some_clock_eq (s : state) (arr : value) (idx : value) (val : value) (s' : state) :
    update_array s arr idx val = some s' → state.clock s' = state.clock s := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ gvs [update_array_def, AllCaseEqs])

/- HOL4: restore_caller (cur with clock := ck) prev = restore_caller cur prev with clock := ck -/
theorem restore_caller_cur_with_clock (ck : Nat) (cur : state) (prev : state) :
    restore_caller { cur with clock := ck } prev = { restore_caller cur prev with clock := ck } := by
  hol4 ⟨⟩ (gvs [restore_caller_def])

/- HOL4: restore_caller cur (prev with clock := ck) = restore_caller cur prev -/
theorem restore_caller_prev_with_clock (cur : state) (ck : Nat) (prev : state) :
    restore_caller cur { prev with clock := ck } = restore_caller cur prev := by
  hol4 ⟨⟩ (gvs [restore_caller_def])

end dafnyProps
