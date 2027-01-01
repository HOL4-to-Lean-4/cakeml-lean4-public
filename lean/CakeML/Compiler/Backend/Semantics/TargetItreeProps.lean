import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Backend.Semantics.TargetItreePropsDefs
import CakeML.Prelude.Itree
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Compiler.Backend.Semantics.TargetItreeSem
import CakeML.Semantics.AltSemantics.ItreeSemantics
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsProps
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors targetSem itree target_itreeSem itree_semantics itree_semanticsProps lab_to_target wordSem evaluateProps asmProps «namespace» ast ffi semanticPrimitives smallStep fpSem option relation pair list arithmetic llist pred_set smallStepProps lprefix_lub lab_filter mllist wordLang alignment finite_map misc asm machine_ieee backend_common evaluate namespaceProps semanticPrimitivesProps asmSem alist integer words string mlstring determ labLang indexedLists toto sorting mergesort stackLang blast bitstring bag byte combin container rich_list comparison bit sptree set_sep integer_word address path res_quan bigStep
hol4_simps labLang.Section_num_def labLang.Section_lines_def labLang.Section_metadata_def determ.Rerr_to_decl_step_result_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def semanticPrimitivesProps.with_same_v semanticPrimitivesProps.unchanged_env semanticPrimitivesProps.Boolv_11 semanticPrimitivesProps.extend_dec_env_assoc semanticPrimitivesProps.shift_lookup_def semanticPrimitivesProps.do_shift_def semanticPrimitivesProps.do_word_op_def semanticPrimitivesProps.do_word_to_int_def semanticPrimitivesProps.do_word_from_int_def semanticPrimitivesProps.lit_same_type_refl semanticPrimitivesProps.map_error_result_def semanticPrimitivesProps.map_error_result_Rtype_error semanticPrimitivesProps.map_error_result_I semanticPrimitivesProps.map_result_def semanticPrimitivesProps.map_result_Rval semanticPrimitivesProps.map_result_Rerr semanticPrimitivesProps.exc_rel_def semanticPrimitivesProps.exc_rel_raise1 semanticPrimitivesProps.exc_rel_raise2 semanticPrimitivesProps.exc_rel_type_error1 semanticPrimitivesProps.exc_rel_type_error2 semanticPrimitivesProps.exc_rel_refl semanticPrimitivesProps.result_rel_def semanticPrimitivesProps.result_rel_Rval semanticPrimitivesProps.result_rel_Rerr1 semanticPrimitivesProps.result_rel_Rerr2 semanticPrimitivesProps.result_rel_refl semanticPrimitivesProps.every_error_result_def semanticPrimitivesProps.every_result_def semanticPrimitivesProps.map_sv_def semanticPrimitivesProps.dest_Refv_def semanticPrimitivesProps.is_Refv_def semanticPrimitivesProps.sv_every_def semanticPrimitivesProps.sv_rel_def semanticPrimitivesProps.sv_rel_refl semanticPrimitivesProps.store_v_vs_def semanticPrimitivesProps.map_match_def semanticPrimitivesProps.ctors_of_tdef_def semanticPrimitivesProps.ctors_of_dec_def semanticPrimitivesProps.FV_def semanticPrimitivesProps.FV_dec_def semanticPrimitivesProps.nat_to_v_11 namespaceProps.mk_id_11 namespaceProps.id_to_mods_mk_id namespaceProps.id_to_namemods_mk_id namespaceProps.nsLookup_nsEmpty namespaceProps.nsLookupMod_nsEmpty namespaceProps.nsOpen_nil namespaceProps.nsOpen_cons namespaceProps.nsAppend_nsEmpty namespaceProps.alist_to_ns_nil namespaceProps.nsSub_nsEmpty namespaceProps.nsAll_nsEmpty namespaceProps.nsAll2_nsEmpty namespaceProps.nsDom_nsEmpty namespaceProps.nsDomMod_nsEmpty namespaceProps.nsMap_nsEmpty namespaceProps.nsBind_nsEmpty namespaceProps.alist_to_ns_cons namespaceProps.nsAppend_nsBind namespaceProps.nsAppend_alist_to_ns namespaceProps.nsAppend_assoc namespaceProps.nsLookup_nsBind namespaceProps.nsAppend_nsSing namespaceProps.nsLookup_nsSing namespaceProps.nsAll_nsSing namespaceProps.nsAll2_nsSing namespaceProps.nsMap_nsSing namespaceProps.nsLookupMod_nsSing namespaceProps.nsBind_11 namespaceProps.nsDom_nsBind namespaceProps.nsDom_nsSing namespaceProps.nsDomMod_nsBind namespaceProps.nsDomMod_nsSing namespaceProps.nsLookupMod_alist_to_ns namespaceProps.alist_to_ns_11 namespaceProps.nsDom_alist_to_ns namespaceProps.nsLookup_nsLift_append namespaceProps.nsDom_nsAppend_alist namespaceProps.eALL_T namespaceProps.nsAll_nsLift namespaceProps.nsAll2_nsLift namespaceProps.nsMap_alist_to_ns namespaceProps.nsMap_I namespaceProps.nsDomMod_alist_to_ns evaluate.list_result_def asm.is_load_def misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def wordLang.cutsets_max_def mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set smallStepProps.extend_dec_env_empty_dec_env semanticPrimitives.one_con_check_def semanticPrimitives.dest_Litv_def semanticPrimitives.the_Litv_IntLit_def semanticPrimitives.the_Litv_Word8_def semanticPrimitives.the_Litv_Word64_def semanticPrimitives.the_Litv_Float64_def semanticPrimitives.the_Litv_Char_def semanticPrimitives.the_Boolv_def semanticPrimitives.num_cmp_def semanticPrimitives.int_cmp_def semanticPrimitives.str_cmp_def ast.every_exp_def asmProps.upd_pc_simps asmProps.binop_upd_consts asmProps.arith_upd_consts asmProps.fp_upd_consts asmProps.asm_consts evaluateProps.no_ptr_eq_def evaluateProps.dest_IO_event_def evaluateProps.io_events_mono_refl evaluateProps.list_result_eq_Rval evaluateProps.list_result_eq_Rerr evaluateProps.result_rel_list_result evaluateProps.evaluate_nil evaluateProps.evaluate_decs_nil evaluateProps.do_eval_NONE wordSem.is_word_def wordSem.get_word_def wordSem.bad_fun_return_def wordSem.cont_loop_def wordSem.exit_loop_def lab_to_target.compile_shmem_def lab_to_target.sec_ok_light_def lab_to_target.zero_labs_acc_of_def itree_semanticsProps.step_n_same itree_semanticsProps.trace_prefix_Div itree_semanticsProps.lprefix_lub_SING itree_semanticsProps.lprefix_lub_LNIL itree_semantics.dreturn_def itree_semantics.dpush_def

namespace target_itreeProps
open HOL
open asm (Addr addr asm_config)
open asmProps (target)
open ffi (ExtCall FFI_failed IO_event MappedRead MappedWrite SharedMem ffi_outcome ffiname io_event oracle_result shmem_op)
open itree (Div' Ret Ret' Vis Vis' itree itree_next)
open itree_semanticsProps (trace_prefix)
open misc (find_index shift_seq)
open mlstring (implode mlstring)
open targetSem (apply_oracle encoded_bytes_in_mem is_valid_mapped_read is_valid_mapped_write machine_config read_ffi_bytearray read_ffi_bytearrays)
open target_itreeSem (eval eval_to machine_sem_itree result)

/- HOL4: itree$itree_unfold_err (equation; not among the library's facts) -/
theorem itree_unfold_err_eq {S A E R X : Type} [Nonempty R] (f : S → itree.itree_next A E R S)
    (err : (E → A → Prop) × (E → X → R) × (E → R)) (s : S) :
    itree.itree_unfold_err f err s =
      match f s with
      | .Ret' r => itree.Ret r
      | .Div' => itree.Div
      | .Vis' e g =>
        itree.Vis e fun a =>
          match a with
          | .inl x => itree.Ret (err.2.1 e x)
          | .inr y => if err.1 e y then itree.itree_unfold_err f err (g y) else itree.Ret (err.2.2 e) := by
  have ext (u v : itree.itree (Sum X A) E R) (h : ∀ p, u.obs p = v.obs p) : u = v := by
    cases u; cases v; simp only [itree.itree.mk.injEq]; exact funext h
  apply ext
  intro p
  cases p with
  | nil =>
    simp only [itree.itree_unfold_err, itree.itree_unfold_err_path]
    cases f s <;> rfl
  | cons a p =>
    simp only [itree.itree_unfold_err, itree.itree_unfold_err_path]
    cases f s with
    | Ret' => rfl
    | Div' => rfl
    | Vis' e g =>
      cases a with
      | inl x => cases p <;> simp [itree.Vis, itree.Ret]
      | inr y =>
        by_cases h : err.1 e y
        · simp [itree.Vis, h]
        · cases p <;> simp [itree.Vis, itree.Ret, h]

/- HOL4: machine_sem_itree (mc,ms) =
  case eval (mc,ms) of
    Ret' r => ireturn r
  | Div' => Div
  | Vis' (s,ws1,ws2) f =>
    Vis (s,ws1,ws2)
      (λa.
         case a of
           INL x => ireturn (FinalFFI (s,ws1,ws2) x)
         | INR y => if LENGTH ws2 = LENGTH y then machine_sem_itree (f y) else ireturn (FinalFFI (s,ws1,ws2) FFI_failed)) -/
theorem machine_sem_itree {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) :
    target_itreeSem.machine_sem_itree (mc, ms) =
      match target_itreeSem.eval (mc, ms) with
      | .Ret' r => Ret r
      | .Div' => itree.Div
      | .Vis' v1 f =>
        match v1 with
        | (s, v4) =>
          match v4 with
          | (ws1, ws2) =>
            Vis (s, ws1, ws2) fun a =>
              match a with
              | .inl x => Ret (result.FinalFFI (s, ws1, ws2) x)
              | .inr y =>
                if LENGTH ws2 = LENGTH y then target_itreeSem.machine_sem_itree (f y) else Ret (result.FinalFFI (s, ws1, ws2) FFI_failed) := by
  hol4 ⟨⟩ (rw_ [machine_sem_itree_def]
  \\ once_rewrite_tac [itree_unfold_err_eq]
  \\ Cases_on (target_itreeSem.eval (mc, ms))
  \\ gvs []
  \\ PairCases_on p
  \\ gvs []
  \\ (AP_TERM_TAC
      \\ rw_ [FUN_EQ_THM])
  \\ CASE_TAC
  \\ gvs []
  \\ CASE_TAC
  \\ gvs []
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: itree$itree_CASE clauses (not among the library's facts) -/
theorem itree_CASE_Ret {A E R B : Type} [Nonempty R] (r : R) (ret : R → B) (div : B) (vis : E → (A → itree.itree A E R) → B) :
    itree.itree_CASE (itree.Ret r) ret div vis = ret r := rfl

theorem itree_CASE_Div {A E R B : Type} [Nonempty R] (ret : R → B) (div : B) (vis : E → (A → itree.itree A E R) → B) :
    itree.itree_CASE (itree.Div : itree.itree A E R) ret div vis = div := rfl

theorem itree_CASE_Vis {A E R B : Type} [Nonempty R] (e : E) (g : A → itree.itree A E R) (ret : R → B) (div : B)
    (vis : E → (A → itree.itree A E R) → B) :
    itree.itree_CASE (itree.Vis e g) ret div vis = vis e g := rfl

/- HOL4: trace_prefix 0 (oracle,ffi_st) (machine_sem_itree (mc,ms)) = ([],NONE) ∧
  trace_prefix (SUC n) (oracle,ffi_st) (machine_sem_itree (mc,ms)) =
  case eval (mc,ms) of
    Ret' r => ([],SOME r)
  | Div' => ([],NONE)
  | Vis' (s,conf,ws) f =>
    case oracle s ffi_st conf ws of
      Oracle_return ffi_st' ws' =>
        if LENGTH ws ≠ LENGTH ws' ∧ n = 0 then ([],NONE)
        else if LENGTH ws ≠ LENGTH ws' then ([],SOME (FinalFFI (s,conf,ws) FFI_failed))
        else
          (let
             (io,res) = trace_prefix n (oracle,ffi_st') (machine_sem_itree (f ws'))
           in
             (IO_event s conf (ZIP (ws,ws'))::io,res))
    | Oracle_final outcome => if n = 0 then ([],NONE) else ([],SOME (FinalFFI (s,conf,ws) outcome)) -/
theorem trace_prefix_machine_sem_itree {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (oracle : ffiname → α → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result α) (ffi_st : α) (mc : machine_config β γ δ) (ms : γ) (n : Nat) :
    trace_prefix 0 (oracle, ffi_st) (target_itreeSem.machine_sem_itree (mc, ms)) = ([], none) ∧
      trace_prefix (Nat.succ n) (oracle, ffi_st) (target_itreeSem.machine_sem_itree (mc, ms)) =
        match target_itreeSem.eval (mc, ms) with
        | .Ret' r => ([], some r)
        | .Div' => ([], none)
        | .Vis' v1 f =>
          match v1 with
          | (s, v4) =>
            match v4 with
            | (conf, ws) =>
              match oracle s ffi_st conf ws with
              | .Oracle_return ffi_st' ws' =>
                if ¬LENGTH ws = LENGTH ws' ∧ n = 0 then ([], none)
                else
                  if ¬LENGTH ws = LENGTH ws' then ([], some (result.FinalFFI (s, conf, ws) FFI_failed))
                  else
                    let (io, res) := trace_prefix n (oracle, ffi_st') (target_itreeSem.machine_sem_itree (f ws'));
                    (IO_event s conf (ZIP (ws, ws')) :: io, res)
              | .Oracle_final outcome => if n = 0 then ([], none) else ([], some (result.FinalFFI (s, conf, ws) outcome)) := by
  hol4 ⟨⟩ (conj_tac
  >- rw_ [trace_prefix_def]
  \\ Cases_on (target_itreeSem.eval (mc, ms))
  \\ gvs []
  >- (hol_have (target_itreeSem.machine_sem_itree (mc, ms) = Ret r) by_
        (once_rewrite_tac [machine_sem_itree]
         \\ gvs [])
      \\ gvs []
      \\ once_rewrite_tac [trace_prefix_def]
      \\ simp_ [itree_CASE_Ret])
  >- (hol_have (target_itreeSem.machine_sem_itree (mc, ms) = itree.Div) by_
        (once_rewrite_tac [machine_sem_itree]
         \\ gvs [])
      \\ gvs []
      \\ once_rewrite_tac [trace_prefix_def]
      \\ simp_ [itree_CASE_Div])
  \\ PairCases_on p
  \\ gvs []
  \\ hol_have (target_itreeSem.machine_sem_itree (mc, ms) = Vis (p0, p1, p2) (fun a => match a with | .inl x => Ret (result.FinalFFI (p0, p1, p2) x) | .inr y => if LENGTH p2 = LENGTH y then target_itreeSem.machine_sem_itree (f y) else Ret (result.FinalFFI (p0, p1, p2) FFI_failed))) by_
       (once_rewrite_tac [machine_sem_itree]
        \\ gvs [])
  \\ gvs []
  \\ once_rewrite_tac [trace_prefix_def]
  \\ simp_ [itree_CASE_Vis]
  \\ Cases_on (oracle p0 ffi_st p1 p2)
  \\ gvs []
  >- (Cases_on (LENGTH p2 = LENGTH l)
      \\ gvs []
      \\ Cases_on n
      \\ gvs [trace_prefix_def]
      \\ once_rewrite_tac [trace_prefix_def]
      \\ simp_ [itree_CASE_Ret])
  \\ Cases_on n
  \\ gvs [trace_prefix_def]
  \\ once_rewrite_tac [trace_prefix_def]
  \\ simp_ [itree_CASE_Ret])

/- HOL4: eval (mc,ms) = eval (mc',ms') ⇒ machine_sem_itree (mc,ms) = machine_sem_itree (mc',ms') -/
theorem machine_sem_itree_eq {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) (mc' : machine_config α β γ) (ms' : β) :
    target_itreeSem.eval (mc, ms) = target_itreeSem.eval (mc', ms') → target_itreeSem.machine_sem_itree (mc, ms) = target_itreeSem.machine_sem_itree (mc', ms') := by
  hol4 ⟨⟩ (rw_ [machine_sem_itree])

/- HOL4: eval_to' 0 mc ms = (Div',mc,ms) -/
theorem eval_to'_0 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) :
    eval_to' 0 mc ms = (Div', mc, ms) := by
  hol4 ⟨⟩ (rw_ [Once eval_to'_def])
attribute [hol_ss] eval_to'_0

/- HOL4: ∀k mc ms. eval_to k mc ms = FST (eval_to' k mc ms) -/
theorem eval_to_eval_to' {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : Nat) (mc : machine_config α β γ) (ms : β) :
    eval_to k mc ms = Prod.fst (eval_to' k mc ms) := by
  hol4 ⟨k mc ms⟩ (recInduct eval_to_ind
  \\ rw_ []
  \\ simp_ [Once eval_to_def, Once eval_to'_def]
  \\ CASE_TAC
  \\ gvs []
  \\ CASE_TAC
  \\ gvs []
  \\ CASE_TAC
  \\ gvs [apply_oracle_def]
  \\ CASE_TAC
  \\ gvs []
  \\ rpt (CASE_TAC
          \\ gvs [])
  \\ pairarg_tac
  \\ gvs []
  \\ rpt (CASE_TAC
          \\ gvs []))

/- HOL4: eval_to' 0 mc ms = (Div',mc,ms) ∧
  eval_to' (SUC n) mc ms =
  case eval_to' 1 mc ms of
    (Ret' v7,v3) => (Ret' v7,v3)
  | (Div',mc',ms') => eval_to' n mc' ms'
  | (Vis' v8 v9,v3) => (Vis' v8 v9,v3) -/
theorem eval_to'_step {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) (n : Nat) :
    eval_to' 0 mc ms = (Div', mc, ms) ∧
      eval_to' (Nat.succ n) mc ms =
        match eval_to' 1 mc ms with
        | (v2, v3) =>
          match v2 with
          | .Ret' v7 => (Ret' v7, v3)
          | .Div' =>
            (match v3 with
            | (mc', ms') => eval_to' n mc' ms')
          | .Vis' v8 v9 => (Vis' v8 v9, v3) := by
  hol4 ⟨⟩ (conj_tac
  >- simp_ [eval_to'_0]
  \\ qabbrev_tac g = (fun (c : machine_config α β γ) (s : β) => eval_to' n c s)
  \\ once_rewrite_tac [eval_to'_def]
  \\ once_rewrite_tac [eval_to'_def]
  \\ simp_ [eval_to'_0]
  \\ unabbrev g
  \\ rpt (CASE_TAC
          \\ gvs [apply_oracle_def, eval_to'_0]))

/- HOL4: eval_to' 0 mc ms = (Div',mc,ms) ∧
  eval_to' (SUC n) mc ms =
  case eval_to' n mc ms of
    (Ret' v7,v3) => (Ret' v7,v3)
  | (Div',mc',ms') => eval_to' 1 mc' ms'
  | (Vis' v8 v9,v3) => (Vis' v8 v9,v3) -/
theorem eval_to'_step_alt {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) (n : Nat) :
    eval_to' 0 mc ms = (Div', mc, ms) ∧
      eval_to' (Nat.succ n) mc ms =
        match eval_to' n mc ms with
        | (v2, v3) =>
          match v2 with
          | .Ret' v7 => (Ret' v7, v3)
          | .Div' =>
            (match v3 with
            | (mc', ms') => eval_to' 1 mc' ms')
          | .Vis' v8 v9 => (Vis' v8 v9, v3) := by
  hol4 ⟨⟩ (conj_tac
  >- simp_ [eval_to'_0]
  \\ (revert_var ms
      \\ revert_var mc
      \\ revert_var n)
  \\ Induct
  >- (rpt gen_tac
      \\ simp_ [eval_to'_0])
  \\ rpt gen_tac
  \\ mp_tac_spec eval_to'_step [mc, ms, Nat.succ ‹Nat›] mp_tac
  \\ strip_tac
  \\ mp_tac_spec eval_to'_step [mc, ms, ‹Nat›] mp_tac
  \\ strip_tac
  \\ qabbrev_tac ev = (eval_to' 1 mc ms)
  \\ PairCases_on ev
  \\ gvs []
  \\ Cases_on ev0
  \\ gvs [])

/- HOL4: ∀a b.
    eval_to' (a + b) mc ms =
    case eval_to' b mc ms of
      (Ret' v7,v3) => (Ret' v7,v3)
    | (Div',mc',ms') => eval_to' a mc' ms'
    | (Vis' v8 v9,v3) => (Vis' v8 v9,v3) -/
theorem eval_to'_add {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) (a : Nat) (b : Nat) :
    eval_to' (a + b) mc ms =
      match eval_to' b mc ms with
      | (v2, v3) =>
        match v2 with
        | .Ret' v7 => (Ret' v7, v3)
        | .Div' =>
          (match v3 with
          | (mc', ms') => eval_to' a mc' ms')
        | .Vis' v8 v9 => (Vis' v8 v9, v3) := by
  hol4 ⟨a b⟩ (Induct
  >- (gen_tac
      \\ qabbrev_tac ev = (eval_to' b mc ms)
      \\ PairCases_on ev
      \\ Cases_on ev0
      \\ gvs [eval_to'_0, Nat.zero_add])
  \\ qabbrev_tac k = ‹Nat›
  \\ gen_tac
  \\ hol_have (Nat.succ k + b = k + Nat.succ b) by_ (simp_ [Nat.succ_add, Nat.add_succ])
  \\ gvs []
  \\ mp_tac_spec eval_to'_step_alt [mc, ms, b] mp_tac
  \\ strip_tac
  \\ qabbrev_tac ev = (eval_to' b mc ms)
  \\ PairCases_on ev
  \\ mp_tac_spec eval_to'_step [ev1, ev2, k] mp_tac
  \\ strip_tac
  \\ Cases_on ev0
  \\ gvs [])

/- HOL4: ∀a b.
    eval_to' (a + b) mc ms =
    case eval_to' a mc ms of
      (Ret' v7,v3) => (Ret' v7,v3)
    | (Div',mc',ms') => eval_to' b mc' ms'
    | (Vis' v8 v9,v3) => (Vis' v8 v9,v3) -/
theorem eval_to'_add_alt {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) (a : Nat) (b : Nat) :
    eval_to' (a + b) mc ms =
      match eval_to' a mc ms with
      | (v2, v3) =>
        match v2 with
        | .Ret' v7 => (Ret' v7, v3)
        | .Div' =>
          (match v3 with
          | (mc', ms') => eval_to' b mc' ms')
        | .Vis' v8 v9 => (Vis' v8 v9, v3) := by
  hol4 ⟨⟩ (once_rewrite_tac [ADD_COMM]
  \\ simp_ [eval_to'_add])

/- HOL4: ∀k mc ms res k'. eval_to' k mc ms = res ∧ FST res ≠ Div' ∧ k ≤ k' ⇒ eval_to' k' mc ms = res -/
theorem eval_to'_add_clock {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : Nat) (mc : machine_config α β γ) (ms : β) (res : itree_next (List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) result
    (machine_config α β γ × β) ×
  machine_config α β γ × β) (k' : Nat) :
    eval_to' k mc ms = res ∧ ¬Prod.fst res = Div' ∧ k ≤ k' → eval_to' k' mc ms = res := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec eval_to'_add_alt [mc, ms, k, k' - k] mp_tac
  \\ hol_have (k + (k' - k) = k') by_ (decide_tac)
  \\ gvs []
  \\ strip_tac
  \\ Cases_on (eval_to' k mc ms)
  \\ Cases_on q
  \\ gvs [])

/- HOL4: ∀k mc ms res1 res2 k'.
    eval_to' k mc ms = res1 ∧ eval_to' k' mc ms = res2 ∧ FST res1 ≠ Div' ∧ FST res2 ≠ Div' ⇒ res1 = res2 -/
theorem eval_to'_agree {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : Nat) (mc : machine_config α β γ) (ms : β) (res1 : itree_next (List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) result
    (machine_config α β γ × β) ×
  machine_config α β γ × β) (res2 : itree_next (List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) result
    (machine_config α β γ × β) ×
  machine_config α β γ × β) (k' : Nat) :
    eval_to' k mc ms = res1 ∧ eval_to' k' mc ms = res2 ∧ ¬Prod.fst res1 = Div' ∧ ¬Prod.fst res2 = Div' → res1 = res2 := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on (k ≤ k')
  >- metis_tac [eval_to'_add_clock]
  \\ hol_have (k' ≤ k) by_ (decide_tac)
  \\ metis_tac [eval_to'_add_clock])

/- HOL4: eval_to' k mc ms = res ∧ FST res = Div' ∧ k' ≤ k ⇒ FST (eval_to' k' mc ms) = Div' -/
theorem eval_to'_remove_clock {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : Nat) (mc : machine_config α β γ) (ms : β) (res : itree_next (List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) result
    (machine_config α β γ × β) ×
  machine_config α β γ × β) (k' : Nat) :
    eval_to' k mc ms = res ∧ Prod.fst res = Div' ∧ k' ≤ k → Prod.fst (eval_to' k' mc ms) = Div' := by
  hol4 ⟨⟩ (metis_tac [eval_to'_add_clock, PAIR])

/- HOL4: ∀k mc ffi ms res.
    eval_to' k mc ms = res ∧ FST res ≠ Div' ⇒
    ∃k'. k' ≤ k ∧ eval_to' k' mc ms = res ∧ ∀m. m < k' ⇒ ∃mc' ms'. eval_to' m mc ms = (Div',mc',ms') -/
theorem eval_to'_min {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (k : Nat) (mc : machine_config α β γ) (ffi : δ) (ms : β) (res : itree_next (List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) result
    (machine_config α β γ × β) ×
  machine_config α β γ × β) :
    eval_to' k mc ms = res ∧ ¬Prod.fst res = Div' →
      ∃ k', k' ≤ k ∧ eval_to' k' mc ms = res ∧ ∀ (m : Nat), m < k' → ∃ mc' ms', eval_to' m mc ms = (Div', mc', ms') := by
  hol4 ⟨k mc ffi ms res⟩ (Induct
  \\ rw_ []
  \\ qabbrev_tac k = ‹Nat›
  \\ qabbrev_tac res = (eval_to' (Nat.succ k) mc ms)
  \\ PairCases_on res
  \\ gvs []
  \\ gvs [eval_to'_step_alt]
  \\ Cases_on (eval_to' k mc ms)
  \\ gvs []
  \\ Cases_on q
  \\ gvs []
  >- (PairCases_on r
      \\ mp_tac_spec eval_to'_step_alt [mc, ms, k] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ first_x_assum (qspecl_then [mc, ms] assume_tac)
      \\ gvs []
      \\ qexists_tac (‹Nat›)
      \\ simp_ [])
  >- (PairCases_on r
      \\ gvs []
      \\ qexists_tac (Nat.succ k)
      \\ simp_ [eval_to'_step_alt]
      \\ rw_ []
      \\ drule eval_to'_remove_clock
      \\ simp_ []
      \\ disch_then (qspecl_then [m] mp_tac)
      \\ simp_ []
      \\ metis_tac [PAIR])
  >- (PairCases_on r
      \\ mp_tac_spec eval_to'_step_alt [mc, ms, k] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ first_x_assum (qspecl_then [mc, ms] assume_tac)
      \\ gvs []
      \\ qexists_tac (‹Nat›)
      \\ simp_ []))

/- HOL4: ∀k mc ms p out mc' ms'. eval_to' k mc ms ≠ (Ret' (FinalFFI p out),mc',ms') -/
theorem eval_to'_Ret_FinalFFI {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : Nat) (mc : machine_config α β γ) (ms : β) (p : ffiname × List (word (Fin 8)) × List (word (Fin 8))) (out : ffi_outcome) (mc' : machine_config α β γ) (ms' : β) :
    ¬eval_to' k mc ms = (Ret' (result.FinalFFI p out), mc', ms') := by
  hol4 ⟨k mc ms p out mc' ms'⟩ (recInduct eval_to'_ind
  \\ rw_ []
  \\ simp_ [Once eval_to'_def]
  \\ (gvs [apply_oracle_def]
      \\ every_case_tac
      \\ fs [])
  \\ rw_ [DISJ_EQ_IMP]
  \\ gvs []
  \\ metis_tac [])

/- HOL4: (∃s. x = SharedMem s) ⇔ ∀s. x ≠ ExtCall s -/
theorem Sh_not_Ext (x : ffiname) : (∃ s, x = SharedMem s) = ∀ (s : mlstring), ¬x = ExtCall s := by
  hol4 ⟨⟩ (Cases_on x
  \\ gvs [])

/- HOL4: (∀s. x ≠ SharedMem s) ⇔ ∃s. x = ExtCall s -/
theorem not_Sh_Ext (x : ffiname) : (∀ (s : shmem_op), ¬x = SharedMem s) = ∃ s, x = ExtCall s := by
  hol4 ⟨⟩ (Cases_on x
  \\ gvs [])

/- HOL4: eval_to' 1 mc ms = (Vis' (s,conf,ws) f,mc',ms') ⇔
  mc.target.get_pc ms ∉ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧ mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧
  ∃n. find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME n ∧
      (s = SharedMem MappedRead ∧
       (∃nb ad r off reg pc'.
          ALOOKUP mc.mmio_info n = SOME (nb,Addr r off,reg,pc') ∧ ad = mc.target.get_reg ms r + i2w off ∧
          (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
          is_valid_mapped_read (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧
          conf = [nb] ∧ ws = word_to_bytes ad F) ∨
       s = SharedMem MappedWrite ∧
       (∃nb ad r off reg pc'.
          ALOOKUP mc.mmio_info n = SOME (nb,Addr r off,reg,pc') ∧ ad = mc.target.get_reg ms r + i2w off ∧
          (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
          is_valid_mapped_write (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧
          conf = [nb] ∧
          ws =
          (if nb = 0w then word_to_bytes (mc.target.get_reg ms reg) F
           else word_to_bytes_aux (w2n nb) (mc.target.get_reg ms reg) F) ++ word_to_bytes ad F) ∨
       ∃t. s = ExtCall t ∧ ALOOKUP mc.mmio_info n = NONE ∧ read_ffi_bytearrays mc ms = (SOME conf,SOME ws)) ∧
      s ≠ ExtCall «» ∧ s = mc.ffi_names❲n❳ ∧ mc' = mc with ffi_interfer := shift_seq 1 mc.ffi_interfer ∧ ms' = ms ∧
      f = (λnew_bytes. (mc',mc.ffi_interfer 0 (n,new_bytes,ms))) -/
theorem eval_to'_1_Vis {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config β α γ) (ms : α) (s : ffiname) (conf : List (word (Fin 8))) (ws : List (word (Fin 8))) (f : List (word (Fin 8)) → machine_config β α γ × α) (mc' : machine_config β α γ) (ms' : α) :
    (eval_to' 1 mc ms = (Vis' (s, conf, ws) f, mc', ms')) =
      (¬IN (target.get_pc (machine_config.target mc) ms)
            (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
        ¬target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc ∧
          ¬target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc ∧
            ∃ n,
              find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 = some n ∧
                ((s = SharedMem MappedRead ∧
                      ∃ nb ad r off reg pc',
                        ALOOKUP (machine_config.mmio_info mc) n = some (nb, Addr r off, reg, pc') ∧
                          ad = word_add (target.get_reg (machine_config.target mc) ms r) (i2w off) ∧
                            (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                              IN ad (machine_config.shared_addresses mc) ∧
                                is_valid_mapped_read (target.get_pc (machine_config.target mc) ms) nb (Addr r off) reg pc'
                                    (machine_config.target mc) ms (machine_config.prog_addresses mc) ∧
                                  conf = [nb] ∧ ws = word_to_bytes ad False) ∨
                    (s = SharedMem MappedWrite ∧
                        ∃ nb ad r off reg pc',
                          ALOOKUP (machine_config.mmio_info mc) n = some (nb, Addr r off, reg, pc') ∧
                            ad = word_add (target.get_reg (machine_config.target mc) ms r) (i2w off) ∧
                              (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                IN ad (machine_config.shared_addresses mc) ∧
                                  is_valid_mapped_write (target.get_pc (machine_config.target mc) ms) nb (Addr r off) reg
                                      pc' (machine_config.target mc) ms (machine_config.prog_addresses mc) ∧
                                    conf = [nb] ∧
                                      ws =
                                        APPEND
                                          (if nb = n2w 0 then
                                            word_to_bytes (target.get_reg (machine_config.target mc) ms reg) False
                                          else
                                            word_to_bytes_aux (w2n nb) (target.get_reg (machine_config.target mc) ms reg)
                                              False)
                                          (word_to_bytes ad False)) ∨
                      ∃ t,
                        s = ExtCall t ∧
                          ALOOKUP (machine_config.mmio_info mc) n = none ∧
                            read_ffi_bytearrays mc ms = (some conf, some ws)) ∧
                  ¬s = ExtCall (implode []) ∧
                    s = EL n (machine_config.ffi_names mc) ∧
                      mc' = { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) } ∧
                        ms' = ms ∧ f = fun new_bytes => (mc', machine_config.ffi_interfer mc 0 (n, new_bytes, ms))) := by
  hol4 ⟨⟩ (simp_ [Once eval_to'_def]
  \\ rpt (CASE_TAC
          \\ gvs [apply_oracle_def, eval_to'_0])
  \\ TRY (eq_tac)
  \\ rw_ []
  \\ gvs [])

/- HOL4: option$some_intro, as a case split (DEEP_INTRO_TAC is not available) -/
theorem option_some_cases {α : Type} (P : α → Prop) :
    (HOL.option_some P = none ∧ ∀ x, ¬P x) ∨ ∃ x, HOL.option_some P = some x ∧ P x := by
  unfold HOL.option_some
  by_cases h : ∃ x, P x
  · rw [dif_pos h]
    exact Or.inr ⟨_, rfl, @Classical.epsilon_spec α P h⟩
  · rw [dif_neg h]
    exact Or.inl ⟨rfl, fun x hx => h ⟨x, hx⟩⟩

/- HOL4: helper for `eval` (the two cases of some_intro on eval_def) -/
theorem eval_eq_eval_to {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) (n : Nat) :
    ¬eval_to n mc ms = Div' → target_itreeSem.eval (mc, ms) = eval_to n mc ms := by
  hol4 ⟨⟩ (strip_tac
  \\ simp_ [target_itreeSem.eval]
  \\ mp_tac_spec option_some_cases [fun k => ¬eval_to k mc ms = Div'] mp_tac
  \\ strip_tac
  >- (first_x_assum (qspecl_then [n] assume_tac)
      \\ gvs [])
  \\ gvs []
  \\ mp_tac_spec eval_to'_agree [x, mc, ms, eval_to' x mc ms, eval_to' n mc ms, n] mp_tac
  \\ gvs [eval_to_eval_to']
  \\ strip_tac
  \\ gvs [])

/- HOL4: helper for `eval` (the recursive cases) -/
theorem eval_eq_eval {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) (mc' : machine_config α β γ) (ms' : β) :
    (∀ n, eval_to (n + 1) mc ms = eval_to n mc' ms') → target_itreeSem.eval (mc, ms) = target_itreeSem.eval (mc', ms') := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on (∃ n, ¬eval_to n mc' ms' = Div')
  >- (gvs []
      \\ mp_tac_spec eval_eq_eval_to [mc', ms', n] mp_tac
      \\ mp_tac_spec eval_eq_eval_to [mc, ms, n + 1] mp_tac
      \\ gvs [])
  \\ hol_have (∀ n, eval_to n mc' ms' = Div') by_ (metis_tac [])
  \\ hol_have (∀ n, eval_to n mc ms = Div') by_
       (Cases
        >- simp_ [Once eval_to_def]
        \\ gvs [])
  \\ simp_ [target_itreeSem.eval]
  \\ mp_tac_spec option_some_cases [fun k => ¬eval_to k mc ms = Div'] mp_tac
  \\ mp_tac_spec option_some_cases [fun k => ¬eval_to k mc' ms' = Div'] mp_tac
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: eval (mc,ms) =
  if mc.target.get_pc ms ∈ mc.prog_addresses DIFF set mc.ffi_entry_pcs then
    if encoded_bytes_in_mem mc.target.config (mc.target.get_pc ms) (mc.target.get_byte ms) mc.prog_addresses then
      (let
         ms1 = mc.target.next ms;
         (ms2,new_oracle) = apply_oracle mc.next_interfer ms1;
         mc = mc with next_interfer := new_oracle
       in
         if
           EVERY mc.target.state_ok [ms; ms1; ms2] ∧
           ∀x. x ∉ mc.prog_addresses ⇒ mc.target.get_byte ms1 x = mc.target.get_byte ms x
         then
           eval (mc,ms2)
         else Ret' Error)
    else Ret' Error
  else if mc.target.get_pc ms = mc.halt_pc then
    if mc.target.get_reg ms mc.ptr_reg = 0w then Ret' Termination else Ret' OutOfMemory
  else if mc.target.get_pc ms = mc.install_pc then
    case read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms of
      NONE => Ret' Error
    | SOME bytes =>
      (let
         (ms1,new_oracle) = apply_oracle mc.install_interfer (bytes,ms);
         mc = mc with install_interfer := new_oracle
       in
         eval (mc,ms1))
  else
    case find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 of
      NONE => Ret' Error
    | SOME ffi_index =>
      case mc.ffi_names❲ffi_index❳ of
        ExtCall v1 =>
          (case ALOOKUP mc.mmio_info ffi_index of
             NONE =>
               (case read_ffi_bytearrays mc ms of
                  (NONE,v3) => Ret' Error
                | (SOME bytes,NONE) => Ret' Error
                | (SOME bytes,SOME bytes2) =>
                  (let
                     mc1 = mc with ffi_interfer := shift_seq 1 mc.ffi_interfer
                   in
                     if mc.ffi_names❲ffi_index❳ = ExtCall «» then eval (mc1,mc.ffi_interfer 0 (ffi_index,bytes2,ms))
                     else
                       Vis' (mc.ffi_names❲ffi_index❳,bytes,bytes2)
                         (λnew_bytes. (mc1,mc.ffi_interfer 0 (ffi_index,new_bytes,ms)))))
           | SOME v => Ret' Error)
      | SharedMem op =>
        case ALOOKUP mc.mmio_info ffi_index of
          NONE => Ret' Error
        | SOME (nb,a,reg,pc') =>
          case op of
            MappedRead =>
              (case a of
                 Addr r off =>
                   (let
                      ad = mc.target.get_reg ms r + i2w off
                    in
                      if
                        (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
                        is_valid_mapped_read (mc.target.get_pc ms) nb a reg pc' mc.target ms mc.prog_addresses
                      then
                        (let
                           mc1 = mc with ffi_interfer := shift_seq 1 mc.ffi_interfer
                         in
                           Vis' (SharedMem MappedRead,[nb],word_to_bytes ad F)
                             (λnew_bytes. (mc1,mc.ffi_interfer 0 (ffi_index,new_bytes,ms))))
                      else Ret' Error))
          | MappedWrite =>
            case a of
              Addr r off =>
                (let
                   ad = mc.target.get_reg ms r + i2w off
                 in
                   if
                     (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
                     is_valid_mapped_write (mc.target.get_pc ms) nb a reg pc' mc.target ms mc.prog_addresses
                   then
                     (let
                        mc1 = mc with ffi_interfer := shift_seq 1 mc.ffi_interfer
                      in
                        Vis'
                          (SharedMem MappedWrite,[nb],
                           (let
                              w = mc.target.get_reg ms reg
                            in
                              if nb = 0w then word_to_bytes w F else word_to_bytes_aux (w2n nb) w F) ++
                           word_to_bytes ad F) (λnew_bytes. (mc1,mc.ffi_interfer 0 (ffi_index,new_bytes,ms))))
                   else Ret' Error) -/
theorem eval {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config β α γ) (ms : α) :
    target_itreeSem.eval (mc, ms) =
      if
          IN (target.get_pc (machine_config.target mc) ms)
            (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) then
        if
            encoded_bytes_in_mem (target.config (machine_config.target mc)) (target.get_pc (machine_config.target mc) ms)
              (target.get_byte (machine_config.target mc) ms) (machine_config.prog_addresses mc) then
          let ms1 := target.next (machine_config.target mc) ms;
          let (ms2, new_oracle) := apply_oracle (machine_config.next_interfer mc) ms1;
          let mc := { mc with next_interfer := new_oracle };
          if
              EVERY (target.state_ok (machine_config.target mc)) [ms, ms1, ms2] ∧
                ∀ (x : word β),
                  ¬IN x (machine_config.prog_addresses mc) →
                    target.get_byte (machine_config.target mc) ms1 x =
                      target.get_byte (machine_config.target mc) ms x then
            target_itreeSem.eval (mc, ms2)
          else Ret' result.Error
        else Ret' result.Error
      else
        if target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc then
          if target.get_reg (machine_config.target mc) ms (machine_config.ptr_reg mc) = n2w 0 then Ret' result.Termination
          else Ret' result.OutOfMemory
        else
          if target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc then
            match read_ffi_bytearray mc (machine_config.ptr_reg mc) (machine_config.len_reg mc) ms with
            | none => Ret' result.Error
            | some bytes =>
              let (ms1, new_oracle) := apply_oracle (machine_config.install_interfer mc) (bytes, ms);
              let mc := { mc with install_interfer := new_oracle };
              target_itreeSem.eval (mc, ms1)
          else
            match find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 with
            | none => Ret' result.Error
            | some ffi_index =>
              match EL ffi_index (machine_config.ffi_names mc) with
              | .ExtCall _ =>
                (match ALOOKUP (machine_config.mmio_info mc) ffi_index with
                | none =>
                  (match read_ffi_bytearrays mc ms with
                  | (v2, v3) =>
                    match v2 with
                    | none => Ret' result.Error
                    | some bytes =>
                      match v3 with
                      | none => Ret' result.Error
                      | some bytes2 =>
                        let mc1 := { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) };
                        if EL ffi_index (machine_config.ffi_names mc) = ExtCall (implode []) then
                          target_itreeSem.eval (mc1, machine_config.ffi_interfer mc 0 (ffi_index, bytes2, ms))
                        else
                          Vis' (EL ffi_index (machine_config.ffi_names mc), bytes, bytes2) fun new_bytes =>
                            (mc1, machine_config.ffi_interfer mc 0 (ffi_index, new_bytes, ms)))
                | some _ => Ret' result.Error)
              | .SharedMem op =>
                match ALOOKUP (machine_config.mmio_info mc) ffi_index with
                | none => Ret' result.Error
                | some v =>
                  match v with
                  | (nb, v2) =>
                    match v2 with
                    | (a, v4) =>
                      match v4 with
                      | (reg, pc') =>
                        match op with
                        | .MappedRead =>
                          (match a with
                          | .Addr r off =>
                            let ad := word_add (target.get_reg (machine_config.target mc) ms r) (i2w off);
                            if
                                (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                  IN ad (machine_config.shared_addresses mc) ∧
                                    is_valid_mapped_read (target.get_pc (machine_config.target mc) ms) nb a reg pc'
                                      (machine_config.target mc) ms (machine_config.prog_addresses mc) then
                              let mc1 := { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) };
                              Vis' (SharedMem MappedRead, [nb], word_to_bytes ad False) fun new_bytes =>
                                (mc1, machine_config.ffi_interfer mc 0 (ffi_index, new_bytes, ms))
                            else Ret' result.Error)
                        | .MappedWrite =>
                          match a with
                          | .Addr r off =>
                            let ad := word_add (target.get_reg (machine_config.target mc) ms r) (i2w off);
                            if
                                (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                  IN ad (machine_config.shared_addresses mc) ∧
                                    is_valid_mapped_write (target.get_pc (machine_config.target mc) ms) nb a reg pc'
                                      (machine_config.target mc) ms (machine_config.prog_addresses mc) then
                              let mc1 := { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) };
                              Vis'
                                (SharedMem MappedWrite, [nb],
                                  APPEND
                                    (let w := target.get_reg (machine_config.target mc) ms reg;
                                    if nb = n2w 0 then word_to_bytes w False else word_to_bytes_aux (w2n nb) w False)
                                    (word_to_bytes ad False))
                                fun new_bytes => (mc1, machine_config.ffi_interfer mc 0 (ffi_index, new_bytes, ms))
                            else Ret' result.Error := by
  hol4 ⟨⟩ (rpt (CASE_TAC
       \\ gvs [apply_oracle_def])
  \\ TRY (match_mp_tac eval_eq_eval
          \\ gen_tac
          \\ qabbrev_tac g = (fun (c : machine_config β α γ) (s : α) => eval_to ‹Nat› c s)
          \\ once_rewrite_tac [eval_to_def]
          \\ simp_ []
          \\ unabbrev g
          \\ gvs [apply_oracle_def])
  \\ mp_tac_spec eval_eq_eval_to [mc, ms, 1] mp_tac
  \\ once_rewrite_tac [eval_to_def]
  \\ gvs [apply_oracle_def])

/- HOL4: eval (mc,ms) =
  case some k. ∀mc' ms'. eval_to' k mc ms ≠ (Div',mc',ms') of
    NONE => Div'
  | SOME k => (let (t,mc',ms') = eval_to' k mc ms in t) -/
theorem eval_alt_def {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) :
    target_itreeSem.eval (mc, ms) =
      match option_some fun k => ∀ (mc' : machine_config α β γ) (ms' : β), ¬eval_to' k mc ms = (Div', mc', ms') with
      | none => Div'
      | some k =>
        let (t, (_, _)) := eval_to' k mc ms;
        t := by
  hol4 ⟨⟩ (simp_ [target_itreeSem.eval, eval_to_eval_to']
  \\ mp_tac_spec option_some_cases [fun k => ¬Prod.fst (eval_to' k mc ms) = Div'] mp_tac
  \\ mp_tac_spec option_some_cases [fun k => ∀ (mc' : machine_config α β γ) (ms' : β), ¬eval_to' k mc ms = (Div', mc', ms')] mp_tac
  \\ rpt strip_tac
  \\ gvs []
  >- (hol_have ((fun k : Nat => ∀ (mc' : machine_config α β γ) (ms' : β), ¬eval_to' k mc ms = (Div', mc', ms')) = (fun k => False)) by_
        (rw_ [FUN_EQ_THM]
         \\ metis_tac [])
      \\ gvs [])
  >- (Cases_on (eval_to' x mc ms)
      \\ Cases_on r
      \\ first_x_assum (qspecl_then [x] assume_tac)
      \\ gvs [])
  >- (Cases_on (eval_to' x mc ms)
      \\ Cases_on r
      \\ first_x_assum (qspecl_then [x] assume_tac)
      \\ gvs [])
  \\ Cases_on (eval_to' x mc ms)
  \\ Cases_on r
  \\ mp_tac_spec eval_to'_agree [x', mc, ms, eval_to' x' mc ms, eval_to' x mc ms, x] mp_tac
  \\ gvs [])

/- HOL4: eval_to' k mc ms = (Div',mc',ms') ⇒ eval (mc,ms) = eval (mc',ms') -/
theorem eval_prefix {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : Nat) (mc : machine_config α β γ) (ms : β) (mc' : machine_config α β γ) (ms' : β) :
    eval_to' k mc ms = (Div', mc', ms') → target_itreeSem.eval (mc, ms) = target_itreeSem.eval (mc', ms') := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (∀ n, eval_to' (n + k) mc ms = eval_to' n mc' ms') by_ (rw_ [eval_to'_add])
  \\ rewrite_tac [eval_alt_def]
  \\ mp_tac_spec option_some_cases [fun n => ∀ (c : machine_config α β γ) (s : β), ¬eval_to' n mc ms = (Div', c, s)] mp_tac
  \\ mp_tac_spec option_some_cases [fun n => ∀ (c : machine_config α β γ) (s : β), ¬eval_to' n mc' ms' = (Div', c, s)] mp_tac
  \\ rpt strip_tac
  \\ fs []
  >- (hol_have ((fun n : Nat => ∀ (c : machine_config α β γ) (s : β), ¬eval_to' n mc ms = (Div', c, s)) = (fun n => False)) by_
        (rw_ [FUN_EQ_THM]
         \\ metis_tac [])
      \\ hol_have ((fun n : Nat => ∀ (c : machine_config α β γ) (s : β), ¬eval_to' n mc' ms' = (Div', c, s)) = (fun n => False)) by_
           (rw_ [FUN_EQ_THM]
            \\ metis_tac [])
      \\ fs [])
  >- (Cases_on (eval_to' x mc ms)
      \\ Cases_on r
      \\ mp_tac_spec eval_to'_add_clock [x, mc, ms, eval_to' x mc ms, x + k] mp_tac
      \\ first_x_assum (qspecl_then [x] assume_tac)
      \\ gvs [])
  >- (Cases_on (eval_to' x mc' ms')
      \\ Cases_on r
      \\ first_x_assum (qspecl_then [x + k] assume_tac)
      \\ gvs [])
  \\ Cases_on (eval_to' x' mc ms)
  \\ Cases_on r
  \\ mp_tac_spec eval_to'_add_clock [x', mc, ms, eval_to' x' mc ms, x' + k] mp_tac
  \\ Cases_on (eval_to' x mc' ms')
  \\ Cases_on r
  \\ mp_tac_spec eval_to'_agree [x', mc', ms', eval_to' x' mc' ms', eval_to' x mc' ms', x] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ strip_tac
  \\ gvs [])

end target_itreeProps
