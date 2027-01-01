import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Backend.Semantics.TargetItreeEquivDefs
import CakeML.Prelude.Itree
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Compiler.Backend.Semantics.TargetItreeSem
import CakeML.Compiler.Backend.Semantics.TargetItreeProps
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsProps
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors evaluateProps ffi targetSem target_itreeSem target_itreeProps itree_semanticsProps ast evaluate «namespace» namespaceProps semanticPrimitives semanticPrimitivesProps misc mlstring lab_to_target wordSem asmProps itree itree_semantics option relation pair list arithmetic llist pred_set smallStep smallStepProps lprefix_lub integer words string fpSem alist machine_ieee alignment blast bitstring bag byte combin container finite_map rich_list sorting toto comparison bit sptree set_sep indexedLists integer_word address path res_quan mllist lab_filter wordLang asm backend_common asmSem determ mergesort labLang stackLang bigStep
hol4_simps labLang.Section_num_def labLang.Section_lines_def labLang.Section_metadata_def determ.Rerr_to_decl_step_result_def asm.is_load_def wordLang.cutsets_max_def mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set smallStepProps.extend_dec_env_empty_dec_env itree_semantics.dreturn_def itree_semantics.dpush_def asmProps.upd_pc_simps asmProps.binop_upd_consts asmProps.arith_upd_consts asmProps.fp_upd_consts asmProps.asm_consts wordSem.is_word_def wordSem.get_word_def wordSem.bad_fun_return_def wordSem.cont_loop_def wordSem.exit_loop_def lab_to_target.compile_shmem_def lab_to_target.sec_ok_light_def lab_to_target.zero_labs_acc_of_def mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def semanticPrimitivesProps.with_same_v semanticPrimitivesProps.unchanged_env semanticPrimitivesProps.Boolv_11 semanticPrimitivesProps.extend_dec_env_assoc semanticPrimitivesProps.shift_lookup_def semanticPrimitivesProps.do_shift_def semanticPrimitivesProps.do_word_op_def semanticPrimitivesProps.do_word_to_int_def semanticPrimitivesProps.do_word_from_int_def semanticPrimitivesProps.lit_same_type_refl semanticPrimitivesProps.map_error_result_def semanticPrimitivesProps.map_error_result_Rtype_error semanticPrimitivesProps.map_error_result_I semanticPrimitivesProps.map_result_def semanticPrimitivesProps.map_result_Rval semanticPrimitivesProps.map_result_Rerr semanticPrimitivesProps.exc_rel_def semanticPrimitivesProps.exc_rel_raise1 semanticPrimitivesProps.exc_rel_raise2 semanticPrimitivesProps.exc_rel_type_error1 semanticPrimitivesProps.exc_rel_type_error2 semanticPrimitivesProps.exc_rel_refl semanticPrimitivesProps.result_rel_def semanticPrimitivesProps.result_rel_Rval semanticPrimitivesProps.result_rel_Rerr1 semanticPrimitivesProps.result_rel_Rerr2 semanticPrimitivesProps.result_rel_refl semanticPrimitivesProps.every_error_result_def semanticPrimitivesProps.every_result_def semanticPrimitivesProps.map_sv_def semanticPrimitivesProps.dest_Refv_def semanticPrimitivesProps.is_Refv_def semanticPrimitivesProps.sv_every_def semanticPrimitivesProps.sv_rel_def semanticPrimitivesProps.sv_rel_refl semanticPrimitivesProps.store_v_vs_def semanticPrimitivesProps.map_match_def semanticPrimitivesProps.ctors_of_tdef_def semanticPrimitivesProps.ctors_of_dec_def semanticPrimitivesProps.FV_def semanticPrimitivesProps.FV_dec_def semanticPrimitivesProps.nat_to_v_11 semanticPrimitives.one_con_check_def semanticPrimitives.dest_Litv_def semanticPrimitives.the_Litv_IntLit_def semanticPrimitives.the_Litv_Word8_def semanticPrimitives.the_Litv_Word64_def semanticPrimitives.the_Litv_Float64_def semanticPrimitives.the_Litv_Char_def semanticPrimitives.the_Boolv_def semanticPrimitives.num_cmp_def semanticPrimitives.int_cmp_def semanticPrimitives.str_cmp_def namespaceProps.mk_id_11 namespaceProps.id_to_mods_mk_id namespaceProps.id_to_namemods_mk_id namespaceProps.nsLookup_nsEmpty namespaceProps.nsLookupMod_nsEmpty namespaceProps.nsOpen_nil namespaceProps.nsOpen_cons namespaceProps.nsAppend_nsEmpty namespaceProps.alist_to_ns_nil namespaceProps.nsSub_nsEmpty namespaceProps.nsAll_nsEmpty namespaceProps.nsAll2_nsEmpty namespaceProps.nsDom_nsEmpty namespaceProps.nsDomMod_nsEmpty namespaceProps.nsMap_nsEmpty namespaceProps.nsBind_nsEmpty namespaceProps.alist_to_ns_cons namespaceProps.nsAppend_nsBind namespaceProps.nsAppend_alist_to_ns namespaceProps.nsAppend_assoc namespaceProps.nsLookup_nsBind namespaceProps.nsAppend_nsSing namespaceProps.nsLookup_nsSing namespaceProps.nsAll_nsSing namespaceProps.nsAll2_nsSing namespaceProps.nsMap_nsSing namespaceProps.nsLookupMod_nsSing namespaceProps.nsBind_11 namespaceProps.nsDom_nsBind namespaceProps.nsDom_nsSing namespaceProps.nsDomMod_nsBind namespaceProps.nsDomMod_nsSing namespaceProps.nsLookupMod_alist_to_ns namespaceProps.alist_to_ns_11 namespaceProps.nsDom_alist_to_ns namespaceProps.nsLookup_nsLift_append namespaceProps.nsDom_nsAppend_alist namespaceProps.eALL_T namespaceProps.nsAll_nsLift namespaceProps.nsAll2_nsLift namespaceProps.nsMap_alist_to_ns namespaceProps.nsMap_I namespaceProps.nsDomMod_alist_to_ns evaluate.list_result_def ast.every_exp_def itree_semanticsProps.step_n_same itree_semanticsProps.trace_prefix_Div itree_semanticsProps.lprefix_lub_SING itree_semanticsProps.lprefix_lub_LNIL target_itreeProps.«eval_to'_0» evaluateProps.no_ptr_eq_def evaluateProps.dest_IO_event_def evaluateProps.io_events_mono_refl evaluateProps.list_result_eq_Rval evaluateProps.list_result_eq_Rerr evaluateProps.result_rel_list_result evaluateProps.evaluate_nil evaluateProps.evaluate_decs_nil evaluateProps.do_eval_NONE

namespace target_itreeEquiv
open HOL
open asm (Addr addr)
open asmProps (target)
open evaluateProps (io_events_mono)
open ffi (Diverge ExtCall FFI_final FFI_outcome FFI_return Fail Final_event MappedRead MappedWrite Resource_limit_hit SharedMem Success Terminate behaviour call_FFI ffi_outcome ffi_result ffi_state ffiname final_event io_event oracle_result outcome shmem_op)
open itree (Div' Ret' Vis' itree itree_next)
open itree_semanticsProps (trace_prefix)
open misc (find_index shift_seq)
open mlstring (implode mlstring)
open targetSem (evaluate is_valid_mapped_read is_valid_mapped_write machine_config machine_result machine_sem read_ffi_bytearrays)
open target_itreeProps (eval_to')
open target_itreeSem (eval machine_sem_itree result)

/- HOL4: evaluate' mc ffi 0 ms = (TimeOut,mc,ms,ffi) -/
theorem evaluate'_0 {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) :
    evaluate' mc ffi 0 ms = (machine_result.TimeOut, mc, ms, ffi) := by
  hol4 ⟨⟩ (rw_ [Once evaluate'_def])
attribute [hol_ss] evaluate'_0

/- HOL4: ∀mc ffi k ms. evaluate mc ffi k ms = (λ(a,b,c,d). (a,c,d)) (evaluate' mc ffi k ms) -/
theorem evaluate_evaluate' {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (k : Nat) (ms : β) :
    evaluate mc ffi k ms =
      let (a, (_, (c, d))) := evaluate' mc ffi k ms;
      (a, c, d) := by
  hol4 ⟨mc ffi k ms⟩ (recInduct evaluate_ind
  \\ rw_ []
  \\ simp_ [Once targetSem.evaluate_def, Once evaluate'_def]
  \\ rpt (CASE_TAC
          \\ gvs [apply_oracle_def])
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ rpt (CASE_TAC
          \\ gvs []))

/- HOL4: evaluate' mc ffi 0 ms = (TimeOut,mc,ms,ffi) ∧
  evaluate' mc ffi (SUC n) ms =
  case evaluate' mc ffi 1 ms of
    (Halt v5,v3) => (Halt v5,v3)
  | (Error,v3) => (Error,v3)
  | (TimeOut,mc',ms',ffi') => evaluate' mc' ffi' n ms' -/
theorem evaluate'_step {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (n : Nat) :
    evaluate' mc ffi 0 ms = (machine_result.TimeOut, mc, ms, ffi) ∧
      evaluate' mc ffi (Nat.succ n) ms =
        match evaluate' mc ffi 1 ms with
        | (v2, v3) =>
          match v2 with
          | .Halt v5 => (machine_result.Halt v5, v3)
          | .Error => (machine_result.Error, v3)
          | .TimeOut =>
            match v3 with
            | (mc', v9) =>
              match v9 with
              | (ms', ffi') => evaluate' mc' ffi' n ms' := by
  hol4 ⟨⟩ (conj_tac
  >- simp_ [evaluate'_0]
  \\ qabbrev_tac g = (fun (c : machine_config α β γ) (f : ffi_state δ) (s : β) => evaluate' c f n s)
  \\ once_rewrite_tac [evaluate'_def]
  \\ once_rewrite_tac [evaluate'_def]
  \\ simp_ [evaluate'_0]
  \\ unabbrev g
  \\ rpt (CASE_TAC
          \\ gvs [apply_oracle_def, evaluate'_0])
  \\ every_case_tac
  \\ gvs [evaluate'_0])

/- HOL4: evaluate' mc ffi 0 ms = (TimeOut,mc,ms,ffi) ∧
  evaluate' mc ffi (SUC n) ms =
  case evaluate' mc ffi n ms of
    (Halt v5,v3) => (Halt v5,v3)
  | (Error,v3) => (Error,v3)
  | (TimeOut,mc',ms',ffi') => evaluate' mc' ffi' 1 ms' -/
theorem evaluate'_step_alt {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (n : Nat) :
    evaluate' mc ffi 0 ms = (machine_result.TimeOut, mc, ms, ffi) ∧
      evaluate' mc ffi (Nat.succ n) ms =
        match evaluate' mc ffi n ms with
        | (v2, v3) =>
          match v2 with
          | .Halt v5 => (machine_result.Halt v5, v3)
          | .Error => (machine_result.Error, v3)
          | .TimeOut =>
            match v3 with
            | (mc', v9) =>
              match v9 with
              | (ms', ffi') => evaluate' mc' ffi' 1 ms' := by
  hol4 ⟨⟩ (conj_tac
  >- simp_ [evaluate'_0]
  \\ (revert_var ms
      \\ revert_var ffi
      \\ revert_var mc
      \\ revert_var n)
  \\ Induct
  >- (rpt gen_tac
      \\ simp_ [evaluate'_0])
  \\ rpt gen_tac
  \\ mp_tac_spec evaluate'_step [mc, ffi, ms, Nat.succ ‹Nat›] mp_tac
  \\ strip_tac
  \\ mp_tac_spec evaluate'_step [mc, ffi, ms, ‹Nat›] mp_tac
  \\ strip_tac
  \\ qabbrev_tac ev = (evaluate' mc ffi 1 ms)
  \\ PairCases_on ev
  \\ gvs []
  \\ Cases_on ev0
  \\ gvs [])

/- HOL4: ∀a b.
    evaluate' mc ffi (a + b) ms =
    case evaluate' mc ffi b ms of
      (Halt v5,v3) => (Halt v5,v3)
    | (Error,v3) => (Error,v3)
    | (TimeOut,mc',ms',ffi') => evaluate' mc' ffi' a ms' -/
theorem evaluate'_add {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (a : Nat) (b : Nat) :
    evaluate' mc ffi (a + b) ms =
      match evaluate' mc ffi b ms with
      | (v2, v3) =>
        match v2 with
        | .Halt v5 => (machine_result.Halt v5, v3)
        | .Error => (machine_result.Error, v3)
        | .TimeOut =>
          match v3 with
          | (mc', v9) =>
            match v9 with
            | (ms', ffi') => evaluate' mc' ffi' a ms' := by
  hol4 ⟨a b⟩ (Induct
  >- (gen_tac
      \\ qabbrev_tac ev = (evaluate' mc ffi b ms)
      \\ PairCases_on ev
      \\ Cases_on ev0
      \\ gvs [evaluate'_0, Nat.zero_add])
  \\ qabbrev_tac k = ‹Nat›
  \\ gen_tac
  \\ hol_have (Nat.succ k + b = k + Nat.succ b) by_ (simp_ [Nat.succ_add, Nat.add_succ])
  \\ gvs []
  \\ mp_tac_spec evaluate'_step_alt [mc, ffi, ms, b] mp_tac
  \\ strip_tac
  \\ qabbrev_tac ev = (evaluate' mc ffi b ms)
  \\ PairCases_on ev
  \\ mp_tac_spec evaluate'_step [ev1, ev3, ev2, k] mp_tac
  \\ strip_tac
  \\ Cases_on ev0
  \\ gvs [])

/- HOL4: ∀a b.
    evaluate' mc ffi (a + b) ms =
    case evaluate' mc ffi a ms of
      (Halt v5,v3) => (Halt v5,v3)
    | (Error,v3) => (Error,v3)
    | (TimeOut,mc',ms',ffi') => evaluate' mc' ffi' b ms' -/
theorem evaluate'_add_alt {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (a : Nat) (b : Nat) :
    evaluate' mc ffi (a + b) ms =
      match evaluate' mc ffi a ms with
      | (v2, v3) =>
        match v2 with
        | .Halt v5 => (machine_result.Halt v5, v3)
        | .Error => (machine_result.Error, v3)
        | .TimeOut =>
          match v3 with
          | (mc', v9) =>
            match v9 with
            | (ms', ffi') => evaluate' mc' ffi' b ms' := by
  hol4 ⟨⟩ (once_rewrite_tac [arithmetic.ADD_COMM]
  \\ simp_ [evaluate'_add])

/- HOL4: ∀mc ffi k ms res mc' ms' ffi'. evaluate' mc ffi k ms = (res,mc',ms',ffi') ⇒ io_events_mono ffi ffi' -/
theorem evaluate'_io_events_mono {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (k : Nat) (ms : β) (res : machine_result) (mc' : machine_config α β γ) (ms' : β) (ffi' : ffi_state δ) :
    evaluate' mc ffi k ms = (res, mc', ms', ffi') → io_events_mono ffi ffi' := by
  hol4 ⟨⟩ (hol_have (∀ (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) res mc' ms' ffi', evaluate' mc ffi 1 ms = (res, mc', ms', ffi') → io_events_mono ffi ffi') by_
    (rpt gen_tac
     \\ once_rewrite_tac [evaluate'_def]
     \\ simp_ [evaluate'_0]
     \\ rpt (CASE_TAC
             \\ gvs [apply_oracle_def, evaluate'_0])
     \\ rw_ []
     \\ gvs []
     \\ irule call_FFI_rel_io_events_mono
     \\ irule RTC_SINGLE
     \\ simp_ [call_FFI_rel_def]
     \\ metis_tac [])
  \\ (revert_var ms
      \\ revert_var ffi
      \\ revert_var mc)
  \\ Induct_on k
  >- (rpt gen_tac
      \\ simp_ [evaluate'_0]
      \\ rw_ []
      \\ simp_ [])
  \\ rpt gen_tac
  \\ mp_tac_spec evaluate'_step [mc, ffi, ms, ‹Nat›] mp_tac
  \\ strip_tac
  \\ qabbrev_tac ev = (evaluate' mc ffi 1 ms)
  \\ PairCases_on ev
  \\ first_x_assum drule
  \\ Cases_on ev0
  \\ gvs []
  \\ rw_ []
  \\ first_x_assum drule
  \\ strip_tac
  \\ irule io_events_mono_trans
  \\ metis_tac [])

/- HOL4: ∀mc ffi k ms res. evaluate' mc ffi k ms = res ∧ FST res ≠ TimeOut ⇒ ∀k'. k ≤ k' ⇒ evaluate' mc ffi k' ms = res -/
theorem evaluate'_add_clock {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (k : Nat) (ms : β) (res : machine_result × machine_config α β γ × β × ffi_state δ) :
    evaluate' mc ffi k ms = res ∧ ¬Prod.fst res = machine_result.TimeOut →
      ∀ (k' : Nat), k ≤ k' → evaluate' mc ffi k' ms = res := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec evaluate'_add_alt [mc, ffi, ms, k, k' - k] mp_tac
  \\ hol_have (k + (k' - k) = k') by_ (decide_tac)
  \\ gvs []
  \\ strip_tac
  \\ Cases_on (evaluate' mc ffi k ms)
  \\ Cases_on q
  \\ gvs [])

/- HOL4: evaluate' mc ffi k1 ms = res1 ∧ evaluate' mc ffi k2 ms = res2 ∧ FST res1 ≠ TimeOut ∧ FST res2 ≠ TimeOut ⇒ res1 = res2 -/
theorem evaluate'_agree {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (k1 : Nat) (ms : β) (res1 : machine_result × machine_config α β γ × β × ffi_state δ) (k2 : Nat) (res2 : machine_result × machine_config α β γ × β × ffi_state δ) :
    evaluate' mc ffi k1 ms = res1 ∧
        evaluate' mc ffi k2 ms = res2 ∧
          ¬Prod.fst res1 = machine_result.TimeOut ∧ ¬Prod.fst res2 = machine_result.TimeOut →
      res1 = res2 := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on (k1 ≤ k2)
  >- metis_tac [evaluate'_add_clock]
  \\ hol_have (k2 ≤ k1) by_ (decide_tac)
  \\ metis_tac [evaluate'_add_clock])

/- HOL4: evaluate' mc ffi k ms = res ∧ FST res = TimeOut ∧ k' ≤ k ⇒ FST (evaluate' mc ffi k' ms) = TimeOut -/
theorem evaluate'_remove_clock {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config α β γ) (ffi : ffi_state δ) (k : Nat) (ms : β) (res : machine_result × machine_config α β γ × β × ffi_state δ) (k' : Nat) :
    evaluate' mc ffi k ms = res ∧ Prod.fst res = machine_result.TimeOut ∧ k' ≤ k →
      Prod.fst (evaluate' mc ffi k' ms) = machine_result.TimeOut := by
  hol4 ⟨⟩ (metis_tac [evaluate'_add_clock, PAIR])

/- HOL4: ∀k mc ffi ms res.
    evaluate' mc ffi k ms = res ∧ FST res ≠ TimeOut ⇒
    ∃k'.
      k' ≤ k ∧ evaluate' mc ffi k' ms = res ∧ ∀m. m < k' ⇒ ∃mc' ms' ffi'. evaluate' mc ffi m ms = (TimeOut,mc',ms',ffi') -/
theorem evaluate'_min {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (k : Nat) (mc : machine_config α β γ) (ffi : ffi_state δ) (ms : β) (res : machine_result × machine_config α β γ × β × ffi_state δ) :
    evaluate' mc ffi k ms = res ∧ ¬Prod.fst res = machine_result.TimeOut →
      ∃ k',
        k' ≤ k ∧
          evaluate' mc ffi k' ms = res ∧
            ∀ (m : Nat), m < k' → ∃ mc' ms' ffi', evaluate' mc ffi m ms = (machine_result.TimeOut, mc', ms', ffi') := by
  hol4 ⟨k mc ffi ms res⟩ (Induct
  \\ rw_ []
  \\ qabbrev_tac k = ‹Nat›
  \\ qabbrev_tac res = (evaluate' mc ffi (Nat.succ k) ms)
  \\ PairCases_on res
  \\ gvs []
  \\ gvs [evaluate'_step_alt]
  \\ Cases_on (evaluate' mc ffi k ms)
  \\ Cases_on q
  \\ gvs []
  >- (PairCases_on r
      \\ mp_tac_spec evaluate'_step_alt [mc, ffi, ms, k] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ first_x_assum (qspecl_then [mc, ffi, ms] assume_tac)
      \\ gvs []
      \\ qexists_tac (‹Nat›)
      \\ simp_ [])
  >- (PairCases_on r
      \\ mp_tac_spec evaluate'_step_alt [mc, ffi, ms, k] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ first_x_assum (qspecl_then [mc, ffi, ms] assume_tac)
      \\ gvs []
      \\ qexists_tac (‹Nat›)
      \\ simp_ [])
  \\ PairCases_on r
  \\ gvs []
  \\ qexists_tac (Nat.succ k)
  \\ simp_ [evaluate'_step_alt]
  \\ rw_ []
  \\ drule evaluate'_remove_clock
  \\ simp_ []
  \\ disch_then (qspecl_then [m] mp_tac)
  \\ simp_ []
  \\ metis_tac [PAIR])

/- HOL4: evaluate' mc ffi 1 ms = (res,mc',ms',ffi') ∧ res ≠ TimeOut ⇒ ffi = ffi' -/
theorem evaluate'_1_ffi_unchanged {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config α β γ) (ffi : ffi_state ffiT) (ms : β) (res : machine_result) (mc' : machine_config α β γ) (ms' : β) (ffi' : ffi_state ffiT) :
    evaluate' mc ffi 1 ms = (res, mc', ms', ffi') ∧ ¬res = machine_result.TimeOut → ffi = ffi' := by
  hol4 ⟨⟩ (simp_ [Once evaluate'_def]
  \\ CASE_TAC
  \\ gvs []
  \\ CASE_TAC
  \\ gvs [apply_oracle_def]
  \\ CASE_TAC
  \\ gvs []
  \\ rpt (CASE_TAC
          \\ gvs [])
  \\ rw_ []
  \\ gvs []
  \\ pairarg_tac
  \\ (gvs []
      \\ every_case_tac
      \\ fs []))

/- HOL4: evaluate' mc ffi 1 ms = (res,mc',ms',ffi') ∧ ffi' ≠ ffi ⇔
  res = TimeOut ∧ mc.target.get_pc ms ∉ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧ mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧ mc' = mc with ffi_interfer := shift_seq 1 mc.ffi_interfer ∧
  ∃n ws1 ws2 l.
    find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME n ∧
    (mc.ffi_names❲n❳ = SharedMem MappedRead ∧
     (∃nb ad r off reg pc'.
        ALOOKUP mc.mmio_info n = SOME (nb,Addr r off,reg,pc') ∧ ad = mc.target.get_reg ms r + i2w off ∧
        (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
        is_valid_mapped_read (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧ ws1 = [nb] ∧
        ws2 = word_to_bytes ad F) ∨
     mc.ffi_names❲n❳ = SharedMem MappedWrite ∧
     (∃nb ad r off reg pc'.
        ALOOKUP mc.mmio_info n = SOME (nb,Addr r off,reg,pc') ∧ ad = mc.target.get_reg ms r + i2w off ∧
        (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
        is_valid_mapped_write (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧
        ws1 = [nb] ∧
        ws2 =
        (let w = mc.target.get_reg ms reg in if nb = 0w then word_to_bytes w F else word_to_bytes_aux (w2n nb) w F) ++
        word_to_bytes ad F) ∨
     (∃s. mc.ffi_names❲n❳ = ExtCall s ∧ s ≠ «») ∧ ALOOKUP mc.mmio_info n = NONE ∧
     read_ffi_bytearrays mc ms = (SOME ws1,SOME ws2)) ∧ call_FFI ffi mc.ffi_names❲n❳ ws1 ws2 = FFI_return ffi' l ∧
    ms' = mc.ffi_interfer 0 (n,l,ms) -/
theorem evaluate'_1_ffi_changed {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config β α γ) (ffi : ffi_state ffiT) (ms : α) (res : machine_result) (mc' : machine_config β α γ) (ms' : α) (ffi' : ffi_state ffiT) :
    (evaluate' mc ffi 1 ms = (res, mc', ms', ffi') ∧ ¬ffi' = ffi) =
      (res = machine_result.TimeOut ∧
        ¬IN (target.get_pc (machine_config.target mc) ms)
              (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
          ¬target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc ∧
            ¬target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc ∧
              mc' = { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) } ∧
                ∃ n ws1 ws2 l,
                  find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 = some n ∧
                    ((EL n (machine_config.ffi_names mc) = SharedMem MappedRead ∧
                          ∃ nb ad r off reg pc',
                            ALOOKUP (machine_config.mmio_info mc) n = some (nb, Addr r off, reg, pc') ∧
                              ad = word_add (target.get_reg (machine_config.target mc) ms r) (i2w off) ∧
                                (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                  IN ad (machine_config.shared_addresses mc) ∧
                                    is_valid_mapped_read (target.get_pc (machine_config.target mc) ms) nb (Addr r off) reg
                                        pc' (machine_config.target mc) ms (machine_config.prog_addresses mc) ∧
                                      ws1 = [nb] ∧ ws2 = word_to_bytes ad False) ∨
                        (EL n (machine_config.ffi_names mc) = SharedMem MappedWrite ∧
                            ∃ nb ad r off reg pc',
                              ALOOKUP (machine_config.mmio_info mc) n = some (nb, Addr r off, reg, pc') ∧
                                ad = word_add (target.get_reg (machine_config.target mc) ms r) (i2w off) ∧
                                  (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                    IN ad (machine_config.shared_addresses mc) ∧
                                      is_valid_mapped_write (target.get_pc (machine_config.target mc) ms) nb (Addr r off)
                                          reg pc' (machine_config.target mc) ms (machine_config.prog_addresses mc) ∧
                                        ws1 = [nb] ∧
                                          ws2 =
                                            APPEND
                                              (let w := target.get_reg (machine_config.target mc) ms reg;
                                              if nb = n2w 0 then word_to_bytes w False
                                              else word_to_bytes_aux (w2n nb) w False)
                                              (word_to_bytes ad False)) ∨
                          (∃ s, EL n (machine_config.ffi_names mc) = ExtCall s ∧ ¬s = implode []) ∧
                            ALOOKUP (machine_config.mmio_info mc) n = none ∧
                              read_ffi_bytearrays mc ms = (some ws1, some ws2)) ∧
                      call_FFI ffi (EL n (machine_config.ffi_names mc)) ws1 ws2 = FFI_return ffi' l ∧
                        ms' = machine_config.ffi_interfer mc 0 (n, l, ms)) := by
  hol4 ⟨⟩ (simp_ [Once evaluate'_def]
  \\ rpt (CASE_TAC
          \\ gvs [apply_oracle_def, evaluate'_0])
  \\ TRY eq_tac
  \\ rw_ []
  \\ (gvs [call_FFI_def, evaluate'_0]
      \\ every_case_tac
      \\ fs [])
  \\ strip_tac
  \\ gvs [ffi_state_component_equality])

/- HOL4: evaluate' mc ffi 1 ms = (Halt (FFI_outcome outcome),mc',ms',ffi') ⇔
  mc.target.get_pc ms ∉ mc.prog_addresses DIFF set mc.ffi_entry_pcs ∧ mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧ ms = ms' ∧ mc = mc' ∧ ffi = ffi' ∧
  ∃n ws1 ws2 l.
    find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME n ∧
    (mc.ffi_names❲n❳ = SharedMem MappedRead ∧
     (∃nb ad r off reg pc'.
        ALOOKUP mc.mmio_info n = SOME (nb,Addr r off,reg,pc') ∧ ad = mc.target.get_reg ms r + i2w off ∧
        (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
        is_valid_mapped_read (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧ ws1 = [nb] ∧
        ws2 = word_to_bytes ad F) ∨
     mc.ffi_names❲n❳ = SharedMem MappedWrite ∧
     (∃nb ad r off reg pc'.
        ALOOKUP mc.mmio_info n = SOME (nb,Addr r off,reg,pc') ∧ ad = mc.target.get_reg ms r + i2w off ∧
        (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
        is_valid_mapped_write (mc.target.get_pc ms) nb (Addr r off) reg pc' mc.target ms mc.prog_addresses ∧
        ws1 = [nb] ∧
        ws2 =
        (let w = mc.target.get_reg ms reg in if nb = 0w then word_to_bytes w F else word_to_bytes_aux (w2n nb) w F) ++
        word_to_bytes ad F) ∨
     (∃s. mc.ffi_names❲n❳ = ExtCall s ∧ s ≠ «») ∧ ALOOKUP mc.mmio_info n = NONE ∧
     read_ffi_bytearrays mc ms = (SOME ws1,SOME ws2)) ∧ call_FFI ffi mc.ffi_names❲n❳ ws1 ws2 = FFI_final outcome -/
theorem evaluate'_1_ffi_failed {α β γ δ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ffiT] (mc : machine_config β α γ) (ffi : ffi_state ffiT) (ms : α) (outcome : final_event) (mc' : machine_config β α γ) (ms' : α) (ffi' : ffi_state ffiT) :
    (evaluate' mc ffi (1 : Nat) ms = (machine_result.Halt (FFI_outcome outcome), mc', ms', ffi')) =
      (¬IN (target.get_pc (machine_config.target mc) ms)
            (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) ∧
        ¬target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc ∧
          ¬target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc ∧
            ms = ms' ∧
              mc = mc' ∧
                ffi = ffi' ∧
                  ∃ (n : Nat),
                    ∃ (ws1 : List (word (Fin (8 : Nat)))),
                      ∃ (ws2 : List (word (Fin (8 : Nat)))),
                        ∃ (l : δ),
                          find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc)
                                (0 : Nat) =
                              some n ∧
                            ((EL n (machine_config.ffi_names mc) = SharedMem MappedRead ∧
                                  ∃ (nb : word (Fin (8 : Nat))),
                                    ∃ (ad : word β),
                                      ∃ (r : Nat),
                                        ∃ (off : Int),
                                          ∃ (reg : Nat),
                                            ∃ (pc' : word β),
                                              ALOOKUP (machine_config.mmio_info mc) n = some (nb, Addr r off, reg, pc') ∧
                                                ad = word_add (target.get_reg (machine_config.target mc) ms r) (i2w off) ∧
                                                  (if nb = n2w (0 : Nat) then
                                                      w2n ad % (dimindex β / ((8 : Nat) : Nat)) = (0 : Nat)
                                                    else True) ∧
                                                    IN ad (machine_config.shared_addresses mc) ∧
                                                      is_valid_mapped_read (target.get_pc (machine_config.target mc) ms)
                                                          nb (Addr r off) reg pc' (machine_config.target mc) ms
                                                          (machine_config.prog_addresses mc) ∧
                                                        ws1 = [nb] ∧ ws2 = word_to_bytes ad False) ∨
                                (EL n (machine_config.ffi_names mc) = SharedMem MappedWrite ∧
                                    ∃ (nb : word (Fin (8 : Nat))),
                                      ∃ (ad : word β),
                                        ∃ (r : Nat),
                                          ∃ (off : Int),
                                            ∃ (reg : Nat),
                                              ∃ (pc' : word β),
                                                ALOOKUP (machine_config.mmio_info mc) n =
                                                    some (nb, Addr r off, reg, pc') ∧
                                                  ad =
                                                      word_add (target.get_reg (machine_config.target mc) ms r)
                                                        (i2w off) ∧
                                                    (if nb = n2w (0 : Nat) then
                                                        w2n ad % (dimindex β / ((8 : Nat) : Nat)) = (0 : Nat)
                                                      else True) ∧
                                                      IN ad (machine_config.shared_addresses mc) ∧
                                                        is_valid_mapped_write
                                                            (target.get_pc (machine_config.target mc) ms) nb (Addr r off)
                                                            reg pc' (machine_config.target mc) ms
                                                            (machine_config.prog_addresses mc) ∧
                                                          ws1 = [nb] ∧
                                                            ws2 =
                                                              APPEND
                                                                (let w :=
                                                                  target.get_reg (machine_config.target mc) ms reg;
                                                                if nb = n2w (0 : Nat) then word_to_bytes w False
                                                                else word_to_bytes_aux (w2n nb) w False)
                                                                (word_to_bytes ad False)) ∨
                                  (∃ (s : mlstring), EL n (machine_config.ffi_names mc) = ExtCall s ∧ ¬s = implode []) ∧
                                    ALOOKUP (machine_config.mmio_info mc) n = none ∧
                                      read_ffi_bytearrays mc ms = (some ws1, some ws2)) ∧
                              call_FFI ffi (EL n (machine_config.ffi_names mc)) ws1 ws2 = FFI_final outcome) := by
  hol4 ⟨⟩ (simp_ [Once evaluate'_def]
  \\ rpt (CASE_TAC
          \\ gvs [apply_oracle_def, evaluate'_0])
  \\ TRY eq_tac
  \\ rw_ []
  \\ (gvs [call_FFI_def, evaluate'_0]
      \\ every_case_tac
      \\ fs []))

/- HOL4: (halt_rel h Success ⇔ h = Termination) ∧ (halt_rel h Resource_limit_hit ⇔ h = OutOfMemory) ∧ (halt_rel h (FFI_outcome _0) ⇔ F) -/
theorem halt_rel_alt_def (h : result) (_0 : final_event) :
    halt_rel h Success = (h = result.Termination) ∧
      halt_rel h Resource_limit_hit = (h = result.OutOfMemory) ∧ halt_rel h (FFI_outcome _0) = False := by
  hol4 ⟨⟩ (Cases_on h
  \\ rw_ [halt_rel_def])

/- HOL4: halt_rel r h ⇒ r ≠ Error ∧ ∀p out. r ≠ FinalFFI p out -/
theorem halt_rel_imps (r : result) (h : outcome) :
    halt_rel r h →
      ¬r = result.Error ∧
        ∀ (p : ffiname × List (word (Fin 8)) × List (word (Fin 8))) (out : ffi_outcome), ¬r = result.FinalFFI p out := by
  hol4 ⟨⟩ (rw_ []
  \\ CCONTR_TAC
  \\ gvs [halt_rel_def])

/- HOL4: helper for the three theorems below: one step of eval_to' against one step of evaluate' -/
theorem eval_to'_1_evaluate' {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config α β γ) (ms : β) (ffi : ffi_state ffiT) :
    match eval_to' 1 mc ms with
    | (.Ret' r, mc1, ms1) =>
      ∃ res, evaluate' mc ffi 1 ms = (res, mc1, ms1, ffi) ∧
        (res = machine_result.Error ∧ r = result.Error ∨ res = machine_result.Halt Success ∧ r = result.Termination ∨
          res = machine_result.Halt Resource_limit_hit ∧ r = result.OutOfMemory)
    | (.Div', mc1, ms1) => evaluate' mc ffi 1 ms = (machine_result.TimeOut, mc1, ms1, ffi)
    | (.Vis' _ _, _) =>
      (∃ mc1 ms1 ffi1, evaluate' mc ffi 1 ms = (machine_result.TimeOut, mc1, ms1, ffi1) ∧ ¬ffi1 = ffi) ∨
        ∃ out mc1 ms1, evaluate' mc ffi 1 ms = (machine_result.Halt (FFI_outcome out), mc1, ms1, ffi) := by
  hol4 ⟨⟩ (simp_ [Once eval_to'_def, Once evaluate'_def, eval_to'_0, evaluate'_0, apply_oracle_def]
  \\ rpt (CASE_TAC
          \\ simp_ [eval_to'_0, evaluate'_0])
  \\ (gvs [call_FFI_def]
      \\ every_case_tac
      \\ fs [])
  \\ gvs [ffi_state_component_equality]
  \\ strip_tac
  \\ CCONTR_TAC
  \\ gvs [])

/- HOL4: helper for the three theorems below: induction on k over the one-step comparison -/
theorem eval_to'_evaluate'_agree {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (k : Nat) (mc : machine_config α β γ) (ms : β) (ffi : ffi_state ffiT) :
    match eval_to' k mc ms with
    | (.Ret' r, mc1, ms1) =>
      ∃ res, evaluate' mc ffi k ms = (res, mc1, ms1, ffi) ∧
        (res = machine_result.Error ∧ r = result.Error ∨ res = machine_result.Halt Success ∧ r = result.Termination ∨
          res = machine_result.Halt Resource_limit_hit ∧ r = result.OutOfMemory)
    | (.Div', mc1, ms1) => evaluate' mc ffi k ms = (machine_result.TimeOut, mc1, ms1, ffi)
    | (.Vis' _ _, _) =>
      ∀ res mc2 ms2, evaluate' mc ffi k ms = (res, mc2, ms2, ffi) → ∃ out, res = machine_result.Halt (FFI_outcome out) := by
  hol4 ⟨⟩ ((revert_var ffi
   \\ revert_var ms
   \\ revert_var mc
   \\ revert_var k)
  \\ Induct
  >- (rpt gen_tac
      \\ simp_ [eval_to'_0, evaluate'_0])
  \\ rpt gen_tac
  \\ mp_tac_spec eval_to'_1_evaluate' [mc, ms, ffi] mp_tac
  \\ mp_tac_spec eval_to'_step [mc, ms, ‹Nat›] mp_tac
  \\ mp_tac_spec evaluate'_step [mc, ffi, ms, ‹Nat›] mp_tac
  \\ rpt strip_tac
  \\ qabbrev_tac ev = (eval_to' 1 mc ms)
  \\ PairCases_on ev
  \\ Cases_on ev0
  >- (gvs []
      \\ Cases_on res
      \\ gvs [])
  >- (gvs [])
  \\ gvs []
  \\ rpt strip_tac
  \\ qpat_x_assum (_ ∨ _) mp_tac
  \\ rpt strip_tac
  >- (gvs []
      \\ imp_res_tac evaluate'_io_events_mono
      \\ mp_tac_spec io_events_mono_antisym [ffi, ‹ffi_state ffiT›] mp_tac
      \\ strip_tac
      \\ gvs [])
  \\ gvs []
  \\ qexists_tac out
  \\ simp_ [])

/- HOL4: halt_rel r h ⇒ (eval_to' k mc ms = (Ret' r,mc',ms') ⇔ evaluate' mc ffi k ms = (Halt h,mc',ms',ffi)) -/
theorem eval_to'_evaluate'_halt_rel {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (r : result) (h : outcome) (k : Nat) (mc : machine_config α β γ) (ms : β) (mc' : machine_config α β γ) (ms' : β) (ffi : ffi_state ffiT) :
    halt_rel r h →
      (eval_to' k mc ms = (Ret' r, mc', ms')) = (evaluate' mc ffi k ms = (machine_result.Halt h, mc', ms', ffi)) := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec eval_to'_evaluate'_agree [k, mc, ms, ffi] mp_tac
  \\ qabbrev_tac ev = (eval_to' k mc ms)
  \\ PairCases_on ev
  \\ Cases_on ev0
  \\ Cases_on r
  \\ gvs [halt_rel_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ eq_tac
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: eval_to' k mc ms = (Ret' Error,mc',ms') ⇔ evaluate' mc ffi k ms = (Error,mc',ms',ffi) -/
theorem eval_to'_evaluate'_error {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (k : Nat) (mc : machine_config α β γ) (ms : β) (mc' : machine_config α β γ) (ms' : β) (ffi : ffi_state ffiT) :
    (eval_to' k mc ms = (Ret' result.Error, mc', ms')) = (evaluate' mc ffi k ms = (machine_result.Error, mc', ms', ffi)) := by
  hol4 ⟨⟩ (mp_tac_spec eval_to'_evaluate'_agree [k, mc, ms, ffi] mp_tac
  \\ qabbrev_tac ev = (eval_to' k mc ms)
  \\ PairCases_on ev
  \\ Cases_on ev0
  >- (rpt strip_tac
      \\ gvs []
      \\ eq_tac
      \\ rpt strip_tac
      \\ gvs [])
  >- (rpt strip_tac
      \\ gvs []
      \\ eq_tac
      \\ rpt strip_tac
      \\ gvs [])
  \\ rpt strip_tac
  \\ gvs []
  \\ strip_tac
  \\ res_tac
  \\ gvs [])

/- HOL4: eval_to' k mc ms = (Div',mc',ms') ⇔ evaluate' mc ffi k ms = (TimeOut,mc',ms',ffi) -/
theorem eval_to'_evaluate'_timeout {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (k : Nat) (mc : machine_config α β γ) (ms : β) (mc' : machine_config α β γ) (ms' : β) (ffi : ffi_state ffiT) :
    (eval_to' k mc ms = (Div', mc', ms')) = (evaluate' mc ffi k ms = (machine_result.TimeOut, mc', ms', ffi)) := by
  hol4 ⟨⟩ (mp_tac_spec eval_to'_evaluate'_agree [k, mc, ms, ffi] mp_tac
  \\ qabbrev_tac ev = (eval_to' k mc ms)
  \\ PairCases_on ev
  \\ Cases_on ev0
  >- (rpt strip_tac
      \\ gvs []
      \\ eq_tac
      \\ rpt strip_tac
      \\ gvs [])
  >- (rpt strip_tac
      \\ gvs []
      \\ eq_tac
      \\ rpt strip_tac
      \\ gvs [])
  \\ rpt strip_tac
  \\ gvs []
  \\ strip_tac
  \\ res_tac
  \\ gvs [])

/- HOL4: halt_rel r h ⇒ (eval (mc,ms) = Ret' r ⇔ ∃k ms'. evaluate mc ffi k ms = (Halt h,ms',ffi)) -/
theorem eval_evaluate_halt_rel {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (r : result) (h : outcome) (mc : machine_config α β γ) (ms : β) (ffi : ffi_state ffiT) :
    halt_rel r h → (eval (mc, ms) = Ret' r) = ∃ k ms', evaluate mc ffi k ms = (machine_result.Halt h, ms', ffi) := by
  hol4 ⟨⟩ (strip_tac
  \\ hol_have (∀ (k : Nat) ms', (evaluate mc ffi k ms = (machine_result.Halt h, ms', ffi)) = ∃ mc', eval_to' k mc ms = (Ret' r, mc', ms')) by_
       (rpt gen_tac
        \\ hol_have (∀ mc', (eval_to' k mc ms = (Ret' r, mc', ms')) = (evaluate' mc ffi k ms = (machine_result.Halt h, mc', ms', ffi))) by_
             (gen_tac
              \\ mp_tac_spec eval_to'_evaluate'_halt_rel [r, h, k, mc, ms, mc', ms', ffi] mp_tac
              \\ simp_ [])
        \\ simp_ [evaluate_evaluate']
        \\ qabbrev_tac ev = (evaluate' mc ffi k ms)
        \\ PairCases_on ev
        \\ gvs [])
  \\ simp_ [target_itreeSem.eval, eval_to_eval_to']
  \\ mp_tac_spec option_some_cases [fun k => ¬Prod.fst (eval_to' k mc ms) = Div'] mp_tac
  \\ rpt strip_tac
  \\ gvs []
  >- (rpt gen_tac
      \\ strip_tac
      \\ first_x_assum (qspecl_then [‹Nat›] mp_tac)
      \\ gvs [])
  \\ eq_tac
  \\ rpt strip_tac
  >- (qexists_tac x
      \\ qabbrev_tac ev = (eval_to' x mc ms)
      \\ PairCases_on ev
      \\ gvs [])
  \\ mp_tac_spec eval_to'_agree [x, mc, ms, eval_to' x mc ms, eval_to' k mc ms, k] mp_tac
  \\ simp_ []
  \\ gvs [])

/- HOL4: eval (mc,ms) = Ret' Error ⇔ ∃k ms'. evaluate mc ffi k ms = (Error,ms',ffi) -/
theorem eval_evaluate_error {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config α β γ) (ms : β) (ffi : ffi_state ffiT) :
    (eval (mc, ms) = Ret' result.Error) = ∃ k ms', evaluate mc ffi k ms = (machine_result.Error, ms', ffi) := by
  hol4 ⟨⟩ (hol_have (∀ (k : Nat) ms', (evaluate mc ffi k ms = (machine_result.Error, ms', ffi)) = ∃ mc', eval_to' k mc ms = (Ret' result.Error, mc', ms')) by_
    (rpt gen_tac
     \\ hol_have (∀ mc', (eval_to' k mc ms = (Ret' result.Error, mc', ms')) = (evaluate' mc ffi k ms = (machine_result.Error, mc', ms', ffi))) by_
          (gen_tac
           \\ simp_ [eval_to'_evaluate'_error])
     \\ simp_ [evaluate_evaluate']
     \\ qabbrev_tac ev = (evaluate' mc ffi k ms)
     \\ PairCases_on ev
     \\ gvs [])
  \\ simp_ [target_itreeSem.eval, eval_to_eval_to']
  \\ mp_tac_spec option_some_cases [fun k => ¬Prod.fst (eval_to' k mc ms) = Div'] mp_tac
  \\ rpt strip_tac
  \\ gvs []
  >- (rpt gen_tac
      \\ strip_tac
      \\ first_x_assum (qspecl_then [‹Nat›] mp_tac)
      \\ gvs [])
  \\ eq_tac
  \\ rpt strip_tac
  >- (qexists_tac x
      \\ qabbrev_tac ev = (eval_to' x mc ms)
      \\ PairCases_on ev
      \\ gvs [])
  \\ mp_tac_spec eval_to'_agree [x, mc, ms, eval_to' x mc ms, eval_to' k mc ms, k] mp_tac
  \\ simp_ []
  \\ gvs [])

/- HOL4: eval (mc,ms) = Div' ⇔ ∀k. ∃ms'. evaluate mc ffi k ms = (TimeOut,ms',ffi) -/
theorem eval_evaluate_timeout {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config α β γ) (ms : β) (ffi : ffi_state ffiT) :
    (eval (mc, ms) = Div') = ∀ (k : Nat), ∃ ms', evaluate mc ffi k ms = (machine_result.TimeOut, ms', ffi) := by
  hol4 ⟨⟩ (hol_have (∀ (k : Nat), (∃ ms', evaluate mc ffi k ms = (machine_result.TimeOut, ms', ffi)) = (Prod.fst (eval_to' k mc ms) = Div')) by_
    (gen_tac
     \\ simp_ [evaluate_evaluate']
     \\ qabbrev_tac ev = (evaluate' mc ffi k ms)
     \\ PairCases_on ev
     \\ qabbrev_tac et = (eval_to' k mc ms)
     \\ PairCases_on et
     \\ eq_tac
     >- (strip_tac
         \\ mp_tac_spec eval_to'_evaluate'_timeout [k, mc, ms, ev1, ev2, ffi] mp_tac
         \\ gvs []
         \\ strip_tac
         \\ gvs [])
     \\ strip_tac
     \\ mp_tac_spec eval_to'_evaluate'_timeout [k, mc, ms, et1, et2, ffi] mp_tac
     \\ gvs []
     \\ strip_tac
     \\ gvs [])
  \\ simp_ [target_itreeSem.eval, eval_to_eval_to']
  \\ mp_tac_spec option_some_cases [fun k => ¬Prod.fst (eval_to' k mc ms) = Div'] mp_tac
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: evaluate' mc ffi 1 ms = (res,mc',ms',ffi') ∧ ffi' ≠ ffi ⇒
  ∃s conf ws f ms''. eval_to' 1 mc ms = (Vis' (s,conf,ws) f,mc',ms'') -/
theorem evaluate'_1_ffi_changed_eval_to' {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config α β γ) (ffi : ffi_state ffiT) (ms : β) (res : machine_result) (mc' : machine_config α β γ) (ms' : β) (ffi' : ffi_state ffiT) :
    evaluate' mc ffi 1 ms = (res, mc', ms', ffi') ∧ ¬ffi' = ffi →
      ∃ s conf ws f ms'', eval_to' 1 mc ms = (Vis' (s, conf, ws) f, mc', ms'') := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec evaluate'_1_ffi_changed [mc, ffi, ms, res, mc', ms', ffi'] mp_tac
  \\ simp_ []
  \\ rpt strip_tac
  \\ simp_ [eval_to'_1_Vis]
  \\ gvs [])

/- HOL4: evaluate' mc ffi 1 ms = (Halt (FFI_outcome outcome),mc',ms',ffi') ⇒
  ∃s conf ws f mc''. eval_to' 1 mc ms = (Vis' (s,conf,ws) f,mc'',ms') -/
theorem evaluate'_1_ffi_failed_eval_to' {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config α β γ) (ffi : ffi_state ffiT) (ms : β) (outcome : final_event) (mc' : machine_config α β γ) (ms' : β) (ffi' : ffi_state ffiT) :
    evaluate' mc ffi 1 ms = (machine_result.Halt (FFI_outcome outcome), mc', ms', ffi') →
      ∃ s conf ws f mc'', eval_to' 1 mc ms = (Vis' (s, conf, ws) f, mc'', ms') := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec evaluate'_1_ffi_failed [mc, ffi, ms, outcome, mc', ms', ffi'] mp_tac
  \\ simp_ []
  \\ rpt strip_tac
  \\ simp_ [eval_to'_1_Vis]
  \\ gvs [])

/- HOL4: eval_to' 1 mc ms = (Vis' (s,conf,ws) f,mc',ms') ⇒
  (∃ms'' ffi'. evaluate' mc ffi 1 ms = (TimeOut,mc',ms'',ffi') ∧ ffi' ≠ ffi) ∨
  ∃out mc''. evaluate' mc ffi 1 ms = (Halt (FFI_outcome out),mc'',ms',ffi) -/
theorem eval_to'_1_ffi_evaluate {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config α β γ) (ms : β) (s : ffiname) (conf : List (word (Fin 8))) (ws : List (word (Fin 8))) (f : List (word (Fin 8)) → machine_config α β γ × β) (mc' : machine_config α β γ) (ms' : β) (ffi : ffi_state ffiT) :
    eval_to' 1 mc ms = (Vis' (s, conf, ws) f, mc', ms') →
      (∃ ms'' ffi', evaluate' mc ffi 1 ms = (machine_result.TimeOut, mc', ms'', ffi') ∧ ¬ffi' = ffi) ∨
        ∃ out mc'', evaluate' mc ffi 1 ms = (machine_result.Halt (FFI_outcome out), mc'', ms', ffi) := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec eval_to'_1_evaluate' [mc, ms, ffi] mp_tac
  \\ simp_ []
  \\ strip_tac
  >- (disj1_tac
      \\ mp_tac_spec eval_to'_1_Vis [mc, ms, s, conf, ws, f, mc', ms'] mp_tac
      \\ mp_tac_spec evaluate'_1_ffi_changed [mc, ffi, ms, machine_result.TimeOut, mc1, ms1, ffi1] mp_tac
      \\ simp_ []
      \\ rpt strip_tac
      \\ gvs [])
  \\ disj2_tac
  \\ mp_tac_spec eval_to'_1_Vis [mc, ms, s, conf, ws, f, mc', ms'] mp_tac
  \\ mp_tac_spec evaluate'_1_ffi_failed [mc, ffi, ms, out, mc1, ms1, ffi] mp_tac
  \\ simp_ []
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: mk_ffi ffi ffi.oracle ffi.ffi_state = ffi -/
theorem mk_ffi_I {α : Type} [Nonempty α] (ffi : ffi_state α) :
    { ffi with oracle := ffi_state.oracle ffi, ffi_state := ffi_state.ffi_state ffi } = ffi := by
  hol4 ⟨⟩ (rw_ [ffi_state_component_equality])

/- HOL4: (none) helper: `eval` results other than Div' come from some `eval_to'` -/
theorem eval_imp_eval_to' {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) (x) :
    eval (mc, ms) = x → x ≠ Div' → ∃ k mc' ms', eval_to' k mc ms = (x, mc', ms') := by
  hol4 ⟨⟩ (rewrite_tac [target_itreeProps.eval_alt_def]
  \\ mp_tac_spec target_itreeProps.option_some_cases [fun k => ∀ (c : machine_config α β γ) (s : β), ¬eval_to' k mc ms = (Div', c, s)] mp_tac
  \\ strip_tac
  >- (strip_tac
      \\ strip_tac
      \\ gvs [])
  \\ strip_tac
  \\ strip_tac
  \\ qexists_tac (x')
  \\ Cases_on (eval_to' x' mc ms)
  \\ Cases_on r
  \\ gvs [])

/- HOL4: (none) helper -/
theorem eval_to'_imp_eval {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (k : Nat) (mc : machine_config α β γ) (ms : β) (x) (y) :
    eval_to' k mc ms = (x, y) → x ≠ Div' → eval (mc, ms) = x := by
  hol4 ⟨⟩ (strip_tac
  \\ strip_tac
  \\ mp_tac_spec target_itreeProps.eval_eq_eval_to [mc, ms, k] mp_tac
  \\ gvs [target_itreeProps.eval_to_eval_to'])

/- HOL4: (none) helper: the single FFI step behind a Vis node -/
theorem vis_step_evaluate' {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config α β γ) (ms : β) (s : ffiname) (conf ws : List (word (Fin 8))) (f : List (word (Fin 8)) → machine_config α β γ × β) (mc' : machine_config α β γ) (ms' : β) (ffi : ffi_state ffiT) :
    eval_to' 1 mc ms = (Vis' (s, conf, ws) f, mc', ms') →
      (∀ l, Prod.fst (f l) = mc') ∧
        evaluate' mc ffi 1 ms =
          (match call_FFI ffi s conf ws with
          | .FFI_return ffi' l => (machine_result.TimeOut, mc', Prod.snd (f l), ffi')
          | .FFI_final out => (machine_result.Halt (FFI_outcome out), mc, ms, ffi)) ∧
          ¬s = ExtCall (implode []) := by
  hol4 ⟨⟩ (strip_tac
  \\ gvs [target_itreeProps.eval_to'_1_Vis]
  \\ simp_ [Once evaluate'_def]
  \\ hol_have (¬(mc.prog_addresses (mc.target.get_pc ms') ∧ ¬mc.target.get_pc ms' ∈ mc.ffi_entry_pcs)) by_ (metis_tac [])
  \\ Cases_on (call_FFI ffi (EL n mc.ffi_names) conf ws)
  \\ (qpat_x_assum (_ ∨ _) mp_tac)
  \\ strip_tac
  \\ gvs [apply_oracle_def])

/- HOL4: (none) helper: forward direction of the three trace_prefix_machine_* theorems -/
theorem trace_prefix_SOME_evaluate' {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (n : Nat) (ffi : ffi_state ffiT) (mc : machine_config α β γ) (ms : β) (io : List io_event) (r : result) :
    trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) = (io, some r) →
      ∃ k mc' ms' ffi',
        evaluate' mc ffi k ms = ((match r with
            | .Termination => machine_result.Halt Success
            | .OutOfMemory => machine_result.Halt Resource_limit_hit
            | .Error => machine_result.Error
            | .FinalFFI p out => machine_result.Halt (FFI_outcome (Final_event (Prod.fst p) (Prod.fst (Prod.snd p)) (Prod.snd (Prod.snd p)) out))), mc', ms', ffi') ∧
          ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨n ffi mc ms io r⟩ (Induct
  >- simp_ [trace_prefix_def]
  \\ rpt gen_tac
  \\ mp_tac_spec target_itreeProps.trace_prefix_machine_sem_itree [ffi_state.oracle ffi, ffi_state.ffi_state ffi, mc, ms, ‹Nat›] mp_tac
  \\ strip_tac
  \\ gvs []
  \\ Cases_on (eval (mc, ms))
  \\ gvs []
  >- (mp_tac_spec eval_imp_eval_to' [mc, ms, (eval (mc, ms))] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ strip_tac
      \\ gvs []
      \\ qexists_tac (k)
      \\ qexists_tac (mc')
      \\ qexists_tac (ms')
      \\ qexists_tac (ffi)
      \\ Cases_on ‹result›
      >- (mp_tac_spec eval_to'_evaluate'_halt_rel [result.Termination, Success, k, mc, ms, mc', ms', ffi] mp_tac
          \\ gvs [halt_rel_def])
      >- (mp_tac_spec eval_to'_evaluate'_halt_rel [result.OutOfMemory, Resource_limit_hit, k, mc, ms, mc', ms', ffi] mp_tac
          \\ gvs [halt_rel_def])
      >- (mp_tac_spec eval_to'_evaluate'_error [k, mc, ms, mc', ms', ffi] mp_tac
          \\ gvs [])
      \\ mp_tac_spec target_itreeProps.eval_to'_Ret_FinalFFI [k, mc, ms, p, f, mc', ms'] mp_tac
      \\ gvs [])
  \\ mp_tac_spec eval_imp_eval_to' [mc, ms, (eval (mc, ms))] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ PairCases_on p
  \\ gvs []
  \\ drule target_itreeProps.eval_to'_min
  \\ simp_ []
  \\ strip_tac
  \\ strip_tac
  \\ Cases_on k'
  >- gvs [target_itreeProps.eval_to'_0]
  \\ first_x_assum (qspecl_then [‹Nat›] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ mp_tac_spec target_itreeProps.eval_to'_step_alt [mc, ms, n] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ mp_tac_spec eval_to'_evaluate'_timeout [n, mc, ms, mc'', ms'', ffi] mp_tac
  \\ mp_tac_spec vis_step_evaluate' [mc'', ms'', p0, p1, p2, f, mc', ms', ffi] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ strip_tac
  \\ strip_tac
  \\ hol_have (evaluate' mc ffi (Nat.succ n) ms = evaluate' mc'' ffi 1 ms'') by_
       (mp_tac_spec evaluate'_step_alt [mc, ffi, ms, n] mp_tac
        \\ gvs [])
  \\ Cases_on (ffi.oracle p0 ffi.ffi_state p1 p2)
  \\ gvs [call_FFI_def]
  >- (Cases_on (LENGTH p2 = LENGTH l)
      >- (hol_have (LENGTH l = LENGTH p2) by_ (gvs [])
          \\ gvs []
          \\ pairarg_tac
          \\ gvs []
          \\ hol_have (∃ s2, f l = (mc', s2)) by_
               (qexists_tac (Prod.snd (f l))
                \\ mp_tac_spec PAIR [f l] mp_tac
                \\ gvs [])
          \\ (pop_assum mp_tac)
          \\ strip_tac
          \\ gvs []
          \\ first_x_assum (qspecl_then [{ ffi with ffi_state := ‹ffiT›, io_events := APPEND (ffi_state.io_events ffi) [io_event.IO_event p0 p1 (ZIP (p2, l))] }, mc', s2] mp_tac)
          \\ gvs []
          \\ strip_tac
          \\ qexists_tac (k' + Nat.succ n)
          \\ simp_ [evaluate'_add]
          \\ gvs [])
      \\ hol_have (¬LENGTH l = LENGTH p2) by_ (metis_tac [])
      \\ gvs []
      \\ (qexists_tac (Nat.succ n)
          \\ qexists_tac (mc'')
          \\ qexists_tac (ms'')
          \\ qexists_tac (ffi)
          \\ (qpat_x_assum (_ = (io, some r)) mp_tac)
          \\ rw_ []
          \\ gvs []
          \\ rfl))
  \\ (qexists_tac (Nat.succ n)
      \\ qexists_tac (mc'')
      \\ qexists_tac (ms'')
      \\ qexists_tac (ffi)
      \\ (qpat_x_assum (_ = (io, some r)) mp_tac)
      \\ rw_ []
      \\ gvs []
      \\ rfl))

/- HOL4: (none) helper: backward direction of the three trace_prefix_machine_* theorems -/
theorem evaluate'_trace_prefix_SOME {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (k : Nat) (ffi : ffi_state ffiT) (mc : machine_config α β γ) (ms : β) (res : machine_result) (mc' : machine_config α β γ) (ms' : β) (ffi' : ffi_state ffiT) :
    evaluate' mc ffi k ms = (res, mc', ms', ffi') → res ≠ machine_result.TimeOut →
      ∃ n io r,
        trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) = (io, some r) ∧
          (match r with
            | .Termination => machine_result.Halt Success
            | .OutOfMemory => machine_result.Halt Resource_limit_hit
            | .Error => machine_result.Error
            | .FinalFFI p out => machine_result.Halt (FFI_outcome (Final_event (Prod.fst p) (Prod.fst (Prod.snd p)) (Prod.snd (Prod.snd p)) out))) = res ∧
            ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨k ffi mc ms res mc' ms' ffi'⟩ (Induct
  >- (simp_ [evaluate'_0]
      \\ rw_ [])
  \\ rpt gen_tac
  \\ mp_tac_spec evaluate'_step [mc, ffi, ms, ‹Nat›] mp_tac
  \\ strip_tac
  \\ gvs []
  \\ qabbrev_tac ev = (evaluate' mc ffi 1 ms)
  \\ PairCases_on ev
  \\ gvs []
  \\ Cases_on ev0
  \\ gvs []
  >- (mp_tac_spec evaluate'_1_ffi_unchanged [mc, ffi, ms, (machine_result.Halt ‹outcome›), ev1, ev2, ev3] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ strip_tac
      \\ strip_tac
      \\ gvs []
      \\ Cases_on o
      >- (mp_tac_spec eval_to'_evaluate'_halt_rel [result.Termination, Success, 1, mc, ms, ev1, ev2, ev3] mp_tac
          \\ gvs [halt_rel_def]
          \\ strip_tac
          \\ mp_tac_spec eval_to'_imp_eval [1, mc, ms, (Ret' result.Termination), (ev1, ev2)] mp_tac
          \\ gvs []
          \\ strip_tac
          \\ qexists_tac (1)
          \\ qexists_tac (result.Termination)
          \\ mp_tac_spec target_itreeProps.trace_prefix_machine_sem_itree [ffi_state.oracle ev3, ffi_state.ffi_state ev3, mc, ms, 0] mp_tac
          \\ gvs [])
      >- (mp_tac_spec eval_to'_evaluate'_halt_rel [result.OutOfMemory, Resource_limit_hit, 1, mc, ms, ev1, ev2, ev3] mp_tac
          \\ gvs [halt_rel_def]
          \\ strip_tac
          \\ mp_tac_spec eval_to'_imp_eval [1, mc, ms, (Ret' result.OutOfMemory), (ev1, ev2)] mp_tac
          \\ gvs []
          \\ strip_tac
          \\ qexists_tac (1)
          \\ qexists_tac (result.OutOfMemory)
          \\ mp_tac_spec target_itreeProps.trace_prefix_machine_sem_itree [ffi_state.oracle ev3, ffi_state.ffi_state ev3, mc, ms, 0] mp_tac
          \\ gvs [])
      \\ mp_tac_spec evaluate'_1_ffi_failed_eval_to' [mc, ev3, ms, ‹final_event›, ev1, ev2, ev3] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ mp_tac_spec vis_step_evaluate' [mc, ms, s, conf, ws, f', mc'', ev2, ev3] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ mp_tac_spec eval_to'_imp_eval [1, mc, ms, (Vis' (s, conf, ws) f'), (mc'', ev2)] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ mp_tac_spec target_itreeProps.trace_prefix_machine_sem_itree [ffi_state.oracle ev3, ffi_state.ffi_state ev3, mc, ms, 1] mp_tac
      \\ Cases_on (ev3.oracle s ev3.ffi_state conf ws)
      \\ gvs [call_FFI_def]
      >- (Cases_on (LENGTH l = LENGTH ws)
          >- gvs []
          \\ hol_have (¬LENGTH ws = LENGTH l) by_ (metis_tac [])
          \\ gvs []
          \\ strip_tac
          \\ qexists_tac (2)
          \\ qexists_tac (result.FinalFFI (s, conf, ws) ffi.FFI_failed)
          \\ gvs [])
      \\ strip_tac
      \\ qexists_tac (2)
      \\ qexists_tac (result.FinalFFI (s, conf, ws) ‹ffi_outcome›)
      \\ gvs [])
  >- (mp_tac_spec evaluate'_1_ffi_unchanged [mc, ffi, ms, machine_result.Error, ev1, ev2, ev3] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ strip_tac
      \\ strip_tac
      \\ gvs []
      \\ mp_tac_spec eval_to'_evaluate'_error [1, mc, ms, ev1, ev2, ev3] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ mp_tac_spec eval_to'_imp_eval [1, mc, ms, (Ret' result.Error), (ev1, ev2)] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ qexists_tac (1)
      \\ qexists_tac (result.Error)
      \\ mp_tac_spec target_itreeProps.trace_prefix_machine_sem_itree [ffi_state.oracle ev3, ffi_state.ffi_state ev3, mc, ms, 0] mp_tac
      \\ gvs [])
  \\ strip_tac
  \\ strip_tac
  \\ Cases_on (ev3 = ffi)
  >- (gvs []
      \\ mp_tac_spec eval_to'_evaluate'_timeout [1, mc, ms, ev1, ev2, ev3] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ drule target_itreeProps.eval_prefix
      \\ strip_tac
      \\ drule target_itreeProps.machine_sem_itree_eq
      \\ strip_tac
      \\ simp_ []
      \\ first_x_assum drule
      \\ gvs [])
  \\ mp_tac_spec evaluate'_1_ffi_changed_eval_to' [mc, ffi, ms, machine_result.TimeOut, ev1, ev2, ev3] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ mp_tac_spec vis_step_evaluate' [mc, ms, s, conf, ws, f, ev1, ms'', ffi] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ Cases_on (ffi.oracle s ffi.ffi_state conf ws)
  \\ gvs [call_FFI_def]
  \\ Cases_on (LENGTH ws = LENGTH l)
  >- (hol_have (LENGTH l = LENGTH ws) by_ (gvs [])
      \\ gvs []
      \\ hol_have (∃ s2, f l = (ev1, s2)) by_
           (qexists_tac (Prod.snd (f l))
            \\ mp_tac_spec PAIR [f l] mp_tac
            \\ gvs [])
      \\ (pop_assum mp_tac)
      \\ strip_tac
      \\ gvs []
      \\ first_x_assum drule
      \\ gvs []
      \\ strip_tac
      \\ mp_tac_spec eval_to'_imp_eval [1, mc, ms, (Vis' (s, conf, ws) f), (ev1, ms'')] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ qexists_tac (Nat.succ n)
      \\ qexists_tac (r)
      \\ mp_tac_spec target_itreeProps.trace_prefix_machine_sem_itree [ffi_state.oracle ffi, ffi_state.ffi_state ffi, mc, ms, n] mp_tac
      \\ gvs [])
  \\ hol_have (¬LENGTH l = LENGTH ws) by_ (metis_tac [])
  \\ gvs [])

/- HOL4: (∃n. trace_prefix n (oracle,ffi_st) (machine_sem_itree (mc,ms)) = (io,SOME Error)) ⇔
  ∃k mc' ms' ffi'.
    evaluate' mc (ffi with <|oracle := oracle; ffi_state := ffi_st|>) k ms = (Error,mc',ms',ffi') ∧
    ffi'.io_events = ffi.io_events ++ io -/
theorem trace_prefix_machine_error {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (oracle : ffiname → ffiT → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result ffiT) (ffi_st : ffiT) (mc : machine_config α β γ) (ms : β) (io : List io_event) (ffi : ffi_state ffiT) :
    (∃ n, trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) = (io, some result.Error)) =
      ∃ k mc' ms' ffi',
        evaluate' mc { ffi with oracle := oracle, ffi_state := ffi_st } k ms = (machine_result.Error, mc', ms', ffi') ∧
          ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨⟩ (eq_tac
  \\ strip_tac
  >- (mp_tac_spec trace_prefix_SOME_evaluate' [n, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, io, result.Error] mp_tac
      \\ gvs [])
  \\ mp_tac_spec evaluate'_trace_prefix_SOME [k, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, machine_result.Error, mc', ms', ffi'] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ Cases_on r
  \\ gvs []
  \\ qexists_tac (n)
  \\ gvs [])

/- HOL4: halt_rel r h ⇒
  ((∃n. trace_prefix n (oracle,ffi_st) (machine_sem_itree (mc,ms)) = (io,SOME r)) ⇔
   ∃k mc' ms' ffi'.
     evaluate' mc (ffi with <|oracle := oracle; ffi_state := ffi_st|>) k ms = (Halt h,mc',ms',ffi') ∧
     ffi'.io_events = ffi.io_events ++ io) -/
theorem trace_prefix_machine_halt {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (r : result) (h : outcome) (oracle : ffiname → ffiT → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result ffiT) (ffi_st : ffiT) (mc : machine_config α β γ) (ms : β) (io : List io_event) (ffi : ffi_state ffiT) :
    halt_rel r h →
      (∃ n, trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) = (io, some r)) =
        ∃ k mc' ms' ffi',
          evaluate' mc { ffi with oracle := oracle, ffi_state := ffi_st } k ms = (machine_result.Halt h, mc', ms', ffi') ∧
            ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨⟩ (strip_tac
  \\ Cases_on r
  \\ gvs [halt_rel_def]
  >- (eq_tac
      \\ strip_tac
      >- (mp_tac_spec trace_prefix_SOME_evaluate' [n, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, io, result.Termination] mp_tac
          \\ gvs [])
      \\ mp_tac_spec evaluate'_trace_prefix_SOME [k, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, (machine_result.Halt Success), mc', ms', ffi'] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ Cases_on r
      \\ gvs []
      \\ qexists_tac (n)
      \\ gvs [])
  \\ eq_tac
  \\ strip_tac
  >- (mp_tac_spec trace_prefix_SOME_evaluate' [n, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, io, result.OutOfMemory] mp_tac
      \\ gvs [])
  \\ mp_tac_spec evaluate'_trace_prefix_SOME [k, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, (machine_result.Halt Resource_limit_hit), mc', ms', ffi'] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ Cases_on r
  \\ gvs []
  \\ qexists_tac (n)
  \\ gvs [])

/- HOL4: (∃n. trace_prefix n (oracle,ffi_st) (machine_sem_itree (mc,ms)) = (io,SOME (FinalFFI (s,conf,ws) out))) ⇔
  ∃k mc' ms' ffi'.
    evaluate' mc (ffi with <|oracle := oracle; ffi_state := ffi_st|>) k ms =
    (Halt (FFI_outcome (Final_event s conf ws out)),mc',ms',ffi') ∧ ffi'.io_events = ffi.io_events ++ io -/
theorem trace_prefix_machine_ffi_error {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (oracle : ffiname → ffiT → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result ffiT) (ffi_st : ffiT) (mc : machine_config α β γ) (ms : β) (io : List io_event) (s : ffiname) (conf : List (word (Fin 8))) (ws : List (word (Fin 8))) (out : ffi_outcome) (ffi : ffi_state ffiT) :
    (∃ n, trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) = (io, some (result.FinalFFI (s, conf, ws) out))) =
      ∃ k mc' ms' ffi',
        evaluate' mc { ffi with oracle := oracle, ffi_state := ffi_st } k ms =
            (machine_result.Halt (FFI_outcome (Final_event s conf ws out)), mc', ms', ffi') ∧
          ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨⟩ (eq_tac
  \\ strip_tac
  >- (mp_tac_spec trace_prefix_SOME_evaluate' [n, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, io, (result.FinalFFI (s, conf, ws) out)] mp_tac
      \\ gvs [])
  \\ mp_tac_spec evaluate'_trace_prefix_SOME [k, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, (machine_result.Halt (FFI_outcome (Final_event s conf ws out))), mc', ms', ffi'] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ Cases_on r
  \\ gvs []
  \\ qexists_tac (n)
  \\ gvs [])

/- HOL4: (none) helper for trace_prefix_evaluate'_io_events, with the oracle and state of `ffi` -/
theorem trace_prefix_NONE_evaluate' {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (n : Nat) (ffi : ffi_state ffiT) (mc : machine_config α β γ) (ms : β) (io : List io_event) :
    trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) = (io, none) →
      ∃ k mc' ms' ffi',
        evaluate' mc ffi k ms = (machine_result.TimeOut, mc', ms', ffi') ∧
          ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨n ffi mc ms io⟩ (Induct
  >- (rw_ [trace_prefix_def]
      \\ qexists_tac (0)
      \\ simp_ [evaluate'_0])
  \\ rpt gen_tac
  \\ mp_tac_spec target_itreeProps.trace_prefix_machine_sem_itree [ffi_state.oracle ffi, ffi_state.ffi_state ffi, mc, ms, ‹Nat›] mp_tac
  \\ strip_tac
  \\ gvs []
  \\ Cases_on (eval (mc, ms))
  \\ gvs []
  >- (strip_tac
      \\ strip_tac
      \\ qexists_tac (0)
      \\ gvs [evaluate'_0])
  \\ mp_tac_spec eval_imp_eval_to' [mc, ms, (eval (mc, ms))] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ PairCases_on p
  \\ gvs []
  \\ drule target_itreeProps.eval_to'_min
  \\ simp_ []
  \\ strip_tac
  \\ strip_tac
  \\ Cases_on k'
  >- gvs [target_itreeProps.eval_to'_0]
  \\ first_x_assum (qspecl_then [‹Nat›] mp_tac)
  \\ simp_ []
  \\ strip_tac
  \\ mp_tac_spec target_itreeProps.eval_to'_step_alt [mc, ms, n] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ mp_tac_spec eval_to'_evaluate'_timeout [n, mc, ms, mc'', ms'', ffi] mp_tac
  \\ mp_tac_spec vis_step_evaluate' [mc'', ms'', p0, p1, p2, f, mc', ms', ffi] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ strip_tac
  \\ strip_tac
  \\ hol_have (evaluate' mc ffi (Nat.succ n) ms = evaluate' mc'' ffi 1 ms'') by_
       (mp_tac_spec evaluate'_step_alt [mc, ffi, ms, n] mp_tac
        \\ gvs [])
  \\ Cases_on (ffi.oracle p0 ffi.ffi_state p1 p2)
  \\ gvs [call_FFI_def]
  >- (Cases_on (LENGTH p2 = LENGTH l)
      >- (hol_have (LENGTH l = LENGTH p2) by_ (gvs [])
          \\ gvs []
          \\ pairarg_tac
          \\ gvs []
          \\ hol_have (∃ s2, f l = (mc', s2)) by_
               (qexists_tac (Prod.snd (f l))
                \\ mp_tac_spec PAIR [f l] mp_tac
                \\ gvs [])
          \\ (pop_assum mp_tac)
          \\ strip_tac
          \\ gvs []
          \\ first_x_assum (qspecl_then [{ ffi with ffi_state := ‹ffiT›, io_events := APPEND (ffi_state.io_events ffi) [io_event.IO_event p0 p1 (ZIP (p2, l))] }, mc', s2] mp_tac)
          \\ gvs []
          \\ strip_tac
          \\ qexists_tac (k' + Nat.succ n)
          \\ simp_ [evaluate'_add]
          \\ gvs [])
      \\ hol_have (¬LENGTH l = LENGTH p2) by_ (metis_tac [])
      \\ gvs []
      \\ (qpat_x_assum (_ = (io, none)) mp_tac)
      \\ rw_ []
      \\ qexists_tac (0)
      \\ gvs [evaluate'_0])
  \\ (qpat_x_assum (_ = (io, none)) mp_tac)
  \\ rw_ []
  \\ qexists_tac (0)
  \\ gvs [evaluate'_0])

/- HOL4: ∀n oracle ffi ffi_st mc ms io.
    trace_prefix n (oracle,ffi_st) (machine_sem_itree (mc,ms)) = (io,NONE) ⇒
    ∃k mc' ms' ffi'.
      evaluate' mc (ffi with <|oracle := oracle; ffi_state := ffi_st|>) k ms = (TimeOut,mc',ms',ffi') ∧
      ffi'.io_events = ffi.io_events ++ io -/
theorem trace_prefix_evaluate'_io_events {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (n : Nat) (oracle : ffiname → ffiT → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result ffiT) (ffi : ffi_state ffiT) (ffi_st : ffiT) (mc : machine_config α β γ) (ms : β) (io : List io_event) :
    trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) = (io, none) →
      ∃ k mc' ms' ffi',
        evaluate' mc { ffi with oracle := oracle, ffi_state := ffi_st } k ms = (machine_result.TimeOut, mc', ms', ffi') ∧
          ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec trace_prefix_NONE_evaluate' [n, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, io] mp_tac
  \\ gvs [])

/- HOL4: ∀k mc ffi ms mc' ms' ffi'.
    evaluate' mc ffi k ms = (TimeOut,mc',ms',ffi') ⇒
    ∃n io.
      trace_prefix n (ffi.oracle,ffi.ffi_state) (machine_sem_itree (mc,ms)) = (io,NONE) ∧
      ffi'.io_events = ffi.io_events ++ io -/
theorem evaluate'_trace_prefix_io_events {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (k : Nat) (mc : machine_config α β γ) (ffi : ffi_state ffiT) (ms : β) (mc' : machine_config α β γ) (ms' : β) (ffi' : ffi_state ffiT) :
    evaluate' mc ffi k ms = (machine_result.TimeOut, mc', ms', ffi') →
      ∃ n io,
        trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) = (io, none) ∧
          ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨k mc ffi ms mc' ms' ffi'⟩ (Induct
  >- (simp_ [evaluate'_0]
      \\ rw_ []
      \\ qexists_tac (0)
      \\ simp_ [trace_prefix_def])
  \\ rpt gen_tac
  \\ mp_tac_spec evaluate'_step [mc, ffi, ms, ‹Nat›] mp_tac
  \\ strip_tac
  \\ gvs []
  \\ qabbrev_tac ev = (evaluate' mc ffi 1 ms)
  \\ PairCases_on ev
  \\ gvs []
  \\ Cases_on ev0
  \\ gvs []
  \\ strip_tac
  \\ Cases_on (ev3 = ffi)
  >- (gvs []
      \\ mp_tac_spec eval_to'_evaluate'_timeout [1, mc, ms, ev1, ev2, ev3] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ drule target_itreeProps.eval_prefix
      \\ strip_tac
      \\ drule target_itreeProps.machine_sem_itree_eq
      \\ strip_tac
      \\ simp_ []
      \\ first_x_assum drule
      \\ gvs [])
  \\ mp_tac_spec evaluate'_1_ffi_changed_eval_to' [mc, ffi, ms, machine_result.TimeOut, ev1, ev2, ev3] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ mp_tac_spec vis_step_evaluate' [mc, ms, s, conf, ws, f, ev1, ms'', ffi] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ Cases_on (ffi.oracle s ffi.ffi_state conf ws)
  \\ gvs [call_FFI_def]
  \\ Cases_on (LENGTH ws = LENGTH l)
  >- (hol_have (LENGTH l = LENGTH ws) by_ (gvs [])
      \\ gvs []
      \\ hol_have (∃ s2, f l = (ev1, s2)) by_
           (qexists_tac (Prod.snd (f l))
            \\ mp_tac_spec PAIR [f l] mp_tac
            \\ gvs [])
      \\ (pop_assum mp_tac)
      \\ strip_tac
      \\ gvs []
      \\ first_x_assum drule
      \\ gvs []
      \\ strip_tac
      \\ mp_tac_spec eval_to'_imp_eval [1, mc, ms, (Vis' (s, conf, ws) f), (ev1, ms'')] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ qexists_tac (Nat.succ n)
      \\ mp_tac_spec target_itreeProps.trace_prefix_machine_sem_itree [ffi_state.oracle ffi, ffi_state.ffi_state ffi, mc, ms, n] mp_tac
      \\ gvs [])
  \\ hol_have (¬LENGTH l = LENGTH ws) by_ (metis_tac [])
  \\ gvs [])

/- HOL4: (∀n. ∃io. trace_prefix n (oracle,ffi_st) (machine_sem_itree (mc,ms)) = (io,NONE)) ⇔
  ∀k. ∃mc' ms' ffi'. evaluate' mc (ffi with <|oracle := oracle; ffi_state := ffi_st|>) k ms = (TimeOut,mc',ms',ffi') -/
theorem evaluate'_trace_prefix_diverge {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (oracle : ffiname → ffiT → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result ffiT) (ffi_st : ffiT) (mc : machine_config α β γ) (ms : β) (ffi : ffi_state ffiT) :
    (∀ (n : Nat), ∃ io, trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) = (io, none)) =
      ∀ (k : Nat),
        ∃ mc' ms' ffi',
          evaluate' mc { ffi with oracle := oracle, ffi_state := ffi_st } k ms = (machine_result.TimeOut, mc', ms', ffi') := by
  hol4 ⟨⟩ (eq_tac
  \\ rw_ []
  >- (qabbrev_tac res = (evaluate' mc { ffi with oracle := oracle, ffi_state := ffi_st } k ms)
      \\ PairCases_on res
      \\ Cases_on (res0 = machine_result.TimeOut)
      >- gvs []
      \\ mp_tac_spec evaluate'_trace_prefix_SOME [k, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, res0, res1, res2, res3] mp_tac
      \\ gvs []
      \\ rpt strip_tac
      \\ first_x_assum (qspecl_then [x] mp_tac)
      \\ gvs [])
  \\ Cases_on (trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)))
  \\ Cases_on r
  >- (qexists_tac (q)
      \\ gvs [])
  \\ mp_tac_spec trace_prefix_SOME_evaluate' [n, { ffi with oracle := oracle, ffi_state := ffi_st }, mc, ms, q, x] mp_tac
  \\ gvs []
  \\ rpt strip_tac
  \\ first_x_assum (qspecl_then [x'] mp_tac)
  \\ Cases_on x
  \\ gvs [])

/- HOL4: halt_rel r h ⇒
  ((∃n. trace_prefix n (ffi.oracle,ffi.ffi_state) (machine_sem_itree (mc,ms)) = (io,SOME r)) ⇔
   ∃k mc' ms' ffi'. evaluate' mc ffi k ms = (Halt h,mc',ms',ffi') ∧ ffi'.io_events = ffi.io_events ++ io) -/
theorem trace_prefix_machine_halt_alt {γ β α ffiT : Type} [Nonempty γ] [Nonempty β] [Nonempty α] [Nonempty ffiT] (r : result) (h : outcome) (ffi : ffi_state ffiT) (mc : machine_config α β γ) (ms : β) (io : List io_event) :
    halt_rel r h →
      (∃ n, trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) = (io, some r)) =
        ∃ k mc' ms' ffi',
          evaluate' mc ffi k ms = (machine_result.Halt h, mc', ms', ffi') ∧
            ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec trace_prefix_machine_halt [r, h, ffi_state.oracle ffi, ffi_state.ffi_state ffi, mc, ms, io, ffi] mp_tac
  \\ gvs [])

/- HOL4: (∃n. trace_prefix n (ffi.oracle,ffi.ffi_state) (machine_sem_itree (mc,ms)) = (io,SOME Error)) ⇔
  ∃k mc' ms' ffi'. evaluate' mc ffi k ms = (Error,mc',ms',ffi') ∧ ffi'.io_events = ffi.io_events ++ io -/
theorem trace_prefix_machine_error_alt {γ β α ffiT : Type} [Nonempty γ] [Nonempty β] [Nonempty α] [Nonempty ffiT] (ffi : ffi_state ffiT) (mc : machine_config α β γ) (ms : β) (io : List io_event) :
    (∃ n,
        trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) =
          (io, some result.Error)) =
      ∃ k mc' ms' ffi',
        evaluate' mc ffi k ms = (machine_result.Error, mc', ms', ffi') ∧
          ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨⟩ (mp_tac_spec trace_prefix_machine_error [ffi_state.oracle ffi, ffi_state.ffi_state ffi, mc, ms, io, ffi] mp_tac
  \\ gvs [])

/- HOL4: (∃n. trace_prefix n (ffi.oracle,ffi.ffi_state) (machine_sem_itree (mc,ms)) = (io,SOME (FinalFFI (s,conf,ws) out))) ⇔
  ∃k mc' ms' ffi'. evaluate' mc ffi k ms = (Halt (FFI_outcome (Final_event s conf ws out)),mc',ms',ffi') ∧ ffi'.io_events = ffi.io_events ++ io -/
theorem trace_prefix_machine_ffi_error_alt {γ β α ffiT : Type} [Nonempty γ] [Nonempty β] [Nonempty α] [Nonempty ffiT] (ffi : ffi_state ffiT) (mc : machine_config α β γ) (ms : β) (io : List io_event) (s : ffiname) (conf : List (word (Fin 8))) (ws : List (word (Fin 8))) (out : ffi_outcome) :
    (∃ n,
        trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) =
          (io, some (result.FinalFFI (s, conf, ws) out))) =
      ∃ k mc' ms' ffi',
        evaluate' mc ffi k ms = (machine_result.Halt (FFI_outcome (Final_event s conf ws out)), mc', ms', ffi') ∧
          ffi_state.io_events ffi' = APPEND (ffi_state.io_events ffi) io := by
  hol4 ⟨⟩ (mp_tac_spec trace_prefix_machine_ffi_error [ffi_state.oracle ffi, ffi_state.ffi_state ffi, mc, ms, io, s, conf, ws, out, ffi] mp_tac
  \\ gvs [])

/- HOL4: lprefix_chain (IMAGE (λk. fromList (SND (SND (SND (evaluate' mc st k ms)))).io_events) 𝕌(:num)) -/
theorem lprefix_chain_evaluate' {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (mc : machine_config γ β δ) (st : ffi_state α) (ms : β) :
    lprefix_chain
      (IMAGE (fun k => llist.fromList (ffi_state.io_events (Prod.snd (Prod.snd (Prod.snd (evaluate' mc st k ms)))))) UNIV) := by
  hol4 ⟨⟩ (rw_ [lprefix_chain_def]
  \\ hol_have (∀ k d, isPREFIX (ffi_state.io_events (Prod.snd (Prod.snd (Prod.snd (evaluate' mc st k ms))))) (ffi_state.io_events (Prod.snd (Prod.snd (Prod.snd (evaluate' mc st (k + d) ms)))))) by_
       (rpt gen_tac
        \\ simp_ [evaluate'_add_alt]
        \\ qabbrev_tac res = (evaluate' mc st k ms)
        \\ PairCases_on res
        \\ Cases_on res0
        \\ gvs [IS_PREFIX_APPEND]
        \\ qabbrev_tac res' = (evaluate' res1 res3 d res2)
        \\ PairCases_on res'
        \\ mp_tac_spec evaluate'_io_events_mono [res1, res3, d, res2, res'0, res'1, res'2, res'3] mp_tac
        \\ gvs [io_events_mono_def, IS_PREFIX_APPEND])
  \\ Cases_on (x ≤ x')
  >- (hol_have (∃ d, x' = x + d) by_
        (qexists_tac (x' - x)
         \\ decide_tac)
      \\ (pop_assum mp_tac)
      \\ strip_tac
      \\ disj1_tac
      \\ irule Aux.M3PartC.list_prefix_lazy
      \\ gvs [])
  \\ hol_have (∃ d, x = x' + d) by_
       (qexists_tac (x - x')
        \\ decide_tac)
  \\ (pop_assum mp_tac)
  \\ strip_tac
  \\ disj2_tac
  \\ irule Aux.M3PartC.list_prefix_lazy
  \\ gvs [])

/- HOL4: (machine_sem mc ffi ms (Terminate outcome io_list) ⇔
   ∃n io res.
     trace_prefix n (ffi.oracle,ffi.ffi_state) (machine_sem_itree (mc,ms)) = (io,SOME res) ∧
     io_list = ffi.io_events ++ io ∧
     if outcome = Success then res = Termination
     else if outcome = Resource_limit_hit then res = OutOfMemory
     else ∃s conf ws f. outcome = FFI_outcome (Final_event s conf ws f) ∧ res = FinalFFI (s,conf,ws) f) ∧
  (machine_sem mc ffi ms (Diverge io_trace) ⇔
   (∀n. ∃io. trace_prefix n (ffi.oracle,ffi.ffi_state) (machine_sem_itree (mc,ms)) = (io,NONE)) ∧
   lprefix_lub
     {fromList (ffi.io_events ++ io) |
      io |
      (∃n res. trace_prefix n (ffi.oracle,ffi.ffi_state) (machine_sem_itree (mc,ms)) = (io,res))} io_trace) ∧
  (machine_sem mc ffi ms Fail ⇔
   ∃n io. trace_prefix n (ffi.oracle,ffi.ffi_state) (machine_sem_itree (mc,ms)) = (io,SOME Error)) -/
theorem itree_machine_semantics {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (mc : machine_config α β γ) (ffi : ffi_state ffiT) (ms : β) (outcome : _root_.ffi.outcome) (io_list : List io_event) (io_trace : llist io_event) :
    (machine_sem mc ffi ms (Terminate outcome io_list) =
        ∃ n io res,
          trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) = (io, some res) ∧
            io_list = APPEND (ffi_state.io_events ffi) io ∧
              if outcome = Success then res = result.Termination
              else
                if outcome = Resource_limit_hit then res = result.OutOfMemory
                else
                  ∃ s conf ws f,
                    outcome = FFI_outcome (Final_event s conf ws f) ∧ res = result.FinalFFI (s, conf, ws) f) ∧
      machine_sem mc ffi ms (Diverge io_trace) =
          ((∀ (n : Nat),
              ∃ io,
                trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) =
                  (io, none)) ∧
            lprefix_lub
              (GSPEC fun io =>
                (llist.fromList (APPEND (ffi_state.io_events ffi) io),
                  ∃ n res,
                    trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) =
                      (io, res)))
              io_trace) ∧
        machine_sem mc ffi ms Fail =
          ∃ n io,
            trace_prefix n (ffi_state.oracle ffi, ffi_state.ffi_state ffi) (machine_sem_itree (mc, ms)) =
              (io, some result.Error) := by
  hol4 ⟨⟩ (hol_have (∀ k, evaluate mc ffi k ms = (Prod.fst (evaluate' mc ffi k ms), Prod.fst (Prod.snd (Prod.snd (evaluate' mc ffi k ms))), Prod.snd (Prod.snd (Prod.snd (evaluate' mc ffi k ms))))) by_
    (rw_ [evaluate_evaluate']
     \\ pairarg_tac
     \\ gvs [])
  \\ simp_ [machine_sem_def]
  \\ conj_tac
  >- (eq_tac
      \\ strip_tac
      >- (qabbrev_tac res = (evaluate' mc ffi k ms)
          \\ PairCases_on res
          \\ mp_tac_spec evaluate'_trace_prefix_SOME [k, ffi, mc, ms, res0, res1, res2, res3] mp_tac
          \\ gvs []
          \\ strip_tac
          \\ qexists_tac (n)
          \\ qexists_tac (io)
          \\ qexists_tac (r)
          \\ gvs []
          \\ Cases_on r
          \\ gvs []
          >- simp_ []
          \\ PairCases_on p
          \\ simp_ [])
      \\ mp_tac_spec trace_prefix_SOME_evaluate' [n, ffi, mc, ms, io, res] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ qexists_tac (k)
      \\ Cases_on (outcome = Success)
      \\ Cases_on (outcome = Resource_limit_hit)
      \\ gvs []
      \\ rfl)
  \\ conj_tac
  >- (hol_have ((∀ (n : Nat), ∃ io, trace_prefix n (ffi.oracle, ffi.ffi_state) (machine_sem_itree (mc, ms)) = (io, none)) = ∀ (k : Nat), ∃ mc' ms' ffi', evaluate' mc ffi k ms = (machine_result.TimeOut, mc', ms', ffi')) by_
        (mp_tac_spec evaluate'_trace_prefix_diverge [ffi_state.oracle ffi, ffi_state.ffi_state ffi, mc, ms, ffi] mp_tac
         \\ gvs [])
      \\ Cases_on (∀ (n : Nat), ∃ io, trace_prefix n (ffi.oracle, ffi.ffi_state) (machine_sem_itree (mc, ms)) = (io, none))
      >- (hol_have (∀ (k : Nat), ∃ mc' ms' ffi', evaluate' mc ffi k ms = (machine_result.TimeOut, mc', ms', ffi')) by_ (metis_tac [])
          \\ hol_have (∀ (k : Nat), Prod.fst (evaluate' mc ffi k ms) = machine_result.TimeOut) by_
               (gen_tac
                \\ first_x_assum (qspecl_then [k] strip_assume_tac)
                \\ gvs [])
          \\ hol_have ((GSPEC fun io => (llist.fromList (APPEND (ffi_state.io_events ffi) io), ∃ n res, trace_prefix n (ffi.oracle, ffi.ffi_state) (machine_sem_itree (mc, ms)) = (io, res))) = IMAGE (fun k => llist.fromList (ffi_state.io_events (Prod.snd (Prod.snd (Prod.snd (evaluate' mc ffi k ms)))))) UNIV) by_
               (rw_ [EXTENSION]
                \\ eq_tac
                \\ strip_tac
                >- (Cases_on res
                    >- (mp_tac_spec trace_prefix_NONE_evaluate' [n, ffi, mc, ms, x'] mp_tac
                        \\ gvs []
                        \\ strip_tac
                        \\ qexists_tac (k)
                        \\ gvs [])
                    \\ mp_tac_spec trace_prefix_SOME_evaluate' [n, ffi, mc, ms, x', x''] mp_tac
                    \\ gvs []
                    \\ strip_tac
                    \\ first_x_assum (qspecl_then [k] assume_tac)
                    \\ Cases_on x''
                    \\ gvs [])
                \\ hol_have (∃ mc' ms' ffi', evaluate' mc ffi x' ms = (machine_result.TimeOut, mc', ms', ffi')) by_ (metis_tac [])
                \\ (pop_assum mp_tac)
                \\ strip_tac
                \\ drule evaluate'_trace_prefix_io_events
                \\ strip_tac
                \\ qexists_tac (io)
                \\ gvs [])
          \\ gvs [])
      \\ hol_have (¬∀ (k : Nat), Prod.fst (evaluate' mc ffi k ms) = machine_result.TimeOut) by_
           (strip_tac
            \\ hol_have (∀ (k : Nat), ∃ mc' ms' ffi', evaluate' mc ffi k ms = (machine_result.TimeOut, mc', ms', ffi')) by_
                 (gen_tac
                  \\ first_x_assum (qspecl_then [k] assume_tac)
                  \\ qabbrev_tac res = (evaluate' mc ffi k ms)
                  \\ PairCases_on res
                  \\ gvs [])
            \\ gvs [])
      \\ simp_ [])
  \\ eq_tac
  \\ strip_tac
  >- (qabbrev_tac res = (evaluate' mc ffi k ms)
      \\ PairCases_on res
      \\ mp_tac_spec evaluate'_trace_prefix_SOME [k, ffi, mc, ms, res0, res1, res2, res3] mp_tac
      \\ gvs []
      \\ strip_tac
      \\ qexists_tac (n)
      \\ qexists_tac (io)
      \\ Cases_on r
      \\ gvs [])
  \\ mp_tac_spec trace_prefix_SOME_evaluate' [n, ffi, mc, ms, io, result.Error] mp_tac
  \\ gvs []
  \\ strip_tac
  \\ qexists_tac (k)
  \\ gvs [])

end target_itreeEquiv
