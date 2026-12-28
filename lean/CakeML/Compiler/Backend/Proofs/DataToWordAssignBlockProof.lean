import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Proofs.DataToWordAssignBlockProofDefs
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Proofs.WordSimpProof
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.Gc.GcCombined
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang
import CakeML.Aux.M19PartE.Block
import CakeML.Aux.M19PartE.Word
import CakeML.Aux.M19PartE.Append
import CakeML.Aux.M19PartE.Main
import CakeML.Aux.M19PartE.Tag
import CakeML.Aux.M19PartE.From
import CakeML.Aux.M19PartE.Call
import CakeML.Aux.M19PartE.Retry
import CakeML.Aux.M19PartF.Assign
import CakeML.Aux.M19PartF.Value
import CakeML.Aux.M19PartG.Block
import CakeML.Aux.M19PartG.Calls
import CakeML.Aux.M19PartG.Extend

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_assign_blockProof
open HOL
open asm (Addr Arch32 Imm Load8 Lower Mem Reg Test addr arch_bytes arch_width arch_width_bits binop cmp inst memop reg_imm)
open ast (Lsl Lsr Ror shift test)
open backendProps (option_le)
open backend_common (is_exn_tag metadata word_shift)
open bvlSem (ref)
open closLang (BlockOp BoolNot BoolTest BoundsCheckBlock Build Cons ConsExtend ElemAt EqualConst FromList LenEq LengthBlock ListAppend PolyCompare PtrEqual TagEq TagLenEq block_op const_part op)
open dataLang (op_requires_names)
open dataSem (arch_size bignum_size cut_env cut_state_opt do_app do_build_const do_cmp do_cmp_list eq_code_stack_max lim_safe_part limits no_thunks_in_refs pop_env set_var size_of_heap size_of_heap_args size_of_stack small_num stack stack_consumed v v_to_list)
open data_to_word (AllocVar AppendLenLoop_code AppendLenLoop_location AppendMainLoop_code AppendMainLoop_location BignumHalt Compare1_code Compare1_location Compare_code Compare_location Equal1_code Equal1_location Equal_code Equal_location FromList1_code FromList1_location FromList_code FromList_location GiveUp Make_ptr_bits_code MemCopy_code MemCopy_location MemEqList None ShiftVar StoreAnyConsts StoreEach adjust_sets adjust_var assign config encode_header gc_kind get_names list_Seq parts_to_words real_addr shift_length)
open data_to_word_assign_commonProof (is_env)
open data_to_word_gcProof (adjust_set cut_locals limits_inv ptr_eq_link state_rel)
open data_to_word_memoryProof (Smallnum all_ones append_writes block_drop const_word copy_list get_addr heap_in_memory_store maxout_bits memcopy memory_rel ptr_bits store_list tag word_cmp_res word_eq word_eq_list word_mem_eq word_num_cmp word_str_cmp_loop)
open ffi (ffi_state)
open gc_combined (gen_state)
open gc_shared (heap_element)
open misc (fromList2 good_dimindex the word_list word_list_exists)
open mlstring (mlstring)
open semanticPrimitives (Cmp_val Rval cmp_result)
open set_sep (SEP_T STAR fun2set)
open sptree (domain fromList insert list_insert lookup)
open stackLang (CurrHeap HeapLength NextFree Temp store_name)
open wordLang (Assign Call Const If Inst Load Lookup Loop MustTerminate Op Return Set Shift Skip Var exp)
open wordSem (Error Loc MustTerminate_limit NotEnoughSpace Result Word bad_fun_return const_addresses const_writes cut_envs evaluate stack_frame stack_size word_exp word_loc)

/- HOL4: (if b then f x else h y) = (if b then f else h) (if b then x else y) -/
theorem split_if {β α : Type} [Nonempty β] [Nonempty α] (b : Prop) (f : β → α) (x : β) (h : β → α) (y : β) :
    (if b then f x else h y) = (if b then f else h) (if b then x else y) := by
  by_cases hb : b <;> simp [hb]

/- HOL4: n < k DIV 4 ⇒ 2 * n < k -/
theorem LESS_DIV_4_IMP (n : Nat) (k : Nat) : n < k / 4 → 2 * n < k := by
  omega

/- HOL4: encode_header c tag l = SOME w ∧ c.len_size < arch_width_bits c.arch_width ⇒ n2w w ' 0 -/
theorem encode_header_IMP_BIT0 {α : Type} [Nonempty α] (c : config) (tag : Nat) (l : Nat) (w : Nat) :
    encode_header c tag l = some w ∧
        data_to_word.recordtype.config.seldef.len_size c <
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) →
      fcp_index (n2w w : word α) 0 := by
  rintro ⟨he, hl⟩
  unfold encode_header at he
  split at he <;> simp only [Option.some.injEq, reduceCtorEq] at he
  · subst w
    have hd : 0 < dimindex α := by unfold dimindex; split <;> omega
    change c.len_size < arch_width_bits c.arch_width at hl
    have ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (show arch_width_bits c.arch_width - c.len_size ≠ 0 by omega)
    simp only [fcp_index, if_pos hd, n2w, BitVec.getLsbD_ofNat, hd, decide_true,
      Bool.true_and, data_to_word.make_header, hm, Nat.pow_succ, Nat.testBit_zero, ← Nat.mul_assoc]
    simp <;> omega

/- HOL4: state_rel c l1 l2 s t vs locs ∧ get_var i s.locals = SOME (Number n) ⇒
  ∃w. get_var (adjust_var i) t = SOME (Word w) ∧ (w = 0w ⇔ n = 0) -/
theorem state_rel_IMP_test_zero {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (vs : Option (List (v × word_loc α))) (locs : List (Nat × Nat)) (i : Nat) (n : Int) :
    state_rel c l1 l2 s t vs locs ∧ dataSem.get_var i (dataSem.state.locals s) = some (v.Number n) →
      ∃ w, wordSem.get_var (adjust_var i) t = some (Word w) ∧ (w = n2w 0) = (n = int_of_num 0) := by
  rintro ⟨hs, hn⟩
  obtain ⟨w, hw⟩ := data_to_word_gcProof.state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ hs hn
  obtain ⟨_, _, _, _, _, _, _, hd, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩ := hs
  change memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain _ at hm
  simp only [APPEND, List.append_assoc] at hm
  have hm' := data_to_word_memoryProof.memory_rel_drop _ _ _ _ _ _ _ _ _ _ hm
  have hr := data_to_word_gcProof.memory_rel_get_var_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm', hn, hw⟩
  obtain ⟨u, rfl⟩ := data_to_word_memoryProof.memory_rel_Number_IMP_Word _ _ _ _ _ _ _ _ _ _ _ hr
  have ht := data_to_word_memoryProof.memory_rel_Number_const_test _ _ _ _ _ _ _ _ _ _ _ (int_of_num 0) ⟨hr, hd⟩
  rw [if_pos (data_to_word_gcProof.small_int_0 hd)] at ht
  have hz : (Smallnum (int_of_num 0) : word α) = n2w 0 := by
    simp [Smallnum, int_of_num, show Num 0 = 0 from Aux.M19PartE.numNat 0]
  rw [hz] at ht
  exact ⟨u, hw, (propext eq_comm).trans ht⟩

/- HOL4: cut_envs (adjust_sets kept_names) t_locals = SOME (y1,y2) ∧ cut_env kept_names s_locals = SOME x ∧ n ∈ domain x ⇒
  adjust_var n ∈ domain y2 -/
theorem cut_envs_domain_IN {α β : Type} [Nonempty α] [Nonempty β] (kept_names : spt Unit) (t_locals : spt α) (y1 : spt α) (y2 : spt α) (s_locals : spt β) (x : spt β) (n : Nat) :
    cut_envs (adjust_sets kept_names) t_locals = some (y1, y2) ∧ cut_env kept_names s_locals = some x ∧ IN n (domain x) →
      IN (adjust_var n) (domain y2) := by
  rintro ⟨ht, hs, hd⟩
  rw [← data_to_word_gcProof.IS_SOME_lookup_domain] at hd ⊢
  exact ((data_to_word_gcProof.adjust_var_cut_env_IMP_MEM _ _ _ n ht).2.trans
    (data_to_word_gcProof.cut_env_IMP_MEM _ _ _ n hs).symm).mpr hd

/- HOL4: ∀xs ww t vars ptr hdr l k frame r1 r2 next_free ts v.
    memory_rel c t.be ts s.refs sp t.store t.memory t.mdomain ((v,Word ww)::vars) ∧ xs ≠ [] ∧ v_to_list v = SOME xs ∧ lookup 10 t.locals = SOME (Word ptr) ∧
    lookup 8 t.locals = SOME (Word (bytes_in_word * n2w (sp − k))) ∧ lookup 6 t.locals = SOME (Word hdr) ∧ lookup 4 t.locals = SOME (Word ww) ∧
    lookup 2 t.locals = SOME (Word next_free) ∧ lookup 0 t.locals = SOME (Loc r1 r2) ∧ k + 3 * LENGTH xs ≤ sp ∧ good_dimindex (:α) ∧
    sp * (dimindex (:α) DIV 8) < dimword (:α) ∧ FLOOKUP t.store (Temp 0w) = SOME tmp0 ∧ FLOOKUP t.store (Temp 2w) = SOME tmp2 ∧
    FLOOKUP t.store NextFree = SOME (Word f) ∧ Abbrev (next_free = f + bytes_in_word * n2w k) ∧
    (∃md. lookup AppendMainLoop_location t.code = SOME (6,AppendMainLoop_code c,md)) ∧ lookup AppendMainLoop_location t.stack_size = t.locals_size ∧
    (word_list_exists next_free (3 * LENGTH xs) * frame) (fun2set (t.memory,t.mdomain)) ∧ LENGTH xs ≤ t.clock ⇒
    ∃m1 ws smx.
      evaluate (AppendMainLoop_code c,t) =
      (SOME (Result (Loc r1 r2) [tmp2]),
       t with
       <|locals := LN; locals_size := SOME 0; store := t.store⟨NextFree ↦ Word (next_free + bytes_in_word * n2w (3 * LENGTH xs))⟩; memory := m1;
         stack_max := smx; clock := t.clock − (LENGTH xs − 1)|>) ∧ LENGTH ws = LENGTH xs ∧
      option_le smx
        (OPTION_MAP2 MAX t.stack_max
           (OPTION_MAP2 $+ (OPTION_MAP2 MAX (lookup AppendMainLoop_location t.stack_size) (lookup AppendLenLoop_location t.stack_size)) (stack_size t.stack))) ∧
      (word_list next_free (append_writes c ptr hdr ws tmp0) * frame) (fun2set (m1,t.mdomain)) ∧
      memory_rel c t.be ts s.refs sp t.store m1 t.mdomain (ZIP (xs,ws) ++ vars) -/
theorem evaluate_AppendMainLoop_code {β ffi γ α : Type} [Nonempty β] [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (s : dataSem.state γ ffi) (sp : Nat) (tmp0 : word_loc α) (tmp2 : word_loc α) (f : word α) (xs : List v) (ww : word α) (t : wordSem.state α γ ffi) (vars : List (v × word_loc α)) (ptr : word α) (hdr : word α) (l : β) (k : Nat) (frame : (word α × word_loc α → Prop) → Prop) (r1 : Nat) (r2 : Nat) (next_free : word α) (ts : Nat) (v : dataSem.v) :
    memory_rel c (wordSem.state.be t) ts (dataSem.state.refs s) sp (wordSem.state.store t) (wordSem.state.memory t)
          (wordSem.state.mdomain t) ((v, Word ww) :: vars) ∧
        ¬xs = [] ∧
          v_to_list v = some xs ∧
            lookup 10 (wordSem.state.locals t) = some (Word ptr) ∧
              lookup 8 (wordSem.state.locals t) = some (Word (word_mul bytes_in_word (n2w (sp - k)))) ∧
                lookup 6 (wordSem.state.locals t) = some (Word hdr) ∧
                  lookup 4 (wordSem.state.locals t) = some (Word ww) ∧
                    lookup 2 (wordSem.state.locals t) = some (Word next_free) ∧
                      lookup 0 (wordSem.state.locals t) = some (Loc r1 r2) ∧
                        k + 3 * LENGTH xs ≤ sp ∧
                          good_dimindex α ∧
                            sp * (dimindex α / 8) < dimword α ∧
                              FLOOKUP (wordSem.state.store t) (Temp (n2w 0)) = some tmp0 ∧
                                FLOOKUP (wordSem.state.store t) (Temp (n2w 2)) = some tmp2 ∧
                                  FLOOKUP (wordSem.state.store t) NextFree = some (Word f) ∧
                                    Abbrev (next_free = word_add f (word_mul bytes_in_word (n2w k))) ∧
                                      (∃ md,
                                          lookup AppendMainLoop_location (wordSem.state.code t) =
                                            some (6, AppendMainLoop_code c, md)) ∧
                                        lookup AppendMainLoop_location (wordSem.state.stack_size t) =
                                            wordSem.state.locals_size t ∧
                                          STAR (word_list_exists next_free (3 * LENGTH xs)) frame
                                              (fun2set (wordSem.state.memory t, wordSem.state.mdomain t)) ∧
                                            LENGTH xs ≤ wordSem.state.clock t →
      ∃ m1 ws smx,
        evaluate (AppendMainLoop_code c, t) =
            (some (Result (Loc r1 r2) [tmp2]),
              { t with
                locals := LN, locals_size := some 0,
                store :=
                  FUPDATE (wordSem.state.store t)
                    (NextFree, Word (word_add next_free (word_mul bytes_in_word (n2w (3 * LENGTH xs))))),
                stack_max := smx, memory := m1, clock := wordSem.state.clock t - (LENGTH xs - 1) }) ∧
          LENGTH ws = LENGTH xs ∧
            option_le smx
                (OPTION_MAP2 MAX (wordSem.state.stack_max t)
                  (OPTION_MAP2 HAdd.hAdd
                    (OPTION_MAP2 MAX (lookup AppendMainLoop_location (wordSem.state.stack_size t))
                      (lookup AppendLenLoop_location (wordSem.state.stack_size t)))
                    (stack_size (wordSem.state.stack t)))) ∧
              STAR (word_list next_free (append_writes c ptr hdr ws tmp0)) frame (fun2set (m1, wordSem.state.mdomain t)) ∧
                memory_rel c (wordSem.state.be t) ts (dataSem.state.refs s) sp (wordSem.state.store t) m1
                  (wordSem.state.mdomain t) (APPEND (ZIP (xs, ws)) vars) := by
  rintro ⟨hm,hne,hl,h10,h8,h6,h4,h2,h0,hk,hg,hb,ht0,ht2,hf,hn,⟨md,hc⟩,_,hs,ht⟩
  exact Aux.M19PartE.fits (t := t) (k := k) (l1 := r1) (l2 := r2) (nf := next_free)
    (ptr := ptr) (hdr := hdr) hm hne hl ⟨h10,h8,h6,h4,h2,h0⟩ hk hg hb ht0 ht2 hf hn hc hs ht

/- HOL4: ∀xs ww t vars ptr hdr l k frame r1 r2 next_free ts v.
    memory_rel c t.be ts s.refs sp t.store t.memory t.mdomain ((v,Word ww)::vars) ∧ xs ≠ [] ∧ v_to_list v = SOME xs ∧ lookup 10 t.locals = SOME (Word ptr) ∧
    lookup 8 t.locals = SOME (Word (bytes_in_word * n2w (sp − k))) ∧ lookup 6 t.locals = SOME (Word hdr) ∧ lookup 4 t.locals = SOME (Word ww) ∧
    lookup 2 t.locals = SOME (Word next_free) ∧ lookup 0 t.locals = SOME (Loc r1 r2) ∧ sp < k + 3 * LENGTH xs ∧ good_dimindex (:α) ∧ k ≤ sp ∧
    sp * (dimindex (:α) DIV 8) < dimword (:α) ∧ FLOOKUP t.store (Temp 0w) = SOME tmp0 ∧ FLOOKUP t.store (Temp 2w) = SOME tmp2 ∧
    FLOOKUP t.store NextFree = SOME (Word f) ∧ Abbrev (next_free = f + bytes_in_word * n2w k) ∧
    (∃md. lookup AppendMainLoop_location t.code = SOME (6,AppendMainLoop_code c,md)) ∧
    (∃md. lookup AppendLenLoop_location t.code = SOME (3,AppendLenLoop_code c,md)) ∧
    (word_list_exists next_free (sp − k) * frame) (fun2set (t.memory,t.mdomain)) ∧ LENGTH xs ≤ t.clock ⇒
    ∃m1 ww2 smx.
      evaluate (AppendMainLoop_code c,t) =
      (case
         STOP evaluate
           (AppendLenLoop_code c,
            t with
            <|locals := fromList2 [Loc r1 r2; Word ww2; Word 0w]; locals_size := lookup AppendLenLoop_location t.stack_size; memory := m1; stack_max := smx;
              clock := t.clock − ((sp − k) DIV 3 + 1)|>)
       of
         (res,s) => if bad_fun_return res then (SOME Error,s) else (res,s)) ∧
      option_le (OPTION_MAP2 $+ (stack_size t.stack) (lookup AppendLenLoop_location t.stack_size)) smx ∧
      option_le smx
        (OPTION_MAP2 MAX t.stack_max
           (OPTION_MAP2 $+ (stack_size t.stack) (OPTION_MAP2 MAX (lookup AppendLenLoop_location t.stack_size) (lookup AppendMainLoop_location t.stack_size)))) ∧
      memory_rel c t.be ts s.refs sp t.store m1 t.mdomain ((THE (block_drop ((sp − k) DIV 3) v),Word ww2)::vars) -/
theorem evaluate_AppendMainLoop_code_alt {β ffi γ α : Type} [Nonempty β] [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (s : dataSem.state γ ffi) (sp : Nat) (tmp0 : word_loc α) (tmp2 : word_loc α) (f : word α) (xs : List v) (ww : word α) (t : wordSem.state α γ ffi) (vars : List (v × word_loc α)) (ptr : word α) (hdr : word α) (l : β) (k : Nat) (frame : (word α × word_loc α → Prop) → Prop) (r1 : Nat) (r2 : Nat) (next_free : word α) (ts : Nat) (v : dataSem.v) :
    memory_rel c (wordSem.state.be t) ts (dataSem.state.refs s) sp (wordSem.state.store t) (wordSem.state.memory t)
          (wordSem.state.mdomain t) ((v, Word ww) :: vars) ∧
        ¬xs = [] ∧
          v_to_list v = some xs ∧
            lookup 10 (wordSem.state.locals t) = some (Word ptr) ∧
              lookup 8 (wordSem.state.locals t) = some (Word (word_mul bytes_in_word (n2w (sp - k)))) ∧
                lookup 6 (wordSem.state.locals t) = some (Word hdr) ∧
                  lookup 4 (wordSem.state.locals t) = some (Word ww) ∧
                    lookup 2 (wordSem.state.locals t) = some (Word next_free) ∧
                      lookup 0 (wordSem.state.locals t) = some (Loc r1 r2) ∧
                        sp < k + 3 * LENGTH xs ∧
                          good_dimindex α ∧
                            k ≤ sp ∧
                              sp * (dimindex α / 8) < dimword α ∧
                                FLOOKUP (wordSem.state.store t) (Temp (n2w 0)) = some tmp0 ∧
                                  FLOOKUP (wordSem.state.store t) (Temp (n2w 2)) = some tmp2 ∧
                                    FLOOKUP (wordSem.state.store t) NextFree = some (Word f) ∧
                                      Abbrev (next_free = word_add f (word_mul bytes_in_word (n2w k))) ∧
                                        (∃ md,
                                            lookup AppendMainLoop_location (wordSem.state.code t) =
                                              some (6, AppendMainLoop_code c, md)) ∧
                                          (∃ md,
                                              lookup AppendLenLoop_location (wordSem.state.code t) =
                                                some (3, AppendLenLoop_code c, md)) ∧
                                            STAR (word_list_exists next_free (sp - k)) frame
                                                (fun2set (wordSem.state.memory t, wordSem.state.mdomain t)) ∧
                                              LENGTH xs ≤ wordSem.state.clock t →
      ∃ m1 ww2 smx,
        (evaluate (AppendMainLoop_code c, t) =
            match
              STOP evaluate
                (AppendLenLoop_code c,
                  { t with
                    locals := fromList2 [Loc r1 r2, Word ww2, Word (n2w 0)],
                    locals_size := lookup AppendLenLoop_location (wordSem.state.stack_size t), stack_max := smx,
                    memory := m1, clock := wordSem.state.clock t - ((sp - k) / 3 + 1) }) with
            | (res, s) => if bad_fun_return res then (some Error, s) else (res, s)) ∧
          option_le
              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                (lookup AppendLenLoop_location (wordSem.state.stack_size t)))
              smx ∧
            option_le smx
                (OPTION_MAP2 MAX (wordSem.state.stack_max t)
                  (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                    (OPTION_MAP2 MAX (lookup AppendLenLoop_location (wordSem.state.stack_size t))
                      (lookup AppendMainLoop_location (wordSem.state.stack_size t))))) ∧
              memory_rel c (wordSem.state.be t) ts (dataSem.state.refs s) sp (wordSem.state.store t) m1
                (wordSem.state.mdomain t) ((THE (block_drop ((sp - k) / 3) v), Word ww2) :: vars) := by
  rintro ⟨hm,hne,hl,h10,h8,h6,h4,h2,h0,hk,hg,_,hb,_,_,hf,hn,⟨md,hc⟩,⟨md',hc'⟩,_,ht⟩
  obtain ⟨m,w,sx,he,bl,br,hr⟩ := Aux.M19PartE.runsOut (t := t) (k := k) (l1 := r1) (l2 := r2)
    (nf := next_free) (ptr := ptr) (hdr := hdr) hm hne hl ⟨h10,h8,h6,h4,h2,h0⟩ hk hg hb hf hn hc hc' ht
  rw [Aux.M19PartE.top, Aux.M19PartE.capFlip] at br
  exact ⟨m,w,sx,he,bl,br,hr⟩

/- HOL4: ∀k t c xs l1 l2 w vars ts v.
    memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((v,Word w)::vars) ∧ v_to_list v = SOME xs ∧ lookup 0 t.locals = SOME (Loc l1 l2) ∧
    lookup 2 t.locals = SOME (Word w) ∧ lookup 4 t.locals = SOME (Word (n2w (6 * k))) ∧
    (∃md. lookup AppendLenLoop_location t.code = SOME (3,AppendLenLoop_code c,md)) ∧ t.locals_size = lookup AppendLenLoop_location t.stack_size ∧
    good_dimindex (:α) ∧ LENGTH xs ≤ t.clock ⇒
    ∃locals smx.
      (case evaluate (AppendLenLoop_code c,t) of (res,s) => if bad_fun_return res then (SOME Error,s) else (res,s)) =
      (case evaluate (AppendLenLoop_code c,t with <|locals := locals; clock := t.clock − LENGTH xs; stack_max := smx|>) of
         (res,s) => if bad_fun_return res then (SOME Error,s) else (res,s)) ∧ lookup 0 locals = SOME (Loc l1 l2) ∧ lookup 2 locals = SOME (Word 0w) ∧
      lookup 4 locals = SOME (Word (n2w (6 * (k + LENGTH xs)))) ∧ option_le t.stack_max smx ∧
      option_le smx (OPTION_MAP2 MAX t.stack_max (OPTION_MAP2 $+ (stack_size t.stack) (lookup AppendLenLoop_location t.stack_size))) -/
theorem evaluate_AppendLenLoop_code {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (refs : spt (ref v)) (sp : Nat) (k : Nat) (t : wordSem.state α γ ffi) (c : config) (xs : List v) (l1 : Nat) (l2 : Nat) (w : word α) (vars : List (v × word_loc α)) (ts : Nat) (v : dataSem.v) :
    memory_rel c (wordSem.state.be t) ts refs sp (wordSem.state.store t) (wordSem.state.memory t)
          (wordSem.state.mdomain t) ((v, Word w) :: vars) ∧
        v_to_list v = some xs ∧
          lookup 0 (wordSem.state.locals t) = some (Loc l1 l2) ∧
            lookup 2 (wordSem.state.locals t) = some (Word w) ∧
              lookup 4 (wordSem.state.locals t) = some (Word (n2w (6 * k))) ∧
                (∃ md, lookup AppendLenLoop_location (wordSem.state.code t) = some (3, AppendLenLoop_code c, md)) ∧
                  wordSem.state.locals_size t = lookup AppendLenLoop_location (wordSem.state.stack_size t) ∧
                    good_dimindex α ∧ LENGTH xs ≤ wordSem.state.clock t →
      ∃ locals smx,
        ((match evaluate (AppendLenLoop_code c, t) with
            | (res, s) => if bad_fun_return res then (some Error, s) else (res, s)) =
            match
              evaluate
                (AppendLenLoop_code c,
                  { t with locals := locals, stack_max := smx, clock := wordSem.state.clock t - LENGTH xs }) with
            | (res, s) => if bad_fun_return res then (some Error, s) else (res, s)) ∧
          lookup 0 locals = some (Loc l1 l2) ∧
            lookup 2 locals = some (Word (n2w 0)) ∧
              lookup 4 locals = some (Word (n2w (6 * (k + LENGTH xs)))) ∧
                option_le (wordSem.state.stack_max t) smx ∧
                  option_le smx
                    (OPTION_MAP2 MAX (wordSem.state.stack_max t)
                      (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                        (lookup AppendLenLoop_location (wordSem.state.stack_size t)))) := by
  induction xs generalizing k t w v with
  | nil =>
    rintro ⟨hm, hl, h0, h2, h4, _, _, hg, _⟩
    obtain ⟨_, hw, _, hz⟩ := Aux.M19PartE.listTest hm hl hg
    cases hw
    rw [hz rfl] at h2
    exact ⟨t.locals,t.stack_max,rfl,h0,h2,h4,backendProps.option_le_refl _,
      Aux.M19PartE.lowerMax _ _⟩
  | cons x xs ih =>
    rintro ⟨hm, hl, h0, h2, h4, ⟨md,hc⟩, hss, hg, ht⟩
    simp only [LENGTH,List.length_cons] at ht
    obtain ⟨tail,wt,hx,hm',he⟩ := Aux.M19PartE.lenStep (k := k) hm hl hg h0 h2 h4 hc (by omega)
    let args := [Loc l1 l2,Word wt,Word (n2w (6*(k+1)))]
    let u := Aux.M19PartE.enter AppendLenLoop_location args t
    obtain ⟨g0,g2,g4⟩ := Aux.M19PartE.get3 (wordSem.dec_clock t) (Loc l1 l2)
      (Word wt) (Word (n2w (6*(k+1)))) (lookup AppendLenLoop_location t.stack_size)
    obtain ⟨ls,sx,he',p0,p2,p4,b1,b2⟩ := ih (k+1) u wt tail
      ⟨hm',hx,g0,g2,g4,⟨md,hc⟩,rfl,hg,by change xs.length ≤ t.clock-1; omega⟩
    rw [show k+1+LENGTH xs = k+LENGTH (x::xs) by simp [LENGTH]; omega] at p4
    have hu : u.stack_max = Aux.M19PartE.peak t AppendLenLoop_location := by
      simp [u,Aux.M19PartE.enterEq]
    rw [hu] at b1 b2
    obtain ⟨bl,br⟩ := Aux.M19PartE.lenBounds (t := t) (i := AppendLenLoop_location) b1 b2
    refine ⟨ls,sx,?_,p0,p2,p4,bl,br⟩
    apply he.trans
    have hclk : t.clock - 1 - LENGTH xs = t.clock - LENGTH (x::xs) := by simp [LENGTH]; omega
    have hu' : {u with locals := ls, stack_max := sx, clock := u.clock - LENGTH xs} =
        {t with locals := ls, stack_max := sx, clock := t.clock - LENGTH (x::xs)} := by
      simp only [u, Aux.M19PartE.enterEq, ← hss, hclk]
    rw [hu'] at he'
    exact he'

/- HOL4: ∀k v l. v_to_list v = SOME l ∧ k < LENGTH l ⇒ v_to_list (THE (block_drop k v)) = SOME (DROP k l) -/
theorem v_to_list_block_drop (k : Nat) (v : dataSem.v) (l : List dataSem.v) :
    v_to_list v = some l ∧ k < LENGTH l → v_to_list (THE (block_drop k v)) = some (DROP k l) := by
  induction k generalizing v l with
  | zero => exact fun h => by simpa [block_drop, THE, DROP] using h.1
  | succ k ih =>
    rintro ⟨hv, hk⟩
    rw [v_to_list.eq_def] at hv
    split at hv <;> try contradiction
    · split at hv <;> simp_all [LENGTH]
    · split at hv <;> try contradiction
      split at hv <;> try contradiction
      cases hv
      rw [block_drop]
      exact ih _ _ ⟨by assumption, by simpa [LENGTH] using hk⟩

/- HOL4: ¬option_le a b ⇒ option_le b a -/
theorem option_le_flip_neg (a : Option Nat) (b : Option Nat) : ¬option_le a b → option_le b a := by
  cases a <;> cases b <;> simp [option_le] <;> omega

/- HOL4: op = BlockOp ListAppend ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_ListAppend {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = BlockOp ListAppend →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro rfl ⟨hs,hn,hc,hg,ht,ha⟩
  obtain ⟨ns,env,rfl,he,rfl⟩ := Aux.M19PartE.named (op := BlockOp ListAppend)
    (by simp [dataLang.op_space_reset]) hn hc
  exact Aux.M19PartE.assignAppend hs he hg ht ha
    evaluate_AppendLenLoop_code v_to_list_block_drop n l dest

/- HOL4: ∀k a b r x m1 a1 a2 a3 a4 a5 a6.
    (∃md. lookup FromList1_location r.code = SOME (6,FromList1_code c,md)) ∧
    copy_list c r.store k (a,x,b,r.memory,r.mdomain) = SOME (b1,m1) ∧ shift_length c < dimindex (:α) ∧
    good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ get_var a1 r = SOME (Loc l1 l2) ∧
    get_var a2 r = SOME (Word b) ∧ get_var a3 r = SOME a ∧ get_var a4 r = SOME (Word (n2w (2 * k))) ∧
    get_var a5 r = SOME ret_val ∧ get_var a6 r = SOME x ∧ 2 * k < dimword (:α) ∧ k < r.clock ⇒
    evaluate (Call NONE (SOME FromList1_location) [a1; a2; a3; a4; a5; a6] NONE,r) =
    (SOME (Result (Loc l1 l2) [ret_val]),
     r with
     <|memory := m1; clock := r.clock − k − 1; locals := LN; locals_size := SOME 0;
       store := r.store⟨NextFree ↦ Word b1⟩;
       stack_max :=
         OPTION_MAP2 MAX r.stack_max (OPTION_MAP2 $+ (stack_size r.stack) (lookup FromList1_location r.stack_size))|>) -/
theorem FromList1_code_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (b1 : word α) (l1 : Nat) (l2 : Nat) (ret_val : word_loc α) (k : Nat) (a : word_loc α) (b : word α) (r : wordSem.state α γ ffi) (x : word_loc α) (m1 : word α → word_loc α) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) :
    (∃ md, lookup FromList1_location (wordSem.state.code r) = some (6, FromList1_code c, md)) ∧
        copy_list c (wordSem.state.store r) k (a, x, b, wordSem.state.memory r, wordSem.state.mdomain r) = some (b1, m1) ∧
          shift_length c < dimindex α ∧
            good_dimindex α ∧
              arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
                wordSem.get_var a1 r = some (Loc l1 l2) ∧
                  wordSem.get_var a2 r = some (Word b) ∧
                    wordSem.get_var a3 r = some a ∧
                      wordSem.get_var a4 r = some (Word (n2w (2 * k))) ∧
                        wordSem.get_var a5 r = some ret_val ∧
                          wordSem.get_var a6 r = some x ∧ 2 * k < dimword α ∧ k < wordSem.state.clock r →
      evaluate (Call none (some FromList1_location) [a1, a2, a3, a4, a5, a6] none, r) =
        (some (Result (Loc l1 l2) [ret_val]),
          { r with
            locals := LN, locals_size := some 0, store := FUPDATE (wordSem.state.store r) (NextFree, Word b1),
            stack_max :=
              OPTION_MAP2 MAX (wordSem.state.stack_max r)
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack r))
                  (lookup FromList1_location (wordSem.state.stack_size r))),
            memory := m1, clock := wordSem.state.clock r - k - 1 }) := by
  rintro ⟨⟨md,hc⟩, h, hs, hg, hw, ha1, ha2, ha3, ha4, ha5, ha6, hk, ht⟩
  have hv : wordSem.get_vars [a1,a2,a3,a4,a5,a6] r =
      some (Aux.M19PartE.copyArgs l1 l2 k a b ret_val x) := by
    simp [wordSem.get_vars, ha1, ha2, ha3, ha4, ha5, ha6, Aux.M19PartE.copyArgs]
  rw [Aux.M19PartE.tailCall hv hc (by omega)]
  exact Aux.M19PartE.copySpec hc hw hs hg ht hk h

/- HOL4: good_dimindex (:α) ∧ 16 * tag < dimword (:α) ⇒ (n2w (16 * tag) <₊ 160w ⇔ tag < 10) ∧ (n2w (16 * tag) && 16w = 0w ⇔ tag MOD 2 = 0) -/
theorem from_list_tag_test {α : Type} [Nonempty α] (tag : Nat) :
    good_dimindex α ∧ (16 : Nat) * tag < dimword α →
      word_lo (n2w ((16 : Nat) * tag) : word α) (n2w 160) = (tag < 10) ∧
        ((word_and (n2w ((16 : Nat) * tag)) (n2w 16) : word α) = n2w 0) = (tag % (2 : Nat) = 0) := by
  rintro ⟨hd, ht⟩
  have h160 : 160 < 2 ^ dimindex α := by rcases hd with hd | hd <;> rw [hd] <;> decide
  unfold dimword at ht
  constructor
  · simp only [word_lo, w2n, n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt h160]
    apply propext
    omega
  · rw [← BitVec.toNat_inj, word_and, BitVec.toNat_and, n2w, n2w, n2w,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt (show 16 < 2 ^ dimindex α by omega), Nat.zero_mod]
    have h4 : (16 * tag).testBit 4 = decide (tag % 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      change decide (16 * tag / 16 % 2 = 1) = _
      rw [Nat.mul_div_cancel_left _ (by decide)]
    apply propext
    constructor
    · intro h
      have h' := congrArg (fun n : Nat => n.testBit 4) h
      simp [Nat.testBit_and, h4, show Nat.testBit 16 4 = true by decide] at h'
      omega
    · intro he
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : Nat.testBit 16 i = decide (4 = i) := Nat.testBit_two_pow (n := 4) (m := i)
      by_cases e : 4 = i
      · subst i
        simp [Nat.testBit_and, h4, he]
      · simp [Nat.testBit_and, hi, e]

/- HOL4: good_dimindex (:α) ∧ 16 * tag < dimword (:α) ∧ get_var 6 t = SOME (Word (n2w (16 * tag))) ⇒
  evaluate (If Lower 6 (Imm 160) body (If Test 6 (Imm 16) Skip body),t) = if is_exn_tag tag then (NONE,t) else evaluate (body,t) -/
theorem evaluate_from_list_tag {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (tag : Nat) (t : wordSem.state α γ ffi) (body : wordLang.prog) :
    good_dimindex α ∧ 16 * tag < dimword α ∧ wordSem.get_var 6 t = some (Word (n2w (16 * tag))) →
      evaluate (If Lower 6 (Imm (int_of_num 160)) body (If Test 6 (Imm (int_of_num 16)) Skip body), t) =
        if is_exn_tag tag then (none, t) else evaluate (body, t) := by
  rintro ⟨hd, ht, hg⟩
  obtain ⟨ha, hb⟩ := from_list_tag_test (α := α) tag ⟨hd, ht⟩
  have h160 : (i2w (int_of_num 160) : word α) = n2w 160 := by
    rw [i2w, if_neg (show ¬int_of_num 160 < 0 by decide), Aux.M19PartE.numNat]
  have h16 : (i2w (int_of_num 16) : word α) = n2w 16 := by
    rw [i2w, if_neg (show ¬int_of_num 16 < 0 by decide), Aux.M19PartE.numNat]
  unfold word_and at hb
  rw [evaluate]
  simp only [hg, wordSem.get_var_imm, h160, wordSem.word_cmp, ha]
  by_cases h : tag < 10
  · simp [h, is_exn_tag, Nat.not_le.mpr h]
  · rw [if_neg h, evaluate]
    simp only [hg, wordSem.get_var_imm, h16, wordSem.word_cmp, hb, is_exn_tag,
      Nat.le_of_not_gt h, true_and]
    split <;> first | rfl | rw [evaluate]

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ encode_header c (4 * tag) 0 ≠ NONE ∧
  get_vars [0; 1; 2] s.locals = SOME [v1; v2; Number (&(8 * tag))] ∧ t.clock = MustTerminate_limit (:α) − 1 ∧
  pop_env s = SOME s1 ∧ is_env (HD s.stack) ∧ s.locals_size = lookup FromList_location s.stack_frame_sizes ∧
  do_app (BlockOp (FromList tag)) [v1; v2] s1 = Rval (v,s2) ∧ option_le s.stack_max s2.stack_max ∧
  size_of_heap (cut_locals (fromList [(); (); ()]) s) ≤ size_of_heap_args [v1; v2] s1 ⇒
  ∃q r new_c.
    evaluate (FromList_code c,t) = (q,r) ∧
    if q = SOME NotEnoughSpace then
      r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧
      (c.gc_kind ≠ None ∧ no_thunks_in_refs s.refs ⇒
       case (v1,v2) of
         (Number n,v3) =>
           ¬small_num s.limits.arch_64_bit n ∨ ¬(Num n < dimword (:α) DIV 16) ∨ ¬(Num n < 2 ** c.len_size) ∨
           s1.limits.heap_limit < size_of_heap_args [v1; v2] s1 + Num n + 1
       | (Word64 v5,v3) => ARB
       | (Block v7 v8 v9,v3) => ARB
       | (CodePtr v13,v3) => ARB
       | (RefPtr v15 v16,v3) => ARB)
    else
      ∃rv.
        q = SOME (Result (Loc l1 l2) [rv]) ∧
        state_rel c r1 r2 (s2 with <|locals := LN; locals_size := SOME 0; clock := new_c; stack := s.stack|>) r
          (SOME [(v,rv)]) locs -/
theorem FromList_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (tag : Nat) (v1 : v) (v2 : v) (s1 : dataSem.state γ ffi) (v : dataSem.v) (s2 : dataSem.state γ ffi) (r1 : Nat) (r2 : Nat) :
    state_rel c l1 l2 s t none locs ∧
        ¬encode_header c (4 * tag) 0 = none ∧
          dataSem.get_vars [0, 1, 2] (dataSem.state.locals s) =
              some [v1, v2, dataSem.v.Number (int_of_num (8 * tag))] ∧
            wordSem.state.clock t = MustTerminate_limit α - 1 ∧
              pop_env s = some s1 ∧
                is_env (HD (dataSem.state.stack s)) ∧
                  dataSem.state.locals_size s = lookup FromList_location (dataSem.state.stack_frame_sizes s) ∧
                    do_app (BlockOp (FromList tag)) [v1, v2] s1 = Rval (v, s2) ∧
                      option_le (dataSem.state.stack_max s) (dataSem.state.stack_max s2) ∧
                        size_of_heap (cut_locals (fromList [(), (), ()]) s) ≤
                          size_of_heap_args [v1, v2] s1 →
      ∃ (q : Option (wordSem.result α)),
        ∃ (r : wordSem.state α γ ffi),
          ∃ (new_c : Nat),
            evaluate (FromList_code c, t) = (q, r) ∧
              if q = some NotEnoughSpace then
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None ∧ no_thunks_in_refs (dataSem.state.refs s) →
                      match (v1, v2) with
                      | (x, _) =>
                        match x with
                        | .Number n =>
                          ¬small_num (limits.arch_64_bit (dataSem.state.limits s)) n ∨
                            ¬Num n < dimword α / 16 ∨
                              ¬Num n < 2 ^ data_to_word.recordtype.config.seldef.len_size c ∨
                                limits.heap_limit (dataSem.state.limits s1) <
                                  size_of_heap_args [v1, v2] s1 + Num n + 1
                        | .Word64 _ => ARB
                        | .Block _ _ _ => ARB
                        | .CodePtr _ => ARB
                        | .RefPtr _ _ => ARB)
              else
                ∃ (rv : word_loc α),
                  q = some (Result (Loc l1 l2) [rv]) ∧
                    state_rel c r1 r2
                      { s2 with
                        locals := LN, locals_size := some 0, stack := dataSem.state.stack s,
                        clock := new_c }
                      r (some [(v, rv)]) locs := by
  rintro ⟨hs,he,hv,ht,hp,henv,_,ha,hb,hsize⟩
  obtain ⟨lv,ys,_,hvals,hl,_⟩ := Aux.M19PartE.fromResult ha
  obtain ⟨rfl,hrest⟩ := List.cons.inj hvals
  obtain ⟨rfl,_⟩ := List.cons.inj hrest
  obtain ⟨w,hw,hzero⟩ := state_rel_IMP_test_zero _ _ _ _ _ _ _ 0 _
    ⟨hs,(Aux.M19PartE.dataCons.mp hv).1⟩
  have hz : (w = n2w 0) = (ys = []) := by rw [hzero]; simp [LENGTH,int_of_num]
  have ho := Aux.M19PartE.fromRun (r1 := r1) (r2 := r2) hs hp henv ha hl he ht hv hb hsize hw hz
    (evaluate_from_list_tag tag t Aux.M19PartE.immBody)
  rcases ho with ⟨hq,hffi,hmax,hfail⟩ | ⟨u,k,hq,hrel⟩
  · refine ⟨_,_,0,rfl,?_⟩
    rw [if_pos hq]
    refine ⟨hffi,hmax,?_⟩
    simp only [Aux.M19PartE.numNat]
    exact hfail
  · refine ⟨_,_,k,rfl,?_⟩
    rw [if_neg (by rw [hq];simp)]
    exact ⟨u,hq,hrel⟩

/- HOL4: do_app (BlockOp (FromList tag)) vals s = Rval (v,s') ⇒
  s'.stack_max =
  OPTION_MAP2 MAX s.stack_max
    (OPTION_MAP2 $+ (stack_consumed s.stack_frame_sizes s.limits (BlockOp (FromList tag)) vals) (OPTION_MAP2 $+ (size_of_stack s.stack) s.locals_size)) -/
theorem do_app_FromList_stack_max {β α : Type} [Nonempty β] [Nonempty α] (tag : Nat) (vals : List v) (s : dataSem.state α β) (v : dataSem.v) (s' : dataSem.state α β) :
    do_app (BlockOp (FromList tag)) vals s = Rval (v, s') →
      dataSem.state.stack_max s' =
        OPTION_MAP2 MAX (dataSem.state.stack_max s)
          (OPTION_MAP2 HAdd.hAdd
            (stack_consumed (dataSem.state.stack_frame_sizes s) (dataSem.state.limits s) (BlockOp (FromList tag)) vals)
            (OPTION_MAP2 HAdd.hAdd (size_of_stack (dataSem.state.stack s)) (dataSem.state.locals_size s))) := by
  intro h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := Aux.M19PartE.fromResult h
  rfl

/- HOL4: v_to_list v2 = SOME ys ∧ do_app (BlockOp (FromList tag)) [Number (&LENGTH ys); v2] s = Rval (v,s') ⇒
  (s'.safe_for_space ⇔
   ((small_num s.limits.arch_64_bit (&LENGTH ys) ∧ LENGTH ys < 2 ** s.limits.length_limit ∧ LENGTH ys < arch_size s.limits DIV 16 ∧
     4 * tag < 2 ** (arch_size s.limits − (s.limits.length_limit + 2)) ∧ 4 * tag < 2 ** arch_size s.limits DIV 16) ∧ s.safe_for_space ∧
    no_thunks_in_refs s.refs ∧ size_of_heap_args [Number (&LENGTH ys); v2] s + (LENGTH ys + 1) ≤ s.limits.heap_limit) ∧
   the F
     (OPTION_MAP ($> s.limits.stack_limit)
        (OPTION_MAP2 $+ (OPTION_MAP2 MAX (lookup FromList_location s.stack_frame_sizes) (lookup FromList1_location s.stack_frame_sizes))
           (OPTION_MAP2 $+ (size_of_stack s.stack) s.locals_size)))) -/
theorem do_app_FromList_safe {ffi γ : Type} [Nonempty ffi] [Nonempty γ] (v2 : v) (ys : List v) (tag : Nat) (s : dataSem.state γ ffi) (v : dataSem.v) (s' : dataSem.state γ ffi) :
    v_to_list v2 = some ys ∧
        do_app (BlockOp (FromList tag)) [dataSem.v.Number (int_of_num (LENGTH ys)), v2] s = Rval (v, s') →
      dataSem.state.safe_for_space s' =
        (((small_num (limits.arch_64_bit (dataSem.state.limits s)) (int_of_num (LENGTH ys)) ∧
              LENGTH ys < 2 ^ limits.length_limit (dataSem.state.limits s) ∧
                LENGTH ys < arch_size (dataSem.state.limits s) / 16 ∧
                  4 * tag <
                      2 ^ (arch_size (dataSem.state.limits s) - (limits.length_limit (dataSem.state.limits s) + 2)) ∧
                    4 * tag < 2 ^ arch_size (dataSem.state.limits s) / 16) ∧
            dataSem.state.safe_for_space s ∧
              no_thunks_in_refs (dataSem.state.refs s) ∧
                size_of_heap_args [dataSem.v.Number (int_of_num (LENGTH ys)), v2] s + (LENGTH ys + 1) ≤
                  limits.heap_limit (dataSem.state.limits s)) ∧
          the False
            (OPTION_MAP (GT.gt (limits.stack_limit (dataSem.state.limits s)))
              (OPTION_MAP2 HAdd.hAdd
                (OPTION_MAP2 MAX (lookup FromList_location (dataSem.state.stack_frame_sizes s))
                  (lookup FromList1_location (dataSem.state.stack_frame_sizes s)))
                (OPTION_MAP2 HAdd.hAdd (size_of_stack (dataSem.state.stack s)) (dataSem.state.locals_size s))))) := by
  rintro ⟨hl, h⟩
  obtain ⟨lv, xs, _, he, hx, _, rfl⟩ := Aux.M19PartE.fromResult h
  simp only [List.cons.injEq] at he
  obtain ⟨_, rfl, _⟩ := he
  rw [hl] at hx
  cases hx
  have hsp : dataSem.space_consumed s (BlockOp (FromList tag))
      [dataSem.v.Number (int_of_num (LENGTH ys)), v2] = LENGTH ys + 1 := by
    change Num (int_of_num (LENGTH ys)) + 1 = _
    rw [Aux.M19PartE.numNat]
  have hstk : stack_consumed s.stack_frame_sizes s.limits (BlockOp (FromList tag))
      [dataSem.v.Number (int_of_num (LENGTH ys)), v2] =
        OPTION_MAP2 MAX (lookup FromList_location s.stack_frame_sizes)
          (lookup FromList1_location s.stack_frame_sizes) := rfl
  simp only [Aux.M19PartE.prepare, dataSem.do_stack, dataSem.do_lim_safe, dataSem.lim_safe, hl,
    if_true, hsp, hstk, Nat.sub_sub]
  exact propext ⟨fun h => h.2, fun h => ⟨fun _ => h.1.1.2.1, h⟩⟩

/- HOL4: v_to_list v2 = SOME ys ∧ do_app (BlockOp (FromList tag)) [Number (&LENGTH ys); v2] s = Rval (v,s') ⇒
  (∃ts'. v = Block ts' tag ys) ∧ s'.space = 0 ∧ s'.refs = s.refs ∧ s'.code = s.code ∧ s'.ffi = s.ffi ∧ s'.handler = s.handler ∧ s'.locals = s.locals ∧
  s'.stack = s.stack ∧ s'.limits = s.limits ∧ s'.stack_frame_sizes = s.stack_frame_sizes ∧ s'.locals_size = s.locals_size ∧ s'.global = s.global ∧
  s'.compile = s.compile ∧ s'.compile_oracle = s.compile_oracle ∧ s'.clock = s.clock ∧ s'.arch_width = s.arch_width ∧
  s'.tstamps = if ys = [] then s.tstamps else OPTION_MAP SUC s.tstamps -/
theorem do_app_FromList_eq {ffi γ : Type} [Nonempty ffi] [Nonempty γ] (v2 : v) (ys : List v) (tag : Nat) (s : dataSem.state γ ffi) (v : dataSem.v) (s' : dataSem.state γ ffi) :
    v_to_list v2 = some ys ∧
        do_app (BlockOp (FromList tag)) [dataSem.v.Number (int_of_num (LENGTH ys)), v2] s = Rval (v, s') →
      (∃ ts', v = dataSem.v.Block ts' tag ys) ∧
        dataSem.state.space s' = 0 ∧
          dataSem.state.refs s' = dataSem.state.refs s ∧
            dataSem.state.code s' = dataSem.state.code s ∧
              dataSem.state.ffi s' = dataSem.state.ffi s ∧
                dataSem.state.handler s' = dataSem.state.handler s ∧
                  dataSem.state.locals s' = dataSem.state.locals s ∧
                    dataSem.state.stack s' = dataSem.state.stack s ∧
                      dataSem.state.limits s' = dataSem.state.limits s ∧
                        dataSem.state.stack_frame_sizes s' = dataSem.state.stack_frame_sizes s ∧
                          dataSem.state.locals_size s' = dataSem.state.locals_size s ∧
                            dataSem.state.global s' = dataSem.state.global s ∧
                              dataSem.state.compile s' = dataSem.state.compile s ∧
                                dataSem.state.compile_oracle s' = dataSem.state.compile_oracle s ∧
                                  dataSem.state.clock s' = dataSem.state.clock s ∧
                                    dataSem.state.arch_width s' = dataSem.state.arch_width s ∧
                                      dataSem.state.tstamps s' =
                                        if ys = [] then dataSem.state.tstamps s
                                        else OPTION_MAP Nat.succ (dataSem.state.tstamps s) := by
  rintro ⟨hl, h⟩
  obtain ⟨lv, xs, ts, he, hx, rfl, rfl⟩ := Aux.M19PartE.fromResult h
  simp only [List.cons.injEq] at he
  obtain ⟨_, rfl, _⟩ := he
  rw [hl] at hx
  cases hx
  exact ⟨⟨ts, rfl⟩, by repeat first | constructor | rfl⟩

/- HOL4: (∃tag. op = BlockOp (FromList tag)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_FromList {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ tag, op = BlockOp (FromList tag)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨tag,rfl⟩ ⟨hs,hn,hc,hg,ht,ha⟩
  obtain ⟨ns,env,rfl,he,rfl⟩ := Aux.M19PartE.named (op := BlockOp (FromList tag))
    (by simp [dataLang.op_space_reset]) hn hc
  exact Aux.M19PartE.assignFrom hs he hg ht ha
    (fun s t q l locs n => state_rel_IMP_test_zero c q l s t none locs 0 (int_of_num n))
    (fun t => evaluate_from_list_tag tag t Aux.M19PartE.immBody) n l dest

/- HOL4: a < d DIV 4 ∧ b < d DIV 4 ∧ 2 * a MOD d = 2 * b MOD d ⇒ a = b -/
theorem tag_mod_eq (a : Nat) (d : Nat) (b : Nat) : a < d / 4 ∧ b < d / 4 ∧ 2 * a % d = 2 * b % d → a = b := by
  rintro ⟨ha, hb, h⟩
  rw [Nat.mod_eq_of_lt (LESS_DIV_4_IMP a d ha), Nat.mod_eq_of_lt (LESS_DIV_4_IMP b d hb)] at h
  omega

/- HOL4: (∃tag. op = BlockOp (TagEq tag)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_TagEq {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ tag, op = BlockOp (TagEq tag)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨n',rfl⟩ ⟨hs,hn,hc,hv,_,ha⟩
  obtain ⟨i,stamp,tag,xs,w,rfl,rfl,hs',hw,hm⟩ :=
    Aux.M19PartE.tagInputs (n := n') (l := none) hs hn hc hv ha
  obtain ⟨r,he,hr⟩ := Aux.M19PartE.tagCompare hs' hm hw n l n' dest names_opt
  exact ⟨none,r,he,by simp,fun _ => ⟨hr,rfl⟩⟩

/- HOL4: all_ones (c.len_bits + (c.tag_bits + 1)) 0 && get_addr c ptr (Word (ptr_bits c tag2 len2)) = ptr_bits c tag2 len2 ‖ 1w -/
theorem all_ones_get_addr {α : Type} [Nonempty α] (c : config) (ptr : Nat) (tag2 : Nat) (len2 : Nat) :
    (word_and
          (all_ones
            (data_to_word.recordtype.config.seldef.len_bits c +
              (data_to_word.recordtype.config.seldef.tag_bits c + (1 : Nat)))
            0)
          (get_addr c ptr (Word (ptr_bits c tag2 len2))) :
        word α) =
      word_or (ptr_bits c tag2 len2) (n2w 1) := by
  rw [get_addr, data_to_word_memoryProof.get_lowerbits_ptrbits, ptr_bits]
  apply Aux.M19PartE.addrMask
  change c.len_bits + (c.tag_bits + 1) ≤ 1 + c.pad_bits + c.len_bits + c.tag_bits + 1
  omega

/- HOL4: ∀b l n. b + l ≤ dimindex (:α) ∧ n < 2 ** b ⇒ n * 2 ** l < dimword (:α) -/
theorem MULT_TWO_EXP_LESS_dimword {α : Type} [Nonempty α] (b : Nat) (l : Nat) (n : Nat) :
    b + l ≤ dimindex α ∧ n < 2 ^ b → n * 2 ^ l < dimword α := by
  rintro ⟨h, hn⟩
  have hmul := Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos l)
  rw [← Nat.pow_add] at hmul
  exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) h)

/- HOL4: b + l ≤ dimindex (:α) ∧ n' < 2 ** b − 1 ⇒ (maxout_bits n b l = maxout_bits n' b l ⇔ n = n') -/
theorem maxout_bits_eq {α : Type} [Nonempty α] (b : Nat) (l : Nat) (n' : Nat) (n : Nat) :
    b + l ≤ dimindex α ∧ n' < (2 : Nat) ^ b - (1 : Nat) → ((maxout_bits n b l : word α) = maxout_bits n' b l) = (n = n') := by
  rintro ⟨hb, hn⟩
  have aux (a : Nat) : (maxout_bits a b l : word α).toNat = min a (2 ^ b - 1) * 2 ^ l := by
    have hp := Nat.two_pow_pos b
    have hm : min a (2 ^ b - 1) < 2 ^ b := by omega
    have ht := MULT_TWO_EXP_LESS_dimword (α := α) b l _ ⟨hb, hm⟩
    unfold dimword at ht
    unfold maxout_bits
    rw [Nat.add_comm l b, data_to_word_memoryProof.all_ones_n2w]
    have hu : (if a < 2 ^ b - 1 then word_lsl (n2w a : word α) l else
        word_lsl (n2w (2 ^ b - 1)) l) = word_lsl (n2w (min a (2 ^ b - 1))) l := by
      split
      · rw [Nat.min_eq_left (by omega)]
      · rw [Nat.min_eq_right (by omega)]
    rw [hu, word_lsl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, n2w, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show min a (2 ^ b - 1) < 2 ^ dimindex α from
        Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))), Nat.mod_eq_of_lt ht]
  apply propext
  constructor
  · intro he
    have ht := congrArg BitVec.toNat he
    rw [aux, aux] at ht
    have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos l) ht
    omega
  · rintro rfl
    rfl

/- HOL4: w1 && w2 = 0w ∧ v1 && v2 = 0w ∧ w1 && v2 = 0w ∧ v1 && w2 = 0w ⇒ (w1 ‖ w2 = v1 ‖ v2 ⇔ w1 = v1 ∧ w2 = v2) -/
theorem word_or_eq_word_or_split {α : Type} [Nonempty α] (w1 : word α) (w2 : word α) (v1 : word α) (v2 : word α) :
    word_and w1 w2 = n2w 0 ∧ word_and v1 v2 = n2w 0 ∧ word_and w1 v2 = n2w 0 ∧ word_and v1 w2 = n2w 0 →
      (word_or w1 w2 = word_or v1 v2) = (w1 = v1 ∧ w2 = v2) := by
  rintro ⟨a, b, c, d⟩
  apply propext
  constructor
  · intro h
    have aux (i : Nat) : w1.getLsbD i = v1.getLsbD i ∧ w2.getLsbD i = v2.getLsbD i := by
      have atBit := fun {x y : word α} (e : x = y) => congrArg (fun w => w.getLsbD i) e
      have ha := atBit a
      have hb := atBit b
      have hc := atBit c
      have hd := atBit d
      have he := atBit h
      simp [word_and, word_or, n2w] at ha hb hc hd he
      grind
    exact ⟨BitVec.eq_of_getLsbD_eq (fun i _ => (aux i).1),
      BitVec.eq_of_getLsbD_eq (fun i _ => (aux i).2)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/- HOL4: tag < 2 ** c.tag_bits − 1 ∧ len < 2 ** c.len_bits − 1 ∧ c.len_bits + c.tag_bits < dimindex (:α) ⇒
  (ptr_bits c tag2 len2 ‖ 1w = ptr_bits c tag len ‖ 1w ⇔ tag2 = tag ∧ len2 = len) -/
theorem ptr_bits_eq_ptr_bits {α : Type} [Nonempty α] (tag : Nat) (c : config) (len : Nat) (tag2 : Nat) (len2 : Nat) :
    tag < (2 : Nat) ^ data_to_word.recordtype.config.seldef.tag_bits c - (1 : Nat) ∧
        len < (2 : Nat) ^ data_to_word.recordtype.config.seldef.len_bits c - (1 : Nat) ∧
          data_to_word.recordtype.config.seldef.len_bits c + data_to_word.recordtype.config.seldef.tag_bits c <
            dimindex α →
      ((word_or (ptr_bits c tag2 len2) (n2w 1) : word α) = word_or (ptr_bits c tag len) (n2w 1)) =
        (tag2 = tag ∧ len2 = len) := by
  rintro ⟨ht, hl, hd⟩
  rw [data_to_word_memoryProof.ptr_bits_or_1_add_1, data_to_word_memoryProof.ptr_bits_or_1_add_1]
  simp only [word_add, BitVec.add_left_inj, ptr_bits]
  rw [word_or_eq_word_or_split _ _ _ _ ⟨Aux.M19PartE.separate _ _ _ _, Aux.M19PartE.separate _ _ _ _,
    Aux.M19PartE.separate _ _ _ _, Aux.M19PartE.separate _ _ _ _⟩,
    maxout_bits_eq _ _ _ _ ⟨by omega, ht⟩, maxout_bits_eq _ _ _ _ ⟨by omega, hl⟩]

/- HOL4: maxout_bits 0 b e = 0w -/
theorem maxout_bits_0 {α : Type} [Nonempty α] (b : Nat) (e : Nat) : (maxout_bits 0 b e : word α) = n2w 0 := by
  cases b with
  | zero => simp [maxout_bits, all_ones]
  | succ b =>
    have h : 0 < 2 ^ (b + 1) - 1 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos b; omega
    simp [maxout_bits, h, word_lsl, n2w]

/- HOL4: len < 2 ** c.len_bits − 1 ∧ c.len_bits < dimindex (:α) ⇒ (ptr_bits c 0 len2 ‖ 1w = ptr_bits c 0 len ‖ 1w ⇔ len2 = len) -/
theorem ptr_bits_eq_ptr_bits_len_only {α : Type} [Nonempty α] (len : Nat) (c : config) (len2 : Nat) :
    len < (2 : Nat) ^ data_to_word.recordtype.config.seldef.len_bits c - (1 : Nat) ∧
        data_to_word.recordtype.config.seldef.len_bits c < dimindex α →
      ((word_or (ptr_bits c 0 len2) (n2w 1) : word α) = word_or (ptr_bits c 0 len) (n2w 1)) = (len2 = len) := by
  rintro ⟨hl, hd⟩
  rw [data_to_word_memoryProof.ptr_bits_or_1_add_1, data_to_word_memoryProof.ptr_bits_or_1_add_1]
  simp only [word_add, BitVec.add_left_inj, ptr_bits, maxout_bits_0, word_or]
  have hu (w : word α) : n2w 0 ||| w = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [n2w]
  rw [hu, hu]
  exact maxout_bits_eq (α := α) (data_to_word.recordtype.config.seldef.len_bits c) 1 len len2 ⟨by omega, hl⟩

/- HOL4: encode_header c tag len = SOME h ∧ c.len_size < arch_width_bits c.arch_width ⇒ n2w h ≠ 0w -/
theorem encode_header_IMP_WORD_NEQ_0 {α : Type} [Nonempty α] (c : config) (tag : Nat) (len : Nat) (h : Nat) :
    encode_header c tag len = some h ∧
        data_to_word.recordtype.config.seldef.len_size c <
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) →
      ¬(n2w h : word α) = n2w 0 := by
  intro hs he
  have hbit := encode_header_IMP_BIT0 (α := α) c tag len h hs
  have hd : 0 < dimindex α := by unfold dimindex; split <;> omega
  rw [he] at hbit
  simp [fcp_index, hd, n2w] at hbit

/- HOL4: (∃tag len. op = BlockOp (TagLenEq tag len)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_TagLenEq {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ tag len, op = BlockOp (TagLenEq tag len)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨n',len,rfl⟩ ⟨hs,hn,hc,hv,_,ha⟩
  obtain ⟨i,stamp,tag,xs,w,rfl,rfl,hs',hw,hm⟩ :=
    Aux.M19PartE.tagInputs (n := n') (l := some len) hs hn hc hv ha
  obtain ⟨r,he,hr⟩ := Aux.M19PartE.tagLenCompare hs' hm hw n l n' len dest names_opt
    (fun p => all_ones_get_addr c p tag (LENGTH xs))
    (ptr_bits_eq_ptr_bits n' c len tag (LENGTH xs))
    (fun h => encode_header_IMP_WORD_NEQ_0 c (4*n') len h)
  exact ⟨none,r,he,by simp,fun _ => ⟨hr,rfl⟩⟩

/- HOL4: k ≠ 0 ⇒ all_ones k 0 && 1w = 1w -/
theorem all_ones_and_1 {α : Type} [Nonempty α] (k : Nat) :
    ¬k = 0 → (word_and (all_ones k 0) (n2w 1) : word α) = n2w 1 := by
  intro hk
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := data_to_word_memoryProof.all_ones_bit i k 0 hi
  simp only [fcp_index, if_pos hi, Nat.zero_le, true_and] at h
  by_cases hz : i = 0
  · subst i
    simp [word_and, (Iff.of_eq h).mpr (by omega)]
  · simp [word_and, n2w, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (show 1 < 2 ^ i by exact Nat.one_lt_two_pow hz)]

/- HOL4: all_ones (c.len_bits + 1) 0 && ptr_bits c tag len = ptr_bits c 0 len -/
theorem all_ones_and_ptr_bits_tag_0 {α : Type} [Nonempty α] (c : config) (tag : Nat) (len : Nat) :
    (word_and (all_ones (data_to_word.recordtype.config.seldef.len_bits c + (1 : Nat)) 0) (ptr_bits c tag len) : word α) =
      ptr_bits c 0 len := by
  unfold ptr_bits
  rw [maxout_bits_0]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm := data_to_word_memoryProof.all_ones_bit i (c.len_bits + 1) 0 hi
  have ht := @data_to_word_memoryProof.maxout_bits_bit α _ tag c.tag_bits (1+c.len_bits) i
  have hl := @data_to_word_memoryProof.maxout_bits_bit α _ len c.len_bits 1 i
  simp only [fcp_index, if_pos hi, and_true] at hm ht hl
  apply Bool.eq_iff_iff.mpr
  simp only [word_and, word_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
    Bool.and_eq_true, Bool.or_eq_true, hm, n2w, BitVec.getLsbD_ofNat, Nat.testBit_zero,
    Bool.and_false, Bool.false_eq_true]
  constructor
  · rintro ⟨⟨_, hi'⟩, ha | hb⟩
    · have := ht ⟨ha, hi⟩
      omega
    · exact Or.inr hb
  · rintro (⟨_, hz⟩ | hb)
    · simp at hz
    · have := hl ⟨hb, hi⟩
      exact ⟨⟨by omega, by omega⟩, Or.inr hb⟩

/- HOL4: memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((Block stamp tag fields_value,v)::vars) ∧ get_var (adjust_var arg_var) t = SOME v ∧
  good_dimindex (:α) ∧ shift_length c < dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ len < dimword (:α) ⇒
  evaluate
    (list_Seq
       [Assign 1 FALSE_CONST;
        If Test (adjust_var arg_var) (Imm 1) Skip (Assign 1 (ShiftN Lsr (Load (real_addr c (adjust_var arg_var))) (arch_width_bits c.arch_width − c.len_size)));
        If Equal 1 (Imm (&len)) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],t) =
  (NONE,t with locals := insert (adjust_var dest) (Word (if LENGTH fields_value = len then 2w else 0w)) (insert 1 (Word (n2w (LENGTH fields_value))) t.locals)) -/
theorem evaluate_block_length_test {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (t : wordSem.state α γ ffi) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (stamp : Nat) (tag : Nat) (fields_value : List v) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (arg_var : Nat) (len : Nat) (dest : Nat) :
    memory_rel c (wordSem.state.be t) ts refs sp (wordSem.state.store t) (wordSem.state.memory t)
          (wordSem.state.mdomain t) ((dataSem.v.Block stamp tag fields_value, v) :: vars) ∧
        wordSem.get_var (adjust_var arg_var) t = some v ∧
          good_dimindex α ∧
            shift_length c < dimindex α ∧
              arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧ len < dimword α →
      evaluate
          (list_Seq
              [Assign 1 (Const (int_of_num 0)),
                If Test (adjust_var arg_var) (Imm (int_of_num 1)) Skip
                  (Assign 1
                    (Shift Lsr (Load (real_addr c (adjust_var arg_var)))
                      (Const
                        (int_of_num
                          (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) -
                            data_to_word.recordtype.config.seldef.len_size c))))),
                If asm.Equal 1 (Imm (int_of_num len)) (Assign (adjust_var dest) (Const (int_of_num 2)))
                  (Assign (adjust_var dest) (Const (int_of_num 0)))],
            t) =
        (none,
          { t with
            locals :=
              sptree.insert (adjust_var dest) (Word (if LENGTH fields_value = len then n2w 2 else n2w 0))
                (sptree.insert 1 (Word (n2w (LENGTH fields_value))) (wordSem.state.locals t)) }) := by
  rintro ⟨hm,hg,hd,hs,hw,hl⟩
  obtain ⟨hn,he⟩ := Aux.M19PartF.loadLenTemp hm hg hd hs hw
  change evaluate (.Seq (.Assign 1 (.Const (int_of_num 0))) (.Seq
    (.If .Test (adjust_var arg_var) (.Imm 1) .Skip (.Assign 1 (Aux.M19PartF.lenExpr c arg_var)))
    (.If .Equal 1 (.Imm (int_of_num len)) (.Assign (adjust_var dest) (.Const (int_of_num 2)))
      (.Assign (adjust_var dest) (.Const (int_of_num 0))))),t) = _
  rw [Aux.M19PartF.seqStep (Aux.M19PartF.constStep 1 0 t), Aux.M19PartF.seqStep he]
  exact Aux.M19PartF.cmpLen hn hl (t := wordSem.set_var 1 (Word (n2w (LENGTH fields_value))) t)
    (by simp [wordProps.get_var_set_var])

/- HOL4: (∃len. op = BlockOp (LenEq len)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_LenEq {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ len, op = BlockOp (LenEq len)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨len,rfl⟩ ⟨hr,hn,hc,hg,_,ha⟩
  obtain ⟨rfl,rfl⟩ := Aux.M19PartF.noCut (by simp [dataLang.op_space_reset]) hn hc
  have hp := Aux.M19PartF.prepRel (BlockOp (LenEq len)) vals hr
  obtain ⟨stamp,tag,xs,rfl,rfl,rfl⟩ := Aux.M19PartF.lenEqApp ha
  obtain ⟨i,is,rfl,hi,ht⟩ := Aux.M19PartF.getCons hg
  have := Aux.M19PartF.getNil ht
  subst is
  obtain ⟨u,vs,hu,hm⟩ := Aux.M19PartF.readVal hr hi
  obtain ⟨hd,hs,hw,_⟩ := Aux.M19PartF.envFacts hr
  obtain ⟨hl,w,rfl,hb⟩ := Aux.M19PartF.blockLen hm hu hd hs hw
  have hn : LENGTH xs < dimword α :=
    Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  let out := Word (Aux.M19PartF.boolW (LENGTH xs = len) : word α)
  let finish := fun (t' : wordSem.state α γ ffi) => wordSem.set_var (adjust_var dest) out t'
  let run := fun (p : wordLang.prog) => ∃ z : word α, evaluate (p,t) =
    (none,finish (wordSem.set_var 1 (Word z) t))
  have slow := fun (h : len < dimword α) =>
    evaluate_block_length_test c t _ _ _ stamp tag xs (Word w) vs i len dest ⟨hm,hu,hd,hs,hw,h⟩
  change ∃ q r, evaluate ((data_to_word.assign_LenEq c n l dest none len i).1,t) = (q,r) ∧ _
  unfold data_to_word.assign_LenEq
  by_cases big : len < 2 ^ arch_width_bits c.arch_width
  · have small : len < dimword α := by rw [hw] at big; exact big
    suffices hr' : run (data_to_word.assign_LenEq c n l dest none len i).1 by
      obtain ⟨z,hz⟩ := hr'
      refine ⟨_,_,hz,by simp,fun _ => ⟨Aux.M19PartF.storeBool dest _ ?_,rfl⟩⟩
      unfold wordSem.set_var
      rw [data_to_word_gcProof.state_rel_insert_1]
      exact hp
    unfold data_to_word.assign_LenEq
    have ho : out = Word (if LENGTH xs = len then n2w 2 else n2w 0) := by
      unfold out Aux.M19PartF.boolW; split <;> rfl
    split
    · next he =>
        subst len
        refine ⟨n2w (LENGTH xs),?_⟩
        unfold finish
        rw [ho]
        exact slow small
    split
    · next he =>
      have hbits : c.len_bits < dimindex α := by unfold shift_length at hs; omega
      apply Aux.M19PartF.maskEval (c := c) (adjust_var dest) len hu (c.len_bits+1) (LENGTH xs = len)
      by_cases hem : xs = [] ∧ ¬is_exn_tag tag
      · obtain ⟨u',hu',ht⟩ := data_to_word_memoryProof.memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hd⟩
        cases hu'
        rw [if_pos hem] at ht
        have hne := Aux.M19PartF.maskEven (w := w) (fun h => ht.2.1 h.2)
          (all_ones (c.len_bits+1) 0) (ptr_bits c 0 len)
        simp [hne,hem.1,LENGTH]
        omega
      · obtain ⟨ptr,rfl⟩ := Aux.M19PartF.ptrShape (t := t) hm hem
        rw [Aux.M19PartF.maskPtr _ _ (by omega) _ _ _ (all_ones_get_addr c ptr tag (LENGTH xs))
          (all_ones_and_ptr_bits_tag_0 c tag (LENGTH xs)) (all_ones_and_1 _ (by omega))]
        exact ptr_bits_eq_ptr_bits_len_only len c (LENGTH xs) ⟨he,hbits⟩
    · refine ⟨n2w (LENGTH xs),?_⟩
      unfold finish
      rw [ho]
      exact slow small
  · have hbig : dimword α ≤ len := by rw [hw] at big; exact Nat.le_of_not_lt big
    have hne : LENGTH xs ≠ len := by omega
    have hbit : c.len_bits < dimindex α := by unfold shift_length at hs; omega
    have hge := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt hbit)
    unfold dimword at hbig hn
    rw [if_neg (by omega),if_neg (by change ¬len < 2 ^ c.len_bits - 1; omega),if_neg (show ¬len < 2 ^ arch_width_bits c.arch_width from big)]
    refine ⟨_,_,Aux.M19PartF.constStep (adjust_var dest) 0 t,by simp,fun _ => ⟨?_,rfl⟩⟩
    simpa only [Aux.M19PartF.boolW, if_neg hne] using
      Aux.M19PartF.storeBool dest (LENGTH xs = len) hp

/- HOL4: op = BlockOp LengthBlock ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_LengthBlock {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = BlockOp LengthBlock →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro rfl ⟨hr,hn,hc,hg,_,ha⟩
  obtain ⟨rfl,rfl⟩ := Aux.M19PartF.noCut (by simp [dataLang.op_space_reset]) hn hc
  have hp := Aux.M19PartF.prepRel (BlockOp LengthBlock) vals hr
  obtain ⟨stamp,tag,xs,rfl,rfl,rfl⟩ := Aux.M19PartF.lengthApp ha
  obtain ⟨i,is,rfl,hi,ht⟩ := Aux.M19PartF.getCons hg
  have := Aux.M19PartF.getNil ht
  subst is
  have hl := (Aux.M19PartF.lenData hr hi).1
  have he := Aux.M19PartF.evalLength hr hi (adjust_var dest)
  exact ⟨_,_,he,by simp,fun _ => ⟨Aux.M19PartF.storeLength dest _ hp hl,rfl⟩⟩

/- HOL4: assign c secn l dest (BlockOp BoundsCheckBlock) args names =
  case args of
    [] => (Skip,l)
  | [v1] => (Skip,l)
  | [v1; v2] =>
    (list_Seq
       [If Test (adjust_var v1) (Imm 1) (Assign 1 FALSE_CONST)
          (Assign 1 (let addr = real_addr c (adjust_var v1); header = Load addr; k = arch_width_bits c.arch_width − c.len_size in ShiftN Lsr header k));
        Assign 3 (ShiftVar (arch_width_bits c.arch_width) Ror (adjust_var v2) 1);
        If Lower 3 (Reg 1) (Assign (adjust_var dest) TRUE_CONST) (Assign (adjust_var dest) FALSE_CONST)],l)
  | v1::v2::v12::v13 => (Skip,l) -/
theorem assign_BoundsCheckBlock_expand (c : config) (secn : Nat) (l : Nat) (dest : Nat) (args : List Nat) (names : Option (spt Unit)) :
    assign c secn l dest (BlockOp BoundsCheckBlock) args names =
      match args with
      | [] => (Skip, l)
      | v1 :: v5 =>
        match v5 with
        | [] => (Skip, l)
        | v2 :: v9 =>
          match v9 with
          | [] =>
            (list_Seq
                [If Test (adjust_var v1) (Imm (int_of_num 1)) (Assign 1 (Const (int_of_num 0)))
                    (Assign 1
                      (let addr := real_addr c (adjust_var v1);
                      let header := Load addr;
                      let k :=
                        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) -
                          data_to_word.recordtype.config.seldef.len_size c;
                      Shift Lsr header (Const (int_of_num k)))),
                  Assign 3
                    (ShiftVar (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c)) Ror (adjust_var v2)
                      1),
                  If Lower 3 (Reg 1) (Assign (adjust_var dest) (Const (int_of_num 2)))
                    (Assign (adjust_var dest) (Const (int_of_num 0)))],
              l)
          | _ :: _ => (Skip, l) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩ <;> rfl

/- HOL4: op = BlockOp BoundsCheckBlock ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_BoundsCheckBlock {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = BlockOp BoundsCheckBlock →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro rfl ⟨hr,hn,hc,hg,_,ha⟩
  obtain ⟨rfl,rfl⟩ := Aux.M19PartF.noCut (by simp [dataLang.op_space_reset]) hn hc
  have hp := Aux.M19PartF.prepRel (BlockOp BoundsCheckBlock) vals hr
  obtain ⟨stamp,tag,xs,z,rfl,rfl,rfl⟩ := Aux.M19PartF.boundsApp ha
  obtain ⟨i,is,rfl,hi,ht⟩ := Aux.M19PartF.getCons hg
  obtain ⟨j,js,rfl,hj,ht'⟩ := Aux.M19PartF.getCons ht
  have := Aux.M19PartF.getNil ht'
  subst js
  obtain ⟨w,he⟩ := Aux.M19PartF.evalBound hr hi hj n l dest
  refine ⟨_,_,he,by simp,fun _ => ⟨Aux.M19PartF.storeBool dest _ ?_,rfl⟩⟩
  unfold wordSem.set_var
  rw [data_to_word_gcProof.state_rel_insert_3, data_to_word_gcProof.state_rel_insert_1]
  exact hp

/- HOL4: op = BlockOp BoolNot ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_BoolNot {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = BlockOp BoolNot →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro rfl ⟨hr,hn,hc,hg,_,ha⟩
  obtain ⟨rfl,rfl⟩ := Aux.M19PartF.noCut (by simp [dataLang.op_space_reset]) hn hc
  have hp := Aux.M19PartF.prepRel (BlockOp BoolNot) vals hr
  obtain ⟨u,b,rfl,hb,rfl,rfl⟩ := Aux.M19PartF.boolNotApp ha
  obtain ⟨i,is,rfl,hi,ht⟩ := Aux.M19PartF.getCons hg
  have := Aux.M19PartF.getNil ht
  subst is
  have he := Aux.M19PartF.evalNot (d := adjust_var dest) (Aux.M19PartF.readBool hr hi hb)
  exact ⟨_,_,he,by simp,fun _ => ⟨Aux.M19PartF.storeBool dest _ hp,rfl⟩⟩

/- HOL4: (∃test. op = BlockOp (BoolTest test)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_BoolTest {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ test, op = BlockOp (BoolTest test)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨test,rfl⟩ ⟨hr,hn,hc,hg,_,ha⟩
  obtain ⟨rfl,rfl⟩ := Aux.M19PartF.noCut (by simp [dataLang.op_space_reset]) hn hc
  have hp := Aux.M19PartF.prepRel (BlockOp (BoolTest test)) vals hr
  obtain ⟨u,z,b,d,rfl,hb,hd,rfl,rfl⟩ := Aux.M19PartF.boolTestApp ha
  obtain ⟨i,is,rfl,hi,ht⟩ := Aux.M19PartF.getCons hg
  obtain ⟨j,js,rfl,hj,ht'⟩ := Aux.M19PartF.getCons ht
  have := Aux.M19PartF.getNil ht'
  subst js
  have he := Aux.M19PartF.evalEq (d := adjust_var dest) (Aux.M19PartF.readBool hr hi hb)
    (Aux.M19PartF.readBool hr hj hd)
  rw [Aux.M19PartF.boolInj (Aux.M19PartF.envFacts hr).1] at he
  exact ⟨_,_,he,by simp,fun _ => ⟨Aux.M19PartF.storeBool dest _ hp,rfl⟩⟩

/- HOL4: op = BlockOp PtrEqual ⇒
  state_rel c l1 l2 s t NONE locs ∧ ptr_eq_link c s t ∧ (op_requires_names op ⇎ names_opt = NONE) ∧
  cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧
  do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE ∧ ptr_eq_link c s2 r) -/
theorem assign_PtrEqual {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = BlockOp PtrEqual →
      state_rel c l1 l2 s t none locs ∧
          ptr_eq_link c s t ∧
            ¬op_requires_names op = (names_opt = none) ∧
              cut_state_opt names_opt s = some x ∧
                dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                  wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace →
                state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none ∧ ptr_eq_link c s2 r) := by
  rintro rfl ⟨hr,hlink,hn,hc,hg,_,ha⟩
  obtain ⟨rfl,rfl⟩ := Aux.M19PartF.noCut (by simp [dataLang.op_space_reset]) hn hc
  have hp := Aux.M19PartF.prepRel (BlockOp PtrEqual) vals hr
  obtain ⟨u,z,m,rfl,hcmp,rfl,rfl⟩ := Aux.M19PartF.ptrApp ha
  obtain ⟨i,is,rfl,hi,ht⟩ := Aux.M19PartF.getCons hg
  obtain ⟨j,js,rfl,hj,ht'⟩ := Aux.M19PartF.getCons ht
  have := Aux.M19PartF.getNil ht'
  subst js
  have he := Aux.M19PartF.ptrEval hr hlink hi hj hcmp dest
  exact ⟨_,_,he,by simp,fun _ =>
    ⟨Aux.M19PartF.storeBool dest _ (Aux.M19PartF.oracleRel hp _), rfl, hlink.1, rfl⟩⟩

/- HOL4: ∀offset c t xs dm m b a.
    word_mem_eq (a + i2w offset) (MAP i2w xs) dm m = SOME b ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ get_var 3 t = SOME (Word a) ∧ dm = t.mdomain ∧
    m = t.memory ⇒
    ∃x. evaluate (MemEqList c offset xs,t) = (NONE,t with locals := ((if b then insert 1 (Word 2w) else I) ∘ if xs ≠ [] then insert 5 x else I) t.locals) -/
theorem MemEqList_thm {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (offset : Int) (c : config) (t : wordSem.state α γ ffi) (xs : List Int) (dm : word α → Prop) (m : word α → word_loc α) (b : Prop) (a : word α) :
    word_mem_eq (word_add a (i2w offset)) (MAP i2w xs) dm m = some b ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          wordSem.get_var 3 t = some (Word a) ∧ dm = wordSem.state.mdomain t ∧ m = wordSem.state.memory t →
      ∃ x,
        evaluate (MemEqList c offset xs, t) =
          (none,
            { t with
              locals :=
                ((if b then sptree.insert 1 (Word (n2w 2)) else I) ∘ if ¬xs = [] then sptree.insert 5 x else I)
                  (wordSem.state.locals t) }) := by
  rintro ⟨hm, hw, hg, rfl, rfl⟩
  exact Aux.M19PartF.memEq c xs offset b hm hw hg

/- HOL4: ∀c t xs b a.
    word_mem_eq a (MAP i2w xs) t.mdomain t.memory = SOME b ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
    get_var 3 t = SOME (Word a) ⇒
    ∃x. evaluate (MemEqList c 0 xs,t) =
        (NONE,t with locals := (if b then insert 1 (Word 2w) else I) ((if xs ≠ [] then insert 5 x else I) t.locals)) -/
theorem MemEqList_thm_2 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (t : wordSem.state α γ ffi) (xs : List Int) (b : Prop) (a : word α) :
    word_mem_eq a (MAP i2w xs) (wordSem.state.mdomain t) (wordSem.state.memory t) = some b ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          wordSem.get_var 3 t = some (Word a) →
      ∃ x,
        evaluate (MemEqList c (int_of_num 0) xs, t) =
          (none,
            { t with
              locals :=
                (if b then sptree.insert 1 (Word (n2w 2)) else I)
                  ((if ¬xs = [] then sptree.insert 5 x else I) (wordSem.state.locals t)) }) := by
  rintro ⟨hm, hw, hg⟩
  apply MemEqList_thm (int_of_num 0) c t xs t.mdomain t.memory b a
  exact ⟨by rw [Aux.M19PartF.natWord]; simpa [n2w, word_add] using hm, hw, hg, rfl, rfl⟩

/- HOL4: ∀n. dimindex (:α) = dimindex (:β) ⇒ MAP w2w (n2mw n) = n2mw n -/
theorem n2mw_same_width {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) :
    dimindex α = dimindex β → (MAP (w2w : word β → word α) (n2mw n) : List (word α)) = n2mw n := by
  intro h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [n2mw.eq_def, n2mw.eq_def (α := α)]
    split
    · rfl
    have hd : dimword α = dimword β := by rw [dimword, dimword, h]
    have hdim : 1 < dimword β := by
      simp [dimword, dimindex]
      split <;> omega
    simp only [MAP, List.map_cons, hd, ih _ (Nat.div_lt_self (by omega) hdim)]
    simp [w2w, n2w, w2n, dimword, h]

/- HOL4: dimindex (:α) = dimindex (:β) ⇒ w2i (w2w w) = w2i w -/
theorem w2i_w2w_same_width {β α : Type} [Nonempty β] [Nonempty α] (w : word β) :
    dimindex α = dimindex β → w2i (w2w w : word α) = w2i w := by
  intro h
  unfold w2i word_msb fcp_index w2w w2n n2w word
  have hp : dimindex β - 1 < dimindex β := by unfold dimindex; split <;> omega
  simp [h, hp]

/- HOL4: dimindex (:α) = dimindex (:β) ⇒ MAP w2i (n2mw n) = MAP w2i (n2mw n) -/
theorem n2mw_w2i_same_width {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) :
    dimindex α = dimindex β → (MAP (w2i : word α → Int) (n2mw n) : List Int) = MAP (w2i : word β → Int) (n2mw n) := by
  intro h
  rw [← n2mw_same_width n h]
  simp [MAP, List.map_map, Function.comp_def, w2i_w2w_same_width _ h]

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ⇒
  (if c.arch_width = Arch32 then (let (sign,ws) = i2mw i in (sign,MAP w2i ws)) else (let (sign,ws) = i2mw i in (sign,MAP w2i ws))) =
  (FST (i2mw i),MAP w2i (SND (i2mw i))) -/
theorem compiler_i2mw_words {α : Type} [Nonempty α] (c : config) (i : Int) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      (if data_to_word.recordtype.config.seldef.arch_width c = Arch32 then
            let (sign, ws) := (i2mw i : Prop × List (word (Fin 32)));
            (sign, MAP w2i ws)
          else
            let (sign, ws) := (i2mw i : Prop × List (word (Fin 64)));
            (sign, MAP w2i ws) :
          Prop × List Int) =
        (Prod.fst (i2mw i : Prop × List (word α)), MAP (w2i : word α → Int) (Prod.snd (i2mw i : Prop × List (word α)))) := by
  intro h
  cases he : data_to_word.recordtype.config.seldef.arch_width c <;>
    rw [he] at h <;> simp [i2mw] <;> apply n2mw_w2i_same_width
  · exact Aux.dimindex_32.trans h
  · exact Aux.dimindex_64.trans h

/- HOL4: i2mw i = (sign,ws) ∧ arch_width_bits c.arch_width = dimindex (:α) ⇒
  (if c.arch_width = Arch32 then (let (sign,ws) = i2mw i in (sign,MAP w2i ws)) else (let (sign,ws) = i2mw i in (sign,MAP w2i ws))) = (sign,MAP w2i ws) -/
theorem compiler_i2mw_words_thm {α : Type} [Nonempty α] (i : Int) (sign : Prop) (ws : List (word α)) (c : config) :
    i2mw i = (sign, ws) ∧ arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      (if data_to_word.recordtype.config.seldef.arch_width c = Arch32 then
            let (sign, ws) := (i2mw i : Prop × List (word (Fin 32)));
            (sign, MAP w2i ws)
          else
            let (sign, ws) := (i2mw i : Prop × List (word (Fin 64)));
            (sign, MAP w2i ws) :
          Prop × List Int) =
        (sign, MAP w2i ws) := by
  rintro ⟨hi, hw⟩
  rw [compiler_i2mw_words c i hw, hi]

/- HOL4: (∃p. op = BlockOp (EqualConst p)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_EqualConst {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ p, op = BlockOp (EqualConst p)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨p,rfl⟩ ⟨hr,hn,hc,hg,_,ha⟩
  obtain ⟨rfl,rfl⟩ := Aux.M19PartF.noCut (by simp [dataLang.op_space_reset]) hn hc
  obtain ⟨r,he,hs⟩ := Aux.M19PartF.constGoal hr hg ha n l dest
    (fun j β _ h => (n2mw_w2i_same_width j h).symm)
  exact ⟨none,r,he,by simp,fun _ => ⟨hs,rfl⟩⟩

/- HOL4: OPTION_MAP ($* (SUC n)) m = OPTION_MAP2 $+ m (OPTION_MAP ($* n) m) -/
theorem option_map_mult_suc (n : Nat) (m : Option Nat) :
    OPTION_MAP (HMul.hMul (Nat.succ n)) m = OPTION_MAP2 HAdd.hAdd m (OPTION_MAP (HMul.hMul n) m) := by
  cases m <;> simp [OPTION_MAP, OPTION_MAP2, Nat.succ_mul, Nat.add_comm]

/- HOL4: l ≠ 0 ⇒
  eq_code_stack_max l tsz =
  OPTION_MAP2 $+
    (OPTION_MAP2 MAX (lookup Equal_location tsz)
       (OPTION_MAP2 MAX (lookup Equal1_location tsz)
          (OPTION_MAP2 MAX (lookup Compare_location tsz) (lookup Compare1_location tsz))))
    (eq_code_stack_max (l − 1) tsz) -/
theorem eq_code_stack_max_sub1 (l : Nat) (tsz : spt Nat) :
    ¬l = 0 →
      eq_code_stack_max l tsz =
        OPTION_MAP2 HAdd.hAdd
          (OPTION_MAP2 MAX (lookup Equal_location tsz)
            (OPTION_MAP2 MAX (lookup Equal1_location tsz)
              (OPTION_MAP2 MAX (lookup Compare_location tsz) (lookup Compare1_location tsz))))
          (eq_code_stack_max (l - 1) tsz) := by
  intro h
  cases l with
  | zero => contradiction
  | succ l => exact option_map_mult_suc l _

/- HOL4: a ≤ b ⇒ option_le (eq_code_stack_max a tsz) (eq_code_stack_max b tsz) -/
theorem eq_code_stack_max_le_mono (a : Nat) (b : Nat) (tsz : spt Nat) :
    a ≤ b → option_le (eq_code_stack_max a tsz) (eq_code_stack_max b tsz) := by
  intro h
  unfold eq_code_stack_max
  generalize OPTION_MAP2 MAX _ _ = z
  cases z with
  | none => trivial
  | some n => exact Nat.mul_le_mul_right n h

/- HOL4: word_num_cmp c t.store t.mdomain t.memory left_word right_word = SOME answer ∧ (word_bit 0 left_word ⇔ ¬word_bit 0 right_word) ∧
  arch_width_bits c.arch_width = dimindex (:α) ∧ shift_length c < dimindex (:α) ∧ good_dimindex (:α) ∧ get_var 0 t = SOME (Loc l1 l2) ∧
  get_var 2 t = SOME (Word left_word) ∧ get_var 4 t = SOME (Word right_word) ⇒
  evaluate (Compare_code c,t) = (SOME (Result (Loc l1 l2) [Word answer]),t with <|locals := LN; locals_size := SOME 0|>) -/
theorem Compare_code_mixed {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (t : wordSem.state α γ ffi) (left_word : word α) (right_word : word α) (answer : word α) (l1 : Nat) (l2 : Nat) :
    word_num_cmp c (wordSem.state.store t) (wordSem.state.mdomain t) (wordSem.state.memory t) left_word right_word =
          some answer ∧
        word_bit 0 left_word = ¬word_bit 0 right_word ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            shift_length c < dimindex α ∧
              good_dimindex α ∧
                wordSem.get_var 0 t = some (Loc l1 l2) ∧
                  wordSem.get_var 2 t = some (Word left_word) ∧ wordSem.get_var 4 t = some (Word right_word) →
      evaluate (Compare_code c, t) =
        (some (Result (Loc l1 l2) [Word answer]), { t with locals := LN, locals_size := some 0 }) := by
  rintro ⟨hm, hb, hw, hs, hd, h0, h2, h4⟩
  unfold Compare_code
  dsimp only
  rw [Aux.M19PartF.ifBit h2]
  by_cases hr : word_bit 0 right_word
  · have hl : ¬word_bit 0 left_word := by rw [hb]; exact not_not.mpr hr
    rw [if_pos hl]
    simp only [word_num_cmp, hl, hr, not_true_eq_false, not_false_eq_true, and_false,
      if_false, if_true] at hm
    cases hh : data_to_word_memoryProof.word_header c t.store right_word t.mdomain t.memory with
    | none => simp [hh] at hm
    | some ah =>
      rcases ah with ⟨a,h⟩
      simp only [hh, Option.some.injEq] at hm
      subst answer
      exact Aux.M19PartF.mixedBranch h0 (Aux.M19PartF.loadHeader hw hs hd h4 hh) 0 2
  · have hl : word_bit 0 left_word := hb.symm ▸ hr
    rw [if_neg (not_not.mpr hl), Aux.M19PartF.ifBit h4, if_pos hr]
    simp only [word_num_cmp, hl, hr, not_true_eq_false, not_false_eq_true, false_and,
      if_false, if_true] at hm
    cases hh : data_to_word_memoryProof.word_header c t.store left_word t.mdomain t.memory with
    | none => simp [hh] at hm
    | some ah =>
      rcases ah with ⟨a,h⟩
      simp only [hh, Option.some.injEq] at hm
      subst answer
      exact Aux.M19PartF.mixedBranch h0 (Aux.M19PartF.loadHeader hw hs hd h2 hh) 2 0

/- HOL4: word_cmp_res (&w2n left) (&w2n right) = if left = right then 1w else if left <₊ right then 0w else 2w -/
theorem word_cmp_res_words {α β : Type} [Nonempty α] [Nonempty β] (left : word α) (right : word α) :
    (word_cmp_res (int_of_num (w2n left)) (int_of_num (w2n right)) : word β) =
      if left = right then n2w 1 else if word_lo left right then n2w 0 else n2w 2 := by
  have he : int_of_num (w2n left) = int_of_num (w2n right) ↔ left = right :=
    Int.ofNat_inj.trans BitVec.toNat_inj
  simp only [word_cmp_res, he, word_lo, int_of_num, Int.ofNat_lt]
  split <;> first | rfl | split <;> rfl

/- HOL4: ∀fuel c a1 a2 r1 r2 len t x1 x2 l1 l2.
    word_str_cmp_loop a1 a2 r1 r2 len t.mdomain t.memory t.be fuel = SOME (x1,x2) ∧ fuel ≤ t.clock ∧ good_dimindex (:α) ∧
    arch_width_bits c.arch_width = dimindex (:α) ∧ get_var 0 t = SOME (Loc l1 l2) ∧ get_var 6 t = SOME (Word r1) ∧ get_var 8 t = SOME (Word r2) ∧
    get_var 10 t = SOME (Word len) ∧ get_var 20 t = SOME (Word a1) ∧ get_var 40 t = SOME (Word a2) ⇒
    (let
       answer n = Seq (Assign 2 (Const n)) (Return 0 [2]);
       cmp left right = If Equal left (Reg right) (answer 1) (If Lower left (Reg right) (answer 0) (answer 2));
       names = list_insert [0; 6; 8; 10; 20; 40] LN
     in
       ∃ck.
         evaluate
           (Loop names
              (If Equal 10 (Imm (&arch_bytes c.arch_width)) (cmp 6 8)
                 (list_Seq
                    [Inst (Mem Load8 1 (Addr 20 0)); Inst (Mem Load8 3 (Addr 40 0)); If Equal 1 (Reg 3) Skip (cmp 1 3); Assign 20 (Op Add [Var 20; Const 1]);
                     Assign 40 (Op Add [Var 40; Const 1]); Assign 10 (Op Sub [Var 10; Const 1])])) names,t) =
         (SOME (Result (Loc l1 l2) [Word (word_cmp_res (&w2n x1) (&w2n x2))]),t with <|clock := ck; locals := LN; locals_size := SOME 0|>) ∧ t.clock < fuel + ck) -/
theorem Equal_code_byte_loop {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (fuel : Nat) (c : config) (a1 : word α) (a2 : word α) (r1 : word α) (r2 : word α) (len : word α) (t : wordSem.state α γ ffi) (x1 : word α) (x2 : word α) (l1 : Nat) (l2 : Nat) :
    word_str_cmp_loop a1 a2 r1 r2 len (wordSem.state.mdomain t) (wordSem.state.memory t) (wordSem.state.be t) fuel =
          some (x1, x2) ∧
        fuel ≤ wordSem.state.clock t ∧
          good_dimindex α ∧
            arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
              wordSem.get_var 0 t = some (Loc l1 l2) ∧
                wordSem.get_var 6 t = some (Word r1) ∧
                  wordSem.get_var 8 t = some (Word r2) ∧
                    wordSem.get_var 10 t = some (Word len) ∧
                      wordSem.get_var 20 t = some (Word a1) ∧ wordSem.get_var 40 t = some (Word a2) →
      let answer := fun n => wordLang.Seq (Assign 2 (Const n)) (Return 0 [2]);
      let cmp := fun left right =>
        If asm.Equal left (Reg right) (answer (int_of_num 1))
          (If Lower left (Reg right) (answer (int_of_num 0)) (answer (int_of_num 2)));
      let names := list_insert [0, 6, 8, 10, 20, 40] LN;
      ∃ ck,
        evaluate
              (Loop names
                  (If asm.Equal 10 (Imm (int_of_num (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c))))
                    (cmp 6 8)
                    (list_Seq
                      [Inst (Mem Load8 1 (Addr 20 (int_of_num 0))), Inst (Mem Load8 3 (Addr 40 (int_of_num 0))),
                        If asm.Equal 1 (Reg 3) Skip (cmp 1 3), Assign 20 (Op asm.Add [Var 20, Const (int_of_num 1)]),
                        Assign 40 (Op asm.Add [Var 40, Const (int_of_num 1)]),
                        Assign 10 (Op asm.Sub [Var 10, Const (int_of_num 1)])]))
                  names,
                t) =
            (some (Result (Loc l1 l2) [Word (word_cmp_res (int_of_num (w2n x1)) (int_of_num (w2n x2)))]),
              { t with locals := LN, locals_size := some 0, clock := ck }) ∧
          wordSem.state.clock t < fuel + ck := by
  rintro ⟨hm,hf,hd,hw,h0,h6,h8,h10,h20,h40⟩
  exact Aux.M19PartF.byteCorrect fuel hm hf hd hw
    (l1 := l1) (l2 := l2) ⟨h0,h6,h8,h10,h20,h40⟩

/- HOL4: (∀c st dm m l wck v1 v2 t l1 l2 res l' wck'.
     word_eq c st dm m l wck v1 v2 = SOME (res,l',wck') ∧ dm = t.mdomain ∧ m = t.memory ∧ st = t.store ∧ (c.be ⇔ t.be) ∧
     l ≤ t.clock ∧ c.len_size + 9 < dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
     shift_length c < dimindex (:α) ∧ (∃md. lookup Equal_location t.code = SOME (3,Equal_code c,md)) ∧
     (∃md. lookup Equal1_location t.code = SOME (4,Equal1_code c,md)) ∧
     (∃md. lookup Compare_location t.code = SOME (3,Compare_code c,md)) ∧
     (∃md. lookup Compare1_location t.code = SOME (4,Compare1_code c,md)) ∧ get_var 0 t = SOME (Loc l1 l2) ∧
     get_var 2 t = SOME (Word v1) ∧ get_var 4 t = SOME (Word v2) ∧ c.len_size ≠ 0 ∧ c.len_size < dimindex (:α) ∧
     sane_locals_size t ∧ good_dimindex (:α) ⇒
     ∃ck new_p smx.
       evaluate (Equal_code c,t) =
       (SOME (Result (Loc l1 l2) [Word res]),
        t with <|clock := ck; locals := LN; locals_size := SOME 0; permute := new_p; stack_max := smx|>) ∧
       option_le smx
         (OPTION_MAP2 MAX t.stack_max (OPTION_MAP2 $+ (stack_size t.stack) (eq_code_stack_max (wck + 1) t.stack_size))) ∧
       l' ≤ ck) ∧
  ∀c st dm m l wck w a1 a2 t l1 l2 res l' wck'.
    word_eq_list c st dm m l wck w a1 a2 = SOME (res,l',wck') ∧ dm = t.mdomain ∧ m = t.memory ∧ st = t.store ∧
    (c.be ⇔ t.be) ∧ l ≤ t.clock ∧ c.len_size + 9 < dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
    shift_length c < dimindex (:α) ∧ (∃md. lookup Equal_location t.code = SOME (3,Equal_code c,md)) ∧
    (∃md. lookup Equal1_location t.code = SOME (4,Equal1_code c,md)) ∧
    (∃md. lookup Compare_location t.code = SOME (3,Compare_code c,md)) ∧
    (∃md. lookup Compare1_location t.code = SOME (4,Compare1_code c,md)) ∧ get_var 0 t = SOME (Loc l1 l2) ∧
    get_var 2 t = SOME (Word w) ∧ get_var 4 t = SOME (Word a1) ∧ get_var 6 t = SOME (Word a2) ∧ sane_locals_size t ∧
    c.len_size ≠ 0 ∧ c.len_size < dimindex (:α) ∧ good_dimindex (:α) ⇒
    ∃ck new_p smx.
      evaluate (Equal1_code c,t) =
      (SOME (Result (Loc l1 l2) [Word res]),
       t with <|clock := ck; locals := LN; locals_size := SOME 0; permute := new_p; stack_max := smx|>) ∧
      option_le smx
        (OPTION_MAP2 MAX t.stack_max (OPTION_MAP2 $+ (stack_size t.stack) (eq_code_stack_max (wck + 1) t.stack_size))) ∧
      l' ≤ ck -/
theorem Equal_code_lemma {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] :
    (∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l wck : Nat)
        (v1 v2 : word α) (t : wordSem.state α γ ffi) (l1 l2 : Nat) (res : word α) (l' wck' : Nat),
        word_eq c st dm m l wck v1 v2 = some (res, l', wck') ∧
            dm = wordSem.state.mdomain t ∧
              m = wordSem.state.memory t ∧
                st = wordSem.state.store t ∧
                  data_to_word.recordtype.config.seldef.be c = wordSem.state.be t ∧
                    l ≤ wordSem.state.clock t ∧
                      data_to_word.recordtype.config.seldef.len_size c + 9 < dimindex α ∧
                        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
                          shift_length c < dimindex α ∧
                            (∃ md, lookup Equal_location (wordSem.state.code t) = some (3, Equal_code c, md)) ∧
                              (∃ md, lookup Equal1_location (wordSem.state.code t) = some (4, Equal1_code c, md)) ∧
                                (∃ md, lookup Compare_location (wordSem.state.code t) = some (3, Compare_code c, md)) ∧
                                  (∃ md,
                                      lookup Compare1_location (wordSem.state.code t) = some (4, Compare1_code c, md)) ∧
                                    wordSem.get_var 0 t = some (Loc l1 l2) ∧
                                      wordSem.get_var 2 t = some (Word v1) ∧
                                        wordSem.get_var 4 t = some (Word v2) ∧
                                          ¬data_to_word.recordtype.config.seldef.len_size c = 0 ∧
                                            data_to_word.recordtype.config.seldef.len_size c < dimindex α ∧
                                              sane_locals_size t ∧ good_dimindex α →
          ∃ ck new_p smx,
            evaluate (Equal_code c, t) =
                (some (Result (Loc l1 l2) [Word res]),
                  { t with locals := LN, locals_size := some 0, stack_max := smx, permute := new_p, clock := ck }) ∧
              option_le smx
                  (OPTION_MAP2 MAX (wordSem.state.stack_max t)
                    (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                      (eq_code_stack_max (wck + 1) (wordSem.state.stack_size t)))) ∧
                l' ≤ ck) ∧
      ∀ (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l wck : Nat)
        (w a1 a2 : word α) (t : wordSem.state α γ ffi) (l1 l2 : Nat) (res : word α) (l' wck' : Nat),
        word_eq_list c st dm m l wck w a1 a2 = some (res, l', wck') ∧
            dm = wordSem.state.mdomain t ∧
              m = wordSem.state.memory t ∧
                st = wordSem.state.store t ∧
                  data_to_word.recordtype.config.seldef.be c = wordSem.state.be t ∧
                    l ≤ wordSem.state.clock t ∧
                      data_to_word.recordtype.config.seldef.len_size c + 9 < dimindex α ∧
                        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
                          shift_length c < dimindex α ∧
                            (∃ md, lookup Equal_location (wordSem.state.code t) = some (3, Equal_code c, md)) ∧
                              (∃ md, lookup Equal1_location (wordSem.state.code t) = some (4, Equal1_code c, md)) ∧
                                (∃ md, lookup Compare_location (wordSem.state.code t) = some (3, Compare_code c, md)) ∧
                                  (∃ md,
                                      lookup Compare1_location (wordSem.state.code t) = some (4, Compare1_code c, md)) ∧
                                    wordSem.get_var 0 t = some (Loc l1 l2) ∧
                                      wordSem.get_var 2 t = some (Word w) ∧
                                        wordSem.get_var 4 t = some (Word a1) ∧
                                          wordSem.get_var 6 t = some (Word a2) ∧
                                            sane_locals_size t ∧
                                              ¬data_to_word.recordtype.config.seldef.len_size c = 0 ∧
                                                data_to_word.recordtype.config.seldef.len_size c < dimindex α ∧
                                                  good_dimindex α →
          ∃ ck new_p smx,
            evaluate (Equal1_code c, t) =
                (some (Result (Loc l1 l2) [Word res]),
                  { t with locals := LN, locals_size := some 0, stack_max := smx, permute := new_p, clock := ck }) ∧
              option_le smx
                  (OPTION_MAP2 MAX (wordSem.state.stack_max t)
                    (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                      (eq_code_stack_max (wck + 1) (wordSem.state.stack_size t)))) ∧
                l' ≤ ck := by
  constructor
  · rintro c st dm m l wck x y t l1 l2 z k k'
      ⟨he,rfl,rfl,rfl,hb,hl,hsize,hw,hshift,h1,h2,h3,h4,h0,hx,hy,hne,hlt,hlocal,hd⟩
    have hs : Aux.M19PartF.Setup c t :=
      ⟨hb,hsize,hw,hshift,h1,h2,h3,h4,hne,hlt,hd⟩
    exact (Aux.M19PartF.bothCases (α := α) (C := γ) (F := ffi) l).1 he
      ⟨hs,hl,Aux.M19PartF.leftLe ..,Aux.M19PartF.rightLe ..⟩ hlocal h0 hx hy
  · rintro c st dm m l wck w a b t l1 l2 z k k'
      ⟨he,rfl,rfl,rfl,hb,hl,hsize,hw,hshift,h1,h2,h3,h4,h0,hw',ha,hb',hlocal,hne,hlt,hd⟩
    have hs : Aux.M19PartF.Setup c t :=
      ⟨hb,hsize,hw,hshift,h1,h2,h3,h4,hne,hlt,hd⟩
    exact (Aux.M19PartF.bothCases (α := α) (C := γ) (F := ffi) l).2 he
      ⟨hs,hl,Aux.M19PartF.leftLe ..,Aux.M19PartF.rightLe ..⟩ hlocal h0 hw' ha hb'

/- HOL4: word_eq c st dm m l wck v1 v2 = SOME (res,l',wck') ∧ dm = t.mdomain ∧ m = t.memory ∧ st = t.store ∧ (c.be ⇔ t.be) ∧
  l ≤ t.clock ∧ c.len_size + 9 < dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧
  shift_length c < dimindex (:α) ∧ t.locals_size = lookup Equal_location t.stack_size ∧
  (∃md. lookup Equal_location t.code = SOME (3,Equal_code c,md)) ∧
  (∃md. lookup Equal1_location t.code = SOME (4,Equal1_code c,md)) ∧
  (∃md. lookup Compare_location t.code = SOME (3,Compare_code c,md)) ∧
  (∃md. lookup Compare1_location t.code = SOME (4,Compare1_code c,md)) ∧ get_var 0 t = SOME (Loc l1 l2) ∧
  get_var 2 t = SOME (Word v1) ∧ get_var 4 t = SOME (Word v2) ∧ c.len_size ≠ 0 ∧ c.len_size < dimindex (:α) ∧
  good_dimindex (:α) ⇒
  ∃ck new_p smx.
    evaluate (Equal_code c,t) =
    (SOME (Result (Loc l1 l2) [Word res]),
     t with <|clock := ck; locals := LN; locals_size := SOME 0; permute := new_p; stack_max := smx|>) ∧
    option_le smx
      (OPTION_MAP2 MAX t.stack_max (OPTION_MAP2 $+ (stack_size t.stack) (eq_code_stack_max (wck + 1) t.stack_size))) ∧
    l' ≤ ck -/
theorem Equal_code_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l : Nat) (wck : Nat) (v1 : word α) (v2 : word α) (res : word α) (l' : Nat) (wck' : Nat) (t : wordSem.state α γ ffi) (l1 : Nat) (l2 : Nat) :
    word_eq c st dm m l wck v1 v2 = some (res, l', wck') ∧
        dm = wordSem.state.mdomain t ∧
          m = wordSem.state.memory t ∧
            st = wordSem.state.store t ∧
              data_to_word.recordtype.config.seldef.be c = wordSem.state.be t ∧
                l ≤ wordSem.state.clock t ∧
                  data_to_word.recordtype.config.seldef.len_size c + 9 < dimindex α ∧
                    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
                      shift_length c < dimindex α ∧
                        wordSem.state.locals_size t = lookup Equal_location (wordSem.state.stack_size t) ∧
                          (∃ md, lookup Equal_location (wordSem.state.code t) = some (3, Equal_code c, md)) ∧
                            (∃ md, lookup Equal1_location (wordSem.state.code t) = some (4, Equal1_code c, md)) ∧
                              (∃ md, lookup Compare_location (wordSem.state.code t) = some (3, Compare_code c, md)) ∧
                                (∃ md, lookup Compare1_location (wordSem.state.code t) = some (4, Compare1_code c, md)) ∧
                                  wordSem.get_var 0 t = some (Loc l1 l2) ∧
                                    wordSem.get_var 2 t = some (Word v1) ∧
                                      wordSem.get_var 4 t = some (Word v2) ∧
                                        ¬data_to_word.recordtype.config.seldef.len_size c = 0 ∧
                                          data_to_word.recordtype.config.seldef.len_size c < dimindex α ∧
                                            good_dimindex α →
      ∃ ck new_p smx,
        evaluate (Equal_code c, t) =
            (some (Result (Loc l1 l2) [Word res]),
              { t with locals := LN, locals_size := some 0, stack_max := smx, permute := new_p, clock := ck }) ∧
          option_le smx
              (OPTION_MAP2 MAX (wordSem.state.stack_max t)
                (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack t))
                  (eq_code_stack_max (wck + 1) (wordSem.state.stack_size t)))) ∧
            l' ≤ ck := by
  rintro ⟨he,hd,hm,hs,hb,hl,hsize,hw,hshift,hloc,rest⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := rest
  exact Equal_code_lemma.1 c st dm m l wck v1 v2 t l1 l2 res l' wck'
    ⟨he,hd,hm,hs,hb,hl,hsize,hw,hshift,h1,h2,h3,h4,h5,h6,h7,h8,h9,Or.inl hloc,h10⟩

/- HOL4: MIN a b − c = MIN (a − c) (b − c) -/
theorem MIN_SUB (a : Nat) (b : Nat) (c : Nat) : MIN a b - c = MIN (a - c) (b - c) := by
  unfold MIN
  split <;> split <;> omega

/- HOL4: op = BlockOp Equal ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Equal {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = BlockOp closLang.Equal →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro rfl ⟨hr,hn,hc,hg,ht,ha⟩
  cases names_opt with
  | none => simp [dataLang.op_requires_names,dataLang.op_space_reset] at hn
  | some ns =>
    have spec : Aux.M19PartF.Solver α γ ffi := by
      intro c' t' a b k w x' y' z' k' w' he hset hclk hsize h0 h2 h4
      obtain ⟨hb,hl,hw,hs,he1,he2,hc1,hc2,hne,hlt,hd⟩ := hset
      exact Equal_code_thm c' _ _ _ k w x' y' z' k' w' t' a b
        ⟨he,rfl,rfl,rfl,hb,hclk,hl,hw,hs,hsize,he1,he2,hc1,hc2,h0,h2,h4,hne,hlt,hd⟩
    obtain ⟨r,he,hs⟩ := Aux.M19PartF.eqGoal spec hr hc hg ht ha n l dest
    exact ⟨none,r,he,by simp,fun _ => ⟨hs,rfl⟩⟩

/- HOL4: (∀refs left right result. do_cmp refs left right = Cmp_val result ⇒ result = -1 ∨ result = 0 ∨ result = 1) ∧
  ∀refs left right result. do_cmp_list refs left right = Cmp_val result ⇒ result = -1 ∨ result = 0 ∨ result = 1 -/
theorem do_cmp_result {α : Type} [Nonempty α] :
    (∀ (refs : spt (ref α)) (left right : v) (result : Int),
        do_cmp refs left right = Cmp_val result →
          result = -int_of_num 1 ∨ result = int_of_num 0 ∨ result = int_of_num 1) ∧
      ∀ (refs : spt (ref α)) (left right : List v) (result : Int),
        do_cmp_list refs left right = Cmp_val result →
          result = -int_of_num 1 ∨ result = int_of_num 0 ∨ result = int_of_num 1 := by
  exact ⟨fun refs x y => Aux.M19PartF.goodVal refs x y,
    fun refs xs ys => Aux.M19PartF.goodList refs xs ys⟩

/- HOL4: result = -1 ∨ result = 0 ∨ result = 1 ⇒ (word_cmp_res result 0 − 1w) ≪ 1 = Smallnum result -/
theorem word_cmp_res_Smallnum {α : Type} [Nonempty α] (result : Int) :
    result = -int_of_num 1 ∨ result = int_of_num 0 ∨ result = int_of_num 1 →
      (word_lsl (word_sub (word_cmp_res result (int_of_num 0)) (n2w 1)) 1 : word α) = Smallnum result := by
  have h0 := Aux.M19PartF.numNat 0
  have h2 := Aux.M19PartF.numNat 2
  change Num 0 = 0 at h0
  change Num 2 = 2 at h2
  have hp : BitVec.twoPow (dimindex α) 1 = 2#(dimindex α) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow]
  intro h
  rcases h with rfl | rfl | rfl <;>
    simp [word_cmp_res, Smallnum, int_of_num, word_lsl, word_sub, n2w, h0, h2]
  · rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.neg_mul, BitVec.one_mul]
    rw [hp]
  · have he : (2#(dimindex α) - 1#(dimindex α)) = 1#(dimindex α) := by
      rw [show 2#(dimindex α) = 1#(dimindex α) + 1#(dimindex α) by
        rw [← BitVec.ofNat_add], BitVec.add_sub_cancel]
    rw [he, BitVec.shiftLeft_eq_mul_twoPow, BitVec.one_mul]
    rw [hp]

/- HOL4: op = BlockOp PolyCompare ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_PolyCompare {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = BlockOp PolyCompare →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro rfl ⟨h, hn, hc, hv, ht, ha⟩
  obtain ⟨x1,x2,i,rfl,rfl,hcmp,rfl⟩ := Aux.M19PartG.polyApp ha
  cases names_opt with
  | none => simp [op_requires_names, dataLang.op_space_reset] at hn
  | some names =>
    have hx := data_to_word_assign_commonProof.cut_state_opt_SOME_eq _ _ _ hc
    subst x
    obtain ⟨y,_,hcut,_,_,_,_,hxy⟩ :=
      data_to_word_assign_commonProof.state_rel_cut_state_opt_SOME _ _ _ _ _ _ _ _ _ _ ⟨h,hv,hc⟩
    obtain ⟨a,b,hcut',rfl⟩ := data_to_word_gcProof.cut_env_IMP_cut_envs _ _ _ hcut
    obtain ⟨ws,hw,hlen,hvlen,hm⟩ := Aux.M19PartG.getRoots h hv
    obtain ⟨r1,r2,rfl⟩ := Aux.M19PartG.twoLength (hlen.trans hvlen.symm)
    obtain ⟨w1,w2,rfl⟩ := Aux.M19PartG.twoLength hvlen.symm
    simp only [ZIP, List.cons_append, List.nil_append] at hm
    change do_cmp s.refs x1 x2 = Cmp_val i at hcmp
    obtain ⟨u,rfl⟩ := data_to_word_memoryProof.memory_rel_do_cmp_Word
      _ _ _ _ _ _ _ _ _ _ _ x2 i ⟨hm, .inl hcmp⟩
    have hm2 := data_to_word_memoryProof.memory_rel_tl _ _ _ _ _ _ _ _ _ _ hm
    obtain ⟨v,rfl⟩ := data_to_word_memoryProof.memory_rel_do_cmp_Word
      _ _ _ _ _ _ _ _ _ _ _ x1 i ⟨hm2, .inr hcmp⟩
    have hg := h.2.2.2.2.2.2.2.1
    obtain ⟨_,left,wck',heq,rfl⟩ := data_to_word_memoryProof.word_eq_thm
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hcmp,hg⟩
    let cs := Aux.M19PartG.callIn t n l Equal_location (a,b) [Word u,Word v]
    obtain ⟨hc1,hc2,he1,he2,_⟩ := Aux.M19PartG.codes h
    have hbe := data_to_word_memoryProof.memory_rel_be _ _ _ _ _ _ _ _ _ hm
    obtain ⟨_,_,_,_,_,_,hh,_⟩ := hm
    have hlen' : c.len_size + 9 < dimindex α := hh.2.2.2.2.2.1
    obtain ⟨ck,pm,sm,heval,hbound,_⟩ := Equal_code_thm c t.store t.mdomain t.memory
      (MustTerminate_limit α - 1) (MIN (dataSem.vs_depth x1) (dataSem.vs_depth x2)) u v _ left wck' cs n l
      ⟨heq,rfl,rfl,rfl,hbe,Nat.le_refl _,hlen',hh.2.2.2.2.1,hh.2.2.2.2.2.2.1,rfl,
        he2,he1,hc2,hc1,
        by simp [cs,Aux.M19PartG.callIn,wordSem.call_env,wordSem.get_var,fromList2,FOLDL,Aux.lookup_insert],
        by simp [cs,Aux.M19PartG.callIn,wordSem.call_env,wordSem.get_var,fromList2,FOLDL,Aux.lookup_insert],
        by simp [cs,Aux.M19PartG.callIn,wordSem.call_env,wordSem.get_var,fromList2,FOLDL,Aux.lookup_insert],
        hh.2.2.2.1,show c.len_size < dimindex α by omega,hg⟩
    have he := Aux.M19PartG.runCall t names n l Equal_location 1 [adjust_var r1,adjust_var r2]
      [Word u,Word v] (Equal_code c) a b sm pm ck (Word (word_cmp_res i (int_of_num 0)))
      t.memory ht hw hcut' he2 heval
    have hlo := wordProps.evaluate_stack_max_le _ _ _ _ he
    have hhi := Aux.M19PartG.polyStack hxy n l (a,b) [Word u,Word v] sm x1 x2 hbound
    have hret := Aux.M19PartG.resetRel hxy (BlockOp PolyCompare) [x1,x2] sm pm hlo hhi
    have hi := (do_cmp_result (α := dataSem.v)).1 _ _ _ _ hcmp
    have hlast := Aux.M19PartG.polyLast hret i dest _ (word_cmp_res_Smallnum i hi) hi
    let last := Assign (adjust_var dest) (wordLang.ShiftN Lsl (Op asm.Sub [Var 1,Const 1]) 1)
    have hseq := Aux.M19PartG.seqSame last he rfl rfl
    change Aux.M19PartG.correct c l1 l2 dest locs (dataSem.v.Number i) _
      (.Seq (Aux.M19PartG.invoke names n l Equal_location 1 [adjust_var r1,adjust_var r2]) last) t
    unfold Aux.M19PartG.correct
    rw [hseq]
    exact hlast

/- HOL4: (∃n. op = BlockOp (ElemAt n)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_ElemAt {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ n, op = BlockOp (ElemAt n)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨i, rfl⟩ ⟨h, hn, hc, hv, _, ha⟩
  obtain ⟨rfl, _, haux⟩ := Aux.M19PartG.simpleApp hn hc ha
    (by simp [op_requires_names, dataLang.op_space_reset]) (by simp)
  obtain ⟨z, xs, rfl, hi, rfl, rfl, hk⟩ := Aux.M19PartG.elemApp haux
  obtain ⟨reg, rfl⟩ := data_to_word_assign_commonProof.get_vars_SING _ _ _ hv
  have hz : dataSem.get_var reg s.locals = some z := by
    cases he : dataSem.get_var reg s.locals <;> simp [dataSem.get_vars, he] at hv ⊢
    exact hv
  obtain ⟨w, he, hm⟩ := Aux.M19PartG.elemEval h dest reg i z xs hz hi hk
  refine ⟨none, wordSem.set_var (adjust_var dest) w t, ?_, by simp,
    fun _ => ⟨Aux.M19PartG.plainFinish h dest _ w (BlockOp (ElemAt i)) [z] rfl hm, rfl⟩⟩
  change evaluate (Assign (adjust_var dest) (Load (Op asm.Add [real_addr c (adjust_var reg),
    Const (Int.ofNat (arch_bytes c.arch_width * (i+1)))])), t) = _
  rw [evaluate, he]

/- HOL4: b1 ∨ b2 ⇔ ¬b1 ⇒ b2 -/
theorem IMP (b1 : Prop) (b2 : Prop) : (b1 ∨ b2) = (¬b1 → b2) := by
  apply propext
  exact or_iff_not_imp_left

/- HOL4: ∀ret_val l1 l2 k c a1 a2 s m dm m1.
    memcopy k a1 a2 m dm = SOME m1 ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ s.memory = m ∧ s.mdomain = dm ∧
    (∃md. lookup MemCopy_location s.code = SOME (5,MemCopy_code c,md)) ∧ k ≤ s.clock ∧ 2 * k < dimword (:α) ∧
    get_var 0 s = SOME (Loc l1 l2) ∧ get_var 2 s = SOME (Word (n2w (2 * k))) ∧ get_var 4 s = SOME (Word a1) ∧
    get_var 6 s = SOME (Word a2) ∧ get_var 8 s = SOME ret_val ⇒
    ∃smx.
      evaluate (MemCopy_code c,s) =
      (SOME (Result (Loc l1 l2) [ret_val]),
       s with <|clock := s.clock − k; memory := m1; locals := LN; locals_size := SOME 0; stack_max := smx|>) ∧
      option_le smx
        (OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 $+ (stack_size s.stack) (lookup MemCopy_location s.stack_size))) -/
theorem MemCopy_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (ret_val : word_loc α) (l1 : Nat) (l2 : Nat) (k : Nat) (c : config) (a1 : word α) (a2 : word α) (s : wordSem.state α γ ffi) (m : word α → word_loc α) (dm : word α → Prop) (m1 : word α → word_loc α) :
    memcopy k a1 a2 m dm = some m1 ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          wordSem.state.memory s = m ∧
            wordSem.state.mdomain s = dm ∧
              (∃ md, lookup MemCopy_location (wordSem.state.code s) = some (5, MemCopy_code c, md)) ∧
                k ≤ wordSem.state.clock s ∧
                  2 * k < dimword α ∧
                    wordSem.get_var 0 s = some (Loc l1 l2) ∧
                      wordSem.get_var 2 s = some (Word (n2w (2 * k))) ∧
                        wordSem.get_var 4 s = some (Word a1) ∧
                          wordSem.get_var 6 s = some (Word a2) ∧ wordSem.get_var 8 s = some ret_val →
      ∃ smx,
        evaluate (MemCopy_code c, s) =
            (some (Result (Loc l1 l2) [ret_val]),
              { s with
                locals := LN, locals_size := some 0, stack_max := smx, memory := m1,
                clock := wordSem.state.clock s - k }) ∧
          option_le smx
            (OPTION_MAP2 MAX (wordSem.state.stack_max s)
              (OPTION_MAP2 HAdd.hAdd (stack_size (wordSem.state.stack s))
                (lookup MemCopy_location (wordSem.state.stack_size s)))) := by
  induction k generalizing a1 a2 s m with
  | zero =>
    rintro ⟨hm, _, rfl, _, _, _, _, h0, h2, _, _, h8⟩
    rw [memcopy, if_pos rfl] at hm
    cases hm
    refine ⟨s.stack_max, ?_, Aux.M19PartG.maxBound _ _⟩
    simp [MemCopy_code, evaluate, wordSem.get_var_imm, wordSem.word_cmp, h2, h0, h8,
      wordSem.get_vars, wordSem.flush_state]
  | succ k ih =>
    rintro ⟨hm, ha, rfl, rfl, hc, hclock, hk, h0, h2, h4, h6, h8⟩
    rw [memcopy, if_neg (Nat.succ_ne_zero _)] at hm
    split at hm
    next hd =>
      let s' := Aux.M19PartG.copyState s a1 a2 k l1 l2 ret_val
      have h' : k ≤ s'.clock := by
        change k ≤ s.clock - 1
        omega
      obtain ⟨smx, he, hl⟩ :=
        ih (word_add a1 bytes_in_word) (word_add a2 bytes_in_word) s'
          (UPDATE a2 (s.memory a1) s.memory)
          ⟨hm, ha, rfl, rfl, hc, h', by omega,
            by simp [s', Aux.M19PartG.copyState, wordSem.get_var, wordSem.call_env, fromList2, FOLDL, Aux.lookup_insert],
            by simp [s', Aux.M19PartG.copyState, wordSem.get_var, wordSem.call_env, fromList2, FOLDL, Aux.lookup_insert],
            by simp [s', Aux.M19PartG.copyState, wordSem.get_var, wordSem.call_env, fromList2, FOLDL, Aux.lookup_insert, word_add],
            by simp [s', Aux.M19PartG.copyState, wordSem.get_var, wordSem.call_env, fromList2, FOLDL, Aux.lookup_insert, word_add],
            by simp [s', Aux.M19PartG.copyState, wordSem.get_var, wordSem.call_env, fromList2, FOLDL, Aux.lookup_insert]⟩
      refine ⟨smx, ?_, ?_⟩
      · rw [Aux.M19PartG.copyStep s c a1 a2 k l1 l2 ret_val hd.1 hd.2 ha hc
          (by omega) hk h0 h2 h4 h6 h8]
        unfold s' at he
        rw [he]
        have hclock' : s.clock - (k+1) = (s.clock - 1) - k := by omega
        rw [hclock']
        simp only [bad_fun_return, if_false]
        rfl
      · simp only [s', Aux.M19PartG.copyState, wordSem.call_env, wordSem.dec_clock] at hl
        rw [Aux.M19PartG.maxAgain] at hl
        exact hl
    · contradiction

/- HOL4: assign c n l dest (BlockOp (ConsExtend tag)) args names_opt =
  case args of
    [] => (Skip,l)
  | [old] => (Skip,l)
  | [old; start] => (Skip,l)
  | [old; start; len] => (Skip,l)
  | old::start::len::tot::rest =>
    case encode_header c (4 * tag) 0 of
      NONE => (GiveUp,l)
    | SOME header =>
      (let
         limit = MIN (2 ** c.len_size) (2 ** arch_width_bits c.arch_width DIV 16);
         h = ShiftN Lsl (Var (adjust_var tot)) (arch_width_bits c.arch_width − c.len_size − 1)
       in
         (list_Seq
            [BignumHalt (adjust_var tot); Assign 1 (Var (adjust_var tot));
             AllocVar c limit (list_insert args (get_names names_opt)); Assign 1 (Lookup NextFree);
             Assign 5 (Op Or [h; Const (&header)]); Assign 7 (ShiftN Lsr (Var (adjust_var tot)) 1);
             Assign 9 (Const (&tag)); StoreEach c 1 (5::MAP adjust_var rest) 0; Make_ptr_bits_code c 9 7 3;
             Set NextFree
               (Op Add
                  [Var 1; Const (&arch_bytes c.arch_width); ShiftN Lsl (Var 7) (shift (arch_width_bits c.arch_width))]);
             Assign 15 (Var (adjust_var len));
             Assign 13 (Op Add [Var 1; Const (&(arch_bytes c.arch_width * (LENGTH rest + 1)))]);
             Assign 11
               (Op Add
                  [real_addr c (adjust_var old); Const (&arch_bytes c.arch_width);
                   ShiftVar (arch_width_bits c.arch_width) Lsl (adjust_var start)
                     (shift (arch_width_bits c.arch_width) − 1)]);
             If Test 15 (Reg 15) (Assign (adjust_var dest) (Var 3))
               (list_Seq
                  [MustTerminate
                     (Call (SOME ([adjust_var dest],adjust_sets (get_names names_opt),Skip,n,l)) (SOME MemCopy_location)
                        [15; 11; 13; 3] NONE)])],l + 1)) -/
theorem assign_ConsExtend_expand (c : config) (n : Nat) (l : Nat) (dest : Nat) (tag : Nat) (args : List Nat) (names_opt : Option (spt Unit)) :
    assign c n l dest (BlockOp (ConsExtend tag)) args names_opt =
      match args with
      | [] => (Skip, l)
      | old :: v3 =>
        match v3 with
        | [] => (Skip, l)
        | start :: v7 =>
          match v7 with
          | [] => (Skip, l)
          | len :: v11 =>
            match v11 with
            | [] => (Skip, l)
            | tot :: rest =>
              match encode_header c (4 * tag) 0 with
              | none => (GiveUp, l)
              | some header =>
                let limit :=
                  MIN (2 ^ data_to_word.recordtype.config.seldef.len_size c)
                    (2 ^ arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) / 16);
                let h :=
                  Shift Lsl (Var (adjust_var tot))
                    (Const
                      (int_of_num
                        (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) -
                            data_to_word.recordtype.config.seldef.len_size c -
                          1)));
                (list_Seq
                    [BignumHalt (adjust_var tot), Assign 1 (Var (adjust_var tot)),
                      AllocVar c limit (list_insert args (get_names names_opt)), Assign 1 (Lookup NextFree),
                      Assign 5 (Op asm.Or [h, Const (int_of_num header)]),
                      Assign 7 (Shift Lsr (Var (adjust_var tot)) (Const (int_of_num 1))),
                      Assign 9 (Const (int_of_num tag)), StoreEach c 1 (5 :: MAP adjust_var rest) 0,
                      Make_ptr_bits_code c 9 7 3,
                      Set NextFree
                        (Op asm.Add
                          [Var 1, Const (int_of_num (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c))),
                            Shift Lsl (Var 7)
                              (Const
                                (int_of_num
                                  (word_shift (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c)))))]),
                      Assign 15 (Var (adjust_var len)),
                      Assign 13
                        (Op asm.Add
                          [Var 1,
                            Const
                              (int_of_num
                                (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c) * (LENGTH rest + 1)))]),
                      Assign 11
                        (Op asm.Add
                          [real_addr c (adjust_var old),
                            Const (int_of_num (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c))),
                            ShiftVar (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c)) Lsl
                              (adjust_var start)
                              (word_shift (arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c)) - 1)]),
                      If Test 15 (Reg 15) (Assign (adjust_var dest) (Var 3))
                        (list_Seq
                          [MustTerminate
                              (Call (some ([adjust_var dest], adjust_sets (get_names names_opt), Skip, n, l))
                                (some MemCopy_location) [15, 11, 13, 3] none)])],
                  l + 1) := by
  have h (w : arch_width) : asm.arch_shift w = word_shift (arch_width_bits w) := by
    cases w <;> rfl
  rcases args with _ | ⟨old, _ | ⟨start, _ | ⟨len, _ | ⟨tot, rest⟩⟩⟩⟩ <;> try rfl
  change data_to_word.assign_ConsExtend c n l dest names_opt tag (old :: start :: len :: tot :: rest) = _
  have hmin (a b : Nat) : MIN a b = min a b := by unfold MIN; split <;> omega
  simp only [data_to_word.assign_ConsExtend, h, hmin]
  cases encode_header c (4 * tag) 0 <;> rfl

/- HOL4: ∀xs s y. get_vars xs s = SOME y ⇒ EVERY (λx. x ∈ domain s) xs -/
theorem get_vars_IMP_domain {α : Type} [Nonempty α] (xs : List Nat) (s : spt α) (y : List α) :
    dataSem.get_vars xs s = some y → EVERY (fun x => IN x (domain s)) xs := by
  intro h
  have hm := fun x hx => dataProps.get_vars_IMP_domain xs x s y ⟨hx, h⟩
  clear h
  induction xs with
  | nil => trivial
  | cons a l ih =>
    exact ⟨hm a (.head _), ih (fun x hx => hm x (.tail _ hx))⟩

/- HOL4: memory_rel c be ts refs sp st m dm vars ⇒
  ∃nfree curr other.
    FLOOKUP st NextFree = SOME (Word nfree) ∧ FLOOKUP st CurrHeap = SOME (Word curr) ∧
    (word_list_exists nfree sp * other) (fun2set (m,dm)) -/
theorem memory_rel_IMP_free_space {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp st m dm vars →
      ∃ nfree curr other,
        FLOOKUP st NextFree = some (Word nfree) ∧
          FLOOKUP st CurrHeap = some (Word curr) ∧ STAR (word_list_exists nfree sp) other (fun2set (m, dm)) := by
  intro h
  have hh := h
  obtain ⟨_, _, _, _, _, _, hi, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, curr, _, _, _, hc, _, hf, _⟩ := hi
  exact ⟨_, curr, SEP_T, hf, hc,
    data_to_word_memoryProof.memory_rel_IMP_word_list_exists _ _ _ _ _ _ _ _ _ _ _ ⟨hh, Nat.le_refl _, hf⟩⟩

/- HOL4: ∀ws a n m dm other.
    (word_list_exists a n * other) (fun2set (m,dm)) ∧ LENGTH ws ≤ n ⇒
    ∃m1.
      store_list a ws m dm = SOME m1 ∧
      (word_list a ws * word_list_exists (a + bytes_in_word * n2w (LENGTH ws)) (n − LENGTH ws) * other)
        (fun2set (m1,dm)) -/
theorem IMP_store_list_SOME {α : Type} [Nonempty α] (ws : List (word_loc α)) (a : word α) (n : Nat) (m : word α → word_loc α) (dm : word α → Prop) (other : (word α × word_loc α → Prop) → Prop) :
    STAR (word_list_exists a n) other (fun2set (m, dm)) ∧ LENGTH ws ≤ n →
      ∃ m1,
        store_list a ws m dm = some m1 ∧
          STAR
            (STAR (word_list a ws)
              (word_list_exists (word_add a (word_mul bytes_in_word (n2w (LENGTH ws)))) (n - LENGTH ws)))
            other (fun2set (m1, dm)) := by
  rintro ⟨h, hle⟩
  have he : n = LENGTH ws + (n - LENGTH ws) := by omega
  rw [he] at h
  rw [data_to_word_memoryProof.word_list_exists_ADD, Aux.M12PartD.g_star_assoc] at h
  rw [Aux.M12PartD.g_star_assoc]
  exact data_to_word_memoryProof.store_list_thm ws a _ m dm h

/- HOL4: ∀vs bs. cut_env nms x1 = SOME x2 ∧ get_vars vs x1 = SOME bs ∧ EVERY (λv. v ∈ domain nms) vs ⇒ get_vars vs x2 = SOME bs -/
theorem get_vars_cut_env {α : Type} [Nonempty α] (nms : spt Unit) (x1 : spt α) (x2 : spt α) (vs : List Nat) (bs : List α) :
    cut_env nms x1 = some x2 ∧ dataSem.get_vars vs x1 = some bs ∧ EVERY (fun v => IN v (domain nms)) vs →
      dataSem.get_vars vs x2 = some bs := by
  rintro ⟨hc, hv, hm⟩
  unfold cut_env at hc
  split at hc <;> cases hc
  suffices he : dataSem.get_vars vs (sptree.mk_wf (sptree.inter x1 nms)) = dataSem.get_vars vs x1 from he.trans hv
  clear hv
  induction vs with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := hm
    obtain ⟨w, hw⟩ := (Aux.domain_iff nms i).mp hi
    rw [dataSem.get_vars, dataSem.get_vars, ih ht]
    simp only [dataSem.get_var, Aux.M19PartG.clean, Aux.lookup_inter, hw]

/- HOL4: FLOOKUP s3.store CurrHeap = SOME (Word curr) ∧ get_var a s3 = SOME (Word ww) ∧ good_dimindex (:α) ∧
  shift_length c < dimindex (:α) ⇒
  ∃wx. word_exp s3 (real_addr c a) = SOME (Word wx) -/
theorem word_exp_real_addr_some_value {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (s3 : wordSem.state α γ ffi) (curr : word α) (a : Nat) (ww : word α) (c : config) :
    FLOOKUP (wordSem.state.store s3) CurrHeap = some (Word curr) ∧
        wordSem.get_var a s3 = some (Word ww) ∧ good_dimindex α ∧ shift_length c < dimindex α →
      ∃ wx, word_exp s3 (real_addr c a) = some (Word wx) := by
  rintro ⟨hc, hv, hg, hs⟩
  have hk : asm.arch_shift c.arch_width < dimindex α := by
    cases c.arch_width <;> simp only [asm.arch_shift] <;> rcases hg with h | h <;> omega
  have hw (n : Nat) (hn : n < dimindex α) :
      ¬(w2n (i2w (Int.ofNat n) : word α) ≠ 0 ∧ w2n (i2w (Int.ofNat n) : word α) ≥ dimindex α) := by
    rw [Aux.M19PartG.iNat]
    simp only [w2n, n2w, BitVec.toNat_ofNat]
    have := Nat.mod_le n (2 ^ dimindex α)
    omega
  have h1 := hw _ hk
  have h2 := hw _ hs
  have h3 := hw (shift_length c - asm.arch_shift c.arch_width) (by omega)
  unfold real_addr
  dsimp only
  split
  · simp [word_exp, wordSem.get_store, hc, hv, wordSem.the_words, wordSem.word_op]
  split <;> simp only [word_exp, wordLang.ShiftN, wordSem.get_store, hc, hv,
    wordSem.the_words, List.map_cons, List.map_nil, wordSem.word_sh, if_neg h1, if_neg h2,
    if_neg h3, Option.map_some, wordSem.word_op] <;> exact ⟨_, rfl⟩

/- HOL4: ∀xs ys a m.
    store_list a (xs ++ ys) m dm =
    case store_list a xs m dm of NONE => NONE | SOME m1 => store_list (a + bytes_in_word * n2w (LENGTH xs)) ys m1 dm -/
theorem store_list_APPEND {α : Type} [Nonempty α] (dm : word α → Prop) (xs : List (word_loc α)) (ys : List (word_loc α)) (a : word α) (m : word α → word_loc α) :
    store_list a (APPEND xs ys) m dm =
      match store_list a xs m dm with
      | none => none
      | some m1 => store_list (word_add a (word_mul bytes_in_word (n2w (LENGTH xs)))) ys m1 dm := by
  apply Option.ext
  intro v
  rw [data_to_word_memoryProof.store_list_append]
  cases store_list a xs m dm <;> simp

/- HOL4: ∀ws2 m dm m1.
    memory_rel c be ts refs n st m dm vars ∧ store_list nfree ws2 m dm = SOME m1 ∧
    FLOOKUP st NextFree = SOME (Word nfree) ∧ LENGTH ws2 ≤ n ⇒
    memory_rel c be ts refs n st m1 dm vars -/
theorem memory_rel_store_list_to_unused {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (n : Nat) (st : fmap store_name (word_loc α)) (vars : List (v × word_loc α)) (nfree : word α) (ws2 : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (m1 : word α → word_loc α) :
    memory_rel c be ts refs n st m dm vars ∧
        store_list nfree ws2 m dm = some m1 ∧ FLOOKUP st NextFree = some (Word nfree) ∧ LENGTH ws2 ≤ n →
      memory_rel c be ts refs n st m1 dm vars := by
  rintro ⟨h, hw, hf, hl⟩
  suffices aux : ∀ (i : Nat) (xs : List (word_loc α)) (mem : word α → word_loc α),
      memory_rel c be ts refs n st mem dm vars →
      store_list (word_add nfree (word_mul bytes_in_word (n2w i))) xs mem dm = some m1 →
      i + LENGTH xs ≤ n → memory_rel c be ts refs n st m1 dm vars by
    apply aux 0 ws2 m h
    · rwa [Aux.M19PartG.offset0]
    · simpa using hl
  intro i xs
  induction xs generalizing i with
  | nil =>
    intro mem hmem hstore _
    simp only [store_list, Option.some.injEq] at hstore
    exact hstore ▸ hmem
  | cons w xs ih =>
    intro mem hmem hstore hn
    obtain ⟨free, he, hw⟩ := data_to_word_memoryProof.memory_rel_write _ _ _ _ _ _ _ _ _ w hmem
    rw [hf] at he
    cases he
    simp only [LENGTH, List.length_cons] at hn
    obtain ⟨hd, hm⟩ := hw i (by omega)
    rw [store_list, if_pos hd, Aux.M19PartG.advance] at hstore
    exact ih (i+1) _ hm hstore (by unfold LENGTH; omega)

/- HOL4: ∀t7.
    get_vars (MAP adjust_var t7) (s1 with locals := insert 9 x9 (insert 7 x7 (insert 5 x5 (insert 1 x1 s1.locals)))) =
    get_vars (MAP adjust_var t7) s1 -/
theorem get_vars_delete_lemma {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (x9 : word_loc α) (x7 : word_loc α) (x5 : word_loc α) (x1 : word_loc α) (s1 : wordSem.state α β γ) (t7 : List Nat) :
    wordSem.get_vars (MAP adjust_var t7)
        { s1 with
          locals :=
            sptree.insert 9 x9
              (sptree.insert 7 x7 (sptree.insert 5 x5 (sptree.insert 1 x1 (wordSem.state.locals s1)))) } =
      wordSem.get_vars (MAP adjust_var t7) s1 := by
  induction t7 with
  | nil => rfl
  | cons i is ih =>
    simp only [MAP, List.map_cons, wordSem.get_vars, wordSem.get_var, Aux.lookup_insert, ih]
    unfold adjust_var
    simp only [show 2 * i + 2 ≠ 9 by omega, show 2 * i + 2 ≠ 7 by omega,
      show 2 * i + 2 ≠ 5 by omega, show 2 * i + 2 ≠ 1 by omega, if_false]

/- HOL4: (p * q) (fun2set (m,dm)) ⇒ (p * SEP_T) (fun2set (m,dm)) -/
theorem STAR_fun2set_IMP_SEP_T {α β : Type} [Nonempty α] [Nonempty β] (p : (α × β → Prop) → Prop) (q : (α × β → Prop) → Prop) (m : α → β) (dm : α → Prop) :
    STAR p q (fun2set (m, dm)) → STAR p SEP_T (fun2set (m, dm)) := by
  rintro ⟨u, w, hs, hp, _⟩
  exact ⟨u, w, hs, hp, trivial⟩

/- HOL4: memory_rel c s1.be ts x.refs sp s1.store m1 s1.mdomain ((Block ts' n' l',Word w_ptr)::(ZIP (ys7,ws1) ++ vars)) ∧
  startptr < LENGTH l' ∧ LENGTH ys7 = LENGTH ws1 ∧ good_dimindex (:α) ∧
  lookup (adjust_var a1) s1.locals = SOME (Word w_ptr) ∧ word_exp s1 (real_addr c (adjust_var a1)) = SOME (Word wx) ⇒
  memory_rel c s1.be ts x.refs sp s1.store m1 s1.mdomain
    ((Block ts' n' l',Word w_ptr)::
       (ZIP (ys7 ++ [l'❲startptr❳],ws1 ++ [m1 (wx + bytes_in_word + bytes_in_word * n2w startptr)]) ++ vars)) ∧
  wx + bytes_in_word + bytes_in_word * n2w startptr ∈ s1.mdomain -/
theorem IMP_memcopy_lemma {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (c : config) (s1 : wordSem.state α β γ) (ts : Nat) (x : dataSem.state δ ε) (sp : Nat) (m1 : word α → word_loc α) (ts' : Nat) (n' : Nat) (l' : List v) (w_ptr : word α) (ys7 : List v) (ws1 : List (word_loc α)) (vars : List (v × word_loc α)) (startptr : Nat) (a1 : Nat) (wx : word α) :
    memory_rel c (wordSem.state.be s1) ts (dataSem.state.refs x) sp (wordSem.state.store s1) m1 (wordSem.state.mdomain s1)
          ((v.Block ts' n' l', Word w_ptr) :: APPEND (ZIP (ys7, ws1)) vars) ∧
        startptr < LENGTH l' ∧
          LENGTH ys7 = LENGTH ws1 ∧
            good_dimindex α ∧
              lookup (adjust_var a1) (wordSem.state.locals s1) = some (Word w_ptr) ∧
                word_exp s1 (real_addr c (adjust_var a1)) = some (Word wx) →
      memory_rel c (wordSem.state.be s1) ts (dataSem.state.refs x) sp (wordSem.state.store s1) m1
          (wordSem.state.mdomain s1)
          ((v.Block ts' n' l', Word w_ptr) ::
            APPEND
              (ZIP
                (APPEND ys7 [EL startptr l'],
                  APPEND ws1 [m1 (word_add (word_add wx bytes_in_word) (word_mul bytes_in_word (n2w startptr)))]))
              vars) ∧
        IN (word_add (word_add wx bytes_in_word) (word_mul bytes_in_word (n2w startptr))) (wordSem.state.mdomain s1) := by
  rintro ⟨hm, hi, hl, hg, hp, he⟩
  obtain ⟨pw, addr, _, heq, haddr, hd, hm'⟩ :=
    data_to_word_memoryProof.memory_rel_El_any _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm, hg, hi⟩
  cases heq
  obtain ⟨_, _, _, _, _, _, hh, _⟩ := hm
  have ha := data_to_word_assign_commonProof.get_real_addr_lemma c _ s1 _ _ 
    ⟨hh.2.2.2.2.2.2.1, hg, hh.2.2.2.2.1, hp, haddr⟩
  rw [he] at ha
  cases ha
  refine ⟨?_, hd⟩
  rw [Aux.M19PartG.zipAppend _ _ _ _ hl]
  refine data_to_word_memoryProof.memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ ?_ hm'
  simp [MEM, APPEND, ZIP]
  grind

/- HOL4: ∀ys7 x wx ws1 w_ptr vars ts' ts startptr sp s1 other nfree n' m1 len l' k full_header c a1.
    memory_rel c s1.be ts x.refs sp s1.store m1 s1.mdomain ((Block ts' n' l',Word w_ptr)::(ZIP (ys7,ws1) ++ vars)) ∧
    (word_list nfree (Word full_header::ws1) * word_list_exists (nfree + bytes_in_word * n2w (SUC (LENGTH ws1))) k *
     other) (fun2set (m1,s1.mdomain)) ∧ len ≤ k ∧ good_dimindex (:α) ∧
    lookup (adjust_var a1) s1.locals = SOME (Word w_ptr) ∧ word_exp s1 (real_addr c (adjust_var a1)) = SOME (Word wx) ∧
    FLOOKUP s1.store NextFree = SOME (Word nfree) ∧ startptr + len ≤ LENGTH l' ∧ LENGTH ws1 + len < sp ∧
    LENGTH ys7 = LENGTH ws1 ⇒
    ∃m2 ws2.
      memcopy len (wx + bytes_in_word + bytes_in_word * n2w startptr) (nfree + bytes_in_word * n2w (LENGTH ws1 + 1)) m1
        s1.mdomain = SOME m2 ∧ (word_list nfree (Word full_header::(ws1 ++ ws2)) * SEP_T) (fun2set (m2,s1.mdomain)) ∧
      LENGTH ws2 = len ∧
      memory_rel c s1.be ts x.refs sp s1.store m2 s1.mdomain
        (ZIP (ys7 ++ TAKE len (DROP startptr l'),ws1 ++ ws2) ++ vars) -/
theorem IMP_memcopy {α γ δ ε φ : Type} [Nonempty α] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty φ] (ys7 : List v) (x : dataSem.state ε φ) (wx : word α) (ws1 : List (word_loc α)) (w_ptr : word α) (vars : List (v × word_loc α)) (ts' : Nat) (ts : Nat) (startptr : Nat) (sp : Nat) (s1 : wordSem.state α γ δ) (other : (word α × word_loc α → Prop) → Prop) (nfree : word α) (n' : Nat) (m1 : word α → word_loc α) (len : Nat) (l' : List v) (k : Nat) (full_header : word α) (c : config) (a1 : Nat) :
    memory_rel c (wordSem.state.be s1) ts (dataSem.state.refs x) sp (wordSem.state.store s1) m1 (wordSem.state.mdomain s1)
          ((v.Block ts' n' l', Word w_ptr) :: APPEND (ZIP (ys7, ws1)) vars) ∧
        STAR
            (STAR (word_list nfree (Word full_header :: ws1))
              (word_list_exists (word_add nfree (word_mul bytes_in_word (n2w (Nat.succ (LENGTH ws1))))) k))
            other (fun2set (m1, wordSem.state.mdomain s1)) ∧
          len ≤ k ∧
            good_dimindex α ∧
              lookup (adjust_var a1) (wordSem.state.locals s1) = some (Word w_ptr) ∧
                word_exp s1 (real_addr c (adjust_var a1)) = some (Word wx) ∧
                  FLOOKUP (wordSem.state.store s1) NextFree = some (Word nfree) ∧
                    startptr + len ≤ LENGTH l' ∧ LENGTH ws1 + len < sp ∧ LENGTH ys7 = LENGTH ws1 →
      ∃ m2 ws2,
        memcopy len (word_add (word_add wx bytes_in_word) (word_mul bytes_in_word (n2w startptr)))
              (word_add nfree (word_mul bytes_in_word (n2w (LENGTH ws1 + 1)))) m1 (wordSem.state.mdomain s1) =
            some m2 ∧
          STAR (word_list nfree (Word full_header :: APPEND ws1 ws2)) SEP_T (fun2set (m2, wordSem.state.mdomain s1)) ∧
            LENGTH ws2 = len ∧
              memory_rel c (wordSem.state.be s1) ts (dataSem.state.refs x) sp (wordSem.state.store s1) m2
                (wordSem.state.mdomain s1) (APPEND (ZIP (APPEND ys7 (TAKE len (DROP startptr l')), APPEND ws1 ws2)) vars) := by
  induction len generalizing ys7 ws1 startptr m1 k with
  | zero =>
    rintro ⟨hm, hs, _⟩
    rw [Aux.M12PartD.g_star_assoc] at hs
    refine ⟨m1, [], ?_, ?_, rfl, ?_⟩
    · rw [memcopy, if_pos rfl]
    · simp only [APPEND, List.append_nil]
      exact STAR_fun2set_IMP_SEP_T _ _ _ _ hs
    · simp only [TAKE, List.take_zero, APPEND, List.append_nil]
      exact data_to_word_memoryProof.memory_rel_tl _ _ _ _ _ _ _ _ _ _ hm
  | succ len ih =>
    rintro ⟨hm, hs, hk, hg, hp, he, hf, hi, hsp, hl⟩
    obtain ⟨hm', hd⟩ := IMP_memcopy_lemma c s1 ts x sp m1 ts' n' l' w_ptr ys7 ws1 vars
      startptr a1 wx ⟨hm, by omega, hl, hg, hp, he⟩
    let src := word_add (word_add wx bytes_in_word) (word_mul bytes_in_word (n2w startptr))
    let dst := word_add nfree (word_mul bytes_in_word (n2w (LENGTH ws1 + 1)))
    let w := m1 src
    obtain ⟨f, hf', hw⟩ := data_to_word_memoryProof.memory_rel_write _ _ _ _ _ _ _ _ _ w hm'
    rw [hf] at hf'
    cases hf'
    obtain ⟨hd', hm''⟩ := hw (LENGTH ws1 + 1) (by omega)
    rw [Aux.M12PartD.star_mid] at hs
    obtain ⟨m', hstore, hs'⟩ := IMP_store_list_SOME [w] dst k m1 _ _ ⟨hs, by simp [LENGTH]; omega⟩
    rw [store_list, if_pos hd', store_list] at hstore
    cases hstore
    rw [← Aux.M12PartD.star_mid, ← Aux.M12PartD.g_star_assoc (word_list nfree _)] at hs'
    have hnew : STAR (STAR (word_list nfree (Word full_header :: (ws1 ++ [w])))
        (word_list_exists (word_add nfree (word_mul bytes_in_word (n2w (Nat.succ (LENGTH (ws1 ++ [w])))))) (k-1)))
        other (fun2set (UPDATE dst w m1, s1.mdomain)) := by
      rw [← List.cons_append, Aux.M12PartD.g_word_list_append, BitVec.mul_comm (n2w _)]
      simp only [LENGTH, List.length_cons, List.length_append, List.length_nil, Nat.zero_add] at *
      have heq : word_add dst (word_mul bytes_in_word (n2w 1)) =
          word_add nfree (word_mul bytes_in_word (n2w (ws1.length + 1 + 1))) := by
        rw [← Aux.M19PartG.advance nfree]
        simp [word_add, word_mul, n2w, dst, LENGTH]
      rw [heq] at hs'
      exact hs'
    obtain ⟨m2, ws2, hcopy, hstar, hlen, hmem⟩ :=
      ih (ys7 ++ [EL startptr l']) (ws1 ++ [w]) (startptr+1) (UPDATE dst w m1) (k-1)
        ⟨hm'', hnew, by omega, hg, hp, he, hf, by omega,
          by simp [LENGTH] at *; omega, by simp [LENGTH] at *; omega⟩
    refine ⟨m2, w :: ws2, ?_, ?_, ?_, ?_⟩
    · rw [memcopy, if_neg (Nat.succ_ne_zero _), if_pos ⟨hd, hd'⟩]
      simp only [LENGTH, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hcopy
      rw [Aux.M19PartG.advance, Aux.M19PartG.advance]
      exact hcopy
    · simpa [APPEND] using hstar
    · simpa [LENGTH] using hlen
    · rw [Aux.M19PartG.takeDropStep _ _ _ hi]
      simpa [APPEND] using hmem

/- HOL4: ODD n ⇒ cut_envs (adjust_sets names) (insert n w t) = cut_envs (adjust_sets names) t -/
theorem cut_envs_adjust_sets_insert_ODD {α : Type} [Nonempty α] (n : Nat) (names : spt Unit) (w : α) (t : spt α) :
    ODD n → cut_envs (adjust_sets names) (sptree.insert n w t) = cut_envs (adjust_sets names) t := by
  exact data_to_word_gcProof.cut_envs_adjust_sets_insert_ODD n names w t

/- HOL4: x ∈ domain (adjust_set the_names) ⇒ ∃xa. x = adjust_var xa ∧ xa ∈ domain the_names -/
theorem IN_domain_adjust_set_IMP {α : Type} [Nonempty α] (x : Nat) (the_names : spt α) :
    IN x (domain (adjust_set the_names)) → ∃ xa, x = adjust_var xa ∧ IN xa (domain the_names) := by
  intro h
  have he := (Aux.EVEN_iff x).mp (data_to_word_gcProof.domain_adjust_set_EVEN _ _ h)
  obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).mp h
  rw [data_to_word_gcProof.lookup_adjust_set] at hw
  split at hw
  · contradiction
  next hn =>
    split at hw
    next hm =>
      refine ⟨_, ?_, hm⟩
      have hz : x ≠ 0 := fun e => hn (.inr e)
      unfold adjust_var
      omega
    · contradiction

/- HOL4: (∃tag. op = BlockOp (ConsExtend tag)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_ConsExtend {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ tag, op = BlockOp (ConsExtend tag)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  have hfields : Aux.M19PartG.FieldSpec α γ ffi := by
    intro conf st u stamp old xs ys ws i len ro full w hm hw hg hsh hi hlen hsp
    obtain ⟨free,curr,other,hf,hcurr,hstar⟩ := memory_rel_IMP_free_space _ _ _ _ _ _ _ _ _ hm
    obtain ⟨wx,haddr⟩ := word_exp_real_addr_some_value u curr (adjust_var ro) w conf ⟨hcurr,hw,hg,hsh⟩
    have hfit : LENGTH (Word (n2w full) :: ws) ≤ st.space := by
      simp only [LENGTH,List.length_cons]
      omega
    obtain ⟨m1,hstore,hseg⟩ := IMP_store_list_SOME (Word (n2w full) :: ws) free st.space u.memory
      u.mdomain other ⟨hstar,hfit⟩
    have hm' := memory_rel_store_list_to_unused _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hstore,hf,hfit⟩
    obtain ⟨m2,ws2,hcopy,hnew,hl,hm2⟩ := IMP_memcopy ys st wx ws w (Aux.M19PartG.roots st u)
      stamp (THE st.tstamps) i st.space u other free old m1 len xs (st.space - (ws.length+1))
      (n2w full) conf ro ⟨hm',hseg,by omega,hg,hw,haddr,hf,hi,hsp,hlen⟩
    exact ⟨free,curr,wx,m1,m2,ws2,hf,hcurr,haddr,hstore,hcopy,hnew,hl,hm2⟩
  have hcopy : Aux.M19PartG.CopySpec α γ ffi := MemCopy_thm
  rintro ⟨tag,rfl⟩ ⟨h,hn,hc,hv,ht,ha⟩
  cases names_opt with
  | none => simp [op_requires_names,dataLang.op_space_reset] at hn
  | some names =>
    obtain ⟨d,hd,rfl⟩ := Aux.M19PartG.narrow hc
    obtain ⟨ts,hts⟩ := data_to_word_assign_commonProof.state_rel_IMP_tstamps _ _ _ _ _ _ _ h
    obtain ⟨stamp,old,xs,i,len,total,ys,rfl,hi,he,hne,rfl,rfl⟩ :=
      Aux.M19PartG.extendApp (x := {s with locals := d}) (ts := ts) hts ha
    obtain ⟨ll,hwide,hd',hall⟩ := Aux.M19PartG.wide hd hv
    have hv' := get_vars_cut_env _ _ _ _ _ ⟨hwide,hv,hall⟩
    exact Aux.M19PartG.extend hcopy hfields h ht hv hi he hne hd hwide hd' hv' hts tag n l dest

/- HOL4: (∃tag. op = BlockOp (Cons tag)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Cons {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ tag, op = BlockOp (Cons tag)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨tag, rfl⟩ ⟨h, hn, hc, hv, _, ha⟩
  obtain ⟨rfl, hsp, haux⟩ := Aux.M19PartG.simpleApp hn hc ha
    (by simp [op_requires_names, dataLang.op_space_reset]) (by simp)
  obtain ⟨ts, ht⟩ := data_to_word_assign_commonProof.state_rel_IMP_tstamps _ _ _ _ _ _ _ h
  let base := Aux.M19PartG.afterSpace s (BlockOp (Cons tag)) vals
  have ht' : base.tstamps = some ts := ht
  obtain ⟨rfl, safe, hsafe, rfl⟩ := Aux.M19PartG.consApp ht' haux
  obtain ⟨ws, hw, hlen, hvlen, hm⟩ := Aux.M19PartG.getRoots h hv
  rw [ht, THE] at hm
  have hg := h.2.2.2.2.2.2.2.1
  have hmax := Aux.M19PartG.stackAfter s (BlockOp (Cons tag)) vals
  obtain ⟨har, hl⟩ := Aux.M19PartG.archSize h
  have hnil : args = [] ↔ vals = [] := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hlen, hvlen]
  change Aux.M19PartG.correct c l1 l2 dest locs (v.Block (if vals = [] then 0 else ts) tag vals)
    {base with tstamps := some (if vals = [] then ts else ts+1), safe_for_space := safe}
    (data_to_word.assign_Cons c l dest tag args).1 t
  by_cases hem : args = [] ∧ ¬is_exn_tag tag
  · have he := hnil.mp hem.1
    simp only [data_to_word.assign_Cons, if_pos hem, he, if_true]
    split
    next hu =>
      have hd : tag < dimword α / 4 := by
        rw [data_to_word_gcProof.state_rel_arch_width _ _ _ _ _ _ _ h] at hu
        exact hu
      have hm0 := Aux.M19PartG.rootMem h
      rw [ht, THE] at hm0
      have hm' := data_to_word_memoryProof.memory_rel_Cons_empty _ _ _ _ _ _ _ _ _ tag
        ⟨hm0,hd,hem.2,hg⟩
      have heval : evaluate (Assign (adjust_var dest) (Const (Int.ofNat (2*tag))),t) =
          (none, wordSem.set_var (adjust_var dest) (Word (data_to_word_memoryProof.BlockNil tag)) t) := by
        rw [evaluate,word_exp,Aux.M19PartG.blockNilVal tag hg]
      apply Aux.M19PartG.success heval
      refine Aux.M19PartG.finish h dest _ _ s.refs (some ts) base.space _ safe t.memory t.store
        (sptree.insert (adjust_var dest) (Word (data_to_word_memoryProof.BlockNil tag)) t.locals)
        (by trivial) hmax (.inl rfl) (by simp [Aux.lookup_insert,adjust_var]) (fun _ => rfl) ?_
      have hbase : base.space = s.space := by
        change s.space - data_space.op_space_req (BlockOp (Cons tag)) vals.length = _
        simp [data_space.op_space_req,he,hem.2]
      rw [hbase]
      exact hm'
    next hu =>
      apply Aux.M19PartG.giveUp h
      · exact hmax
      intro he'
      have hh : dataSem.lim_safe s.limits (BlockOp (Cons tag)) vals := (hsafe he').1.1
      simp [dataSem.lim_safe,he,hem.2,har] at hh
      omega
  · have hne : ¬(vals = [] ∧ ¬is_exn_tag tag) := fun e => hem ⟨hnil.mpr e.1,e.2⟩
    have hr : data_space.op_space_req (BlockOp (Cons tag)) vals.length = ws.length + 1 := by
      simp [data_space.op_space_req,hne,← hvlen]
    rw [hr] at hsp
    cases hh : encode_header c (4*tag) ws.length with
    | none =>
      simp only [data_to_word.assign_Cons, if_neg hem, hlen, hh]
      apply Aux.M19PartG.giveUp h
      · exact hmax
      intro he
      have hlim : dataSem.lim_safe s.limits (BlockOp (Cons tag)) vals := (hsafe he).1.1
      rw [dataSem.lim_safe, if_neg hne, har, hl] at hlim
      simp only [LENGTH, hvlen] at hlim
      rw [encode_header, if_pos ⟨hlim.2.2.2,hlim.2.2.1,hlim.2.1,hlim.1⟩] at hh
      contradiction
    | some hd =>
      obtain ⟨free,curr,m1,hf,hcurr,hstore,hmem⟩ := data_to_word_memoryProof.memory_rel_Cons1
        c t.be ts s.refs s.space t.store t.memory t.mdomain vals ws (Aux.M19PartG.roots s t) tag hd
        ⟨hm,hvlen,fun he => Classical.byContradiction fun hn => hne ⟨he,hn⟩,hh,hsp,hg⟩
      apply Aux.M19PartG.success (Aux.M19PartG.consEval h args ws tag hd l dest free curr m1
        hw hlen hem hh hf hcurr hstore)
      refine Aux.M19PartG.allocated h dest _ (data_to_word_memoryProof.make_cons_ptr c (free-curr)
        tag ws.length) s.refs _ base.space _ safe m1 _ _ hmax ?_ ?_ ?_
      · simp [Aux.lookup_insert]
      · intro k hk
        simp [IN,LIST_TO_SET] at hk
        simp [Aux.M19PartG.tmp,wordSem.set_var,Aux.lookup_insert,hk.1,hk.2.1,hk.2.2]
      · have hb : base.space = s.space - (ws.length+1) := by
          change s.space - data_space.op_space_req (BlockOp (Cons tag)) vals.length = _
          rw [hr]
        rw [hb]
        exact hmem

/- HOL4: ∀ws m a m1 free.
    store_list free (MAP (const_word c a) ws) m dm = SOME m1 ⇒
    const_addresses free ws dm ∧
    const_writes free (a ≪ (shift_length c − shift (dimindex (:α)))) (MAP (λ(b,i). (b,i2w i)) ws) m = m1 -/
theorem store_list_word_cond_add_IMP {α : Type} [Nonempty α] (c : config) (dm : word α → Prop) (ws : List (Prop × Int)) (m : word α → word_loc α) (a : word α) (m1 : word α → word_loc α) (free : word α) :
    store_list free (MAP (const_word c a) ws) m dm = some m1 →
      const_addresses free ws dm ∧
        const_writes free (word_lsl a (shift_length c - word_shift (dimindex α))) (MAP (fun (b, i) => (b, i2w i)) ws) m =
          m1 := by
  induction ws generalizing free m with
  | nil => simp [MAP, store_list, const_addresses, const_writes]
  | cons w ws ih =>
    obtain ⟨b, i⟩ := w
    simp only [MAP, List.map_cons, store_list, const_addresses, const_writes]
    split
    next h =>
      intro hs
      obtain ⟨ht, hw⟩ := ih _ _ hs
      refine ⟨⟨h, ht⟩, ?_⟩
      unfold const_word data_to_word_memoryProof.word_cond_add at hw
      by_cases hb : b <;> simp only [hb, if_true, if_false] at hw ⊢ <;> exact hw
    · simp

/- HOL4: ∀r1 r2 r3 vs w s free m dm m1.
    store_list free (MAP (const_word c a) vs) m dm = SOME m1 ∧ m = s.memory ∧ dm = s.mdomain ∧
    ALL_DISTINCT [r1; r2; r3] ∧ lookup r2 s.locals = SOME (Word free) ∧
    lookup r3 s.locals = SOME (Word (a ≪ (shift_length c − shift (dimindex (:α))))) ⇒
    ∃ll.
      evaluate (StoreAnyConsts r1 r2 r3 vs w,s) =
      (NONE,
       s with <|memory := m1; locals := ll; store := s.store⟨NextFree ↦ Word (free + bytes_in_word * n2w (LENGTH vs))⟩|>) ∧
      lookup r1 ll = SOME (const_word c a w) ∧ ∀n. ¬MEM n [r1; r2; r3] ⇒ lookup n ll = lookup n s.locals -/
theorem evaluate_StoreAnyConsts {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (a : word α) (r1 : Nat) (r2 : Nat) (r3 : Nat) (vs : List (Prop × Int)) (w : Prop × Int) (s : wordSem.state α γ ffi) (free : word α) (m : word α → word_loc α) (dm : word α → Prop) (m1 : word α → word_loc α) :
    store_list free (MAP (const_word c a) vs) m dm = some m1 ∧
        m = wordSem.state.memory s ∧
          dm = wordSem.state.mdomain s ∧
            ALL_DISTINCT [r1, r2, r3] ∧
              lookup r2 (wordSem.state.locals s) = some (Word free) ∧
                lookup r3 (wordSem.state.locals s) = some (Word (word_lsl a (shift_length c - word_shift (dimindex α)))) →
      ∃ ll,
        evaluate (StoreAnyConsts r1 r2 r3 vs w, s) =
            (none,
              { s with
                locals := ll,
                store :=
                  FUPDATE (wordSem.state.store s)
                    (NextFree, Word (word_add free (word_mul bytes_in_word (n2w (LENGTH vs))))),
                memory := m1 }) ∧
          lookup r1 ll = some (const_word c a w) ∧
            ∀ (n : Nat), ¬IN n (LIST_TO_SET [r1, r2, r3]) → lookup n ll = lookup n (wordSem.state.locals s) := by
  rintro ⟨hs, rfl, rfl, hdist, h2, h3⟩
  obtain ⟨ha, hw⟩ := store_list_word_cond_add_IMP c _ _ _ a _ _ hs
  simp [ALL_DISTINCT] at hdist
  obtain ⟨⟨h12, h13⟩, h23⟩ := hdist
  obtain ⟨b, i⟩ := w
  cases vs with
  | nil =>
    simp [MAP, store_list] at hs
    clear hw
    subst m1
    refine ⟨sptree.insert r1 (const_word c a (b,i)) s.locals, ?_, by simp [Aux.lookup_insert], ?_⟩
    · simp only [LENGTH, List.length_nil, Aux.M19PartG.offset0]
      by_cases hb : b <;>
        simp [StoreAnyConsts, hb, evaluate, wordSem.fix_clock, word_exp, wordSem.get_var, h2, h3,
          wordSem.set_store, wordSem.the_words, wordSem.word_op, wordSem.set_var, const_word,
          data_to_word_memoryProof.word_cond_add, word_add, n2w]
    · simp [IN, LIST_TO_SET, Aux.lookup_insert]; grind
  | cons u us =>
    let base := sptree.delete r2 (sptree.delete r3 s.locals)
    let off := word_lsl a (shift_length c - word_shift (dimindex α))
    let last := word_add free (word_mul bytes_in_word (n2w (LENGTH (u :: us))))
    refine ⟨sptree.insert r1 (const_word c a (b,i))
      (sptree.insert r2 (Word last) (sptree.insert r3 (Word off) base)), ?_,
      by simp [Aux.lookup_insert], ?_⟩
    · by_cases hb : b <;>
        simp [StoreAnyConsts, hb, evaluate, wordSem.fix_clock, word_exp, wordSem.get_var, h2, h3,
          wordSem.set_store, wordSem.the_words, wordSem.word_op, wordSem.set_var, wordSem.unset_var,
          const_word, data_to_word_memoryProof.word_cond_add, Aux.lookup_insert, Ne.symm h23,
          ha, base, off, last, word_add, n2w, LENGTH] <;> exact hw
    · simp [IN, LIST_TO_SET, Aux.lookup_insert, Aux.lookup_delete, base]; grind

/- HOL4: do_build_const parts x (SOME ts) = (v,vs,ts1) ⇒ ∃ts2. ts1 = SOME ts2 -/
theorem do_build_const_IMP_SOME {α : Type} [Nonempty α] (parts : List const_part) (x : spt (ref α)) (ts : Nat) (v : dataSem.v) (vs : spt (ref α)) (ts1 : Option Nat) :
    do_build_const parts x (some ts) = (v, vs, ts1) → ∃ ts2, ts1 = some ts2 := by
  unfold do_build_const
  generalize (fun _ : Nat => dataSem.v.Number (int_of_num 0)) = m
  generalize (0 : Nat) = j
  induction parts generalizing x ts m j with
  | nil => simp [dataSem.do_build]; grind
  | cons p ps ih =>
    rw [dataSem.do_build]
    cases p <;> simp only [dataSem.do_part] <;> try apply ih
    split <;> apply ih

/- HOL4: (2 ** n ≤ 3 ⇒ n < 2) ∧ (2 ** n ≤ 2 ⇒ n < 2) ∧ (2 ** n ≤ 1 ⇒ n < 1) -/
theorem TWO_POW_LEMMA (n : Nat) : (2 ^ n ≤ 3 → n < 2) ∧ (2 ^ n ≤ 2 → n < 2) ∧ (2 ^ n ≤ 1 → n < 1) := by
  have h (k : Nat) (hk : k ≤ n) := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h1 := h 1
  have h2 := h 2
  omega

/- HOL4: good_dimindex (:α) ⇒ bignum_size (dimindex (:α) = 64) i = LENGTH (n2mw (Num (ABS i))) + 1 -/
theorem bignum_size {α : Type} [Nonempty α] (i : Int) :
    good_dimindex α → bignum_size (dimindex α = 64) i = LENGTH (n2mw (Num (ABS i)) : List (word α)) + (1 : Nat) := by
  intro hg
  unfold dataSem.bignum_size
  rw [Nat.add_comm]
  congr 1
  generalize Num (ABS i) = n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [dataSem.bignum_digits, n2mw]
    by_cases hn : n = 0
    · simp [hn, LENGTH]
    have hl : 1 < dimword α := by
      unfold dimword
      rcases hg with h | h <;> rw [h] <;> decide
    have H := ih (n / dimword α) (Nat.div_lt_self (by omega) hl)
    simp only [hn, if_false, LENGTH, List.length_cons, Nat.add_comm 1]
    unfold dimword at H ⊢
    rcases hg with h | h <;> simp [h, LENGTH] at H ⊢ <;> exact H

/- HOL4: ∀parts off m aa t s.
    parts_to_words c m aa parts off = NONE ∧ good_dimindex (:α) ∧ heap_in_memory_store heap a sp sp1 gens c t.store t.memory t.mdomain limit ⇒
    limits_inv s.limits (FLOOKUP t.store HeapLength) t.stack_limit c.len_size c.has_fp_ops c.has_fp_tern ⇒
    EXISTS ($¬ ∘ lim_safe_part s.limits) parts -/
theorem parts_to_words_NONE {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (c : config) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (limit : Nat) (parts : List const_part) (off : Int) (m : spt (Prop × Int)) (aa : Nat) (t : wordSem.state α γ ffi) (s : dataSem.state γ ffi) :
    parts_to_words c m aa parts off = none ∧
        good_dimindex α ∧
          heap_in_memory_store heap a sp sp1 gens c (wordSem.state.store t) (wordSem.state.memory t)
            (wordSem.state.mdomain t) limit →
      limits_inv (dataSem.state.limits s) (FLOOKUP (wordSem.state.store t) HeapLength) (wordSem.state.stack_limit t)
          (data_to_word.recordtype.config.seldef.len_size c) (data_to_word.recordtype.config.seldef.has_fp_ops c)
          (data_to_word.recordtype.config.seldef.has_fp_tern c) →
        EXISTS ((fun x => ¬x) ∘ lim_safe_part (dataSem.state.limits s)) parts := by
  rintro ⟨hn, hg, hh⟩ hlim
  have ha : arch_width_bits c.arch_width = dimindex α := hh.2.2.2.2.1
  have hb : c.len_size + 9 < arch_width_bits c.arch_width := ha.symm ▸ hh.2.2.2.2.2.1
  have hl : s.limits.length_limit = c.len_size := hlim.2.1
  have he : s.limits.arch_64_bit = (arch_width_bits c.arch_width = 64) := by
    rw [ha]
    exact hlim.2.2.1
  have hd (i : Int) : dataSem.bignum_size s.limits.arch_64_bit i =
      (if c.arch_width = Arch32 then (n2mw i.natAbs : List word32).length
       else (n2mw i.natAbs : List word64).length) + 1 := by
    rw [he]
    cases c.arch_width
    · have h := bignum_size (α := Fin 32) i (.inl Aux.dimindex_32)
      rw [Aux.dimindex_32, Aux.M19PartG.numAbs] at h
      simpa [arch_width_bits, LENGTH] using h
    · have h := bignum_size (α := Fin 64) i (.inr Aux.dimindex_64)
      rw [Aux.dimindex_64, Aux.M19PartG.numAbs] at h
      simpa [arch_width_bits, LENGTH] using h
  induction parts generalizing m aa off with
  | nil => simp [parts_to_words] at hn
  | cons p ps ih =>
    rw [EXISTS]
    by_cases hp : lim_safe_part s.limits p
    · right
      obtain ⟨⟨w, ws⟩, hw⟩ := Aux.M19PartG.partSome c _ m p off hb hl he hd hp
      rw [parts_to_words, hw] at hn
      simp only at hn
      split at hn
      next h => exact ih _ _ _ h
      · contradiction
    · exact .inl hp

/- HOL4: (∃parts. op = BlockOp (Build parts)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Build {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ parts, op = BlockOp (Build parts)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨parts, rfl⟩ ⟨h, hn, hc, _, _, ha⟩
  obtain ⟨rfl, hspace, haux⟩ := Aux.M19PartG.simpleApp hn hc ha
    (by simp [op_requires_names, dataLang.op_space_reset]) (by simp)
  obtain ⟨rfl, refs, ts', hb, rfl⟩ := Aux.M19PartG.buildApp haux
  let base := Aux.M19PartG.afterSpace s (BlockOp (Build parts)) []
  change do_build_const parts s.refs s.tstamps = (v,refs,ts') at hb
  change Aux.M19PartG.correct c l1 l2 dest locs v {base with refs := refs, tstamps := ts'}
    (data_to_word.assign_Build c n l dest none parts).1 t
  have hm := Aux.M19PartG.rootMem h
  have hg := h.2.2.2.2.2.2.2.1
  have hmax := Aux.M19PartG.stackAfter s (BlockOp (Build parts)) []
  cases hp : data_to_word.const_parts_to_words c parts with
  | none =>
    simp only [data_to_word.assign_Build, hp]
    apply Aux.M19PartG.giveUp h
    · exact hmax
    intro hs
    have hall : EVERY (lim_safe_part s.limits) parts := hs.1.1
    obtain ⟨heap, limit, a, sp, sp1, gens, hh, _⟩ := hm
    have hbad := parts_to_words_NONE c heap a sp sp1 gens limit parts 0 LN 0 t s
      ⟨hp,hg,hh⟩ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact Aux.M19PartG.badPart _ _ hbad hall
  | some pair =>
    obtain ⟨w,ws⟩ := pair
    obtain ⟨ts,ht⟩ := data_to_word_assign_commonProof.state_rel_IMP_tstamps _ _ _ _ _ _ _ h
    rw [ht] at hb hm
    obtain ⟨ts1,rfl⟩ := do_build_const_IMP_SOME _ _ _ _ _ _ hb
    obtain ⟨free,curr,_,hf,hcurr,_⟩ := memory_rel_IMP_free_space _ _ _ _ _ _ _ _ _ hm
    obtain ⟨m1, hm1, hw⟩ := data_to_word_memoryProof.memory_rel_do_build_const
      parts s.refs ts v refs ts1 c w ws t.be s.space t.store t.memory t.mdomain
      (Aux.M19PartG.roots s t) free curr ⟨hb,hp,hm,hspace,hf,hcurr,hg⟩
    let t' := Aux.M19PartG.buildStart c free curr t
    have hd := Aux.M19PartG.adjusted dest
    obtain ⟨ll, he, hw', hl⟩ := evaluate_StoreAnyConsts c (word_sub free curr) (adjust_var dest) 1 3 ws w
      t' free t.memory t.mdomain m1 ⟨hw,rfl,rfl,by simp [ALL_DISTINCT,hd.2.1,hd.2.2],
        by simp [t', Aux.M19PartG.buildStart,wordSem.set_var,Aux.lookup_insert],
        by simp [t', Aux.M19PartG.buildStart,wordSem.set_var,Aux.lookup_insert,Aux.M19PartG.shifted,word_sub]⟩
    have hev := Aux.M19PartG.buildEval c parts n l dest t free curr ws w hp
      (data_to_word_gcProof.state_rel_arch_width _ _ _ _ _ _ _ h) h.2.2.2.2.2.2.2.2.1 hf hcurr
    apply Aux.M19PartG.success (hev.trans he)
    refine Aux.M19PartG.allocated h dest v _ refs ts1 base.space base.stack_max base.safe_for_space
      m1 _ ll hmax hw' ?_ ?_
    · intro k hk
      rw [hl k hk]
      simp [IN, LIST_TO_SET] at hk
      simp [t', Aux.M19PartG.buildStart, wordSem.set_var, Aux.lookup_insert,hk.2.1,hk.2.2]
    · refine data_to_word_memoryProof.memory_rel_less_space _ _ _ _ _ _ _ _ _ _ ⟨hm1, ?_⟩
      exact Nat.sub_le_sub_left (data_to_word_memoryProof.const_parts_to_words_LENGTH _ _ _ _ hp) _

/- HOL4: (b1 ⇒ x) ∧ (b2 ⇒ x) ⇒ b1 ∨ b2 ⇒ x -/
theorem join_lemma (b1 : Prop) (x : Prop) (b2 : Prop) : (b1 → x) ∧ (b2 → x) → b1 ∨ b2 → x := by
  exact fun h d => d.elim h.1 h.2

/- HOL4: op = BlockOp BoolNot ∨ (∃test. op = BlockOp (BoolTest test)) ∨ op = BlockOp BoundsCheckBlock ∨ (∃parts. op = BlockOp (Build parts)) ∨
  (∃tag. op = BlockOp (Cons tag)) ∨ (∃tag. op = BlockOp (ConsExtend tag)) ∨ (∃n. op = BlockOp (ElemAt n)) ∨ op = BlockOp Equal ∨
  (∃p. op = BlockOp (EqualConst p)) ∨ (∃tag. op = BlockOp (FromList tag)) ∨ (∃len. op = BlockOp (LenEq len)) ∨ op = BlockOp LengthBlock ∨
  op = BlockOp ListAppend ∨ op = BlockOp PolyCompare ∨ (∃tag. op = BlockOp (TagEq tag)) ∨ (∃tag len. op = BlockOp (TagLenEq tag len)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧
  t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒ r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem imp_assign {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (op = BlockOp BoolNot ∨
        (∃ test, op = BlockOp (BoolTest test)) ∨
          op = BlockOp BoundsCheckBlock ∨
            (∃ parts, op = BlockOp (Build parts)) ∨
              (∃ tag, op = BlockOp (Cons tag)) ∨
                (∃ tag, op = BlockOp (ConsExtend tag)) ∨
                  (∃ n, op = BlockOp (ElemAt n)) ∨
                    op = BlockOp closLang.Equal ∨
                      (∃ p, op = BlockOp (EqualConst p)) ∨
                        (∃ tag, op = BlockOp (FromList tag)) ∨
                          (∃ len, op = BlockOp (LenEq len)) ∨
                            op = BlockOp LengthBlock ∨
                              op = BlockOp ListAppend ∨
                                op = BlockOp PolyCompare ∨
                                  (∃ tag, op = BlockOp (TagEq tag)) ∨ ∃ tag len, op = BlockOp (TagLenEq tag len)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  · exact assign_BoolNot op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_BoolTest op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_BoundsCheckBlock op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_Build op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_Cons op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_ConsExtend op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_ElemAt op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_Equal op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_EqualConst op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_FromList op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_LenEq op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_LengthBlock op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_ListAppend op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_PolyCompare op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_TagEq op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_TagLenEq op c l1 l2 s t locs names_opt x args vals v s2 n l dest h

/- HOL4: (∃b. op = BlockOp b) ∧ op ≠ BlockOp PtrEqual ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_BlockOp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ b, op = BlockOp b) ∧ ¬op = BlockOp PtrEqual →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨⟨b, rfl⟩, hn⟩
  cases b <;> try solve | apply imp_assign; simp_all
  case Constant cst =>
    rintro ⟨_, _, _, _, _, ha⟩
    unfold do_app at ha
    split at ha
    · contradiction
    split at ha
    · contradiction
    split at ha
    · contradiction
    change semanticPrimitives.Rerr _ = Rval _ at ha
    contradiction

end data_to_word_assign_blockProof
