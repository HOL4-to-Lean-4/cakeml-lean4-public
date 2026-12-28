import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Proofs.DataToWordProofDefs
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Proofs.WordToWordProof
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Proofs.DataToWordBignumProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignIntProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignWordProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignBlockProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignGlobProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignMemProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignThunkProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignMiscProof
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.WordConvsProof
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.WordToWord
import CakeML.Aux.M19PartM.Locals
import CakeML.Aux.M19PartN.Lift
import CakeML.Aux.M19PartN.Bridge
import CakeML.Aux.M19PartN.Initial
import CakeML.Aux.M19PartN.Pop
import CakeML.Aux.M19PartN.Force

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_wordProof
open HOL
open asm (Arch32 Arch64 arch_bytes arch_width arch_width_bits arch_wordsize architecture asm_config)
open ast (Evaluated thunk_mode)
open backendProps (option_le)
open backend_common (bytes_to_mlstring data_num_stubs metadata)
open bvlSem (ref)
open closLang (BlockOp Install PtrEqual block_op op)
open dataLang (op_requires_names)
open dataProps (zero_limits)
open dataSem (cut_state_opt data_lang_safe_for_space do_app do_space get_vars initial_state limits stack v)
open data_to_word (None adjust_sets adjust_var assign comp compile_part conf_ok config gc_kind)
open data_to_word_gcProof (adjust_set alloc_size code_rel init_store_ok join_env mk_loc ptr_eq_link state_rel)
open data_to_word_memoryProof (get_real_addr memory_rel tag v_inv word_addr word_ptr_eq)
open ffi (Fail behaviour ffi_state final_event io_event)
open gc_shared (heap_address heap_element)
open misc (good_dimindex)
open mlstring (mlstring)
open semanticPrimitives (Rabort Rerr Rtype_error Rval abort error_result)
open semanticsProps (extend_with_resource_limit extend_with_resource_limit')
open sptree (domain fromAList inter lookup toAList)
open stackLang (store_name)
open wordProps (inc_clock)
open wordSem (Exception FinalFFI Loc NotEnoughSpace Result TimeOut Word buffer jump_exc stack_frame upper_w2w word_lang_safe_for_space word_loc)
open word_gcFunctions (word_gc_fun)
open word_to_word (full_compile_single)
open word_to_wordProof (code_rel_ext)

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ⇒ n2w (arch_bytes c.arch_width) = bytes_in_word -/
theorem arch_bytes_word {α : Type} [Nonempty α] (c : config) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α →
      (n2w (arch_bytes (data_to_word.recordtype.config.seldef.arch_width c)) : word α) = bytes_in_word := by
  intro h
  unfold bytes_in_word
  congr 1
  rw [← h]
  cases data_to_word.recordtype.config.seldef.arch_width c <;> rfl

/- HOL4: i2w (if k * (dimindex (:α) DIV 8) < dimword (:α) then (&(k * (dimindex (:α) DIV 8))) else (-1)) = alloc_size k -/
theorem alloc_size_i2w {α : Type} [Nonempty α] (k : Nat) :
    (i2w (if k * (dimindex α / (8 : Nat)) < dimword α then int_of_num (k * (dimindex α / (8 : Nat))) else -int_of_num 1) :
        word α) =
      alloc_size k := by
  have hn (m : Nat) : HOL.Num (int_of_num m) = m := by
    unfold HOL.Num
    have hh := Classical.epsilon_spec (p := fun n : Nat =>
      if 0 ≤ int_of_num m then int_of_num m = (n : Int) else int_of_num m = -(n : Int))
      (show ∃ n : Nat, _ from ⟨m, by simp [int_of_num]⟩)
    rw [if_pos (Int.natCast_nonneg m)] at hh
    exact (Int.ofNat_inj.mp hh).symm
  unfold alloc_size
  split
  · rw [i2w, if_neg (Int.not_lt.mpr (Int.natCast_nonneg _)), hn]
  · rw [i2w, if_pos (by decide), Int.neg_neg, hn]

/- HOL4: op ≠ BlockOp PtrEqual ∧ op ≠ Install ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_thm {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    ¬op = BlockOp PtrEqual ∧ ¬op = Install →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          wordSem.evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨hp, hi⟩
  cases op with
  | Label k =>
    exact data_to_word_assign_miscProof.assign_LabelFFI
      _ c l1 l2 s t locs names_opt x args vals v s2 n l dest (.inl ⟨k, rfl⟩)
  | FFI k =>
    exact data_to_word_assign_miscProof.assign_LabelFFI
      _ c l1 l2 s t locs names_opt x args vals v s2 n l dest (.inr ⟨k, rfl⟩)
  | IntOp k =>
    exact data_to_word_assign_intProof.assign_IntOp
      _ c l1 l2 s t locs names_opt x args vals v s2 n l dest ⟨k, rfl⟩
  | WordOp k =>
    exact data_to_word_assign_wordProof.assign_WordOp
      _ c l1 l2 s t locs names_opt x args vals v s2 n l dest ⟨k, rfl⟩
  | BlockOp k =>
    exact data_to_word_assign_blockProof.assign_BlockOp
      _ c l1 l2 s t locs names_opt x args vals v s2 n l dest ⟨⟨k, rfl⟩, hp⟩
  | GlobOp k =>
    exact data_to_word_assign_globProof.assign_GlobOp
      _ c l1 l2 s t locs names_opt x args vals v s2 n l dest ⟨k, rfl⟩
  | MemOp k =>
    exact data_to_word_assign_memProof.assign_MemOp
      _ c l1 l2 s t locs names_opt x args vals v s2 n l dest ⟨k, rfl⟩
  | Install => exact (hi rfl).elim
  | ThunkOp k =>
    exact data_to_word_assign_thunkProof.assign_ThunkOp
      _ c l1 l2 s t locs names_opt x args vals v s2 n l dest ⟨k, rfl⟩

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ ptr_eq_link c s t ∧ (op_requires_names op ⇎ names_opt = NONE) ∧
  cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧
  do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE ∧ ptr_eq_link c s2 r) -/
theorem assign_thm_ptr_eq_link {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (op : closLang.op) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    state_rel c l1 l2 s t none locs ∧
        ptr_eq_link c s t ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
      ∃ q r,
        wordSem.evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
          (q = some NotEnoughSpace →
              wordSem.state.ffi r = wordSem.state.ffi t ∧
                option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                  (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
            (¬q = some NotEnoughSpace →
              state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none ∧ ptr_eq_link c s2 r) := by
  intro h
  by_cases hp : op = BlockOp PtrEqual
  · exact data_to_word_assign_blockProof.assign_PtrEqual
      op c l1 l2 s t locs names_opt x args vals v s2 n l dest hp h
  by_cases hi : op = Install
  · exact data_to_word_assign_miscProof.assign_Install
      op c l1 l2 s t locs names_opt x args vals v s2 n l dest hi h
  obtain ⟨hs, hlink, hrest⟩ := h
  obtain ⟨q, r, he, hf, hok⟩ := assign_thm op c l1 l2 s t locs names_opt x args vals v s2 n l dest
    ⟨hp, hi⟩ ⟨hs, hrest⟩
  refine ⟨q, r, he, hf, fun hq => (show _ ∧ _ ∧ _ from ⟨(hok hq).1, (hok hq).2, ?_⟩)⟩
  exact data_to_word_assign_commonProof.assign_ptr_eq_link
    op c l1 l2 s t locs names_opt x vals v s2 n l dest args q r
    ⟨hp, hi, hs, hlink, hrest.2.1, hrest.2.2.2.2, he⟩

/- HOL4: state_rel c l1 l2 (x with <|locals := l; safe_for_space := m|>) r t locs ⇔
  state_rel c l1 l2 (x with locals := l) r t locs -/
theorem state_rel_with_locals_sfs {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (l : spt v) (m : Prop) (x : dataSem.state α β) (r : wordSem.state γ α β) (t : Option (List (v × word_loc γ))) (locs : List (Nat × Nat)) :
    state_rel c l1 l2 { x with locals := l, safe_for_space := m } r t locs =
      state_rel c l1 l2 { x with locals := l } r t locs := by
  rfl

/- HOL4: do_space op vs s = SOME s1 ⇒ s1.code = s.code ∧ s1.compile_oracle = s.compile_oracle -/
theorem do_space_code_const {α β : Type} [Nonempty α] [Nonempty β] (op : closLang.op) (vs : List v) (s : dataSem.state α β) (s1 : dataSem.state α β) :
    do_space op vs s = some s1 →
      dataSem.state.code s1 = dataSem.state.code s ∧ dataSem.state.compile_oracle s1 = dataSem.state.compile_oracle s := by
  unfold do_space dataSem.consume_space
  repeat' first | split | (intro h; cases h; exact ⟨rfl, rfl⟩) | (intro h; contradiction)

/- HOL4: good_dimindex (:α) ⇒ (60w && x = n2w ((8 + 6) * 4) ⇔ ¬word_bit 2 x ∧ word_bit 3 x ∧ word_bit 4 x ∧ word_bit 5 x) -/
theorem word_test_lemma1 {α : Type} [Nonempty α] (x : word α) :
    good_dimindex α →
      (word_and (n2w 60) x = n2w ((8 + 6) * 4)) = (¬word_bit 2 x ∧ word_bit 3 x ∧ word_bit 4 x ∧ word_bit 5 x) := by
  intro h
  have hd : 6 ≤ dimindex α := by unfold good_dimindex at h; omega
  simpa only [word_bit, fcp_index, show 5 ≤ dimindex α - 1 by omega,
    show 5 < dimindex α by omega, if_true, true_and] using
    Aux.M19PartM.mask_bits x true hd

/- HOL4: good_dimindex (:α) ⇒ (60w && x = n2w ((0 + 6) * 4) ⇔ ¬word_bit 2 x ∧ word_bit 3 x ∧ word_bit 4 x ∧ ¬word_bit 5 x) -/
theorem word_test_lemma2 {α : Type} [Nonempty α] (x : word α) :
    good_dimindex α →
      (word_and (n2w 60) x = n2w ((0 + 6) * 4)) = (¬word_bit 2 x ∧ word_bit 3 x ∧ word_bit 4 x ∧ ¬word_bit 5 x) := by
  intro h
  have hd : 6 ≤ dimindex α := by unfold good_dimindex at h; omega
  simpa only [word_bit, fcp_index, show 5 ≤ dimindex α - 1 by omega,
    show 5 < dimindex α by omega, if_true, true_and, Bool.eq_false_iff] using
    Aux.M19PartM.mask_bits x false hd

/- HOL4: memory_rel c be ts refs sp st m dm ((RefPtr bl p,Word w)::vars) ∧ lookup p refs = SOME (Thunk ev z) ∧
  good_dimindex (:α) ∧ get_real_addr c st w = SOME a ∧ m a = Word x ∧ w ' 0 ⇒
  ¬bl ∧ ev = Evaluated ∧ 60w && x ≠ n2w ((0 + 6) * 4) ∧ 60w && x ≠ n2w ((8 + 6) * 4) ∨
  case ev of Evaluated => 60w && x = n2w ((8 + 6) * 4) | NotEvaluated => 60w && x = n2w ((0 + 6) * 4) -/
theorem memory_rel_Thunk_bits {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (bl : Prop) (p : Nat) (w : word α) (vars : List (v × word_loc α)) (ev : thunk_mode) (z : v) (a : word α) (x : word α) :
    memory_rel c be ts refs sp st m dm ((v.RefPtr bl p, Word w) :: vars) ∧
        lookup p refs = some (bvlSem.Thunk ev z) ∧
          good_dimindex α ∧ get_real_addr c st w = some a ∧ m a = Word x ∧ fcp_index w 0 →
      ¬bl ∧ ev = Evaluated ∧ ¬word_and (n2w 60) x = n2w ((0 + 6) * 4) ∧ ¬word_and (n2w 60) x = n2w ((8 + 6) * 4) ∨
        match ev with
        | .Evaluated => word_and (n2w 60) x = n2w ((8 + 6) * 4)
        | .NotEvaluated => word_and (n2w 60) x = n2w ((0 + 6) * 4) := by
  rintro ⟨hm, hl, hd, ha, hx, hw⟩
  rcases data_to_word_memoryProof.memory_rel_Thunk_IMP c be ts refs sp st m dm bl p (Word w)
      vars ev z ⟨hm, hl, hd⟩ with ⟨hb, he, h⟩ | h
  · obtain ⟨_, a', x', ha', hx', _, h0, h1⟩ := h w ⟨rfl, hw⟩
    cases ha.symm.trans ha'
    cases hx.symm.trans hx'
    rw [show word_and (n2w 60) x = word_and x (n2w 60) from BitVec.and_comm ..]
    exact .inl ⟨hb, he, h0, h1⟩
  · obtain ⟨w', a', x', hw', _, h3, h2, h4, _, ha', hx', _, _, _, h5, _⟩ := h
    cases hw'
    cases ha.symm.trans ha'
    cases hx.symm.trans hx'
    right
    cases ev <;> simp [word_test_lemma1 x hd, word_test_lemma2 x hd, h2, h3, h4, h5]

/- HOL4: ∀a t r s.
    MEM a (join_env x (toAList (inter t (adjust_set x)))) ∧ cut_env r s = SOME x ⇒
    MEM a (join_env s (toAList (inter t (adjust_set s)))) -/
theorem MEM_join_env_cut_env {α : Type} [Nonempty α] (x : spt v) (a : v × word_loc α) (t : spt (word_loc α)) (r : spt Unit) (s : spt v) :
    MEM a (join_env x (toAList (inter t (adjust_set x)))) ∧ dataSem.cut_env r s = some x →
      MEM a (join_env s (toAList (inter t (adjust_set s)))) := by
  rcases a with ⟨y,w⟩
  rw [Aux.M19PartM.join_lookup, Aux.M19PartM.join_lookup]
  rintro ⟨⟨n, hn, ht⟩, hc⟩
  exact ⟨n, Aux.M19PartM.cut_lookup hc hn, ht⟩

/- HOL4: jump_exc (t with locals := l) = jump_exc t -/
theorem jump_exc_locals {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (l : spt (word_loc α)) (t : wordSem.state α β γ) :
    jump_exc { t with locals := l } = jump_exc t := by
  unfold jump_exc
  dsimp only

/- HOL4: ∀t s locs l2 l1 kept_names c env.
    state_rel c l1 l2 s t NONE locs ∧ cut_env kept_names s.locals = SOME env ⇒
    ∃y. cut_env (adjust_sets kept_names) t.locals = SOME y ∧ state_rel c l1 l2 (s with locals := env) t NONE locs ∧
        state_rel c l1 l2 (s with locals := env) (t with locals := y) NONE locs -/
theorem state_rel_cut_env_IMP_cut_env {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (t : wordSem.state γ α β) (s : dataSem.state α β) (locs : List (Nat × Nat)) (l2 : Nat) (l1 : Nat) (kept_names : spt Unit) (c : config) (env : spt v) :
    state_rel c l1 l2 s t none locs ∧ dataSem.cut_env kept_names (dataSem.state.locals s) = some env →
      ∃ y,
        wordSem.cut_env (adjust_sets kept_names) (wordSem.state.locals t) = some y ∧
          state_rel c l1 l2 { s with locals := env } t none locs ∧
            state_rel c l1 l2 { s with locals := env } { t with locals := y } none locs := by
  intro h
  obtain ⟨y, hy⟩ := data_to_word_gcProof.cut_env_IMP_cut_env c l1 l2 s t locs kept_names env h
  exact ⟨y, hy, data_to_word_gcProof.state_rel_cut_env c l1 l2 s t locs kept_names env h,
    data_to_word_gcProof.state_rel_cut_env_cut_env c l1 l2 s t locs kept_names env y
      ⟨h.1, h.2, hy⟩⟩

/- HOL4: v_inv c v1 s.refs (v2,f,tf,heap) ∧ word_addr c v2 = Loc n1 n2 ⇒ n2 = 0 -/
theorem v_inv_Loc {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (c : config) (v1 : v) (s : dataSem.state β γ) (v2 : heap_address (word_loc α)) (f : fmap Nat Nat) (tf : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (n1 : Nat) (n2 : Nat) :
    v_inv c v1 (dataSem.state.refs s) (v2, f, tf, heap) ∧ word_addr c v2 = Loc n1 n2 → n2 = 0 := by
  rintro ⟨_, h⟩
  cases v2 with
  | Pointer => contradiction
  | Data w => cases w <;> simp [word_addr] at h <;> exact h.2.symm

/- HOL4: state_rel c l1 l2 s t v1 locs ∧ get_var n s.locals = SOME (RefPtr b p) ∧ get_var (adjust_var n) t = SOME (Loc n1 n2) ⇒ n2 = 0 -/
theorem state_rel_get_var_RefPtr_Loc {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (v1 : Option (List (v × word_loc γ))) (locs : List (Nat × Nat)) (n : Nat) (b : Prop) (p : Nat) (n1 : Nat) (n2 : Nat) :
    state_rel c l1 l2 s t v1 locs ∧
        dataSem.get_var n (dataSem.state.locals s) = some (v.RefPtr b p) ∧
          wordSem.get_var (adjust_var n) t = some (Loc n1 n2) →
      n2 = 0 := by
  rintro ⟨hs, hn, ht⟩
  have hm := (Aux.M19PartM.join_lookup s.locals t.locals (v.RefPtr b p) (Loc n1 n2)).mpr
    ⟨n, hn, ht⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heap, limit, a, sp, sp1, gens, _, hw, _⟩ := hs
  obtain ⟨xs, _, hr⟩ := hw
  apply Aux.M19PartM.loc_of_rel c n1 n2 xs _ hr
  apply List.mem_map.mpr
  exact ⟨(v.RefPtr b p, Loc n1 n2), List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hm)), rfl⟩

/- HOL4: cut_state_opt names_opt r = SOME v1 ⇒ v1.ffi = r.ffi -/
theorem cut_state_opt_ffi {β α : Type} [Nonempty β] [Nonempty α] (names_opt : Option (spt Unit)) (r : dataSem.state α β) (v1 : dataSem.state α β) :
    cut_state_opt names_opt r = some v1 → dataSem.state.ffi v1 = dataSem.state.ffi r := by
  cases names_opt with
  | none => intro h; cases Option.some.inj h; rfl
  | some names =>
    simp only [cut_state_opt, dataSem.cut_state]
    split <;> simp only [reduceCtorEq, Option.some.injEq]
    · exact False.elim
    · rintro rfl; rfl

/- HOL4: state_rel c q l s1 t1 (SOME (ZIP (as,ws))) locs ∧ LENGTH as = LENGTH ws ∧ LENGTH ns = LENGTH as ∧ ALL_DISTINCT ns ∧ pop_env s1 = SOME s2 ⇒
  ∃t2 l8 l9 ll. pop_env t1 = SOME t2 ∧ locs = (l8,l9)::ll ∧ state_rel c l8 l9 (set_vars ns as s2) (set_vars (MAP adjust_var ns) ws t2) NONE ll -/
theorem state_rel_pop_env_set_vars_IMP {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (q : Nat) (l : Nat) (s1 : dataSem.state γ ffi) (t1 : wordSem.state α γ ffi) (as : List v) (ws : List (word_loc α)) (locs : List (Nat × Nat)) (ns : List Nat) (s2 : dataSem.state γ ffi) :
    state_rel c q l s1 t1 (some (ZIP (as, ws))) locs ∧
        LENGTH as = LENGTH ws ∧ LENGTH ns = LENGTH as ∧ ALL_DISTINCT ns ∧ dataSem.pop_env s1 = some s2 →
      ∃ t2 l8 l9 ll,
        wordSem.pop_env t1 = some t2 ∧
          locs = (l8, l9) :: ll ∧
            state_rel c l8 l9 (dataSem.set_vars ns as s2) (wordSem.set_vars (MAP adjust_var ns) ws t2) none ll := by
  rintro ⟨hr, ha, hn, _, hp⟩
  exact Aux.M19PartN.restore ns as ws hn ha hr hp

/- HOL4: ∀prog s c n l l1 l2 res s1 t locs.
    evaluate (prog,s) = (res,s1) ∧ res ≠ SOME (Rerr (Rabort Rtype_error)) ∧ state_rel c l1 l2 s t NONE locs ∧
    ptr_eq_link c s t ∧ t.termdep > 1 ⇒
    ∃t1 res1.
      evaluate (FST (comp c n l prog),t) = (res1,t1) ∧ option_le t1.stack_max s1.stack_max ∧
      (res1 = SOME NotEnoughSpace ⇒ t1.ffi.io_events ≼ s1.ffi.io_events ∧ (c.gc_kind ≠ None ⇒ ¬s1.safe_for_space)) ∧
      (res1 ≠ SOME NotEnoughSpace ⇒
       case res of
         NONE => state_rel c l1 l2 s1 t1 NONE locs ∧ res1 = NONE ∧ ptr_eq_link c s1 t1
       | SOME (Rval v) =>
         ∃ws.
           LENGTH ws = LENGTH v ∧ state_rel c l1 l2 s1 t1 (SOME (ZIP (v,ws))) locs ∧
           res1 = SOME (Result (Loc l1 l2) ws) ∧ ptr_eq_link c s1 t1
       | SOME (Rerr (Rraise v')) =>
         t1.ffi = s1.ffi ∧ ptr_eq_link c s1 t1 ∧
         ∃w l5 l6 ll.
           res1 = SOME (Exception (mk_loc (jump_exc t)) w) ∧
           (jump_exc t ≠ NONE ⇒
            LASTN (LENGTH s1.stack + 1) locs = (l5,l6)::ll ∧
            ∀i. state_rel c l5 l6 (set_var i v' s1) (set_var (adjust_var i) w t1) NONE ll)
       | SOME (Rerr (Rabort Rtype_error)) => res1 = SOME TimeOut ∧ t1.ffi = s1.ffi
       | SOME (Rerr (Rabort Rtimeout_error)) => res1 = SOME TimeOut ∧ t1.ffi = s1.ffi
       | SOME (Rerr (Rabort (Rffi_error f))) => res1 = SOME (FinalFFI f) ∧ t1.ffi = s1.ffi) -/
theorem data_compile_correct {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (prog : dataLang.prog) (s : dataSem.state γ ffi) (c : config) (n : Nat) (l : Nat) (l1 : Nat) (l2 : Nat) (res : Option (semanticPrimitives.result (List v) v)) (s1 : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) :
    dataSem.evaluate (prog, s) = (res, s1) ∧
        ¬res = some (Rerr (Rabort Rtype_error)) ∧
          state_rel c l1 l2 s t none locs ∧ ptr_eq_link c s t ∧ wordSem.state.termdep t > 1 →
      ∃ t1 res1,
        wordSem.evaluate (Prod.fst (comp c n l prog), t) = (res1, t1) ∧
          option_le (wordSem.state.stack_max t1) (dataSem.state.stack_max s1) ∧
            (res1 = some NotEnoughSpace →
                isPREFIX (ffi_state.io_events (wordSem.state.ffi t1)) (ffi_state.io_events (dataSem.state.ffi s1)) ∧
                  (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s1)) ∧
              (¬res1 = some NotEnoughSpace →
                match res with
                | none => state_rel c l1 l2 s1 t1 none locs ∧ res1 = none ∧ ptr_eq_link c s1 t1
                | some v1 =>
                  match v1 with
                  | .Rval v =>
                    ∃ ws,
                      LENGTH ws = LENGTH v ∧
                        state_rel c l1 l2 s1 t1 (some (ZIP (v, ws))) locs ∧
                          res1 = some (Result (Loc l1 l2) ws) ∧ ptr_eq_link c s1 t1
                  | .Rerr v3 =>
                    match v3 with
                    | .Rraise v' =>
                      wordSem.state.ffi t1 = dataSem.state.ffi s1 ∧
                        ptr_eq_link c s1 t1 ∧
                          ∃ w l5 l6 ll,
                            res1 = some (Exception (mk_loc (jump_exc t)) w) ∧
                              (¬jump_exc t = none →
                                LASTN (LENGTH (dataSem.state.stack s1) + 1) locs = (l5, l6) :: ll ∧
                                  ∀ (i : Nat),
                                    state_rel c l5 l6 (dataSem.set_var i v' s1) (wordSem.set_var (adjust_var i) w t1) none
                                      ll)
                    | .Rabort v5 =>
                      match v5 with
                      | .Rffi_error f => res1 = some (FinalFFI f) ∧ wordSem.state.ffi t1 = dataSem.state.ffi s1
                      | _ => res1 = some TimeOut ∧ wordSem.state.ffi t1 = dataSem.state.ffi s1) := by
  rintro ⟨he, hn, hr, hp, ht⟩
  have sim := Aux.M19PartN.correct c α (C := γ) (F := ffi)
    (assign_thm_ptr_eq_link c) state_rel_cut_env_IMP_cut_env alloc_size_i2w
    word_test_lemma1 word_test_lemma2 state_rel_get_var_RefPtr_Loc prog s
    n l l1 l2 res s1 t locs he hn hr hp ht
  obtain ⟨z,q,ez,le,sp,g⟩ := sim
  refine ⟨z,q,ez,le,sp,fun ne => ?_⟩
  specialize g ne
  rcases res with _ | (vs | (x | a))
  · exact g
  · exact g
  · exact g
  · cases a <;> exact g

/- HOL4: ∀s c l1 l2 res s1 t start.
    evaluate (Call NONE (SOME start) [] NONE,s) = (res,s1) ∧ res ≠ SOME (Rerr (Rabort Rtype_error)) ∧ t.termdep > 1 ∧
    state_rel c l1 l2 s t NONE [] ∧ ptr_eq_link c s t ⇒
    ∃t1 res1.
      evaluate (Call NONE (SOME start) [0] NONE,t) = (res1,t1) ∧ option_le t1.stack_max s1.stack_max ∧
      (res1 = SOME NotEnoughSpace ⇒ t1.ffi.io_events ≼ s1.ffi.io_events ∧ (c.gc_kind ≠ None ⇒ ¬s1.safe_for_space)) ∧
      (res1 ≠ SOME NotEnoughSpace ⇒
       case res of
         NONE => t1.ffi = s1.ffi ∧ res1 = NONE
       | SOME (Rval v) => t1.ffi = s1.ffi ∧ ∃w. res1 = SOME (Result (Loc l1 l2) w)
       | SOME (Rerr (Rraise v')) => t1.ffi = s1.ffi ∧ ∃v w. res1 = SOME (Exception v w)
       | SOME (Rerr (Rabort Rtype_error)) => res1 = SOME TimeOut ∧ t1.ffi = s1.ffi
       | SOME (Rerr (Rabort Rtimeout_error)) => res1 = SOME TimeOut ∧ t1.ffi = s1.ffi
       | SOME (Rerr (Rabort (Rffi_error f))) => res1 = SOME (FinalFFI f) ∧ t1.ffi = s1.ffi) -/
theorem compile_correct_lemma {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (s : dataSem.state γ ffi) (c : config) (l1 : Nat) (l2 : Nat) (res : Option (semanticPrimitives.result (List v) v)) (s1 : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (start : Nat) :
    dataSem.evaluate (dataLang.Call none (some start) [] none, s) = (res, s1) ∧
        ¬res = some (Rerr (Rabort Rtype_error)) ∧
          wordSem.state.termdep t > 1 ∧ state_rel c l1 l2 s t none [] ∧ ptr_eq_link c s t →
      ∃ t1 res1,
        wordSem.evaluate (wordLang.Call none (some start) [0] none, t) = (res1, t1) ∧
          option_le (wordSem.state.stack_max t1) (dataSem.state.stack_max s1) ∧
            (res1 = some NotEnoughSpace →
                isPREFIX (ffi_state.io_events (wordSem.state.ffi t1)) (ffi_state.io_events (dataSem.state.ffi s1)) ∧
                  (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s1)) ∧
              (¬res1 = some NotEnoughSpace →
                match res with
                | none => wordSem.state.ffi t1 = dataSem.state.ffi s1 ∧ res1 = none
                | some v1 =>
                  match v1 with
                  | .Rval _ => wordSem.state.ffi t1 = dataSem.state.ffi s1 ∧ ∃ w, res1 = some (Result (Loc l1 l2) w)
                  | .Rerr v3 =>
                    match v3 with
                    | .Rraise _ => wordSem.state.ffi t1 = dataSem.state.ffi s1 ∧ ∃ v w, res1 = some (Exception v w)
                    | .Rabort v5 =>
                      match v5 with
                      | .Rffi_error f => res1 = some (FinalFFI f) ∧ wordSem.state.ffi t1 = dataSem.state.ffi s1
                      | _ => res1 = some TimeOut ∧ wordSem.state.ffi t1 = dataSem.state.ffi s1) := by
  rintro ⟨he, hn, ht, hr, hp⟩
  obtain ⟨u, r, hu, hm, hs, h⟩ :=
    data_compile_correct (.Call none (some start) [] none) s c 0 0 l1 l2 res s1 t []
      ⟨he, hn, hr, hp, ht⟩
  refine ⟨u, r, ?_, hm, hs, fun ne => ?_⟩
  · simpa only [comp, List.map_nil] using hu
  specialize h ne
  rcases res with _ | (vs | (v' | a))
  · exact ⟨h.1.1, h.2.1⟩
  · obtain ⟨ws, _, hr', e, _⟩ := h
    exact ⟨hr'.1, ws, e⟩
  · obtain ⟨e, _, w, _, _, _, hw, _⟩ := h
    exact ⟨e, _, w, hw⟩
  · cases a <;> exact h

/- HOL4: ∀x s l1 l2 res s1 t start.
    evaluate (Call NONE (SOME start) [] NONE,s) = (res,s1) ∧ res ≠ SOME (Rerr (Rabort Rtype_error)) ∧
    state_rel_ext x l1 l2 s t ⇒
    ∃ck t1 res1.
      evaluate (Call NONE (SOME start) [0] NONE,inc_clock ck t) = (res1,t1) ∧ option_le t1.stack_max s1.stack_max ∧
      (res1 = SOME NotEnoughSpace ⇒ t1.ffi.io_events ≼ s1.ffi.io_events ∧ (x.gc_kind ≠ None ⇒ ¬s1.safe_for_space)) ∧
      (res1 ≠ SOME NotEnoughSpace ⇒
       t1.ffi = s1.ffi ∧
       case res of
         NONE => res1 = NONE
       | SOME (Rval v) => ∃w. res1 = SOME (Result (Loc l1 l2) w)
       | SOME (Rerr (Rraise v')) => ∃v w. res1 = SOME (Exception v w)
       | SOME (Rerr (Rabort Rtype_error)) => res1 = SOME TimeOut
       | SOME (Rerr (Rabort Rtimeout_error)) => res1 = SOME TimeOut
       | SOME (Rerr (Rabort (Rffi_error f))) => res1 = SOME (FinalFFI f)) -/
theorem compile_correct {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (x : config) (s : dataSem.state γ ffi) (l1 : Nat) (l2 : Nat) (res : Option (semanticPrimitives.result (List v) v)) (s1 : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (start : Nat) :
    dataSem.evaluate (dataLang.Call none (some start) [] none, s) = (res, s1) ∧
        ¬res = some (Rerr (Rabort Rtype_error)) ∧ state_rel_ext x l1 l2 s t →
      ∃ ck t1 res1,
        wordSem.evaluate (wordLang.Call none (some start) [0] none, inc_clock ck t) = (res1, t1) ∧
          option_le (wordSem.state.stack_max t1) (dataSem.state.stack_max s1) ∧
            (res1 = some NotEnoughSpace →
                isPREFIX (ffi_state.io_events (wordSem.state.ffi t1)) (ffi_state.io_events (dataSem.state.ffi s1)) ∧
                  (¬data_to_word.recordtype.config.seldef.gc_kind x = None → ¬dataSem.state.safe_for_space s1)) ∧
              (¬res1 = some NotEnoughSpace →
                wordSem.state.ffi t1 = dataSem.state.ffi s1 ∧
                  match res with
                  | none => res1 = none
                  | some v1 =>
                    match v1 with
                    | .Rval _ => ∃ w, res1 = some (Result (Loc l1 l2) w)
                    | .Rerr v3 =>
                      match v3 with
                      | .Rraise _ => ∃ v w, res1 = some (Exception v w)
                      | .Rabort v5 =>
                        match v5 with
                        | .Rffi_error f => res1 = some (FinalFFI f)
                        | _ => res1 = some TimeOut) := by
  rintro ⟨he, hn, u, code, hr, hp, hd, ht, ⟨tt, kk, aa, co, hb, ho, hc⟩, hl, hu⟩
  obtain ⟨m, hm, hdom, hmap⟩ := Aux.M19PartN.liftCode (dimindex α) u.code code hd hl
  have hg := data_to_word_gcProof.gc_fun_const_ok_word_gc_fun (α := α) x
  rw [← hr.2.2.2.2.1] at hg
  obtain ⟨perm, ck, hsim⟩ := word_to_wordProof.compile_word_to_word_thm u m
    (dimindex α) co tt kk aa t.compile_oracle t.compile start
    ⟨rfl, hb, hm, hdom, hc, ho, hg⟩
  obtain ⟨v, r, hv, bound, space, result⟩ :=
    compile_correct_lemma s x l1 l2 res s1 { u with permute := perm } start
      ⟨he, hn, ht, hr, hp⟩
  have ok : r ≠ some wordSem.Error := by
    rintro rfl
    specialize result (by simp)
    rcases res with _ | (vs | (ex | a))
    · cases result.2
    · obtain ⟨_, _, h⟩ := result; cases h
    · obtain ⟨_, _, _, h⟩ := result; cases h
    · cases a <;> cases result.1
  dsimp only at hsim
  rw [hv] at hsim
  simp only [if_neg ok] at hsim
  have eq : inc_clock ck t =
      { u with code := sptree.map Aux.M13PartJ.rmC m, clock := u.clock + ck,
               termdep := 0, compile := t.compile, compile_oracle := t.compile_oracle } := by
    rw [hmap]
    exact congrArg (inc_clock ck) hu
  refine ⟨ck, (wordSem.evaluate (.Call none (some start) [0] none, inc_clock ck t)).2, r, ?_⟩
  rw [eq]
  obtain ⟨er, _, ef, em⟩ := hsim
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← er]
  · rw [em]; exact bound
  · rw [ef]; exact space
  · rw [ef]
    intro h
    specialize result h
    rcases res with _ | (vs | (ex | a))
    · exact result
    · exact result
    · exact result
    · cases a <;> exact And.symm result

/- HOL4: state_rel_ext a b c s1 s2 ⇒ state_rel_ext a b c (s1 with clock := k) (s2 with clock := k) -/
theorem state_rel_ext_with_clock {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (a : config) (b : Nat) (c : Nat) (s1 : dataSem.state α β) (s2 : wordSem.state γ α β) (k : Nat) :
    state_rel_ext a b c s1 s2 → state_rel_ext a b c { s1 with clock := k } { s2 with clock := k } := by
  rintro ⟨t, l, hr, hp, hd, ht, hc, hl, he⟩
  refine ⟨{ t with clock := k }, l, ?_, hp, hd, ht, hc, hl, ?_⟩
  · exact ⟨hr.1, rfl, hr.2.2⟩
  · exact congrArg (fun u => { u with clock := k }) he

/- HOL4: state_rel_ext conf 1 0 (initial_state ffi (fromAList prog) co cc po aw T lims t.stack_size t.clock) t ∧
  fs = t.stack_size ∧ semantics ffi (fromAList prog) co cc po aw lims fs start ≠ Fail ⇒
  semantics t start ∈ extend_with_resource_limit {semantics ffi (fromAList prog) co cc po aw lims fs start} -/
theorem compile_semantics_lemma {α γ ffiT : Type} [Nonempty α] [Nonempty γ] [Nonempty ffiT] (conf : config) (ffi : ffi_state ffiT) (prog : List (Nat × Nat × dataLang.prog × metadata)) (co : Nat → γ × List (Nat × Nat × dataLang.prog × metadata)) (cc : γ → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × γ)) (po : Nat → Nat → Prop) (aw : arch_width) (lims : limits) (t : wordSem.state α γ ffiT) (fs : spt Nat) (start : Nat) :
    state_rel_ext conf 1 0
          (initial_state ffi (fromAList prog) co cc po aw True lims (wordSem.state.stack_size t) (wordSem.state.clock t))
          t ∧
        fs = wordSem.state.stack_size t ∧ ¬dataSem.semantics ffi (fromAList prog) co cc po aw lims fs start = Fail →
      IN (wordSem.semantics t start)
        (extend_with_resource_limit (INSERT (dataSem.semantics ffi (fromAList prog) co cc po aw lims fs start) EMPTY)) := by
  rintro ⟨hr, rfl, hf⟩
  let s := initial_state ffi (fromAList prog) co cc po aw True lims t.stack_size 0
  have sim : Aux.M19PartN.Bridge s t start (¬data_to_word.recordtype.config.seldef.gc_kind conf = None) := by
    intro k r u he hn
    have hk := state_rel_ext_with_clock _ _ _ _ _ k hr
    exact compile_correct conf { s with clock := k } 1 0 r u { t with clock := k } start
      ⟨he, hn, hk⟩
  rw [Aux.M19PartN.dsem] at hf
  rw [Aux.M19PartN.dsem, Aux.M19PartN.wsem]
  simpa only [extend_with_resource_limit', if_false] using Aux.M19PartN.transfer False hf sim False.elim

/- HOL4: state_rel_ext c l1 l2 s t ⇒ s.arch_width = if s.limits.arch_64_bit then Arch64 else Arch32 -/
theorem state_rel_ext_arch_width {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) :
    state_rel_ext c l1 l2 s t →
      dataSem.state.arch_width s = if limits.arch_64_bit (dataSem.state.limits s) then Arch64 else Arch32 := by
  rintro ⟨u, _, hr, _⟩
  obtain ⟨_, _, hw, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ := hr
  rw [hi.2.2.1, ← hw]
  cases dataSem.state.arch_width s <;> simp [arch_width_bits]

/- HOL4: state_rel_ext conf 1 0 (initial_state ffi (fromAList prog) co cc po aw T lims t.stack_size t.clock) t ∧
  fs = t.stack_size ∧ data_lang_safe_for_space ffi po (fromAList prog) lims fs start ∧ conf.gc_kind ≠ None ∧
  semantics ffi (fromAList prog) co cc po aw lims fs start ≠ Fail ⇒
  semantics t start ∈ extend_with_resource_limit' T {semantics ffi (fromAList prog) co cc po aw lims fs start} -/
theorem compile_semantics_precise_lemma {α γ ffiT : Type} [Nonempty α] [Nonempty γ] [Nonempty ffiT] (conf : config) (ffi : ffi_state ffiT) (prog : List (Nat × Nat × dataLang.prog × metadata)) (co : Nat → γ × List (Nat × Nat × dataLang.prog × metadata)) (cc : γ → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × γ)) (po : Nat → Nat → Prop) (aw : arch_width) (lims : limits) (t : wordSem.state α γ ffiT) (fs : spt Nat) (start : Nat) :
    state_rel_ext conf 1 0
          (initial_state ffi (fromAList prog) co cc po aw True lims (wordSem.state.stack_size t) (wordSem.state.clock t))
          t ∧
        fs = wordSem.state.stack_size t ∧
          data_lang_safe_for_space ffi po (fromAList prog) lims fs start ∧
            ¬data_to_word.recordtype.config.seldef.gc_kind conf = None ∧
              ¬dataSem.semantics ffi (fromAList prog) co cc po aw lims fs start = Fail →
      IN (wordSem.semantics t start)
        (extend_with_resource_limit' True
          (INSERT (dataSem.semantics ffi (fromAList prog) co cc po aw lims fs start) EMPTY)) := by
  rintro ⟨hr, rfl, hs, hg, hf⟩
  let s := initial_state ffi (fromAList prog) co cc po aw True lims t.stack_size 0
  have sim : Aux.M19PartN.Bridge s t start (¬data_to_word.recordtype.config.seldef.gc_kind conf = None) := by
    intro k r u he hn
    have hk := state_rel_ext_with_clock _ _ _ _ _ k hr
    exact compile_correct conf { s with clock := k } 1 0 r u { t with clock := k } start
      ⟨he, hn, hk⟩
  rw [Aux.M19PartN.dsem] at hf
  rw [Aux.M19PartN.dsem, Aux.M19PartN.wsem]
  have ha : aw = if lims.arch_64_bit then Arch64 else Arch32 :=
    state_rel_ext_arch_width _ _ _ _ _ hr
  exact Aux.M19PartN.transfer True hf sim
    (fun _ => ⟨hg, Aux.M19PartN.safe_eval _ _ _ _ _ _ _ _ _ ha hs⟩)

/- HOL4: state_rel_ext conf 1 0 (initial_state ffi (fromAList prog) co cc po aw T lims t.stack_size t.clock) t ∧
  fs = t.stack_size ∧ conf.gc_kind ≠ None ∧ semantics ffi (fromAList prog) co cc po aw lims fs start ≠ Fail ∧
  data_lang_safe_for_space ffi po (fromAList prog) lims fs start ⇒
  semantics t start = semantics ffi (fromAList prog) co cc po aw lims fs start -/
theorem compile_semantics_precise {α γ ffiT : Type} [Nonempty α] [Nonempty γ] [Nonempty ffiT] (conf : config) (ffi : ffi_state ffiT) (prog : List (Nat × Nat × dataLang.prog × metadata)) (co : Nat → γ × List (Nat × Nat × dataLang.prog × metadata)) (cc : γ → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × γ)) (po : Nat → Nat → Prop) (aw : arch_width) (lims : limits) (t : wordSem.state α γ ffiT) (fs : spt Nat) (start : Nat) :
    state_rel_ext conf 1 0
          (initial_state ffi (fromAList prog) co cc po aw True lims (wordSem.state.stack_size t) (wordSem.state.clock t))
          t ∧
        fs = wordSem.state.stack_size t ∧
          ¬data_to_word.recordtype.config.seldef.gc_kind conf = None ∧
            ¬dataSem.semantics ffi (fromAList prog) co cc po aw lims fs start = Fail ∧
              data_lang_safe_for_space ffi po (fromAList prog) lims fs start →
      wordSem.semantics t start = dataSem.semantics ffi (fromAList prog) co cc po aw lims fs start := by
  rintro ⟨hr, hs, hg, hf, hp⟩
  have h := compile_semantics_precise_lemma conf ffi prog co cc po aw lims t fs start
    ⟨hr, hs, hp, hg, hf⟩
  simpa [extend_with_resource_limit', IN, INSERT, EMPTY] using h

/- HOL4: option_le x (SOME n) ⇔ ∃m. x = SOME m ∧ m ≤ n -/
theorem option_le_SOME (x : Option Nat) (n : Nat) : option_le x (some n) = ∃ m, x = some m ∧ m ≤ n := by
  cases x <;> simp [option_le]

/- HOL4: t.handler = 0 ∧ t.gc_fun = word_gc_fun c ∧ init_store_ok c t.store t.memory t.mdomain t.code_buffer t.data_buffer ∧
  good_dimindex (:α) ∧ lookup 0 t.locals = SOME (Loc 1 0) ∧ t.stack = [] ∧ conf_ok (dimindex (:α)) c ∧ t.termdep = 0 ∧
  code_rel c (fromAList prog) x1 ∧
  cc = (λcfg. OPTION_MAP (bytes_to_mlstring ## MAP upper_w2w ## I) ∘ tcc cfg ∘ MAP (compile_part c)) ∧
  Abbrev (tco = (I ## MAP (compile_part c)) ∘ co) ∧ (∀n. EVERY (λ(n,_0). data_num_stubs ≤ n) (SND (co n))) ∧
  code_rel_ext (dimindex (:α)) x1 t.code ∧ domain x1 = domain t.code ∧ (t.be ⇔ c.be) ∧ t.stack_max = SOME 1 ∧
  t.locals_size = SOME 0 ∧ t.stack_limit ≠ 0 ∧ isa_bits coo = dimindex (:α) ∧
  t.compile_oracle = (I ## MAP (λp. full_compile_single (dimindex (:α)) tt kk aa coo (p,NONE))) ∘ tco ∧
  Abbrev
    (tcc = (λconf progs. t.compile conf (MAP (λp. full_compile_single (dimindex (:α)) tt kk aa coo (p,NONE)) progs))) ∧
  fs = t.stack_size ∧ t.ptr_eq_rel = word_ptr_eq c ∧ t.ptr_eq_oracle = SOME po ∧
  Fail ≠ semantics t.ffi (fromAList prog) co cc po c.arch_width zero_limits fs start ⇒
  (data_lang_safe_for_space t.ffi po (fromAList prog) (get_limits c t) fs start ∧ c.gc_kind ≠ None ⇒
   word_lang_safe_for_space t start) ∧
  semantics t start ∈
  extend_with_resource_limit'
    (data_lang_safe_for_space t.ffi po (fromAList prog) (get_limits c t) fs start ∧ c.gc_kind ≠ None)
    {semantics t.ffi (fromAList prog) co cc po c.arch_width zero_limits fs start} -/
theorem compile_semantics_oracle {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (t : wordSem.state α γ ffi) (c : config) (prog : List (Nat × Nat × dataLang.prog × metadata)) (x1 : spt (Nat × wordLang.prog × metadata)) (cc : γ → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × γ)) (tcc : γ → List (Nat × Nat × wordLang.prog × metadata) → Option (List (word (Fin 8)) × List (word α) × γ)) (tco : Nat → γ × List (Nat × Nat × wordLang.prog × metadata)) (co : Nat → γ × List (Nat × Nat × dataLang.prog × metadata)) (coo : asm_config) (tt : Prop) (kk : Nat) (aa : Nat) (fs : spt Nat) (po : Nat → Nat → Prop) (start : Nat) :
    wordSem.state.handler t = 0 ∧
        wordSem.state.gc_fun t = word_gc_fun c ∧
          init_store_ok c (wordSem.state.store t) (wordSem.state.memory t) (wordSem.state.mdomain t)
              (wordSem.state.code_buffer t) (wordSem.state.data_buffer t) ∧
            good_dimindex α ∧
              lookup 0 (wordSem.state.locals t) = some (Loc 1 0) ∧
                wordSem.state.stack t = [] ∧
                  conf_ok (dimindex α) c ∧
                    wordSem.state.termdep t = 0 ∧
                      code_rel c (fromAList prog) x1 ∧
                        (cc = fun cfg =>
                            OPTION_MAP (PAIR_MAP bytes_to_mlstring (PAIR_MAP (MAP upper_w2w) I)) ∘
                              tcc cfg ∘ MAP fun x => compile_part c x) ∧
                          Abbrev (tco = PAIR_MAP I (MAP fun x => compile_part c x) ∘ co) ∧
                            (∀ (n : Nat), EVERY (fun (n, _) => data_num_stubs ≤ n) (Prod.snd (co n))) ∧
                              code_rel_ext (dimindex α) x1 (wordSem.state.code t) ∧
                                domain x1 = domain (wordSem.state.code t) ∧
                                  wordSem.state.be t = data_to_word.recordtype.config.seldef.be c ∧
                                    wordSem.state.stack_max t = some 1 ∧
                                      wordSem.state.locals_size t = some 0 ∧
                                        ¬wordSem.state.stack_limit t = 0 ∧
                                          arch_width_bits (arch_wordsize (asm_config.ISA coo)) = dimindex α ∧
                                            wordSem.state.compile_oracle t =
                                                PAIR_MAP I
                                                    (MAP fun p =>
                                                      full_compile_single (dimindex α) tt kk aa coo (p, none)) ∘
                                                  tco ∧
                                              Abbrev
                                                  (tcc = fun conf progs =>
                                                    wordSem.state.compile t conf
                                                      (MAP
                                                        (fun p => full_compile_single (dimindex α) tt kk aa coo (p, none))
                                                        progs)) ∧
                                                fs = wordSem.state.stack_size t ∧
                                                  wordSem.state.ptr_eq_rel t = word_ptr_eq c ∧
                                                    wordSem.state.ptr_eq_oracle t = some po ∧
                                                      ¬Fail =
                                                          dataSem.semantics (wordSem.state.ffi t) (fromAList prog) co cc
                                                            po (data_to_word.recordtype.config.seldef.arch_width c)
                                                            zero_limits fs start →
      (data_lang_safe_for_space (wordSem.state.ffi t) po (fromAList prog) (get_limits c t) fs start ∧
            ¬data_to_word.recordtype.config.seldef.gc_kind c = None →
          word_lang_safe_for_space t start) ∧
        IN (wordSem.semantics t start)
          (extend_with_resource_limit'
            (data_lang_safe_for_space (wordSem.state.ffi t) po (fromAList prog) (get_limits c t) fs start ∧
              ¬data_to_word.recordtype.config.seldef.gc_kind c = None)
            (INSERT
              (dataSem.semantics (wordSem.state.ffi t) (fromAList prog) co cc po
                (data_to_word.recordtype.config.seldef.arch_width c) zero_limits fs start)
              EMPTY)) := by
  rintro ⟨hh, hg, hi, hd, hl, hs, hc, ht, hcode, hcc, hco, hall, hx, hdom, hb, hm,
    hls, hlim, ha, ho, htc, rfl, hp, hpo, hn⟩
  let u := { t with code := x1, termdep := 2, compile := tcc, compile_oracle := tco }
  let aw := data_to_word.recordtype.config.seldef.arch_width c
  let lim := get_limits c t
  let init := initial_state t.ffi (fromAList prog) co cc po aw True lim t.stack_size
  have oracle : data_to_word_gcProof.code_oracle_rel c cc co t.store tcc tco t.code_buffer t.data_buffer := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,b1,b2,b3,b4,b5,b6,_⟩ := hi
    exact ⟨b5,b6,b1,b2,b3,b4,hcc,hco,hall⟩
  obtain ⟨size,heap⟩ := Aux.M19PartN.heap_length c t hd hi
  have rel : state_rel_ext c 1 0 (init t.clock) t := by
    refine ⟨u,t.code,?_,⟨hp,hpo⟩,hdom,by exact Nat.lt_succ_self 1,
      ⟨tt,kk,aa,coo,ha,ho,htc⟩,?_,?_⟩
    · exact data_to_word_gcProof.state_rel_init u t.ffi c (fromAList prog) cc co 1 0 lim po
        ⟨rfl,hh,hg,hcode,oracle,hd,hl,hs,hm,hls,rfl,rfl,hb.symm,rfl,size,heap,rfl,rfl,hc,hi⟩
    · rintro n ⟨a,p⟩ e
      obtain ⟨tt',k',a',c',col,e1,e2⟩ := hx n a p e.symm
      exact ⟨tt',k',a',c',col,e1,e2.symm⟩
    · exact (congrArg (fun d => { t with termdep := d }) ht)
  have ez := (dataProps.semantics_zero_limits t.ffi (fromAList prog) co cc po aw lim t.stack_size start).trans
    (dataProps.semantics_zero_limits t.ffi (fromAList prog) co cc po aw zero_limits t.stack_size start).symm
  have nf : dataSem.semantics t.ffi (fromAList prog) co cc po aw lim t.stack_size start ≠ Fail :=
    fun h => hn (h.symm.trans ez)
  constructor
  · rintro ⟨safe,_⟩
    have ha' : aw = if lim.arch_64_bit then Arch64 else Arch32 :=
      state_rel_ext_arch_width _ _ _ _ _ rel
    have sim : Aux.M19PartN.Bridge (init 0) t start
        (¬data_to_word.recordtype.config.seldef.gc_kind c = None) := by
      intro k r v he ne
      have hk := state_rel_ext_with_clock _ _ _ _ _ k rel
      exact compile_correct c (init k) 1 0 r v {t with clock := k} start ⟨he,ne,hk⟩
    rw [Aux.M19PartN.dsem] at nf
    exact Aux.M19PartN.stack_bound nf sim
      (Aux.M19PartN.safe_eval _ _ _ _ _ _ _ _ _ ha' safe) rfl
      (show 1 ≤ t.stack_limit by omega)
  · rw [← ez]
    unfold extend_with_resource_limit'
    split
    · next h =>
      exact .inl (compile_semantics_precise c t.ffi prog co cc po aw lim t _ start
        ⟨rel,rfl,h.2,nf,h.1⟩)
    · exact compile_semantics_lemma c t.ffi prog co cc po aw lim t _ start ⟨rel,rfl,nf⟩

/- HOL4: (∀k. ∃rest.
     evaluate (Call NONE (SOME start) [0] NONE,t with <|clock := k; ptr_eq_oracle := SOME po|>) =
     (I ## (λs. s with ptr_eq_oracle := SOME rest)) (evaluate (Call NONE (SOME start) [0] NONE,t with clock := k))) ∧
  t.handler = 0 ∧ t.gc_fun = word_gc_fun c ∧ init_store_ok c t.store t.memory t.mdomain t.code_buffer t.data_buffer ∧
  good_dimindex (:α) ∧ isa_bits coo = dimindex (:α) ∧ lookup 0 t.locals = SOME (Loc 1 0) ∧ t.stack = [] ∧
  conf_ok (dimindex (:α)) c ∧ t.termdep = 0 ∧ code_rel c (fromAList prog) x1 ∧
  cc = (λcfg. OPTION_MAP (bytes_to_mlstring ## MAP upper_w2w ## I) ∘ tcc cfg ∘ MAP (compile_part c)) ∧
  Abbrev (tco = (I ## MAP (compile_part c)) ∘ co) ∧ (∀n. EVERY (λ(n,_0). data_num_stubs ≤ n) (SND (co n))) ∧
  code_rel_ext (dimindex (:α)) x1 t.code ∧ domain x1 = domain t.code ∧ (t.be ⇔ c.be) ∧ t.stack_max = SOME 1 ∧
  t.locals_size = SOME 0 ∧ t.stack_limit ≠ 0 ∧
  t.compile_oracle = (I ## MAP (λp. full_compile_single (dimindex (:α)) tt kk aa coo (p,NONE))) ∘ tco ∧
  Abbrev
    (tcc = (λconf progs. t.compile conf (MAP (λp. full_compile_single (dimindex (:α)) tt kk aa coo (p,NONE)) progs))) ∧
  fs = t.stack_size ∧ t.ptr_eq_rel = word_ptr_eq c ∧ t.ptr_eq_oracle = NONE ∧
  Fail ≠ semantics t.ffi (fromAList prog) co cc po c.arch_width zero_limits fs start ⇒
  (data_lang_safe_for_space t.ffi po (fromAList prog) (get_limits c t) fs start ∧ c.gc_kind ≠ None ⇒
   word_lang_safe_for_space t start) ∧
  semantics t start ∈
  extend_with_resource_limit'
    (data_lang_safe_for_space t.ffi po (fromAList prog) (get_limits c t) fs start ∧ c.gc_kind ≠ None)
    {semantics t.ffi (fromAList prog) co cc po c.arch_width zero_limits fs start} -/
theorem compile_semantics {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (start : Nat) (po : Nat → Nat → Prop) (t : wordSem.state α γ ffi) (c : config) (coo : asm_config) (prog : List (Nat × Nat × dataLang.prog × metadata)) (x1 : spt (Nat × wordLang.prog × metadata)) (cc : γ → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × γ)) (tcc : γ → List (Nat × Nat × wordLang.prog × metadata) → Option (List (word (Fin 8)) × List (word α) × γ)) (tco : Nat → γ × List (Nat × Nat × wordLang.prog × metadata)) (co : Nat → γ × List (Nat × Nat × dataLang.prog × metadata)) (tt : Prop) (kk : Nat) (aa : Nat) (fs : spt Nat) :
    (∀ (k : Nat),
          ∃ rest,
            wordSem.evaluate (wordLang.Call none (some start) [0] none, { t with clock := k, ptr_eq_oracle := some po }) =
              PAIR_MAP I (fun s => { s with ptr_eq_oracle := some rest })
                (wordSem.evaluate (wordLang.Call none (some start) [0] none, { t with clock := k }))) ∧
        wordSem.state.handler t = 0 ∧
          wordSem.state.gc_fun t = word_gc_fun c ∧
            init_store_ok c (wordSem.state.store t) (wordSem.state.memory t) (wordSem.state.mdomain t)
                (wordSem.state.code_buffer t) (wordSem.state.data_buffer t) ∧
              good_dimindex α ∧
                arch_width_bits (arch_wordsize (asm_config.ISA coo)) = dimindex α ∧
                  lookup 0 (wordSem.state.locals t) = some (Loc 1 0) ∧
                    wordSem.state.stack t = [] ∧
                      conf_ok (dimindex α) c ∧
                        wordSem.state.termdep t = 0 ∧
                          code_rel c (fromAList prog) x1 ∧
                            (cc = fun cfg =>
                                OPTION_MAP (PAIR_MAP bytes_to_mlstring (PAIR_MAP (MAP upper_w2w) I)) ∘
                                  tcc cfg ∘ MAP fun x => compile_part c x) ∧
                              Abbrev (tco = PAIR_MAP I (MAP fun x => compile_part c x) ∘ co) ∧
                                (∀ (n : Nat), EVERY (fun (n, _) => data_num_stubs ≤ n) (Prod.snd (co n))) ∧
                                  code_rel_ext (dimindex α) x1 (wordSem.state.code t) ∧
                                    domain x1 = domain (wordSem.state.code t) ∧
                                      wordSem.state.be t = data_to_word.recordtype.config.seldef.be c ∧
                                        wordSem.state.stack_max t = some 1 ∧
                                          wordSem.state.locals_size t = some 0 ∧
                                            ¬wordSem.state.stack_limit t = 0 ∧
                                              wordSem.state.compile_oracle t =
                                                  PAIR_MAP I
                                                      (MAP fun p =>
                                                        full_compile_single (dimindex α) tt kk aa coo (p, none)) ∘
                                                    tco ∧
                                                Abbrev
                                                    (tcc = fun conf progs =>
                                                      wordSem.state.compile t conf
                                                        (MAP
                                                          (fun p =>
                                                            full_compile_single (dimindex α) tt kk aa coo (p, none))
                                                          progs)) ∧
                                                  fs = wordSem.state.stack_size t ∧
                                                    wordSem.state.ptr_eq_rel t = word_ptr_eq c ∧
                                                      wordSem.state.ptr_eq_oracle t = none ∧
                                                        ¬Fail =
                                                            dataSem.semantics (wordSem.state.ffi t) (fromAList prog) co cc
                                                              po (data_to_word.recordtype.config.seldef.arch_width c)
                                                              zero_limits fs start →
      (data_lang_safe_for_space (wordSem.state.ffi t) po (fromAList prog) (get_limits c t) fs start ∧
            ¬data_to_word.recordtype.config.seldef.gc_kind c = None →
          word_lang_safe_for_space t start) ∧
        IN (wordSem.semantics t start)
          (extend_with_resource_limit'
            (data_lang_safe_for_space (wordSem.state.ffi t) po (fromAList prog) (get_limits c t) fs start ∧
              ¬data_to_word.recordtype.config.seldef.gc_kind c = None)
            (INSERT
              (dataSem.semantics (wordSem.state.ffi t) (fromAList prog) co cc po
                (data_to_word.recordtype.config.seldef.arch_width c) zero_limits fs start)
              EMPTY)) := by
  rintro ⟨he, hh, hg, hi, hd, ha, hl, hs, hc, ht, hcode, hcc, hco, hall, hx,
    hdom, hb, hm, hls, hlim, ho, htc, hf, hp, _, hn⟩
  obtain ⟨safe, sem⟩ := compile_semantics_oracle { t with ptr_eq_oracle := some po }
    c prog x1 cc tcc tco co coo tt kk aa fs po start
    ⟨hh, hg, hi, hd, hl, hs, hc, ht, hcode, hcc, hco, hall, hx, hdom, hb, hm, hls,
      hlim, ha, ho, htc, hf, hp, rfl, hn⟩
  rw [wordProps.semantics_ptr_eq_oracle t start po he] at sem
  refine ⟨fun h k r u hu => ?_, sem⟩
  obtain ⟨rest, hk⟩ := he k
  rw [hu] at hk
  exact safe h k r { u with ptr_eq_oracle := some rest } hk

end data_to_wordProof
