import CakeML.Aux.M13PartN.Final

/-! Labels and conventions of whole compiled programs. -/

open Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

abbrev WProgs := List (Nat × Nat × wordLang.prog × metadata)

theorem every_mem {α : Type} {P : α → Prop} {l : List α} : EVERY P l ↔ ∀ x ∈ l, P x :=
  Aux.M12PartF.every_iff _ _

theorem sgcl {α : Type} {p : List (Nat × stackLang.prog × α)} {elabs : HOL.set Nat}
    (h : ∀ x ∈ p, ∀ l, stackProps.get_code_labels x.2.1 l →
      stackProps.stack_get_handler_labels x.1 x.2.1 l ∨
        ∃ n, l = (n,0) ∧ (n ∈ p.map (fun x => x.1) ∨ elabs n)) :
    stackProps.stack_good_code_labels p elabs := by
  rintro l ⟨_, ⟨q, rfl, hq⟩, hl⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  rcases h x hx l hl with h | ⟨n, e, h | h⟩
  · exact .inl ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, h⟩
  · exact .inr (.inl ⟨n, e, h⟩)
  · exact .inr (.inr (.inl ⟨n, e, h⟩))

theorem sghl {α : Type} {p : List (Nat × stackLang.prog × α)}
    (h : ∀ x ∈ p, ∀ l, stackProps.get_code_labels x.2.1 l → l.2 ≠ 0 →
      stackProps.stack_get_handler_labels x.1 x.2.1 l) :
    stackProps.stack_good_handler_labels p := by
  rintro l ⟨⟨_, ⟨q, rfl, hq⟩, hl⟩, h0⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact .inl ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, h x hx l hl h0⟩

theorem seq_salloc_code (a : Nat) (p : stackLang.prog) :
    stackProps.get_code_labels (.Seq (.StackAlloc a) p) = stackProps.get_code_labels p := by
  rw [meas_code.seq, meas_code.salloc, un_l]

theorem seq_salloc_hand (n a : Nat) (p : stackLang.prog) :
    stackProps.stack_get_handler_labels n (.Seq (.StackAlloc a) p) =
      stackProps.stack_get_handler_labels n p := by
  rw [(meas_hand n).seq, (meas_hand n).salloc, un_l]

theorem cws_code {ac : asm_config} {k : Nat} {ps : WProgs} {bs}
    (hg : ∀ y ∈ ps, wordConvs.good_handlers y.1 y.2.2.1) :
    ∀ x ∈ (compile_word_to_stack ac false k ps bs).1, ∀ l, stackProps.get_code_labels x.2.1 l →
      l = (wordLang.raise_stub_location,0) ∨ l = (wordLang.store_consts_stub_location,0) ∨
      (∃ m, l = (m,0) ∧ ∃ y ∈ ps, wordConvs.get_code_labels y.2.2.1 m) ∨
      stackProps.stack_get_handler_labels x.1 x.2.1 l := by
  intro x hx l hl
  obtain ⟨y, hy, a, bs', kf, hk, e1, e2⟩ := cws_mem _ _ _ _ _ x hx
  rw [e2, seq_salloc_code] at hl
  rw [e2, seq_salloc_hand, e1]
  rcases comp_code ac false y.2.2.1 bs' kf y.1 rfl (hg y hy) l hl with h | h | ⟨m, h, h'⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨m, h, y, hy, h'⟩))
  · exact .inr (.inr (.inr h))

theorem raise_code (k : Nat) : stackProps.get_code_labels (raise_stub false k) = EMPTY := by
  simp only [raise_stub, stackProps.get_code_labels, un_l, if_false, Bool.false_eq_true]

theorem store_code (k : Nat) : stackProps.get_code_labels (store_consts_stub k) = EMPTY := by
  simp only [store_consts_stub, stackProps.get_code_labels, un_l]

theorem compile_code {ac : asm_config} {ps : WProgs}
    (hg : ∀ y ∈ ps, wordConvs.good_handlers y.1 y.2.2.1) :
    ∀ x ∈ (word_to_stack.compile ac false ps).2.2.2, ∀ l, stackProps.get_code_labels x.2.1 l →
      l = (wordLang.raise_stub_location,0) ∨ l = (wordLang.store_consts_stub_location,0) ∨
      (∃ m, l = (m,0) ∧ ∃ y ∈ ps, wordConvs.get_code_labels y.2.2.1 m) ∨
      stackProps.stack_get_handler_labels x.1 x.2.1 l := by
  obtain ⟨bs, m1, m2, e⟩ := compile_list ac false ps
  rw [e]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · intro l hl; dsimp only at hl; rw [raise_code] at hl; exact hl.elim
  rcases List.mem_cons.mp hx with rfl | hx
  · intro l hl; dsimp only at hl; rw [store_code] at hl; exact hl.elim
  exact cws_code hg x hx

theorem compile_fst (ac : asm_config) (perf : Bool) (ps : WProgs) :
    (word_to_stack.compile ac perf ps).2.2.2.map Prod.fst =
      wordLang.raise_stub_location :: wordLang.store_consts_stub_location :: ps.map Prod.fst := by
  obtain ⟨bs, m1, m2, e⟩ := compile_list ac perf ps
  rw [e]; simp [cws_fst]

theorem good_code_compile {ac : asm_config} {ps : WProgs} {elabs : HOL.set Nat}
    (h : wordConvs.good_code_labels ps elabs) :
    stackProps.stack_good_code_labels (word_to_stack.compile ac false ps).2.2.2 elabs := by
  obtain ⟨hg, hs⟩ := h
  have hg := every_mem.mp hg
  apply sgcl
  intro x hx l hl
  have hf := compile_fst ac false ps
  rw [show (word_to_stack.compile ac false ps).2.2.2.map (fun x => x.1) = _ from hf]
  rcases compile_code hg x hx l hl with h | h | ⟨m, h, y, hy, h'⟩ | h
  · exact .inr ⟨_, h, .inl (by simp)⟩
  · exact .inr ⟨_, h, .inl (by simp)⟩
  · refine .inr ⟨m, h, ?_⟩
    rcases hs m ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, h'⟩ with h | h
    · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · exact .inr h
  · exact .inl h

theorem good_code_cws {ac : asm_config} {k : Nat} {ps : WProgs} {bs} {elabs : HOL.set Nat}
    (h1 : elabs wordLang.raise_stub_location) (h2 : elabs wordLang.store_consts_stub_location)
    (h : wordConvs.good_code_labels ps elabs) :
    stackProps.stack_good_code_labels (compile_word_to_stack ac false k ps bs).1 elabs := by
  obtain ⟨hg, hs⟩ := h
  have hg := every_mem.mp hg
  apply sgcl
  intro x hx l hl
  have hf := cws_fst ac false k ps bs
  rw [show (compile_word_to_stack ac false k ps bs).1.map (fun x => x.1) = _ from hf]
  rcases cws_code hg x hx l hl with h | h | ⟨m, h, y, hy, h'⟩ | h
  · exact .inr ⟨_, h, .inr h1⟩
  · exact .inr ⟨_, h, .inr h2⟩
  · refine .inr ⟨m, h, ?_⟩
    rcases hs m ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, h'⟩ with h | h
    · exact .inl h
    · exact .inr h
  · exact .inl h

theorem good_hand_compile {ac : asm_config} {ps : WProgs}
    (hg : ∀ y ∈ ps, wordConvs.good_handlers y.1 y.2.2.1) :
    stackProps.stack_good_handler_labels (word_to_stack.compile ac false ps).2.2.2 := by
  apply sghl
  intro x hx l hl h0
  rcases compile_code hg x hx l hl with h | h | ⟨m, h, y, hy, h'⟩ | h
  · exact absurd (by rw [h]) h0
  · exact absurd (by rw [h]) h0
  · exact absurd (by rw [h]) h0
  · exact h

theorem good_hand_cws {ac : asm_config} {k : Nat} {ps : WProgs} {bs}
    (hg : ∀ y ∈ ps, wordConvs.good_handlers y.1 y.2.2.1) :
    stackProps.stack_good_handler_labels (compile_word_to_stack ac false k ps bs).1 := by
  apply sghl
  intro x hx l hl h0
  rcases cws_code hg x hx l hl with h | h | ⟨m, h, y, hy, h'⟩ | h
  · exact absurd (by rw [h]) h0
  · exact absurd (by rw [h]) h0
  · exact absurd (by rw [h]) h0
  · exact h

theorem cws_lab {ac : asm_config} {perf : Bool} {k : Nat} {ps : WProgs} {bs} :
    ∀ x ∈ (compile_word_to_stack ac perf k ps bs).1, ∃ y ∈ ps, x.1 = y.1 ∧
      stackProps.extract_labels x.2.1 = wordConvs.extract_labels y.2.2.1 := by
  intro x hx
  obtain ⟨y, hy, a, bs', kf, hk, e1, e2⟩ := cws_mem _ _ _ _ _ x hx
  refine ⟨y, hy, e1, ?_⟩
  rw [e2, meas_lab.seq, meas_lab.salloc, comp_lab, List.nil_append]

theorem raise_lab (k : Nat) : stackProps.extract_labels (raise_stub false k) = [] := by
  simp only [raise_stub, stackProps.extract_labels, if_false, Bool.false_eq_true, List.nil_append]

theorem store_lab (k : Nat) : stackProps.extract_labels (store_consts_stub k) = [] := by
  simp only [store_consts_stub, stackProps.extract_labels, List.nil_append]

theorem no_install_of_code {ps : WProgs} (hd : ALL_DISTINCT (ps.map Prod.fst))
    (h : ∀ k n p md, sptree.lookup k (sptree.fromAList ps) = some (n,p,md) → wordConvs.no_install p) :
    ∀ y ∈ ps, wordConvs.no_install y.2.2.1 := by
  rintro ⟨k, n, p, md⟩ hy
  refine h k n p md ?_
  rw [_root_.Aux.lookup_fromAList]
  exact alookup_mem _ _ _ ((Aux.M12PartF.distinct_iff _).mp hd) hy

/-- All register conventions of one compiled function. -/
theorem all_convs {ac : asm_config} {k bits : Nat} {p : wordLang.prog} {a : Nat} {bs} {kf : Nat × Nat × Nat}
    (hk : kf.1 = k) (hb : isa_bits ac = bits)
    (h : wordConvs.full_inst_ok_less ac p ∧
      (ac.two_reg_arith → wordConvs.every_inst wordConvs.two_reg_inst p) ∧
      (wordConvs.no_share_inst p ∨ ac.ISA ≠ .Ag32) ∧ wordConvs.post_alloc_conventions bits k p)
    (h4 : 4 < k) (hr : k+1 < ac.reg_count - ac.avoid_regs.length) :
    let q := stackLang.Seq (.StackAlloc a) (comp ac false p bs kf).1
    stackProps.stack_asm_name ac q ∧ stackProps.stack_asm_remove ac q ∧ stackProps.alloc_arg q ∧
      stackProps.reg_bound q (k+2) ∧ stackProps.call_args q 1 2 3 4 0 := by
  subst hk
  obtain ⟨h1, h2, h3, h5, -, h6⟩ := h
  refine ⟨⟨trivial, comp_name hb rfl h5 h6 h1 h2 h3 hr h4⟩, ⟨trivial, comp_remove hr⟩,
    ⟨trivial, comp_alloc⟩, ⟨trivial, comp_bound h6 (by omega) rfl⟩, ⟨trivial, comp_callargs h6⟩⟩

theorem raise_convs {ac : asm_config} {k : Nat} (hr : k+1 < ac.reg_count - ac.avoid_regs.length) :
    stackProps.stack_asm_name ac (raise_stub false k) ∧ stackProps.stack_asm_remove ac (raise_stub false k) := by
  simp [raise_stub, stackProps.stack_asm_name, stackProps.stack_asm_remove, stackProps.reg_name]
  omega

theorem store_convs {ac : asm_config} {k : Nat} (hr : k+1 < ac.reg_count - ac.avoid_regs.length) :
    stackProps.stack_asm_name ac (store_consts_stub k) ∧ stackProps.stack_asm_remove ac (store_consts_stub k) := by
  simp [store_consts_stub, stackProps.stack_asm_name, stackProps.stack_asm_remove, stackProps.reg_name]
  omega

theorem raise_convs2 (k : Nat) :
    stackProps.alloc_arg (raise_stub false k) ∧ stackProps.reg_bound (raise_stub false k) (k+2) ∧
      stackProps.call_args (raise_stub false k) 1 2 3 4 0 := by
  simp [raise_stub, stackProps.alloc_arg, stackProps.reg_bound, stackProps.call_args]

theorem store_convs2 (k : Nat) (h : 4 ≤ k) :
    stackProps.alloc_arg (store_consts_stub k) ∧ stackProps.reg_bound (store_consts_stub k) (k+2) ∧
      stackProps.call_args (store_consts_stub k) 1 2 3 4 0 := by
  simp [store_consts_stub, stackProps.alloc_arg, stackProps.reg_bound, stackProps.call_args]
  omega

theorem raise_noi (k : Nat) : stackProps.no_install (raise_stub false k) ∧
    stackProps.no_shmemop (raise_stub false k) := by
  simp [raise_stub, stackProps.no_install, stackProps.no_shmemop]

theorem store_noi (k : Nat) : stackProps.no_install (store_consts_stub k) ∧
    stackProps.no_shmemop (store_consts_stub k) := by
  simp [store_consts_stub, stackProps.no_install, stackProps.no_shmemop]

end Aux.M13PartN
