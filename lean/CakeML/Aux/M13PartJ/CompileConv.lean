import CakeML.Aux.M13PartJ.CompileSim

/-! Conventions established by `full_compile_single`, domains of code tables, and the dependence of
`semantics` on the outcomes only. -/

open Classical
noncomputable section
namespace Aux.M13PartJ
open wordSem wordLang word_to_word wordConvs word_alloc

theorem labels_rel_eq {α : Type} {a b c : List α} (h : labels_rel a b) (e : b = c) : labels_rel a c :=
  e ▸ h

theorem labels_rel_tr {α : Type} {a b c : List α} (h1 : labels_rel a b) (h2 : labels_rel b c) :
    labels_rel a c :=
  ⟨fun h => h2.1 (h1.1 h), fun x hx => h1.2 x (h2.2 x hx)⟩

theorem fcs_conv {B : Type} (n m : Nat) (p : prog) (md : B) (o : Option (HOL.num_map Nat))
    (t : Prop) (k a : Nat) (c : asm.asm_config) (r : prog)
    (hr : r = (full_compile_single (asm.isa_bits c) t k a c ((n,m,p,md),o)).2.2.1) :
    labels_rel (extract_labels p) (extract_labels r) ∧ flat_exp_conventions r ∧
    post_alloc_conventions (asm.isa_bits c) k r ∧
    (every_inst (inst_ok_less c) p ∧ asm.addr_offset_ok c 0 ∧ asm.hw_offset_ok c 0 ∧
      asm.byte_offset_ok c 0 → full_inst_ok_less c r) ∧
    (t → every_inst two_reg_inst r) := by
  generalize hbits : asm.isa_bits c = bits at hr ⊢
  have er : r = word_remove.remove_must_terminate
    (word_alloc bits n c a k (remove_dead_prog bits (word_unreach.remove_unreach
      (word_inst.three_to_two_reg_prog t (word_copy.copy_prop (word_cse.word_common_subexp_elim
        (remove_dead_prog bits (full_ssa_cc_trans bits m (word_inst.inst_select bits c
          (max_var bits (word_simp.compile_exp bits p) + 1) (word_simp.compile_exp bits p))))))))) o) := hr
  rw [er]
  clear er hr
  have l1 := wordConvsProof.extract_labels_compile_exp bits p
  have i1 := wordConvsProof.compile_exp_no_inst (inst_ok_less c) bits p
  generalize word_simp.compile_exp bits p = p1 at l1 i1 ⊢
  have l2 := labels_rel_eq l1 (wordConvsProof.inst_select_lab_pres bits c (max_var bits p1 + 1) p1)
  have f2 := wordConvsProof.inst_select_flat_exp_conventions bits c (max_var bits p1 + 1) p1
  have i2 := wordConvsProof.inst_select_full_inst_ok_less bits c (max_var bits p1 + 1) p1
  generalize word_inst.inst_select bits c (max_var bits p1 + 1) p1 = p2 at l2 f2 i2 ⊢
  have l3 := labels_rel_eq l2 (wordConvsProof.full_ssa_cc_trans_lab_pres bits p2 m)
  have f3 := wordConvsProof.full_ssa_cc_trans_flat_exp_conventions (bits := bits) p2 m f2
  have i3 := word_allocProof.full_ssa_cc_trans_full_inst_ok_less (bits := bits) p2 m c
  have c3 := word_allocProof.full_ssa_cc_trans_pre_alloc_conventions (bits := bits) m p2
  generalize full_ssa_cc_trans bits m p2 = p3 at l3 f3 i3 c3 ⊢
  have R4 := @wordConvsProof.remove_dead_prog_conventions p3 bits c two_reg_inst
  generalize remove_dead_prog bits p3 = p4 at R4 ⊢
  have l4 := labels_rel_eq l3 R4.2.2.2.2.2
  have f4 := R4.1 f3
  have c4 := R4.2.2.1 c3
  have l5 := labels_rel_eq l4 (wordConvsProof.extract_labels_word_common_subexp_elim (p := p4)).symm
  have f5 := wordConvsProof.flat_exp_conventions_word_common_subexp_elim f4
  have c5 := word_cseProof.pre_alloc_conventions_word_common_subexp_elim p4 c4
  have i5 := word_cseProof.full_inst_ok_less_word_common_subexp_elim c p4
  generalize word_cse.word_common_subexp_elim p4 = p5 at l5 f5 c5 i5 ⊢
  have l6 := labels_rel_eq l5 (wordConvsProof.extract_labels_copy_prop (p := p5)).symm
  have f6 := wordConvsProof.flat_exp_conventions_copy_prop f5
  have c6 := wordConvsProof.pre_alloc_conventions_copy_prop c5
  have i6 := @wordConvsProof.full_inst_ok_less_copy_prop c p5
  generalize word_copy.copy_prop p5 = p6 at l6 f6 c6 i6 ⊢
  have l7 := labels_rel_eq l6 (wordConvsProof.three_to_two_reg_prog_lab_pres (b := t) p6)
  have f7 := wordConvsProof.three_to_two_reg_prog_flat_exp_conventions (b := t) p6 f6
  have c7 := wordConvsProof.three_to_two_reg_prog_pre_alloc_conventions (b := t) p6 c6
  have i7 := wordConvsProof.three_to_two_reg_prog_full_inst_ok_less (b := t) (c := c) p6
  have t7 := wordConvsProof.three_to_two_reg_prog_two_reg_inst (b := t) p6
  generalize word_inst.three_to_two_reg_prog t p6 = p7 at l7 f7 c7 i7 t7 ⊢
  have l8 := labels_rel_tr l7 (wordConvsProof.labels_rel_remove_unreach (q := p7))
  have f8 := wordConvsProof.flat_exp_conventions_remove_unreach p7 f7
  have c8 := wordConvsProof.pre_alloc_conventions_remove_unreach c7
  have i8 := wordConvsProof.full_inst_ok_less_remove_unreach c p7
  have t8 := wordConvsProof.every_inst_remove_unreach two_reg_inst p7
  generalize word_unreach.remove_unreach p7 = p8 at l8 f8 c8 i8 t8 ⊢
  have R9 := @wordConvsProof.remove_dead_prog_conventions p8 bits c two_reg_inst
  generalize remove_dead_prog bits p8 = p9 at R9 ⊢
  have l9 := labels_rel_eq l8 R9.2.2.2.2.2
  have f9 := R9.1 f8
  have c9 := R9.2.2.1 c8
  have l10 := labels_rel_eq l9 (wordConvsProof.word_alloc_lab_pres bits n c a k p9 o)
  have f10 := wordConvsProof.word_alloc_flat_exp_conventions bits n c a k p9 o f9
  have c10 := word_allocProof.pre_post_conventions_word_alloc bits n a k c p9 o ⟨hbits, c9⟩
  have i10 := word_allocProof.word_alloc_full_inst_ok_less n a k bits p9 o c
  have t10 := wordConvsProof.word_alloc_two_reg_inst bits n c a k p9 o
  generalize word_alloc bits n c a k p9 o = p10 at l10 f10 c10 i10 t10 ⊢
  have R11 := wordConvsProof.remove_must_terminate_conventions bits two_reg_inst p10 c k
  dsimp only at R11
  generalize word_remove.remove_must_terminate p10 = p11 at R11 ⊢
  refine ⟨labels_rel_eq l10 R11.2.2.2.2, R11.1 f10, R11.2.2.1 c10, ?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact R11.2.1 (i10 ⟨hbits, R9.2.1 (i8 (i7 (i6 (i5 (R4.2.1 (i3 ⟨hbits,
      i2 ⟨hbits, h2, h3, h4, i1 h1⟩⟩))))))⟩)
  · intro ht
    exact R11.2.2.2.1 (t10 (R9.2.2.2.1 (t8 (t7 ht))))

/-! ### Domains -/

theorem alookup_iff {β : Type} (l : List (Nat × β)) (k : Nat) :
    (∃ v, HOL.ALOOKUP l k = some v) ↔ k ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [HOL.ALOOKUP]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    by_cases h : a = k
    · subst h; simp [HOL.ALOOKUP]
    · simp only [HOL.ALOOKUP, if_neg h, ih, List.map_cons, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (e | e)
        · exact (h e.symm).elim
        · exact e

theorem dom_fromAList {β β' : Type} (l : List (Nat × β)) (l' : List (Nat × β'))
    (h : l.map Prod.fst = l'.map Prod.fst) :
    sptree.domain (sptree.fromAList l) = sptree.domain (sptree.fromAList l') := by
  funext k
  apply propext
  rw [Aux.domain_iff, Aux.domain_iff]
  simp only [Aux.lookup_fromAList]
  rw [alookup_iff, alookup_iff, h]

theorem dom_union {β β' : Type} (s t : HOL.num_map β) (s' t' : HOL.num_map β')
    (h1 : sptree.domain s = sptree.domain s') (h2 : sptree.domain t = sptree.domain t') :
    sptree.domain (sptree.union s t) = sptree.domain (sptree.union s' t') := by
  have key : ∀ {γ : Type} (a b : HOL.num_map γ) k, sptree.domain (sptree.union a b) k ↔
      sptree.domain a k ∨ sptree.domain b k := by
    intro γ a b k
    simp only [Aux.domain_iff, Aux.lookup_union]
    cases sptree.lookup k a <;> simp
  funext k
  apply propext
  rw [key, key, h1, h2]

theorem compile_names {β : Type} (c1 : config) (c2 : asm.asm_config)
    (code : List (Nat × Nat × prog × β)) (col : List (Option (HOL.num_map Nat)))
    (code' : List (Nat × Nat × prog × β)) (h : word_to_word.compile c1 c2 code = (col,code')) :
    code'.map Prod.fst = code.map Prod.fst := by
  have e : code' = (code.zip (next_n_oracle code.length c1.col_oracle).1).map
      (full_compile_single (asm.isa_bits c2) c2.two_reg_arith
        (c2.reg_count - (5 + c2.avoid_regs.length)) c1.reg_alg c2) := (congrArg Prod.snd h).symm
  rw [e]
  have hlen := (Aux.M12PartH.next_oracle_length code.length c1.col_oracle).symm
  generalize (next_n_oracle code.length c1.col_oracle).1 = os at hlen ⊢
  clear e h
  induction code generalizing os with
  | nil => rfl
  | cons x xs ih =>
    cases os with
    | nil => cases hlen
    | cons o os =>
      simp only [List.zip_cons_cons, List.map_cons]
      rw [ih os (Nat.succ.inj hlen)]
      rfl

theorem tr_id {α C F : Type}
    {cc : C → List (Nat × Ent) → Option (List HOL.word8 × List (HOL.word α) × C)}
    {l : HOL.num_map Ent} {X : state α C F} (h : X.compile = cc) :
    tr id cc l X = {X with code := l} := by
  subst h; rfl

/-! ### `semantics` -/

theorem semantics_congr {α C F C' F' : Type} (s : state α C F) (t : state α C' F') (start : Nat)
    (h : ∀ k, (evaluate (.Call none (some start) [0] none, {s with clock := k})).1 =
        (evaluate (.Call none (some start) [0] none, {t with clock := k})).1 ∧
      (evaluate (.Call none (some start) [0] none, {s with clock := k})).2.ffi.io_events =
        (evaluate (.Call none (some start) [0] none, {t with clock := k})).2.ffi.io_events) :
    semantics s start = semantics t start := by
  have key : ∀ {C F : Type} (s : state α C F) (Q : Option (result α) → ffi.outcome → Prop)
      (res : ffi.behaviour),
      (∃ (k : Nat) (t : state α C F) (r : Option (result α)) (oc : ffi.outcome),
        evaluate (.Call none (some start) [0] none, {s with clock := k}) = (r,t) ∧ Q r oc ∧
          res = ffi.Terminate oc t.ffi.io_events) ↔
      ∃ (k : Nat) (oc : ffi.outcome),
        Q (evaluate (.Call none (some start) [0] none, {s with clock := k})).1 oc ∧
        res = ffi.Terminate oc
          (evaluate (.Call none (some start) [0] none, {s with clock := k})).2.ffi.io_events := by
    intro C F s Q res
    constructor
    · rintro ⟨k, t, r, oc, e, h1, h2⟩
      exact ⟨k, oc, by rw [e]; exact ⟨h1, h2⟩⟩
    · rintro ⟨k, oc, h1, h2⟩
      exact ⟨k, _, _, oc, rfl, h1, h2⟩
  unfold semantics
  dsimp only
  simp only [key s, key t, (h _).1, (h _).2]

end Aux.M13PartJ
