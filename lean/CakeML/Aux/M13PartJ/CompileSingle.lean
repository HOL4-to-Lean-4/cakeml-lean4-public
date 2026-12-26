import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Backend.Proofs.WordSimpProof
import CakeML.Compiler.Backend.Proofs.WordAllocProof
import CakeML.Compiler.Backend.Proofs.WordInstProof
import CakeML.Compiler.Backend.Proofs.WordCseProof
import CakeML.Compiler.Backend.Proofs.WordCopyProof
import CakeML.Compiler.Backend.Proofs.WordUnreachProof
import CakeML.Compiler.Backend.Proofs.WordConvsProof

/-! Correctness of the pipeline `compile_single`. -/

open Classical
noncomputable section
namespace Aux.M13PartJ
open wordSem wordLang word_to_word wordConvs word_alloc

/-- The final locals agree, except when the program ends inside a function body. -/
def rl {α : Type} (res : Option (result α)) (l l' : HOL.num_map (word_loc α)) : Prop :=
  bad_fun_return res ∨ l = l'

theorem rl_trans {α : Type} {res : Option (result α)} {l1 l2 l3 : HOL.num_map (word_loc α)}
    (h1 : rl res l1 l2) (h2 : rl res l2 l3) : rl res l1 l3 := by
  rcases h1 with h | h
  · exact Or.inl h
  · rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (h.trans h2)

theorem rl_match {α : Type} {res : Option (result α)} {l l' : HOL.num_map (word_loc α)} :
    (match res with
      | none => True
      | some (.Break _) => True
      | some (.Continue _) => True
      | some _ => l = l') ↔ rl res l l' := by
  rcases res with _ | r
  · exact ⟨fun _ => Or.inl trivial, fun _ => trivial⟩
  · cases r <;> simp [rl, bad_fun_return]

theorem wser_eq {α C F : Type} {s t : state α C F} (h : word_allocProof.word_state_eq_rel s t) :
    t = {s with locals := t.locals, permute := t.permute} := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23⟩ := h
  cases s; cases t
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  subst_vars
  rfl

theorem wser_mk {α C F : Type} (s : state α C F) (l : HOL.num_map (word_loc α)) (p : Nat → Nat → Nat) :
    word_allocProof.word_state_eq_rel s {s with locals := l, permute := p} := by
  unfold word_allocProof.word_state_eq_rel
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cs_lem {α C F B : Type} (bits n : Nat) (prog : prog) (st : state α C F)
    (c : asm.asm_config) (t : Prop) (k a name : Nat) (md : B) (col : Option (HOL.num_map Nat))
    (hb : bits = HOL.dimindex α) (hc : asm.isa_bits c = bits)
    (hd : sptree.domain st.locals = HOL.LIST_TO_SET (even_list n))
    (hg : word_simpProof.gc_fun_const_ok st.gc_fun) :
    ∃ perm', (evaluate (prog, {st with permute := perm'})).1 = some .Error ∨
      ∃ l p, evaluate ((compile_single bits t k a c ((name,n,prog,md),col)).2.2.1, st) =
        ((evaluate (prog, {st with permute := perm'})).1,
          {(evaluate (prog, {st with permute := perm'})).2 with locals := l, permute := p}) ∧
        rl (evaluate (prog, {st with permute := perm'})).1
          (evaluate (prog, {st with permute := perm'})).2.locals l := by
  have ecs : (compile_single bits t k a c ((name,n,prog,md),col)).2.2.1 =
    word_alloc bits name c a k (remove_dead_prog bits (word_unreach.remove_unreach
      (word_inst.three_to_two_reg_prog t (word_copy.copy_prop (word_cse.word_common_subexp_elim
        (remove_dead_prog bits (full_ssa_cc_trans bits n (word_inst.inst_select bits c
          (max_var bits (word_simp.compile_exp bits prog) + 1) (word_simp.compile_exp bits prog))))))))) col := rfl
  rw [ecs]
  clear ecs
  generalize ep1 : word_simp.compile_exp bits prog = p1
  generalize ep2 : word_inst.inst_select bits c (max_var bits p1 + 1) p1 = p2
  have f2 : flat_exp_conventions p2 := by
    rw [← ep2]; exact wordConvsProof.inst_select_flat_exp_conventions _ _ _ _
  generalize ep3 : full_ssa_cc_trans bits n p2 = p3
  have f3 : flat_exp_conventions p3 := by
    rw [← ep3]; exact wordConvsProof.full_ssa_cc_trans_flat_exp_conventions _ _ f2
  have w3 : wf_cutsets p3 := by
    rw [← ep3]; exact wordConvsProof.full_ssa_cc_trans_wf_cutsets _ _ _
  have d3 : every_inst distinct_tar_reg p3 := by
    rw [← ep3]; exact word_allocProof.full_ssa_cc_trans_distinct_tar_reg _ _
  generalize ep4 : remove_dead_prog bits p3 = p4
  have R4 := @wordConvsProof.remove_dead_prog_conventions p3 bits c distinct_tar_reg
  rw [ep4] at R4
  have f4 := R4.1 f3
  have w4 := R4.2.2.2.2.1 w3
  have d4 := R4.2.2.2.1 d3
  generalize ep5 : word_cse.word_common_subexp_elim p4 = p5
  have f5 : flat_exp_conventions p5 := by
    rw [← ep5]; exact wordConvsProof.flat_exp_conventions_word_common_subexp_elim f4
  have w5 : wf_cutsets p5 := by
    rw [← ep5]; exact wordConvsProof.wf_cutsets_word_common_subexp_elim w4
  have d5 : every_inst distinct_tar_reg p5 := by
    rw [← ep5]; exact word_cseProof.every_inst_distinct_tar_reg_word_common_subexp_elim _ d4
  generalize ep6 : word_copy.copy_prop p5 = p6
  have f6 : flat_exp_conventions p6 := by
    rw [← ep6]; exact wordConvsProof.flat_exp_conventions_copy_prop f5
  have w6 : wf_cutsets p6 := by
    rw [← ep6]; exact wordConvsProof.wf_cutsets_copy_prop w5
  have d6 : every_inst distinct_tar_reg p6 := by
    rw [← ep6]; exact wordConvsProof.every_inst_distinct_tar_reg_copy_prop d5
  generalize ep7 : word_inst.three_to_two_reg_prog t p6 = p7
  have f7 : flat_exp_conventions p7 := by
    rw [← ep7]; exact wordConvsProof.three_to_two_reg_prog_flat_exp_conventions _ f6
  have w7 : wf_cutsets p7 := by
    rw [← ep7]; exact wordConvsProof.three_to_two_reg_prog_wf_cutsets _ w6
  generalize ep8 : word_unreach.remove_unreach p7 = p8
  have f8 : flat_exp_conventions p8 := by
    rw [← ep8]; exact wordConvsProof.flat_exp_conventions_remove_unreach _ f7
  have w8 : wf_cutsets p8 := by
    rw [← ep8]; exact wordConvsProof.wf_cutsets_remove_unreach _ w7
  generalize ep9 : remove_dead_prog bits p8 = p9
  have R9 := @wordConvsProof.remove_dead_prog_conventions p8 bits c distinct_tar_reg
  rw [ep9] at R9
  have w9 := R9.2.2.2.2.1 w8
  have heven : word_allocProof.even_starting_locals st.locals := by
    intro x hx
    rw [hd] at hx
    obtain ⟨m, _, rfl⟩ : ∃ m, m < n ∧ x = 2 * m := by
      have hx' : x ∈ even_list n := by simpa [HOL.LIST_TO_SET] using hx
      simp only [even_list, Aux.GENLIST_eq] at hx'
      simpa [eq_comm] using hx'
    show 2 * m % 2 = 0
    omega
  obtain ⟨perm1, H1⟩ := word_allocProof.word_alloc_correct bits name a k c p9 col st ⟨hb, hc, heven, w9⟩
  obtain ⟨perm2, H2⟩ := word_allocProof.full_ssa_cc_trans_correct bits p2 {st with permute := perm1} n ⟨hb, hd⟩
  refine ⟨perm2, ?_⟩
  by_cases hne : (evaluate (prog, {st with permute := perm2})).1 = some .Error
  · exact Or.inl hne
  refine Or.inr ?_
  generalize hev : evaluate (prog, {st with permute := perm2}) = q at hne ⊢
  obtain ⟨res, rst⟩ := q
  dsimp only at hne ⊢
  have e1 : evaluate (p1, {st with permute := perm2}) = (res, rst) := by
    rw [← ep1, hb]
    exact word_simpProof.compile_exp_thm prog _ rst res ⟨hev, hne, hg⟩
  obtain ⟨l2, e2, m2⟩ := word_instProof.inst_select_thm bits c (max_var bits p1 + 1) p1
    {st with permute := perm2} res rst st.locals ⟨hb, e1,
      Aux.M12PartA.every_vars_mono bits p1 _ _ (word_allocProof.max_var_max bits p1)
        (fun x hx => Nat.lt_succ_of_le hx), hne, fun _ _ => rfl⟩
  rw [ep2] at e2
  have r2 : rl res rst.locals l2 := by
    rcases res with _ | r
    · exact Or.inl trivial
    · cases r <;> first | exact Or.inl trivial | exact Or.inr m2
  dsimp only at H2
  have e2' : evaluate (p2, {st with permute := perm2}) = (res, {rst with locals := l2}) := e2
  rw [ep3] at H2
  rw [show ({({st with permute := perm1} : state α C F) with permute := perm2}) =
    ({st with permute := perm2} : state α C F) from rfl, e2'] at H2
  simp only [if_neg hne] at H2
  obtain ⟨a1, a2, a3⟩ := H2
  have a3 := rl_match.mp a3
  have a2 := wser_eq a2
  dsimp only at a1 a2 a3
  -- the state after the ssa pass
  have e3 : ∃ l3 pp3, evaluate (p3, {st with permute := perm1}) =
      (res, {rst with locals := l3, permute := pp3}) ∧ rl res rst.locals l3 :=
    ⟨_, _, Prod.ext a1.symm a2, rl_trans r2 a3⟩
  obtain ⟨l3, pp3, e3, r3⟩ := e3
  obtain ⟨l4, e4, m4⟩ := word_allocProof.evaluate_remove_dead_prog bits p3 _ _ res ⟨hb, f3, e3, hne⟩
  have r4 := rl_match.mp m4
  rw [ep4] at e4
  have e5 := word_cseProof.word_common_subexp_elim_correct _ _ _ _ ⟨e4, f4, hne⟩
  rw [ep5] at e5
  have e6 := word_copyProof.evaluate_copy_prop p5 {st with permute := perm1} (by rw [e5]; exact hne)
  rw [ep6, e5] at e6
  have e7 := word_instProof.evaluate_three_to_two_reg_prog t p6 _ _ _ ⟨e6, hne, d6⟩
  rw [ep7] at e7
  have e8 := word_unreachProof.evaluate_remove_unreach p7 _ _ _ ⟨e7, hne⟩
  rw [ep8] at e8
  obtain ⟨l9, e9, m9⟩ := word_allocProof.evaluate_remove_dead_prog bits p8 _ _ res ⟨hb, f8, e8, hne⟩
  have r9 := rl_match.mp m9
  rw [ep9] at e9
  dsimp only at H1
  rw [e9] at H1
  simp only [if_neg hne] at H1
  obtain ⟨b1, b2, b3⟩ := H1
  have b3 := rl_match.mp b3
  have b2 := wser_eq b2
  exact ⟨_, _, Prod.ext b1.symm b2, rl_trans r3 (rl_trans r4 (rl_trans r9 b3))⟩

end Aux.M13PartJ
