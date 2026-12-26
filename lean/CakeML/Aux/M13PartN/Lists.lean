import CakeML.Aux.M13PartN.Conv

/-! Entries of the output of `compile_word_to_stack` and `compile`. -/

open Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

theorem compile_prog_eq (ac : asm_config) (perf : Bool) (p : wordLang.prog) (n k : Nat)
    (bs : misc.app_list Nat × Nat) : ∃ a kf, kf.1 = k ∧
    (compile_prog ac perf p n k bs).1 = .Seq (.StackAlloc a) (comp ac perf p bs kf).1 := by
  unfold compile_prog
  exact ⟨_, (k, _, _), rfl, rfl⟩

theorem cws_cons (ac : asm_config) (perf : Bool) (k i n : Nat) (p : wordLang.prog) (md : metadata)
    (ps) (bs : misc.app_list Nat × Nat) : ∃ bs',
    (compile_word_to_stack ac perf k ((i,n,p,md)::ps) bs).1 =
      (i, (compile_prog ac perf p n k bs).1, md) :: (compile_word_to_stack ac perf k ps bs').1 := by
  refine ⟨(compile_prog ac perf p n k bs).2.2, ?_⟩
  simp only [compile_word_to_stack]

theorem cws_fst (ac : asm_config) (perf : Bool) (k : Nat) :
    ∀ (ps : List (Nat × Nat × wordLang.prog × metadata)) bs,
    (compile_word_to_stack ac perf k ps bs).1.map Prod.fst = ps.map Prod.fst
  | [], bs => by simp [compile_word_to_stack]
  | (i,n,p,md)::ps, bs => by
      obtain ⟨bs', h⟩ := cws_cons ac perf k i n p md ps bs
      rw [h]; simp [cws_fst ac perf k ps bs']

theorem cws_mem (ac : asm_config) (perf : Bool) (k : Nat) :
    ∀ (ps : List (Nat × Nat × wordLang.prog × metadata)) bs,
    ∀ x ∈ (compile_word_to_stack ac perf k ps bs).1, ∃ y ∈ ps, ∃ a bs' kf, kf.1 = k ∧ x.1 = y.1 ∧
      x.2.1 = .Seq (.StackAlloc a) (comp ac perf y.2.2.1 bs' kf).1
  | [], bs, x, hx => by simp [compile_word_to_stack] at hx
  | (i,n,p,md)::ps, bs, x, hx => by
      obtain ⟨bs', h⟩ := cws_cons ac perf k i n p md ps bs
      rw [h] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨a, kf, hk, e⟩ := compile_prog_eq ac perf p n k bs
        exact ⟨_, List.mem_cons_self .., a, bs, kf, hk, rfl, e⟩
      · obtain ⟨y, hy, r⟩ := cws_mem ac perf k ps bs' x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, r⟩

theorem compile_list (ac : asm_config) (perf : Bool) (ps : List (Nat × Nat × wordLang.prog × metadata)) :
    ∃ bs m1 m2, (word_to_stack.compile ac perf ps).2.2.2 =
      (wordLang.raise_stub_location, raise_stub perf (ac.reg_count - (5 + ac.avoid_regs.length)), m1) ::
      (wordLang.store_consts_stub_location, store_consts_stub (ac.reg_count - (5 + ac.avoid_regs.length)), m2) ::
      (compile_word_to_stack ac perf (ac.reg_count - (5 + ac.avoid_regs.length)) ps bs).1 := by
  unfold word_to_stack.compile
  exact ⟨if perf then (misc.app_list.List [16],1) else (misc.app_list.List [4],1), _, _, rfl⟩

/-- A predicate on output programs that is known for each `comp` and for the two stubs. -/
theorem compile_all {ac : asm_config} {perf : Bool} {ps : List (Nat × Nat × wordLang.prog × metadata)}
    {P : stackLang.prog → Prop} {W : wordLang.prog → Prop}
    (hr : P (raise_stub perf (ac.reg_count - (5 + ac.avoid_regs.length))))
    (hs : P (store_consts_stub (ac.reg_count - (5 + ac.avoid_regs.length))))
    (hc : ∀ a p bs kf, kf.1 = ac.reg_count - (5 + ac.avoid_regs.length) → W p →
      P (.Seq (.StackAlloc a) (comp ac perf p bs kf).1))
    (hp : ∀ y ∈ ps, W y.2.2.1) : ∀ x ∈ (word_to_stack.compile ac perf ps).2.2.2, P x.2.1 := by
  obtain ⟨bs, m1, m2, e⟩ := compile_list ac perf ps
  rw [e]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hr
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  obtain ⟨y, hy, a, bs', kf, hk, -, e⟩ := cws_mem _ _ _ _ _ x hx
  rw [e]; exact hc _ _ _ _ hk (hp y hy)

theorem cws_all {ac : asm_config} {perf : Bool} {k : Nat} {bs}
    {ps : List (Nat × Nat × wordLang.prog × metadata)}
    {P : stackLang.prog → Prop} {W : wordLang.prog → Prop}
    (hc : ∀ a p bs kf, kf.1 = k → W p → P (.Seq (.StackAlloc a) (comp ac perf p bs kf).1))
    (hp : ∀ y ∈ ps, W y.2.2.1) : ∀ x ∈ (compile_word_to_stack ac perf k ps bs).1, P x.2.1 := by
  intro x hx
  obtain ⟨y, hy, a, bs', kf, hk, -, e⟩ := cws_mem _ _ _ _ _ x hx
  rw [e]; exact hc _ _ _ _ hk (hp y hy)

end Aux.M13PartN
