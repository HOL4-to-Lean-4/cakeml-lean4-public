import CakeML.Compiler.Backend.Semantics.WordSem

open Classical HOL wordSem
noncomputable section
namespace Aux.M12PartF

theorem gc_gc_fun {α C F : Type} (s t : state α C F)
    (h : gc s = some t) : t.gc_fun = s.gc_fun := by
  unfold gc at h
  repeat' first | split at h | (cases h; rfl) | cases h

theorem pop_gc_fun {α C F : Type} (s t : state α C F)
    (h : pop_env s = some t) : t.gc_fun = s.gc_fun := by
  unfold pop_env at h
  split at h
  all_goals try { cases h; rfl }
  cases h

theorem alloc_gc_fun {α C F : Type} (w : HOL.word α) (ns : wordLang.cutsets)
    (s : state α C F) (r : Option (result α)) (t : state α C F)
    (h : alloc w ns s = (r,t)) : t.gc_fun = s.gc_fun := by
  unfold alloc at h
  repeat' first | split at h | (cases h; simp [flush_state]; done)
  all_goals
    have hg := gc_gc_fun _ _ (by assumption)
    try have hp := pop_gc_fun _ _ (by assumption)
    simp only [push_env, set_store] at hg
    cases h
    first | simpa [flush_state] using hg | simpa [flush_state] using hp.trans hg

theorem share_gc_fun {α C F : Type} (op : asm.memop) (v : Nat) (ad : HOL.word α)
    (s : state α C F) (r : Option (result α)) (t : state α C F)
    (h : share_inst op v ad s = (r,t)) : t.gc_fun = s.gc_fun := by
  cases op <;> unfold share_inst at h
  all_goals simp only [sh_mem_set_var, sh_mem_store, sh_mem_store_byte, sh_mem_store16,
    sh_mem_store32] at h
  all_goals repeat' first | split at h | (cases h <;> first | rfl | (simp [flush_state, set_var]; done))

theorem inst_gc_fun {α C F : Type} (i : asm.inst) (s t : state α C F)
    (h : inst i s = some t) : t.gc_fun = s.gc_fun := by
  unfold inst at h
  simp only [assign] at h
  all_goals repeat' first
    | split at h
    | (rw [Option.map_eq_some_iff] at h; obtain ⟨_,_,h⟩ := h)
  all_goals try { cases h <;> rfl }
  all_goals
    unfold mem_store at h
    split at h <;> cases h
    rfl

theorem fixed_bounds {α C F : Type} (s : state α C F)
    (x : Option (result α) × state α C F) (r : Option (result α)) (t : state α C F)
    (h : fix_clock s x = (r,t)) : t.clock ≤ s.clock ∧ t.termdep = s.termdep := by
  cases x
  cases h
  exact ⟨Nat.min_le_left _ _,rfl⟩

theorem pop_clocks {α C F : Type} (s t : state α C F)
    (h : pop_env s = some t) : t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold pop_env at h
  split at h
  all_goals try { cases h; exact ⟨rfl,rfl⟩ }
  cases h

set_option maxHeartbeats 2000000 in
set_option pp.structureInstances false in
theorem evaluate_gc_fun {α C F : Type} (p : wordLang.prog) (s t : state α C F)
    (r : Option (result α)) (h : evaluate (p,s) = (r,t)) : t.gc_fun = s.gc_fun := by
  let rec go (q : wordLang.prog) (u : state α C F) :
      (evaluate (q,u)).2.gc_fun = u.gc_fun := by
    clear h
    cases q with
    | MustTerminate q =>
        rw [evaluate]
        split
        · rfl
        · dsimp only
          split
          · rfl
          · exact go q _
    | Seq q1 q2 =>
        rw [evaluate, fix_clock_evaluate]
        have hbounds := evaluate_clock q1 u _ _ rfl
        split
        · exact (go q2 _).trans (go q1 u)
        · exact go q1 u
    | If c v ri q1 q2 =>
        rw [evaluate]
        repeat' first | split | rfl | exact go q1 u | exact go q2 u
    | Loop ns body exits =>
        rw [evaluate]
        split
        · rfl
        · rename_i env he
          dsimp only
          rw [fix_clock_evaluate]
          have hb := go body {u with locals := env}
          have hbounds := evaluate_clock body {u with locals := env} _ _ rfl
          split
          · split
            · simpa [flush_state] using hb
            · exact (go (.Loop ns body exits) _).trans hb
          · split
            · split
              · exact hb
              · rename_i t ht
                unfold cut_state at ht
                obtain ⟨e,_,ht⟩ := Option.map_eq_some_iff.mp ht
                cases ht
                exact hb
            · exact hb
    | Call ret dest args handler =>
        rw [evaluate]
        split
        · rfl
        · rename_i xs hx
          split
          · rfl
          · split
            · rfl
            · rename_i args1 callee ss hc
              split
              · split
                · split
                  · simp [flush_state]
                  · have hg := go callee (call_env args1 ss (dec_clock u))
                    dsimp only
                    split <;> exact hg
                · rfl
              · rename_i ns names rh l1 l2
                split
                · rfl
                · split
                  · rfl
                  · rename_i envs he
                    split
                    · simp [flush_state]
                    · have hg := go callee (call_env args1 ss (push_env envs handler (dec_clock u)))
                      dsimp only
                      rw [fix_clock_evaluate]
                      generalize hev : evaluate (callee,call_env args1 ss (push_env envs handler (dec_clock u))) = rt at hg ⊢
                      obtain ⟨res,v⟩ := rt
                      have hv := evaluate_clock _ _ _ _ hev
                      dsimp only at hg hv
                      cases res with
                      | none => exact hg
                      | some rv =>
                          cases rv with
                          | Result w ys =>
                              dsimp only
                              split
                              · exact hg
                              · split
                                · exact hg
                                · rename_i t hp
                                  have hpop := pop_clocks _ _ hp
                                  have hpg := pop_gc_fun _ _ hp
                                  split
                                  · exact (go rh _).trans (hpg.trans hg)
                                  · exact hpg.trans hg
                          | Exception w y =>
                              dsimp only
                              split
                              · exact hg
                              · rename_i n eh el1 el2
                                split
                                · exact hg
                                · split
                                  · exact (go eh _).trans hg
                                  · exact hg
                          | _ => exact hg
    | _ =>
        rw [evaluate]
        repeat' first
          | split
          | (dsimp only; split)
          | rfl
          | (simp [flush_state]; done)
          | exact alloc_gc_fun _ _ _ _ _ rfl
          | exact share_gc_fun _ _ _ _ _ _ rfl
        all_goals try exact inst_gc_fun _ _ _ (by assumption)
        all_goals try
          (rename_i hm
           unfold mem_store at hm
           split at hm <;> cases hm <;> rfl)
        all_goals
          rename_i hj
          unfold jump_exc at hj
          repeat' first | split at hj | (cases hj; rfl) | cases hj
  termination_by (u.termdep,u.clock,sizeOf q)
  decreasing_by
    all_goals simp_wf
    all_goals simp_all +zetaDelta [Prod.lex_def, fix_clock, dec_clock, call_env, push_env,
      set_vars, set_var, sizeOf, wordLang.prog._sizeOf_1]
    all_goals omega
  simpa only [h] using go p s

theorem seq_cong {α C F : Type} (p p' q q' : wordLang.prog)
    (s : state α C F) (hp : evaluate (p,s) = evaluate (p',s))
    (hq : ∀ t : state α C F, evaluate (q,t) = evaluate (q',t)) :
    evaluate (.Seq p q,s) = evaluate (.Seq p' q',s) := by
  rw [evaluate, evaluate, hp]
  split
  · apply hq
  · rfl

theorem seq_cong_gc {α C F : Type} (p p' q q' : wordLang.prog)
    (s : state α C F) (R : gc_fun_type α stackLang.store_name → Prop)
    (hp : evaluate (p,s) = evaluate (p',s))
    (hq : ∀ t : state α C F, R t.gc_fun → evaluate (q,t) = evaluate (q',t))
    (hs : R s.gc_fun) : evaluate (.Seq p q,s) = evaluate (.Seq p' q',s) := by
  rw [evaluate, evaluate, fix_clock_evaluate, fix_clock_evaluate, hp]
  split
  · apply hq
    have hg := evaluate_gc_fun p' s _ _ rfl
    simpa only [hg] using hs
  · rfl

theorem seq_assoc {α C F : Type} (p q r : wordLang.prog) (s : state α C F) :
    evaluate (.Seq (.Seq p q) r,s) = evaluate (.Seq p (.Seq q r),s) := by
  conv => lhs; rw [evaluate, fix_clock_evaluate]
  conv => rhs; rw [evaluate, fix_clock_evaluate]
  rw [evaluate, fix_clock_evaluate]
  generalize he : evaluate (p,s) = rt
  obtain ⟨res,t⟩ := rt
  by_cases hr : res = none
  · subst res
    simp only [↓reduceIte]
    rw [evaluate, fix_clock_evaluate]
  · simp [hr]

theorem must_cong {α C F : Type} (p q : wordLang.prog) (s : state α C F)
    (h : ∀ t : state α C F, evaluate (p,t) = evaluate (q,t)) :
    evaluate (.MustTerminate p,s) = evaluate (.MustTerminate q,s) := by
  rw [evaluate, evaluate]
  split
  · rfl
  · dsimp only
    rw [h]

theorem call_map_cong {α C F : Type} (f : wordLang.prog → wordLang.prog)
    (hf : ∀ p (s : state α C F), evaluate (f p,s) = evaluate (p,s))
    (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat))
    (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
    evaluate (.Call (ret.map (fun z => (z.1,z.2.1,f z.2.2.1,z.2.2.2.1,z.2.2.2.2))) dest args
      (handler.map (fun z => (z.1,f z.2.1,z.2.2.1,z.2.2.2))),s) =
      evaluate (.Call ret dest args handler,s) := by
  cases ret <;> cases handler
  all_goals simp only [Option.map_none, Option.map_some]
  all_goals rw [evaluate, evaluate]
  all_goals dsimp only
  all_goals simp only [add_ret_loc, push_env, Option.map_some, Option.map_none,
    Option.some_ne_none, ↓reduceIte, hf]

set_option maxHeartbeats 2000000 in
theorem call_map_cong_gc {α C F : Type} (f : wordLang.prog → wordLang.prog)
    (R : gc_fun_type α stackLang.store_name → Prop)
    (hf : ∀ p (s : state α C F), R s.gc_fun → evaluate (f p,s) = evaluate (p,s))
    (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat))
    (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F)
    (hs : R s.gc_fun) :
    evaluate (.Call (ret.map (fun z => (z.1,z.2.1,f z.2.2.1,z.2.2.2.1,z.2.2.2.2))) dest args
      (handler.map (fun z => (z.1,f z.2.1,z.2.2.1,z.2.2.2))),s) =
      evaluate (.Call ret dest args handler,s) := by
  cases ret <;> cases handler
  all_goals simp only [Option.map_none, Option.map_some]
  all_goals rw [evaluate, evaluate]
  all_goals dsimp only
  all_goals simp only [add_ret_loc, push_env, Option.map_some, Option.map_none,
    Option.some_ne_none, ↓reduceIte]
  all_goals repeat'
    (try simp_all only [Option.some.injEq, Option.some_ne_none, reduceCtorEq, Prod.mk.injEq]) <;>
      first | rfl | split | (dsimp only; split)
  all_goals try simp only [fix_clock_evaluate] at *
  all_goals
    have hg := evaluate_gc_fun _ _ _ _ (by assumption)
    change _ = s.gc_fun at hg
    apply hf
    try have hp := pop_gc_fun _ _ (by assumption)
    first
    | simpa only [set_var, set_vars, hg] using hs
    | simpa only [set_var, set_vars, hp, hg] using hs

theorem if_cong {α C F : Type} (c : asm.cmp) (r : Nat) (ri : asm.reg_imm)
    (p p' q q' : wordLang.prog) (s : state α C F)
    (hp : ∀ t : state α C F, evaluate (p,t) = evaluate (p',t))
    (hq : ∀ t : state α C F, evaluate (q,t) = evaluate (q',t)) :
    evaluate (.If c r ri p q,s) = evaluate (.If c r ri p' q',s) := by
  rw [evaluate, evaluate]
  repeat' first | split | rfl | apply hp | apply hq

theorem if_seq {α C F : Type} (c : asm.cmp) (r : Nat) (ri : asm.reg_imm)
    (p q z : wordLang.prog) (s : state α C F) :
    evaluate (.Seq (.If c r ri p q) z,s) =
      evaluate (.If c r ri (.Seq p z) (.Seq q z),s) := by
  rw [evaluate, fix_clock_evaluate]
  conv => lhs; rw [evaluate]
  conv => rhs; rw [evaluate]
  repeat' first
    | split
    | rfl
    | (simp [fix_clock, evaluate]; done)
    | (rw [evaluate, fix_clock_evaluate]; done)
  all_goals simp_all only [evaluate, fix_clock_evaluate, Prod.fst, Option.some_ne_none, ↓reduceIte]

theorem seq_nonreturn {α C F : Type} (p q : wordLang.prog) (s : state α C F)
    (h : (evaluate (p,s)).1 ≠ none) : evaluate (.Seq p q,s) = evaluate (p,s) := by
  rw [evaluate, fix_clock_evaluate, if_neg h]

theorem w2i_formula {α : Type} (w : HOL.word α) :
    HOL.w2i w = if 2 ^ (HOL.dimindex α - 1) ≤ w.toNat then
      (w.toNat : Int) - (2 ^ HOL.dimindex α : Nat) else (w.toNat : Int) := by
  have hd : 0 < HOL.dimindex α := by unfold HOL.dimindex; split <;> omega
  have hb : HOL.dimindex α - 1 < HOL.dimindex α := by omega
  have hm : HOL.word_msb w ↔ 2 ^ (HOL.dimindex α - 1) ≤ w.toNat := by
    rw [HOL.word_msb, HOL.fcp_index, if_pos hb, ← BitVec.msb_eq_getLsbD_last,
      BitVec.msb_eq_decide]
    simp
  rw [HOL.w2i]
  by_cases h : HOL.word_msb w
  · have hn := hm.mp h
    rw [if_pos h, if_pos hn]
    change -((-w).toNat : Int) = (w.toNat : Int) - (2 ^ HOL.dimindex α : Nat)
    rw [BitVec.toNat_neg]
    have hp := Nat.two_pow_pos (HOL.dimindex α - 1)
    have hw := w.isLt
    have hz : 0 < w.toNat := by omega
    rw [Nat.mod_eq_of_lt (by omega), Int.natCast_sub (by omega)]
    omega
  · have hn : ¬ 2 ^ (HOL.dimindex α - 1) ≤ w.toNat := fun hn => h (hm.mpr hn)
    rw [if_neg h, if_neg hn]

theorem word_lt_w2i {α : Type} (a b : HOL.word α) :
    HOL.word_lt a b ↔ HOL.w2i a < HOL.w2i b := by
  have hd : 0 < HOL.dimindex α := by unfold HOL.dimindex; split <;> omega
  have hb : HOL.dimindex α - 1 < HOL.dimindex α := by omega
  have hm (w : HOL.word α) : HOL.word_msb w ↔ 2 ^ (HOL.dimindex α - 1) ≤ w.toNat := by
    rw [HOL.word_msb, HOL.fcp_index, if_pos hb, ← BitVec.msb_eq_getLsbD_last,
      BitVec.msb_eq_decide]
    simp
  have ha := a.isLt
  have hb' := b.isLt
  have hai : (a.toNat : Int) < ((2 ^ HOL.dimindex α : Nat) : Int) := Int.ofNat_lt.mpr ha
  have hbi : (b.toNat : Int) < ((2 ^ HOL.dimindex α : Nat) : Int) := Int.ofNat_lt.mpr hb'
  simp only [Int.natCast_pow] at hai hbi
  change (a.toNat : Int) < (2 : Int) ^ HOL.dimindex α at hai
  change (b.toNat : Int) < (2 : Int) ^ HOL.dimindex α at hbi
  rw [HOL.word_lt, w2i_formula, w2i_formula]
  by_cases h1 : HOL.word_msb a <;> by_cases h2 : HOL.word_msb b
  all_goals have hn1 := hm a
  all_goals have hn2 := hm b
  all_goals simp only [h1, h2, true_iff, false_iff] at hn1 hn2
  all_goals simp [h1, h2, hn1, hn2, HOL.w2n]
  all_goals omega

theorem w2i_toInt {α : Type} (w : HOL.word α) : HOL.w2i w = w.toInt := by
  rw [w2i_formula, BitVec.toInt_eq_toNat_cond]
  have hd : 0 < HOL.dimindex α := by unfold HOL.dimindex; split <;> omega
  have hp : 2 ^ HOL.dimindex α = 2 ^ (HOL.dimindex α - 1) * 2 := by
    conv => lhs; rw [show HOL.dimindex α = (HOL.dimindex α - 1) + 1 from by omega]
    exact Nat.pow_succ _ _
  split <;> split <;> omega

end Aux.M12PartF
