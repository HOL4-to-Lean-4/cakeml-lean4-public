/-
  The `Loop` case of `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompEasy
import CakeML.Aux.M12PartA.Trees

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

/-- Forgetting local variables. -/
theorem SRel.shrink (h : SRel ac k f f' s t lens extra) {l : HOL.num_map (word_loc α)}
    (hs : ∀ n v, sptree.lookup n l = some v → sptree.lookup n s.locals = some v) (hw : sptree.wf l) :
    SRel ac k f f' {s with locals := l} t lens extra :=
  { h with wf := hw, locals := fun n v hv => h.locals n v (hs n v hv) }

theorem cut_envs_get {β : Type} {ns : wordLang.cutsets} {l : HOL.num_map β} {e : HOL.num_map β × HOL.num_map β}
    (h : wordSem.cut_envs ns l = some e) : e = (sptree.inter l ns.1,sptree.inter l ns.2) ∧
      (∀ n, (sptree.lookup n ns.1).isSome → (sptree.lookup n l).isSome) ∧
      (∀ n, (sptree.lookup n ns.2).isSome → (sptree.lookup n l).isSome) := by
  unfold wordSem.cut_envs wordSem.cut_names at h
  by_cases h1 : HOL.SUBSET (sptree.domain ns.1) (sptree.domain l)
  · by_cases h2 : HOL.SUBSET (sptree.domain ns.2) (sptree.domain l)
    · simp only [if_pos h1, if_pos h2] at h
      cases h
      refine ⟨rfl, fun n hn => ?_, fun n hn => ?_⟩
      · exact Option.isSome_iff_exists.2 ((Aux.domain_iff _ _).1 (h1 _ ((Aux.domain_iff _ _).2 (Option.isSome_iff_exists.1 hn))))
      · exact Option.isSome_iff_exists.2 ((Aux.domain_iff _ _).1 (h2 _ ((Aux.domain_iff _ _).2 (Option.isSome_iff_exists.1 hn))))
    · simp only [if_pos h1, if_neg h2] at h; cases h
  · simp only [if_neg h1] at h; cases h

theorem cut_env_get {β : Type} {ns : wordLang.cutsets} {l e : HOL.num_map β} (h : wordSem.cut_env ns l = some e) :
    sptree.wf e ∧ ∀ n v, sptree.lookup n e = some v →
      sptree.lookup n l = some v ∧ ((sptree.lookup n ns.1).isSome ∨ (sptree.lookup n ns.2).isSome) := by
  unfold wordSem.cut_env at h
  obtain ⟨p, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, _, _⟩ := cut_envs_get h1
  refine ⟨Aux.M12PartA.wf_union _ _ (Aux.M12PartA.wf_inter _ _) (Aux.M12PartA.wf_inter _ _), fun n v hv => ?_⟩
  rw [Aux.lookup_union, Aux.lookup_inter, Aux.lookup_inter] at hv
  cases h2 : sptree.lookup n ns.2 with
  | some y =>
    simp only [h2] at hv
    cases h3 : sptree.lookup n l with
    | some z => simp only [h3] at hv; exact ⟨hv, .inr rfl⟩
    | none =>
      simp only [h3] at hv
      cases h4 : sptree.lookup n ns.1 <;> simp [h4] at hv
  | none =>
    simp only [h2] at hv
    cases h4 : sptree.lookup n ns.1 with
    | none => simp [h4] at hv
    | some y => simp only [h4] at hv; exact ⟨hv, .inl rfl⟩

theorem SRel.cut (h : SRel ac k f f' s t lens extra) {ns e} (hc : wordSem.cut_env ns s.locals = some e) :
    SRel ac k f f' {s with locals := e} t lens extra :=
  h.shrink (fun n v hv => ((cut_env_get hc).2 n v hv).1) (cut_env_get hc).1

theorem flush_stack_max {C' : Type} (s : wordSem.state α C' F) :
    (wordSem.flush_state True s).stack_max = s.stack_max ∧ (wordSem.flush_state True s).stack_limit = s.stack_limit := by
  simp [wordSem.flush_state]

theorem Bad.flush {res1} (h : Bad s1 res1 t1) : Bad (wordSem.flush_state True s1) res1 t1 :=
  h.congr (flush_ffi s1) (flush_stack_max s1).1 (flush_stack_max s1).2

theorem cont_loop_iff (r : Option (wordSem.result α)) :
    stackSem.cont_loop (r.map compile_result) ↔ wordSem.cont_loop r := by
  rcases r with _ | r
  · exact Iff.rfl
  · cases r <;> exact Iff.rfl

theorem exit_loop_map {r : Option (wordSem.result α)} (h : r ≠ some (.Break 0)) :
    stackSem.exit_loop (r.map compile_result) = (wordSem.exit_loop r).map compile_result := by
  rcases r with _ | r
  · rfl
  · cases r with
    | Break n =>
      have hn : n ≠ 0 := fun e => h (by rw [e])
      show (if n = 0 then none else _) = _
      rw [if_neg hn]; rfl
    | _ => rfl

theorem dec_ack {c : Nat} (h : t.clock ≠ 0) :
    stackSem.dec_clock (Aux.M13PartM.ack c t) = Aux.M13PartM.ack c (stackSem.dec_clock t) := by
  have : t.clock + c - 1 = t.clock - 1 + c := by omega
  simp only [stackSem.dec_clock, Aux.M13PartM.ack, this]

theorem SRel.decClock (h : SRel ac k f f' s t lens extra) :
    SRel ac k f f' (wordSem.dec_clock s) (stackSem.dec_clock t) lens extra := by
  have := h.setClock (s.clock - 1)
  unfold stackSem.dec_clock wordSem.dec_clock
  rw [← h.clock]; exact this

theorem ev_gr_ack {p r} {ck : Nat} (e : stackSem.evaluate (p,Aux.M13PartM.ack ck t) = (r,t1)) : Gr t t1 := by
  have := ev_gr p (Aux.M13PartM.ack ck t)
  rw [e] at this; exact (Gr.ack ck t).trans this

theorem CC_Loop {names exits : HOL.num_set} {body : wordLang.prog}
    (hb : ∀ env, CC ac body {s with locals := env})
    (hl : ∀ s' : wordSem.state α (Nat × C) F, s'.termdep = s.termdep → s'.clock < s.clock → CC ac (.Loop names body exits) s') :
    CC ac (.Loop names body exits) s := by
  intro k f f' res s2 t bs bs' sprog lens he hr h hpo hf hc hbm hla hm
  have hm1 : wordLang.max_var (dimindex α) body < 2*f'+2*k := (lt_max3 hm).2.1
  have hc0 := hc
  rw [comp_Loop] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  have pc : wordConvs.post_alloc_conventions (dimindex α) k body := ⟨hpo.1.2.1, hpo.2.1, hpo.2.2⟩
  rw [Aux.M12PartC.ev_Loop] at he
  rcases hcut : wordSem.cut_env (names,HOL.LN) s.locals with _ | env
  · simp only [hcut] at he; cases he; exact absurd rfl hr
  simp only [hcut] at he
  have hck := Aux.M12PartC.evaluate_ck body {s with locals := env}
  rcases h1 : wordSem.evaluate (body,{s with locals := env}) with ⟨r1, s1⟩
  rw [h1] at he hck
  dsimp only at he
  have hr1 : r1 ≠ some .Error := by
    rintro rfl
    simp only [wordSem.cont_loop, wordSem.exit_loop, if_false] at he
    split at he
    · rename_i h2; cases h2
    · cases he; exact hr rfl
  obtain ⟨ck, t1, res1, e1, g⟩ := hb env k f f' r1 s1 t bs _ _ lens h1 hr1 (h.cut hcut) pc hf rfl hbm hla hm1
  rcases g with g | ⟨rfl, g⟩
  · -- overflow in the body
    refine ⟨ck, t1, res1, ?_, .inl ?_⟩
    · rw [ev_Loop, e1, g.1]; dsimp only
      rw [if_neg (show ¬ stackSem.cont_loop (some (.Halt (.Word 2))) from id)]; rfl
    · split at he
      · split at he
        · cases he; exact g.flush
        · exact Bad.later (s1 := wordSem.dec_clock s1) (g.congr rfl rfl rfl) he
      · split at he
        · split at he
          · cases he; exact g
          · rename_i s3 h3
            cases he
            obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.1 h3
            exact g.congr rfl rfl rfl
        · cases he; exact g
  · split at he
    · rename_i hcl
      have hcs := (cont_loop_iff r1).2 hcl
      have hrel : SRel ac k f f' s1 t1 lens 0 := by
        rcases r1 with _ | r1
        · exact g
        · cases r1 <;> first | exact g | exact hcl.elim
      split at he
      · rename_i h0
        cases he
        refine ⟨ck, stackSem.empty_env t1, _, ?_, .inr ⟨rfl, ?_⟩⟩
        · rw [ev_Loop, e1]; dsimp only
          rw [if_pos hcs, if_pos (hrel.clock ▸ h0)]; rfl
        · exact ⟨(flush_ffi s1).trans hrel.ffi.symm, (flush_clock s1).trans hrel.clock⟩
      · rename_i h0
        have h0' : t1.clock ≠ 0 := hrel.clock ▸ h0
        have hh : s1.handler = s.handler := by
          rcases r1 with _ | r1
          · exact (ev_handler h1).trans rfl
          · cases r1 <;> first | exact (ev_handler_cont h1).trans rfl | exact hcl.elim
        have gr := ev_gr_ack e1
        have c2 : s1.clock ≤ s.clock := hck.1
        obtain ⟨ck2, t2, res2, e2, g2⟩ := hl (wordSem.dec_clock s1) hck.2 (by show s1.clock - 1 < s.clock; omega)
          k f f' res s2 (stackSem.dec_clock t1) bs _ _ lens he hr hrel.decClock hpo hf hc0
          (hbm.gr (gr.trans (.of_eq rfl rfl))) (hla.gr (gr.trans (.of_eq rfl rfl))) hm
        refine ⟨ck + ck2, t2, res2, ?_, ?_⟩
        · rw [← ack_ack, ev_Loop, ev_ack e1 ?_ ck2]
          · have h9 : ¬ (Aux.M13PartM.ack ck2 t1).clock = 0 := by
              show ¬ (t1.clock + ck2 = 0); omega
            dsimp only
            rw [if_pos hcs, if_neg h9, dec_ack h0']
            exact e2
          · rcases r1 with _ | r1
            · simp
            · cases r1 <;> first | (simp [compile_result]; done) | exact hcl.elim
        · have hh : (wordSem.dec_clock s1).handler = s.handler := hh
          rw [hh] at g2; exact g2
    · rename_i hcl
      have hcs := mt (cont_loop_iff r1).1 hcl
      split at he
      · rename_i hb0
        subst hb0
        have hrel : SRel ac k f f' s1 t1 lens 0 := g
        split at he
        · cases he; exact absurd rfl hr
        · rename_i s3 h3
          cases he
          obtain ⟨e, h4, rfl⟩ := Option.map_eq_some_iff.1 h3
          refine ⟨ck, t1, none, ?_, .inr ⟨rfl, hrel.cut h4⟩⟩
          rw [ev_Loop, e1]; dsimp only
          rw [if_neg hcs]; rfl
      · rename_i hb0
        cases he
        refine ⟨ck, t1, _, ?_, .inr ⟨rfl, ?_⟩⟩
        · rw [ev_Loop, e1]; dsimp only
          rw [if_neg hcs, exit_loop_map hb0]
        · rcases r1 with _ | r1
          · exact absurd trivial hcl
          · cases r1 <;> exact g

end
end Aux.M13PartM
