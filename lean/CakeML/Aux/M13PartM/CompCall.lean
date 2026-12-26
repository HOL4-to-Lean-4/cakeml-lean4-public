/-
  The returning call for `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompArgs

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

/-- What a returning call does with the result `z` of the callee. -/
def afterCall (rh : stackLang.prog) (l1 l2 : Nat) (h : Option (stackLang.prog × Nat × Nat))
    (z : Option (stackSem.result α) × stackSem.state α C F) : Option (stackSem.result α) × stackSem.state α C F :=
  match z.1 with
  | some (.Result x) => if x ≠ .Loc l1 l2 then (some .Error,z.2) else stackSem.evaluate (rh,z.2)
  | some (.Exception x) => match h with
      | none => (some (.Exception x),z.2)
      | some (h,hl1,hl2) => if x ≠ .Loc hl1 hl2 then (some .Error,z.2) else stackSem.evaluate (h,z.2)
  | none | some (.Break _) | some (.Continue _) => (some .Error,z.2)
  | r => (r,z.2)

/-- The destination is a register that survives, or a label. -/
def DestOK (k n : Nat) (dest : Sum Nat Nat) (t : stackSem.state α C F) : Prop :=
  dest = .inl n ∨ ∃ r, dest = .inr r ∧ r ≠ 0 ∧ r ≠ k ∧ stackSem.get_var r t = some (.Loc n 0)

theorem DestOK.find {n : Nat} {dest} (h : DestOK k n dest t) {q md'} (hq : sptree.lookup n t.code = some (q,md')) :
    stackSem.find_code dest (HOL.fdomsub t.regs 0) t.code = some q := by
  rcases h with rfl | ⟨r, rfl, h1, _, h2⟩
  · show (sptree.lookup n t.code).map Prod.fst = _; rw [hq]; rfl
  · have h2 : HOL.FLOOKUP t.regs r = some (.Loc n 0) := h2
    have h3 : HOL.FLOOKUP (HOL.fdomsub t.regs 0) r = some (.Loc n 0) := by rw [look_dom, if_neg h1]; exact h2
    simp only [stackSem.find_code, h3, hq]; rfl

theorem DestOK.regs {n : Nat} {dest} (h : DestOK k n dest t) (hr : ∀ i, i ≠ k → stackSem.get_var i t' = stackSem.get_var i t) :
    DestOK k n dest t' := by
  rcases h with rfl | ⟨r, rfl, h1, h2, h3⟩
  · exact .inl rfl
  · exact .inr ⟨r, rfl, h1, h2, (hr r h2).trans h3⟩

theorem call_core {n args1 callee md ss r2 l1 l2 dest} {L : List Nat}
    (h : SRel ac k 0 0 s t L (args1.length-k)) (hLN : s.locals = LN)
    (hcode : sptree.lookup n s.code = some (args1.length,callee,md)) (hss : ss = sptree.lookup n s.stack_size)
    (ha : ArgsAt k args1 (stackSem.set_var 0 (.Loc l1 l2) t)) (hd : DestOK k n dest t) (h0 : t.clock ≠ 0)
    (he : wordSem.evaluate (callee,wordSem.call_env args1 ss (wordSem.dec_clock s)) = (r2,s2)) (hr : r2 ≠ some .Error)
    (ih : CC ac callee (wordSem.call_env args1 ss (wordSem.dec_clock s))) :
    ∃ ck t1 r1, Gr t t1 ∧ (Bad s2 r1 t1 ∨ (r1 = r2.map compile_result ∧ ∃ fs svc, Good ac k fs svc L s.handler r2 s2 t1)) ∧
      ∀ rh hh c, r1 ≠ some .TimeOut ∨ c = 0 →
        stackSem.evaluate (.Call (some (rh,0,l1,l2)) dest hh,Aux.M13PartM.ack (ck+c) t) =
          afterCall rh l1 l2 hh (r1,Aux.M13PartM.ack c t1) := by
  have hT : SRel ac k 0 0 s (stackSem.set_var 0 (.Loc l1 l2) t) L (args1.length-k) :=
    { h with locals := by intro n v hv; rw [hLN, Aux.lookup_LN] at hv; cases hv }
  obtain ⟨q, md', hq, fs, svc, ck, t1, r1, e1, g1⟩ := enter hT.decClock hcode hss
    (show ArgsAt k args1 (stackSem.dec_clock (stackSem.set_var 0 (.Loc l1 l2) t)) from ha) he hr ih
  refine ⟨ck, t1, r1, ?_, ?_, ?_⟩
  · have g := ev_gr_ack e1
    exact (Gr.of_eq rfl rfl : Gr t (stackSem.dec_clock (stackSem.set_var 0 (.Loc l1 l2) t))).trans g
  · rcases g1 with g1 | ⟨g1, g2⟩
    · exact .inl g1
    · exact .inr ⟨g1, fs, svc, g2⟩
  · intro rh hh c hc
    rw [ev_Call_ret]
    have hf : stackSem.find_code dest (HOL.fdomsub (Aux.M13PartM.ack (ck+c) t).regs 0) (Aux.M13PartM.ack (ck+c) t).code = some q :=
      hd.find hq
    rw [hf]
    dsimp only
    rw [if_neg (show ¬ (Aux.M13PartM.ack (ck+c) t).clock = 0 from fun e => h0 (Nat.eq_zero_of_add_eq_zero_right e))]
    have hz : stackSem.evaluate (q,stackSem.dec_clock (stackSem.set_var 0 (.Loc l1 l2) (Aux.M13PartM.ack (ck+c) t))) =
        (r1,Aux.M13PartM.ack c t1) := by
      show stackSem.evaluate (q,stackSem.dec_clock (Aux.M13PartM.ack (ck+c) (stackSem.set_var 0 (.Loc l1 l2) t))) = _
      rw [dec_ack (t := stackSem.set_var 0 (.Loc l1 l2) t) h0, ← ack_ack]
      rcases hc with hc | hc
      · exact ev_ack e1 hc c
      · subst hc; exact e1
    rw [hz]
    rfl

theorem call_end {n args1 callee md ss envs ns rh l1 l2 dest res} {hh : Option (Nat × wordLang.prog × Nat × Nat)}
    {L : List Nat} {rh' : stackLang.prog} {hh' : Option (stackLang.prog × Nat × Nat)}
    (h : SRel ac k 0 0 {wordSem.push_env envs hh s with locals := LN, locals_size := some 0} t L (args1.length-k))
    (hcode : sptree.lookup n s.code = some (args1.length,callee,md)) (hss : ss = sptree.lookup n s.stack_size)
    (ha : ArgsAt k args1 (stackSem.set_var 0 (.Loc l1 l2) t)) (hd : DestOK k n dest t)
    (he : (if s.clock = 0 then
        (some .TimeOut,wordSem.flush_state True {s with stack := [], stack_max := (wordSem.call_env args1 ss (wordSem.push_env envs hh s)).stack_max})
      else Aux.M12PartC.callRet ns envs rh l1 l2 hh
        (wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s))) = (res,s1)) (hr : res ≠ some .Error)
    (ih : s.clock ≠ 0 → CC ac callee (Aux.M12PartC.callSt args1 ss envs hh s))
    (kres : ∀ s2 v ys, s.clock ≠ 0 → wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s) = (some (.Result v ys),s2) →
      Aux.M12PartC.callRet ns envs rh l1 l2 hh (some (.Result v ys),s2) = (res,s1) →
      ∀ t1 : stackSem.state α C F, Gr t t1 → SRel ac k 0 0 s2 t1 L (ys.length-(k-1)) → RetAt k ys t1 →
        Runs ac k f f' lens s.handler res s1 rh' t1)
    (kexc : ∀ s2 v w, s.clock ≠ 0 → wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s) = (some (.Exception v w),s2) →
      Aux.M12PartC.callRet ns envs rh l1 l2 hh (some (.Exception v w),s2) = (res,s1) →
      ∀ t1 : stackSem.state α C F, Gr t t1 →
        Good ac k 0 0 L (wordSem.push_env envs hh s).handler (some (.Exception v w)) s2 t1 →
        (hh' = none ∧ res = some (.Exception v w) ∧ Good ac k f f' lens s.handler res s1 t1) ∨
        (∃ q h1 h2, hh' = some (q,h1,h2) ∧ v = .Loc h1 h2 ∧ Runs ac k f f' lens s.handler res s1 q t1)) :
    Runs ac k f f' lens s.handler res s1 (.Call (some (rh',0,l1,l2)) dest hh') t := by
  have hck : s.clock = t.clock := h.clock
  split at he
  · rename_i h0
    cases he
    obtain ⟨c1, c2, bb, i, bs2, i2, f0, q, c3, c4, c5, c6, ⟨md', c7⟩, c8⟩ := h.code _ _ _ _ hcode
    refine .of_eval (t1 := stackSem.empty_env t) ?_ ⟨?_, ?_⟩
    · rw [ev_Call_ret, hd.find c7]
      dsimp only
      rw [if_pos (by omega)]; rfl
    · rw [flush_ffi]; exact h.ffi.symm
    · rw [(Aux.M12PartC.flush_clock _ _).1]; exact hck
  · rename_i h0
    rcases hz : wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s) with ⟨r2, s2⟩
    rw [hz] at he
    have hr2 : r2 ≠ some .Error := by rintro rfl; cases he; exact hr rfl
    obtain ⟨ck, t1, r1, hg, g1, ev⟩ := call_core h rfl hcode hss ha hd (by omega) hz hr2 (ih h0)
    rcases g1 with g1 | ⟨rfl, fs, svc, g1⟩
    · refine ⟨ck, t1, r1, ?_, .inl (g1.callRet he)⟩
      have := ev rh' hh' 0 (.inr rfl)
      rw [g1.1] at this ⊢
      exact this
    · rcases r2 with _ | r2
      · cases he; exact absurd rfl hr
      · cases r2 with
        | Result v ys =>
          have hv : v = .Loc l1 l2 := by
            simp only [Aux.M12PartC.callRet] at he
            split at he
            · cases he; exact absurd rfl hr
            · rename_i h1; exact Classical.byContradiction fun h2 => h1 (.inl h2)
          obtain ⟨c2, t2, res2, e2, g2⟩ := kres s2 v ys h0 hz he t1 hg g1.1 g1.2
          refine ⟨ck+c2, t2, res2, ?_, g2⟩
          rw [ev rh' hh' c2 (.inl (by simp [compile_result]))]
          subst hv
          show (if (word_loc.Loc l1 l2 : word_loc α) ≠ .Loc l1 l2 then _ else _) = _
          rw [if_neg (by simp)]
          exact e2
        | Exception v w =>
          rcases kexc s2 v w h0 hz he t1 hg g1 with ⟨rfl, rfl, g2⟩ | ⟨q, h1, h2, rfl, rfl, c2, t2, res2, e2, g2⟩
          · exact ⟨ck, t1, _, ev rh' none 0 (.inr rfl), .inr ⟨rfl, g2⟩⟩
          · refine ⟨ck+c2, t2, res2, ?_, g2⟩
            rw [ev rh' _ c2 (.inl (by simp [compile_result]))]
            show (if (word_loc.Loc h1 h2 : word_loc α) ≠ .Loc h1 h2 then _ else _) = _
            rw [if_neg (by simp)]
            exact e2
        | Break _ => cases he; exact absurd rfl hr
        | Continue _ => cases he; exact absurd rfl hr
        | Error => exact absurd rfl hr2
        | TimeOut => cases he; exact ⟨ck, t1, _, ev rh' hh' 0 (.inr rfl), .inr ⟨rfl, g1⟩⟩
        | NotEnoughSpace => cases he; exact ⟨ck, t1, _, ev rh' hh' 0 (.inr rfl), .inr ⟨rfl, g1⟩⟩
        | FinalFFI _ => cases he; exact ⟨ck, t1, _, ev rh' hh' 0 (.inr rfl), .inr ⟨rfl, g1⟩⟩

/-! ### wordLang facts about a call -/

theorem dom_even (h : SRel ac k f f' s t lens extra) {names envs} (hc : wordSem.cut_envs names s.locals = some envs)
    {l : HOL.num_map (word_loc α)} (hd : sptree.domain l = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)) :
    ∀ n v, sptree.lookup n l = some v → EVEN n := by
  intro n v hv
  have h1 : sptree.domain l n := (Aux.domain_iff _ _).2 ⟨v, hv⟩
  rw [hd] at h1
  obtain ⟨rfl, _, _⟩ := cut_envs_get hc
  have key : ∀ m : HOL.num_set, sptree.domain (sptree.inter s.locals m) n → EVEN n := by
    intro m hm
    obtain ⟨x, hx⟩ := (Aux.domain_iff _ _).1 hm
    rw [Aux.lookup_inter] at hx
    split at hx
    · exact (h.locals n x hx).1
    · cases hx
  rcases h1 with h1 | h1
  · exact key _ h1
  · exact key _ h1

theorem ret_word {ns envs rh l1 l2 hh args1 ss callee v ys res} (h0 : s.clock ≠ 0)
    (e : wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s) = (some (.Result v ys),s2))
    (he : Aux.M12PartC.callRet ns envs rh l1 l2 hh (some (.Result v ys),s2) = (res,s1)) (hr : res ≠ some .Error) :
    ys.length = ns.length ∧ s2.clock < s.clock ∧ s2.termdep = s.termdep ∧
      s2.handler = (wordSem.push_env envs hh s).handler ∧
      ∃ m e0 e xs, s2.stack = .StackFrame m e0 e (hh.map (fun h => (s.handler,h.2.2.1,h.2.2.2))) :: xs ∧
      ∃ s3, wordSem.pop_env s2 = some s3 ∧ sptree.domain s3.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) ∧
        wordSem.evaluate (rh,wordSem.set_vars ns ys s3) = (res,s1) := by
  haveI := (st_nonempty s).1; haveI := (st_nonempty s).2
  have c := Aux.M12PartC.evaluate_ck callee (Aux.M12PartC.callSt args1 ss envs hh s)
  have sw := wordProps.evaluate_stack_swap callee (Aux.M12PartC.callSt args1 ss envs hh s)
  rw [e] at c sw
  obtain ⟨c1, c2⟩ := c
  have c1 : s2.clock ≤ s.clock - 1 := c1
  obtain ⟨w1, w2, _⟩ := sw
  simp only [Aux.M12PartC.callRet] at he
  split at he
  · cases he; exact absurd rfl hr
  rename_i h1
  split at he
  · cases he; exact absurd rfl hr
  rename_i s3 h3
  split at he
  rotate_left
  · cases he; exact absurd rfl hr
  rename_i h4
  refine ⟨Classical.byContradiction fun h2 => h1 (.inr h2), by omega, c2, w2, ?_⟩
  rcases hs : s2.stack with _ | ⟨⟨m, e0, e, o⟩, xs⟩
  · rw [hs] at w1; exact w1.elim
  · rw [hs] at w1
    obtain ⟨⟨_, _, _, w3⟩, _⟩ := w1
    exact ⟨m, e0, e, xs, by subst w3; rfl, s3, h3, h4, he⟩

theorem exc_word_none {envs args1 ss callee v w}
    (e : wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs none s) = (some (.Exception v w),s2)) :
    s.handler + 1 ≤ s.stack.length := by
  haveI := (st_nonempty s).1; haveI := (st_nonempty s).2
  have sw := wordProps.evaluate_stack_swap callee (Aux.M12PartC.callSt args1 ss envs none s)
  rw [e] at sw
  obtain ⟨w1, e0, e1, n, ls, m, lss, w2, _⟩ := sw
  have w1 : s.handler < s.stack.length + 1 := w1
  rcases Nat.lt_or_ge s.handler s.stack.length with h | h
  · exact h
  · exfalso
    have w2 : LASTN (s.handler+1) (.StackFrame s.locals_size (sptree.toAList envs.1) (wordSem.env_to_list envs.2 s.permute).1 none :: s.stack) = _ := w2
    rw [LASTN_all (by rw [List.length_cons]; omega)] at w2
    cases w2

theorem exc_word_some {envs args1 ss callee v w} {hh : Nat × wordLang.prog × Nat × Nat}
    (e : wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs (some hh) s) = (some (.Exception v w),s2)) :
    s2.handler = s.handler := by
  haveI := (st_nonempty s).1; haveI := (st_nonempty s).2
  have sw := wordProps.evaluate_stack_swap callee (Aux.M12PartC.callSt args1 ss envs (some hh) s)
  rw [e] at sw
  obtain ⟨w1, e0, e1, n, ls, m, lss, w2, _, _, _, w3, _⟩ := sw
  have w2 : LASTN (s.stack.length+1) (.StackFrame s.locals_size (sptree.toAList envs.1) (wordSem.env_to_list envs.2 s.permute).1
    (some (s.handler,hh.2.2.1,hh.2.2.2)) :: s.stack) = _ := w2
  rw [LASTN_all (by rw [List.length_cons]; omega)] at w2
  cases w2
  exact w3

end
end Aux.M13PartM
