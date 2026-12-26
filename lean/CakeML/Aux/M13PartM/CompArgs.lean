/-
  Pieces of a returning call for `comp_correct`: moving the arguments,
  running out of stack, and coming back to the frame of the caller.
-/
import CakeML.Aux.M13PartM.CompPop

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

/-! ### an overflow stays one -/

theorem Bad.callRet {ns envs rh l1 l2 hh r2 res res1} (h : Bad s2 res1 t1)
    (he : Aux.M12PartC.callRet ns envs rh l1 l2 hh (r2,s2) = (res,s1)) : Bad s1 res1 t1 := by
  rcases r2 with _ | r2
  · cases he; exact h
  · cases r2 with
    | Result v ys =>
      simp only [Aux.M12PartC.callRet] at he
      split at he
      · cases he; exact h
      · split at he
        · cases he; exact h
        · rename_i s3 h3
          have h4 : Bad s3 res1 t1 := by
            unfold wordSem.pop_env at h3
            split at h3
            · cases h3; exact h.congr rfl rfl rfl
            · cases h3; exact h.congr rfl rfl rfl
            · cases h3
          split at he
          · have h5 : Bad (wordSem.set_vars ns ys s3) res1 t1 := h4.congr rfl rfl rfl
            exact h5.later he
          · cases he; exact h4
    | Exception v w =>
      rcases hh with _ | ⟨n, q, h1, h2⟩ <;> simp only [Aux.M12PartC.callRet] at he
      · cases he; exact h
      · split at he
        · cases he; exact h
        · split at he
          · have h5 : Bad (wordSem.set_var n w s2) res1 t1 := h.congr rfl rfl rfl
            exact h5.later he
          · cases he; exact h
    | _ => cases he; exact h

/-- The final state of a call is bad when the state at the entry of the callee is. -/
theorem Bad.call {ns envs rh l1 l2 hh args1 ss callee res res1}
    (h : Bad (Aux.M12PartC.callSt args1 ss envs hh s) res1 t1)
    (he : (if s.clock = 0 then
        (some .TimeOut,wordSem.flush_state True {s with stack := [], stack_max := (wordSem.call_env args1 ss (wordSem.push_env envs hh s)).stack_max})
      else Aux.M12PartC.callRet ns envs rh l1 l2 hh
        (wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s))) = (res,s1)) : Bad s1 res1 t1 := by
  split at he
  · cases he
    exact Bad.flush (h.congr rfl rfl rfl)
  · rcases hz : wordSem.evaluate (callee,Aux.M12PartC.callSt args1 ss envs hh s) with ⟨r2, s2⟩
    rw [hz] at he
    exact (h.later hz).callRet he

theorem bad_intro (e1 : t1.ffi = s1.ffi) (e2 : ∀ m, s1.stack_max = some m → m > s1.stack_limit) :
    Bad s1 (some (.Halt (.Word 2))) t1 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [e1, Aux.isPREFIX_iff]; exact List.prefix_rfl
  · rcases hm : s1.stack_max with _ | m
    · exact Nat.lt_succ_self _
    · exact e2 m hm

/-- No room for the arguments. -/
theorem bad_args {envs hh args1 ss n callee md} {T : stackSem.state α C F} {L}
    (h : SRel ac k 0 0 {wordSem.push_env envs hh s with locals := LN, locals_size := some 0} T L 0)
    (hcode : sptree.lookup n s.code = some (args1.length,callee,md)) (hss : ss = sptree.lookup n s.stack_size)
    (hs : T.stack_space < args1.length - k) :
    Bad (Aux.M12PartC.callSt args1 ss envs hh s) (some (.Halt (.Word 2))) (stackSem.empty_env T) := by
  refine bad_intro h.ffi ?_
  intro m hm
  obtain ⟨m0, a, b, m1, m2, m3, m4⟩ := call_env_max (s := wordSem.push_env envs hh (wordSem.dec_clock s)) hm
  obtain ⟨_, _, bs, i, bs2, i2, f0, q, c3, _, _, _, _, c8⟩ := h.code _ _ _ _ hcode
  have c9 := compile_prog_stack_size c3
  have c8 : (sptree.lookup n s.stack_size).getD f0 = f0 := c8
  rw [← hss, m3] at c8
  have c8 : b = f0 := c8
  obtain ⟨_, g2, g3⟩ := h.size
  obtain ⟨g4, _, x, g5, g6⟩ := g3 m0 m1
  have m2 : stack_size (wordSem.push_env envs hh s).stack = some a := m2
  have g5 : stack_size (wordSem.push_env envs hh s).stack = some x := g5
  rw [m2] at g5; cases g5
  have hr := h.room
  have g2 : s.stack_limit = T.stack.length := g2
  show m > s.stack_limit
  omega

/-- No room for the handler. -/
theorem bad_push {envs args1 ss} {hh : Nat × wordLang.prog × Nat × Nat} {T : stackSem.state α C F} {L}
    (h : SRel ac k 0 0 {wordSem.push_env envs none s with locals := LN, locals_size := some 0} T L 0)
    (hs : T.stack_space < 3) :
    Bad (Aux.M12PartC.callSt args1 ss envs (some hh) s) (some (.Halt (.Word 2))) (stackSem.empty_env T) := by
  refine bad_intro h.ffi ?_
  intro m hm
  obtain ⟨m0, a, b, m1, m2, m3, m4⟩ := call_env_max (s := wordSem.push_env envs (some hh) (wordSem.dec_clock s)) hm
  obtain ⟨_, g2, g3⟩ := h.size
  have hr := h.room
  have g2 : s.stack_limit = T.stack.length := g2
  have m2 : stack_size (.StackFrame s.locals_size (sptree.toAList envs.1) (wordSem.env_to_list envs.2 s.permute).1
    (some (s.handler,hh.2.2.1,hh.2.2.2)) :: s.stack) = some a := m2
  have m1 : HOL.OPTION_MAP2 max s.stack_max (stack_size (.StackFrame s.locals_size (sptree.toAList envs.1) (wordSem.env_to_list envs.2 s.permute).1
    (some (s.handler,hh.2.2.1,hh.2.2.2)) :: s.stack)) = some m0 := m1
  rw [m2] at m1
  rw [ss_cons] at m2
  rcases h1 : s.stack_max with _ | c
  · rw [h1] at m1; cases m1
  rcases h2 : s.locals_size with _ | l
  · rw [h2] at m2; cases m2
  rcases h3 : stack_size s.stack with _ | d
  · rw [h3] at m2; simp only [stack_size_frame, h2] at m2; cases m2
  rw [h2, h3] at m2
  have m2 : some (l+3+d) = some a := m2
  cases m2
  have e : (wordSem.push_env envs none s).stack_max = some (max c (l+d)) := by
    show HOL.OPTION_MAP2 max s.stack_max (stack_size (.StackFrame s.locals_size _ _ none :: s.stack)) = _
    rw [ss_cons, h1, h2, h3]; rfl
  obtain ⟨g4, _, x, g5, g6⟩ := g3 _ e
  have g5 : stack_size (.StackFrame s.locals_size (sptree.toAList envs.1) (wordSem.env_to_list envs.2 s.permute).1 none :: s.stack) = some x := g5
  rw [ss_cons, h2, h3] at g5
  have g5 : some (l+d) = some x := g5
  cases g5
  show m > s.stack_limit
  omega

/-! ### the arguments -/

theorem args_run (h : SRel ac k 0 0 s t lens 0) {sac g : Nat} (hg : sac ≤ g) (hr : t.stack_space + g ≤ t.stack.length)
    (hs : sac ≤ t.stack_space) :
    ∃ t' : stackSem.state α C F, stackSem.evaluate (stack_move sac 0 g k (.StackAlloc sac),t) = (none,t') ∧
      SRel ac k 0 0 s t' lens sac ∧ t'.code = t.code ∧ t'.bitmaps = t.bitmaps ∧
      (∀ i, i ≠ k → stackSem.get_var i t' = stackSem.get_var i t) ∧
      (∀ x, x < sac → t'.stack[t'.stack_space + (sac-1-x)]? = t.stack[t.stack_space + (g-1-x)]?) := by
  let t0 : stackSem.state α C F := {t with stack_space := t.stack_space - sac}
  obtain ⟨t', e1, st, rg, rfl, g1, g2, g3, g4, g5⟩ := evaluate_stack_move (k := k) sac 0 t0 g
    ⟨h.use_stack, by show t.stack_space - sac + 0 + sac + g ≤ t.stack.length; omega, hg⟩
  have g2 : t.stack.length = st.length := g2
  have g4 : List.drop (t.stack_space - sac + 0 + sac) st = List.drop (t.stack_space - sac + 0 + sac) t.stack := g4
  rw [show t.stack_space - sac + 0 + sac = t.stack_space by omega] at g4
  have g5 : ∀ x, x < sac → EL (x+g) (List.drop (t.stack_space - sac + 0) t.stack) = EL x (List.drop (t.stack_space - sac + 0) st) := g5
  have g1 : ∀ i, i ≠ k → HOL.FLOOKUP rg i = HOL.FLOOKUP t.regs i := g1
  refine ⟨{t0 with stack := st, regs := rg}, ?_, ?_, rfl, rfl, g1, ?_⟩
  · rw [ev_stack_move_seq, ev_Seq_none (ev_StackAlloc h.use_stack hs)]; exact e1
  · refine { h with sp := ?_, slen := ?_, size := ?_, stack := ?_, locals := ?_ }
    · show t.stack_space - sac + 0 ≤ st.length; omega
    · show st.length < _; rw [← g2]; exact h.slen
    · obtain ⟨a1, a2, a3⟩ := h.size
      refine ⟨a1, a2.trans g2, fun m hm => ?_⟩
      obtain ⟨b1, b2, x, b3, b4⟩ := a3 m hm
      refine ⟨?_, b2, x, b3, ?_⟩
      · show st.length - (t.stack_space - sac) - 0 - sac ≤ m; omega
      · show x = st.length - (t.stack_space - sac) - 0 - sac; omega
    · have := h.stack
      rw [List.drop_zero, Nat.add_zero] at this
      show stack_rel k s.handler s.stack _ ((st.drop (t.stack_space - sac + sac)).drop 0) st.length _ _
      rw [List.drop_zero, show t.stack_space - sac + sac = t.stack_space by omega, g4, ← g2]
      exact this
    · intro n v hv
      obtain ⟨h1, h2⟩ := h.locals n v hv
      refine ⟨h1, ?_⟩
      by_cases h3 : n/2 < k
      · rw [if_pos h3] at h2 ⊢; exact (g1 _ (by omega)).trans h2
      · rw [if_neg h3] at h2; omega
  · intro x hx
    show st[t.stack_space - sac + (sac-1-x)]? = _
    have h1 := g5 (sac-1-x) (by omega)
    rw [EL_drop (by omega), EL_drop (by omega)] at h1
    rw [get_EL (by omega), get_EL (by omega)]
    rw [show t.stack_space - sac + (sac-1-x) = t.stack_space - sac + 0 + (sac-1-x) by omega, ← h1]
    congr 2; omega

theorem args_fail (hu : t.use_stack = true) {sac g k : Nat} (hs : t.stack_space < sac) :
    stackSem.evaluate (stack_move sac 0 g k (.StackAlloc sac),t) = (some (.Halt (.Word 2)),stackSem.empty_env t) := by
  rw [ev_stack_move_seq, ev_Seq_some (ev_StackAlloc_fail hu hs)]

/-! ### back in the caller -/

theorem ev_copy_ret (b : Bool) (kf : Nat × Nat × Nat) (vs : List Nat) (kont : stackLang.prog) (t : stackSem.state α C F) :
    stackSem.evaluate (copy_ret false b kf vs kont,t) =
      stackSem.evaluate (.Seq (copy_ret_aux kf.1 (if b then kf.2.1+3 else kf.2.1) (vs.length+1-kf.1))
        (SeqStackFree (vs.length+1-kf.1) kont),t) := by
  unfold copy_ret num_stack_ret
  dsimp only
  split
  · rename_i h; rw [h]; exact (ev_Skip_Seq _ _).symm
  · rfl

/-- The results at their places after the callee returned. -/
def RetAt (k : Nat) (ys : List (word_loc α)) (t1 : stackSem.state α C F) : Prop :=
  ∀ i, i < ys.length → if i+1 < k then HOL.FLOOKUP t1.regs (i+1) = some (EL i ys)
        else misc.LLOOKUP (DROP t1.stack_space t1.stack) (ys.length-(i+1)) = some (EL i ys)

theorem ret_none {ns : List Nat} {ys : List (word_loc α)} (h : SRel ac k 0 0 s t (f'::lens) (ys.length-(k-1)))
    (hR : RetAt k ys t) {m e0 e xs}
    (hs : s.stack = .StackFrame m e0 e none :: xs) (h0 : 0 < f')
    (hev : ∀ n v, sptree.lookup n (sptree.union (sptree.fromAList e) (sptree.fromAList e0)) = some v → EVEN n)
    (hns : ns = GENLIST (fun x => 2*(x+1)) ns.length) (hl : ys.length = ns.length) (hb : ns.length + 1 - k ≤ f')
    (kont : stackLang.prog) :
    ∃ t2 : stackSem.state α C F, (∀ c, stackSem.evaluate (copy_ret false false (k,f'+1,f') ns kont,Aux.M13PartM.ack c t) =
        stackSem.evaluate (kont,Aux.M13PartM.ack c t2)) ∧ t2.code = t.code ∧ t2.bitmaps = t.bitmaps ∧
      SRel ac k (f'+1) f' (wordSem.set_vars ns ys {s with locals := sptree.union (sptree.fromAList e) (sptree.fromAList e0), stack := xs, locals_size := m})
        t2 lens 0 := by
  have hk := h.k4
  have r3 := h.popNone hs h0 hev
  have hx : ys.length-(k-1) = ns.length+1-k := by omega
  rw [hx] at r3
  have hsp : t.stack_space + (ns.length+1-k) + (f'+1) ≤ t.stack.length := r3.sp
  obtain ⟨st, rg, e1, a1, a2, a3, a4⟩ := copy_ret_sim k (f'+1) (ns.length+1-k) t h.use_stack (by omega) (by omega)
  refine ⟨{t with stack := st, regs := rg, stack_space := t.stack_space + (ns.length+1-k)}, ?_, rfl, rfl, ?_⟩
  · intro c
    rw [ev_copy_ret]
    show stackSem.evaluate (.Seq (copy_ret_aux k (f'+1) (ns.length+1-k)) (SeqStackFree (ns.length+1-k) kont),_) = _
    rw [ev_Seq_none (ev_ack e1 (by simp) c), ev_SeqStackFree (t := Aux.M13PartM.ack c {t with stack := st, regs := rg}) _ h.use_stack
      (by show t.stack_space + (ns.length+1-k) ≤ st.length; omega)]
    rfl
  · refine r3.setRet (st := st) (rg := rg) hns hl hb a1 a2 ?_ ?_
    · intro i v hi
      have hi1 := (List.getElem?_eq_some_iff.1 hi).1
      have h3 := hR i hi1
      rw [EL_get hi] at h3
      split
      · rename_i h4; rw [if_pos h4] at h3; exact h3
      · rename_i h4; rw [if_neg h4] at h3
        unfold misc.LLOOKUP at h3
        have h3 : HOL.oEL (ys.length-(i+1)) (List.drop t.stack_space t.stack) = some v := h3
        rw [Aux.oEL_eq, List.getElem?_drop] at h3
        have h5 := a3 (ys.length-(i+1)) (by omega)
        rw [h3] at h5
        show st[t.stack_space + (ns.length+1-k) + (f'+1-1-(i+1-k))]? = some v
        rw [← h5]; congr 1; omega
    · intro j hj
      refine a4 j ?_
      have hj : j < t.stack_space + (ns.length+1-k) + (f'+1-(ns.length+1-k)) ∨ t.stack_space + (ns.length+1-k) + (f'+1) ≤ j := hj
      omega

theorem ret_some {ns : List Nat} {ys : List (word_loc α)} (h : SRel ac k 0 0 s t (f'::lens) (ys.length-(k-1)))
    (hR : RetAt k ys t) {m e0 e h' l1 l2 xs}
    (hs : s.stack = .StackFrame m e0 e (some (h',l1,l2)) :: xs) (h0 : 0 < f')
    (hev : ∀ n v, sptree.lookup n (sptree.union (sptree.fromAList e) (sptree.fromAList e0)) = some v → EVEN n)
    (hns : ns = GENLIST (fun x => 2*(x+1)) ns.length) (hl : ys.length = ns.length) (hb : ns.length + 1 - k ≤ f')
    (kont : stackLang.prog) :
    ∃ t2 : stackSem.state α C F, (∀ c, stackSem.evaluate (copy_ret false true (k,f'+1,f') ns (PopHandler false (k,f'+1,f') kont),Aux.M13PartM.ack c t) =
        stackSem.evaluate (kont,Aux.M13PartM.ack c t2)) ∧ t2.code = t.code ∧ t2.bitmaps = t.bitmaps ∧
      SRel ac k (f'+1) f' (wordSem.set_vars ns ys {s with locals := sptree.union (sptree.fromAList e) (sptree.fromAList e0), stack := xs, locals_size := m, handler := h'})
        t2 lens 0 := by
  have hk := h.k4
  obtain ⟨hv, hhv, r3⟩ := h.popSome hs h0 hev
  have hx : ys.length-(k-1) = ns.length+1-k := by omega
  rw [hx] at r3 hhv
  have hsp : t.stack_space + (ns.length+1-k) + 3 + (f'+1) ≤ t.stack.length := r3.sp
  obtain ⟨st, rg, e1, a1, a2, a3, a4⟩ := copy_ret_sim k (f'+1+3) (ns.length+1-k) t h.use_stack (by omega) (by omega)
  let u : stackSem.state α C F := {t with stack := st, regs := rg, stack_space := t.stack_space + (ns.length+1-k)}
  let u2 : stackSem.state α C F := {stackSem.set_store stackLang.Handler hv (stackSem.set_var k hv u) with stack_space := t.stack_space + (ns.length+1-k) + 3}
  have b1 : stackSem.evaluate (.StackLoad k 2,u) = (none,stackSem.set_var k hv u) := by
    rw [ev_StackLoad (s := u) h.use_stack (by show t.stack_space + (ns.length+1-k) + 2 < st.length; omega)]
    have : EL (u.stack_space + 2) u.stack = hv := EL_get (by
      show st[t.stack_space + (ns.length+1-k) + 2]? = some hv
      rw [a4 _ (.inl (by omega))]; exact hhv)
    rw [this]
  have b2 : stackSem.evaluate (.Set stackLang.Handler k,stackSem.set_var k hv u) = (none,stackSem.set_store stackLang.Handler hv (stackSem.set_var k hv u)) :=
    ev_Set h.use_store (sget_set _ _ _)
  have b3 : stackSem.evaluate (.StackFree 3,stackSem.set_store stackLang.Handler hv (stackSem.set_var k hv u)) = (none,u2) :=
    ev_StackFree h.use_stack (by show t.stack_space + (ns.length+1-k) + 3 ≤ st.length; omega)
  refine ⟨u2, ?_, rfl, rfl, ?_⟩
  · intro c
    rw [ev_copy_ret]
    show stackSem.evaluate (.Seq (copy_ret_aux k (f'+1+3) (ns.length+1-k)) (SeqStackFree (ns.length+1-k) _),_) = _
    rw [ev_Seq_none (ev_ack e1 (by simp) c), ev_SeqStackFree (t := Aux.M13PartM.ack c {t with stack := st, regs := rg}) _ h.use_stack
      (by show t.stack_space + (ns.length+1-k) ≤ st.length; omega)]
    show stackSem.evaluate (.Seq (.StackLoad k 2) (.Seq (.Set stackLang.Handler k) (.Seq (.StackFree 3) kont)),Aux.M13PartM.ack c u) = _
    rw [ev_Seq_none (ev_ack b1 (by simp) c), ev_Seq_none (ev_ack b2 (by simp) c), ev_Seq_none (ev_ack b3 (by simp) c)]
  · refine r3.setRet (st := st) (rg := HOL.FUPDATE rg (k,hv)) hns hl hb ?_ a2 ?_ ?_
    · intro i hi; rw [look_upd, if_neg hi]; exact a1 i hi
    · intro i v hi
      have hi1 := (List.getElem?_eq_some_iff.1 hi).1
      have h3 := hR i hi1
      rw [EL_get hi] at h3
      split
      · rename_i h4; rw [if_pos h4] at h3; exact h3
      · rename_i h4; rw [if_neg h4] at h3
        unfold misc.LLOOKUP at h3
        have h3 : HOL.oEL (ys.length-(i+1)) (List.drop t.stack_space t.stack) = some v := h3
        rw [Aux.oEL_eq, List.getElem?_drop] at h3
        have h5 := a3 (ys.length-(i+1)) (by omega)
        rw [h3] at h5
        show st[t.stack_space + (ns.length+1-k) + 3 + (f'+1-1-(i+1-k))]? = some v
        rw [← h5]; congr 1; omega
    · intro j hj
      refine a4 j ?_
      have hj : j < t.stack_space + (ns.length+1-k) + 3 + (f'+1-(ns.length+1-k)) ∨ t.stack_space + (ns.length+1-k) + 3 + (f'+1) ≤ j := hj
      omega

/-- The handler runs in the frame of the caller. -/
theorem exc_back {l0 l w L} (h : SRel ac k 0 0 (push_locals l0 l s) t L 0) (hL : L = f'::lens)
    (hloc : s.locals = sptree.union (sptree.fromAList l) (sptree.fromAList l0)) (hw : HOL.FLOOKUP t.regs 1 = some w)
    (h0 : 0 < f') (hev : ∀ n v, sptree.lookup n s.locals = some v → EVEN n) :
    SRel ac k (f'+1) f' (wordSem.set_var 2 w s) t lens 0 := by
  subst hL
  have hk := h.k4
  have r := h.popNone (m := s.locals_size) (e0 := l0) (e := l) (xs := s.stack) rfl h0 (by rw [← hloc]; exact hev)
  rw [← hloc] at r
  have r : SRel ac k (f'+1) f' s t lens 0 := r
  have r2 := r.setLo (r := 2) w (even_mod.2 rfl) (by omega)
  refine r2.regs (rg := t.regs) (fun i _ => ?_)
  show _ = HOL.FLOOKUP (HOL.FUPDATE t.regs (2/2,w)) i
  rw [look_upd]
  split
  · rename_i h1; rw [h1]; exact hw
  · rfl

end
end Aux.M13PartM
