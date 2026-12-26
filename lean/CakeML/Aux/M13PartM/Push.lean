/-
  Pushing an exception handler.
-/
import CakeML.Aux.M13PartM.Regs

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

theorem drop_set3 {β : Type} {l : List β} {a : Nat} (x y z : β) (h : a + 3 ≤ l.length) :
    (((l.set (a+0) x).set (a+1) y).set (a+2) z).drop a = x :: y :: z :: l.drop (a+3) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop]
  rcases i with _ | _ | _ | i
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]; rfl
  · rw [List.getElem?_set_self (by simp; omega)]; rfl
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    simp only [List.getElem?_cons_succ, List.getElem?_drop]
    congr 1; omega

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' : Nat} {lens : List Nat}
variable {s : wordSem.state α (Nat × C) F} {t : stackSem.state α C F}

theorem ev_StackGetSize {r : Nat} (hu : t.use_stack = true) :
    stackSem.evaluate (.StackGetSize r,t) = (none,stackSem.set_var r (.Word (n2w t.stack_space)) t) := by
  rw [stackSem.evaluate]; simp [hu]

theorem fdomsub_FUPDATE_eq {β γ : Type} (m : HOL.fmap β γ) (h : β) (x : γ) :
    HOL.fdomsub (HOL.FUPDATE m (h,x)) h = HOL.fdomsub m h := by
  apply Aux.fmap_ext
  intro y
  simp only [HOL.fdomsub, Aux.look_FUPDATE, Aux.look_DRESTRICT]
  by_cases hy : y = h
  · subst hy; simp [HOL.COMPL, HOL.INSERT, HOL.EMPTY]
  · simp [hy]

/-- Frame relation: a plain frame becomes a handler frame. -/
theorem stack_rel_push {wstack : List (wordSem.stack_frame α)} {h l1 l2 len n l0 l} {hv : word_loc α}
    {sstack bs}
    (hr : stack_rel k h (.StackFrame n l0 l none :: wstack) (some hv) sstack len bs lens) :
    stack_rel k wstack.length (.StackFrame n l0 l (some (h,l1,l2)) :: wstack)
      (some (.Word (n2w (len - (sstack.length + 3)) : word α)))
      (.Word 1 :: .Loc l1 l2 :: hv :: sstack) len bs lens := by
  obtain ⟨h1, st, h2, h3, h4⟩ := hr
  obtain ⟨w, st', bits, ls', ys, rfl, rfl, hb, h5, h6, rfl⟩ := abs_none h2
  rw [stack_rel_aux] at h4
  have hlen := (abs_lens _ _ _ _ _ h6).2.1
  have ha := abs_some_intro (n := n) (l0 := l0) (l := l) (o := (h,l1,l2)) (loc := .Loc l1 l2) (hv := hv) hb h5 h6
  refine ⟨?_, _, ha, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h1 (.StackFrame n l0 l none) (by simp)
    · exact h1 f (by simp [hf])
  · intro _
    have e := (abs_lens _ _ _ _ _ ha).2.2
    rw [LASTN_all (by simp [hlen]), e]
    simp only [List.length_cons]
  · rw [stack_rel_aux]
    refine ⟨?_, rfl, h4⟩
    rintro ⟨h7, h8⟩
    have := h3 ⟨by simp; omega, by
      rw [List.length_cons, show wstack.length + 1 - (h+1) = (wstack.length - (h+1)) + 1 by omega,
        EL_succ, ← hlen]; exact h8⟩
    rw [LASTN_cons _ (by omega)] at this
    exact Option.some.inj this

theorem PushHandler_sim {x' x''0 x''1 x''2 x''3}
    (h3 : 3 ≤ t.stack_space)
    (h : SRel ac k 0 0 {wordSem.push_env x' none s with locals := LN, locals_size := some 0} t (f'::lens) 0)
    (hc : stackSem.loc_check (α := metadata) t.code (x''2,x''3)) :
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (PushHandler false x''2 x''3 (k,f,f'),t) = (none,t') ∧
      t' = {t with stack_space := t'.stack_space, regs := t'.regs, stack := t'.stack, store := t'.store} ∧
      (∃ x y z, t'.stack.drop t'.stack_space = x :: y :: z :: t.stack.drop t.stack_space) ∧
      (∀ i, i ≠ k → stackSem.get_var i t' = stackSem.get_var i t) ∧
      t'.stack_space+3 = t.stack_space ∧ t'.stack.length = t.stack.length ∧
      SRel ac k 0 0 {wordSem.push_env x' (some (x''0,x''1,x''2,x''3)) s with locals := LN, locals_size := some 0}
        t' (f'::lens) 0 := by
  have hsp : t.stack_space + 0 ≤ t.stack.length := h.sp
  obtain ⟨a, ha⟩ : ∃ a, t.stack_space = a + 3 := ⟨t.stack_space - 3, by omega⟩
  obtain ⟨hv, hhv⟩ : ∃ hv, HOL.FLOOKUP t.store stackLang.Handler = some hv := by
    have := (Aux.FDOM_iff _ _).1 h.handler
    simpa [HOL.FLOOKUP, Option.ne_none_iff_exists'] using this
  -- the states passed through
  let t1 : stackSem.state α C F := {t with stack_space := a}
  let t2 := stackSem.set_var k (.Word 1) t1
  let t3 : stackSem.state α C F := {t2 with stack := t.stack.set (a+0) (.Word 1)}
  let t4 := stackSem.set_var k (.Loc x''2 x''3) t3
  let t5 : stackSem.state α C F := {t4 with stack := (t.stack.set (a+0) (.Word 1)).set (a+1) (.Loc x''2 x''3)}
  let t6 := stackSem.set_var k hv t5
  let t7 : stackSem.state α C F := {t6 with stack := ((t.stack.set (a+0) (.Word 1)).set (a+1) (.Loc x''2 x''3)).set (a+2) hv}
  let t8 := stackSem.set_var k (.Word (n2w a)) t7
  let t9 := stackSem.set_store stackLang.Handler (.Word (n2w a)) t8
  have hu : t.use_stack = true := h.use_stack
  have e1 : stackSem.evaluate (.StackAlloc 3,t) = (none,t1) := by
    rw [ev_StackAlloc hu h3, ha]; rfl
  have e2 : stackSem.evaluate (.Inst (.Const k 1),t1) = (none,t2) := by
    refine ev_Inst ?_
    rw [inst_Const]
    have : (i2w 1 : word α) = 1 := by rw [Aux.M12PartF.i2w_ofInt]; rfl
    rw [this]
  have e3 : stackSem.evaluate (.StackStore k 0,t2) = (none,t3) :=
    ev_StackStore (s := t2) hu (by show a + 0 < t.stack.length; omega) (sget_set _ _ _)
  have e4 : stackSem.evaluate (.LocValue k x''2 x''3,t3) = (none,t4) := ev_LocValue hc
  have e5 : stackSem.evaluate (.StackStore k 1,t4) = (none,t5) :=
    ev_StackStore (s := t4) hu (by show a + 1 < (t.stack.set _ _).length; simp; omega) (sget_set _ _ _)
  have e6 : stackSem.evaluate (.Get k .Handler,t5) = (none,t6) := ev_Get (s := t5) h.use_store hhv
  have e7 : stackSem.evaluate (.StackStore k 2,t6) = (none,t7) :=
    ev_StackStore (s := t6) hu (by show a + 2 < ((t.stack.set _ _).set _ _).length; simp; omega) (sget_set _ _ _)
  have e8 : stackSem.evaluate (.StackGetSize k,t7) = (none,t8) := ev_StackGetSize (t := t7) hu
  have e9 : stackSem.evaluate (.Set .Handler k,t8) = (none,t9) := ev_Set (s := t8) h.use_store (sget_set _ _ _)
  have hdrop : t9.stack.drop t9.stack_space = .Word 1 :: .Loc x''2 x''3 :: hv :: t.stack.drop t.stack_space := by
    rw [ha]; exact drop_set3 (a := a) _ _ _ (by omega)
  have hlen : t9.stack.length = t.stack.length := by
    show (((t.stack.set _ _).set _ _).set _ _).length = _
    simp
  refine ⟨t9, ?_, rfl, ⟨_, _, _, hdrop⟩, ?_, ha.symm, hlen, ?_⟩
  · show stackSem.evaluate (.Seq (.StackAlloc 3) (.Seq (.Inst (.Const k 1)) (.Seq (.StackStore k 0)
      (.Seq (.LocValue k x''2 x''3) (.Seq (.StackStore k 1) (.Seq (.Get k .Handler)
        (.Seq (.StackStore k 2) (.Seq .Skip (.Seq (.StackGetSize k) (.Set .Handler k))))))))),t) = _
    rw [ev_Seq_none e1, ev_Seq_none e2, ev_Seq_none e3, ev_Seq_none e4, ev_Seq_none e5, ev_Seq_none e6,
      ev_Seq_none e7, ev_Skip_Seq, ev_Seq_none e8, e9]
  · intro i hi
    show stackSem.get_var i t8 = _
    exact (sget_set_ne _ t7 hi).trans ((sget_set_ne _ t5 hi).trans ((sget_set_ne _ t3 hi).trans (sget_set_ne _ t1 hi)))
  · refine { h with store := ?_, handler := ?_, sp := ?_, slen := ?_, size := ?_, stack := ?_, locals := ?_ }
    · exact h.store.trans (fdomsub_FUPDATE_eq _ _ _).symm
    · show HOL.FDOM (HOL.FUPDATE t.store _) _
      rw [Aux.FDOM_iff, Aux.look_FUPDATE]; simp
    · rw [hlen]; show a + 0 ≤ _; omega
    · rw [hlen]; exact h.slen
    · obtain ⟨_, g2, g3⟩ := h.size
      refine ⟨fun hh => absurd rfl hh, g2.trans hlen.symm, ?_⟩
      intro sm hsm
      rw [hlen]
      let B := stack_frame.StackFrame s.locals_size (sptree.toAList x'.1) (env_to_list x'.2 s.permute).1 none :: s.stack
      let A := stack_frame.StackFrame s.locals_size (sptree.toAList x'.1) (env_to_list x'.2 s.permute).1
        (some (s.handler,x''2,x''3)) :: s.stack
      have key : stack_size A = (stack_size B).map (·+3) := by
        show (match s.locals_size.map (·+3), stack_size s.stack with | some a, some b => some (a+b) | _,_ => none) =
          (match s.locals_size, stack_size s.stack with | some a, some b => some (a+b) | _,_ => none).map (·+3)
        cases s.locals_size <;> cases stack_size s.stack <;> simp
        omega
      have hsm : HOL.OPTION_MAP2 max s.stack_max (stack_size A) = some sm := hsm
      have g3 : ∀ sm, HOL.OPTION_MAP2 max s.stack_max (stack_size B) = some sm →
          t.stack.length - t.stack_space - 0 - 0 ≤ sm ∧ _ ∧
          ∃ ss, stack_size B = some ss ∧ ss = t.stack.length - t.stack_space - 0 - 0 := g3
      show t.stack.length - a - 0 - 0 ≤ sm ∧ _ ∧ ∃ ss, stack_size A = some ss ∧ ss = t.stack.length - a - 0 - 0
      rw [key] at hsm ⊢
      rcases m1 : s.stack_max with _ | m <;> rcases m2 : stack_size B with _ | q <;>
        rw [m1, m2] at hsm g3
      · cases hsm
      · cases hsm
      · cases hsm
      · obtain ⟨g4, _, ss, g5, g6⟩ := g3 _ rfl
        cases g5; cases hsm
        refine ⟨?_, rfl, _, rfl, ?_⟩
        · show _ ≤ max m (q+3); omega
        · show q + 3 = _; omega
    · have hs := h.stack
      rw [hhv] at hs
      have : t9.stack.drop (t9.stack_space + 0) = _ := hdrop
      rw [this, hlen]
      have key := stack_rel_push (k := k) (l1 := x''2) (l2 := x''3) (len := t.stack.length) (sstack := t.stack.drop t.stack_space)
        (h := s.handler) (n := s.locals_size) (l0 := sptree.toAList x'.1)
        (l := (env_to_list x'.2 s.permute).1) (wstack := s.stack) (bs := t.bitmaps) (lens := f' :: lens) (hv := hv) hs
      have e : t.stack.length - ((t.stack.drop t.stack_space).length + 3) = a := by simp; omega
      rw [e] at key
      have hF : HOL.FLOOKUP t9.store stackLang.Handler = some (.Word (n2w a)) := by
        show HOL.FLOOKUP (HOL.FUPDATE t.store _) _ = _
        rw [look_upd, if_pos rfl]
      rw [hF]
      exact key
    · intro n v hv
      have hv : sptree.lookup n (LN : HOL.num_map (word_loc α)) = some v := hv
      rw [Aux.lookup_LN] at hv; cases hv

theorem evaluate_PushHandler {x' x''0 x''1 x''2 x''3} :
    3 ≤ t.stack_space ∧
      state_rel ac k 0 0 {wordSem.push_env x' none s with locals := LN, locals_size := some 0} t (f'::lens) 0 ∧
      stackSem.loc_check (α := metadata) t.code (x''2,x''3) →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (PushHandler false x''2 x''3 (k,f,f'),t) = (none,t') ∧
      t' = {t with stack_space := t'.stack_space, regs := t'.regs, stack := t'.stack, store := t'.store} ∧
      (∀ n, n < t.stack.length - t.stack_space → EL n (DROP t.stack_space t.stack) = EL (n+3) (DROP t'.stack_space t'.stack)) ∧
      (∀ i, i ≠ k → stackSem.get_var i t' = stackSem.get_var i t) ∧
      t'.stack_space+3 = t.stack_space ∧ t'.stack.length = t.stack.length ∧
      state_rel ac k 0 0 {wordSem.push_env x' (some (x''0,x''1,x''2,x''3)) s with locals := LN, locals_size := some 0} t' (f'::lens) 0 := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨t', e, a1, ⟨x, y, z, a2⟩, a3, a4, a5, a6⟩ := PushHandler_sim (f := f) h1 (srel_iff.1 h2) h3
  refine ⟨t', e, a1, ?_, a3, a4, a5, srel_iff.2 a6⟩
  intro n hn
  show EL n (t.stack.drop t.stack_space) = EL (n+3) (t'.stack.drop t'.stack_space)
  rw [a2]; rfl

end
end Aux.M13PartM
