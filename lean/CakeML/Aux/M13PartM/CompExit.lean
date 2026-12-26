/-
  `Return` and `Raise` for `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompLoop
import CakeML.Aux.M13PartM.PtrEq

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

/-! ### suffixes of the stack -/

theorem hv_pos {α β γ : Type} (r : List (Option α × β × List γ)) : 1 ≤ handler_val r := by
  cases r with
  | nil => exact Nat.le_refl _
  | cons a r => obtain ⟨_ | _, b, c⟩ := a <;> simp only [handler_val] <;> omega

theorem hv_drop {α β γ : Type} : ∀ (m : Nat) (r : List (Option α × β × List γ)),
    handler_val (r.drop m) ≤ handler_val r
  | 0, r => Nat.le_refl _
  | m+1, [] => Nat.le_refl _
  | m+1, (o,b,c) :: r => by
    have := hv_drop m r
    cases o <;> simp only [handler_val, List.drop_succ_cons] <;> omega

theorem abs_drop {α β : Type} {bm : List (word α)} : ∀ (m : Nat) {xs : List (stack_frame β)} {st ls r},
    abs_stack bm xs st ls = some r →
    abs_stack bm (xs.drop m) (st.drop (st.length - handler_val (r.drop m))) (ls.drop m) = some (r.drop m)
  | 0, xs, st, ls, r, h => by
    have := (abs_lens _ _ _ _ _ h).2.2
    simp only [List.drop_zero, this, Nat.sub_self]; exact h
  | m+1, [], st, ls, r, h => by
    obtain ⟨rfl, rfl, rfl⟩ := abs_nil h; exact h
  | m+1, .StackFrame n l0 l o :: xs, st, ls, r, h => by
    cases o with
    | none =>
      obtain ⟨w, st', bits, ls', ys, rfl, rfl, hb, h1, h2, rfl⟩ := abs_none h
      have ih := abs_drop m h2
      have e := (abs_lens _ _ _ _ _ h2).2.2
      have e2 := hv_drop m ys
      rw [List.drop_drop] at ih
      simp only [List.drop_succ_cons]
      rw [List.length_drop] at ih e
      have e3 := hv_pos (ys.drop m)
      rw [show (w :: st').length - handler_val (ys.drop m) =
        (bits.length + (st'.length - bits.length - handler_val (ys.drop m))) + 1 by simp only [List.length_cons]; omega,
        List.drop_succ_cons]
      exact ih
    | some o =>
      obtain ⟨loc, hv, w, st', bits, ls', ys, rfl, rfl, hb, h1, h2, rfl⟩ := abs_some h
      have ih := abs_drop m h2
      have e := (abs_lens _ _ _ _ _ h2).2.2
      have e2 := hv_drop m ys
      rw [List.drop_drop] at ih
      simp only [List.drop_succ_cons]
      rw [List.length_drop] at ih e
      have e3 := hv_pos (ys.drop m)
      rw [show (wordSem.Word 1 :: loc :: hv :: w :: st').length - handler_val (ys.drop m) =
        (bits.length + (st'.length - bits.length - handler_val (ys.drop m))) + 1 + 1 + 1 + 1 by
          simp only [List.length_cons]; omega,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
      exact ih

theorem aux_drop {α β γ : Type} {k len : Nat} : ∀ (m : Nat) {xs : List (stack_frame α)}
    {st : List (Option (wordSem.word_loc β × wordSem.word_loc γ) × List Bool × List (wordSem.word_loc α))},
    stack_rel_aux k len xs st → stack_rel_aux k len (xs.drop m) (st.drop m)
  | 0, _, _, h => h
  | m+1, [], [], h => h
  | m+1, [], _ :: _, h => by simp [stack_rel_aux] at h
  | m+1, .StackFrame _ _ _ none :: _, [], h => by simp [stack_rel_aux] at h
  | m+1, .StackFrame _ _ _ (some _) :: _, [], h => by simp [stack_rel_aux] at h
  | m+1, .StackFrame _ _ _ none :: xs, (none,_,_) :: st, h => by
      rw [stack_rel_aux] at h; exact aux_drop m h.2.2.2
  | m+1, .StackFrame _ _ _ none :: xs, (some _,_,_) :: st, h => by simp [stack_rel_aux] at h
  | m+1, .StackFrame _ _ _ (some (_,_,_)) :: xs, (some (_,_),_,_) :: st, h => by
      rw [stack_rel_aux] at h; exact aux_drop m h.2.2.2.2.2
  | m+1, .StackFrame _ _ _ (some _) :: xs, (none,_,_) :: st, h => by simp [stack_rel_aux] at h

theorem ss_cons {α : Type} (x : stack_frame α) (xs : List (stack_frame α)) :
    stack_size (x :: xs) = (match stack_size_frame x, stack_size xs with | some a, some b => some (a+b) | _,_ => none) := rfl

theorem ss_drop {α : Type} : ∀ (m : Nat) {xs : List (stack_frame α)}, (stack_size xs).isSome →
    (stack_size (xs.drop m)).isSome
  | 0, _, h => h
  | m+1, [], h => h
  | m+1, x :: xs, h => by
    refine ss_drop m ?_
    rw [ss_cons] at h
    cases stack_size_frame x <;> cases h2 : stack_size xs <;> simp [h2] at h ⊢

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

theorem SRel.f_eq (h : SRel ac k f f' s t lens extra) : (f' = 0 ∧ f = 0) ∨ (0 < f' ∧ f = f' + 1) := by
  have := h.ff; split at this <;> omega

/-- Dropping the frame but for `m` slots. -/
theorem SRel.leave (h : SRel ac k f f' s t lens 0) {m : Nat} (hm : m ≤ f) :
    SRel ac k 0 0 {s with locals := LN, locals_size := some 0} {t with stack_space := t.stack_space + (f-m)} lens m := by
  have hsp := h.sp
  refine { h with sp := ?_, ff := rfl, wf := trivial, size := ?_, stack := ?_, locals := ?_ }
  · show t.stack_space + (f-m) + 0 ≤ t.stack.length; omega
  · obtain ⟨_, g2, g3⟩ := h.size
    refine ⟨fun hh => absurd rfl hh, g2, fun sm hsm => ?_⟩
    obtain ⟨a, _, ss, b, c⟩ := g3 sm hsm
    refine ⟨?_, rfl, ss, b, ?_⟩
    · show t.stack.length - (t.stack_space + (f-m)) - 0 - m ≤ sm; omega
    · show ss = t.stack.length - (t.stack_space + (f-m)) - 0 - m; omega
  · have := h.stack
    show stack_rel k s.handler s.stack _ ((t.stack.drop (t.stack_space + (f-m) + m)).drop 0) _ _ _
    rw [List.drop_zero, show t.stack_space + (f-m) + m = t.stack_space + 0 + f by omega, ← List.drop_drop]
    exact this
  · intro n v hv
    have hv : sptree.lookup n (LN : HOL.num_map (word_loc α)) = some v := hv
    rw [Aux.lookup_LN] at hv; cases hv

theorem ev_SeqStackFree {n : Nat} (p : stackLang.prog) (hu : t.use_stack = true)
    (h : t.stack_space + n ≤ t.stack.length) :
    stackSem.evaluate (SeqStackFree n p,t) = stackSem.evaluate (p,{t with stack_space := t.stack_space + n}) := by
  unfold SeqStackFree
  split
  · rename_i h0; subst h0; rfl
  · exact ev_Seq_none (ev_StackFree hu h) p

/-- Values of variables `2,4,…`. -/
theorem get_vars_ret {ms : List Nat} {ys} (hm : ms = GENLIST (fun x => 2*(x+1)) ms.length)
    (h : wordSem.get_vars ms s = some ys) :
    ys.length = ms.length ∧ ∀ i, i < ys.length → wordSem.get_var (2*(i+1)) s = some (EL i ys) := by
  obtain ⟨h1, h2⟩ := get_vars_get h
  refine ⟨h1, fun i hi => ?_⟩
  have h3 : ms[i]? = some (2*(i+1)) := by rw [hm]; exact GENLIST_get _ _ _ (by omega)
  rw [← get_EL hi]; exact h2 i _ h3

theorem comp_Return (ac : asm_config) (perf) (v : Nat) (vs : List Nat) (bs) (kf : Nat × Nat × Nat) :
    comp ac perf (.Return v vs) bs kf =
      (wStackLoad (wReg1 v kf).1 (SeqStackFree (skip_free kf vs) (.Return (wReg1 v kf).2)),bs) := by
  rw [comp.eq_def]

theorem CC_Return (v : Nat) (vs : List Nat) : CC ac (.Return v vs) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc _ _ hm
  rw [comp_Return] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rw [wordSem.evaluate] at he
  rcases h1 : wordSem.get_var v s with _ | (w | ⟨l1, l2⟩) <;> rcases h2 : wordSem.get_vars vs s with _ | ys <;>
    simp only [h1, h2] at he <;> cases he <;> first | exact absurd rfl hr | skip
  have hk := h.k4
  obtain ⟨t2, e1, r2, f2, o2, _, g1⟩ := load1 h h1
  obtain ⟨hl, hv⟩ := get_vars_ret hp.2.2 h2
  have hn : ys.length + 1 - k ≤ f := by
    by_cases h0 : ys.length < k
    · omega
    · have h3 := hv (ys.length - 1) (by omega)
      have h4 := (r2.locals _ _ h3).2
      rw [if_neg (by omega)] at h4
      have := r2.f_eq
      omega
  have hsp := r2.sp
  have e3 : skip_free (k,f,f') vs = f - (ys.length + 1 - k) := by unfold skip_free num_stack_ret; rw [hl]
  let t3 : stackSem.state α C F := {t2 with stack_space := t2.stack_space + (f - (ys.length+1-k))}
  refine .of_eval (t1 := t3) ?_ ⟨?_, ?_⟩
  · rw [e1, e3, ev_SeqStackFree _ r2.use_stack (by omega), stackSem.evaluate]
    have : stackSem.get_var (wReg1 v (k,f,f')).2 t3 = some (.Loc l1 l2) := g1
    simp only [t3] at this ⊢
    simp only [this]; rfl
  · have := r2.leave hn
    have e4 : wordSem.flush_state False s = {s with locals := LN, locals_size := some 0} := by
      simp [wordSem.flush_state]
    rw [e4, show ys.length - (k-1) = ys.length + 1 - k by omega]
    exact this
  · intro i hi
    have h3 := hv i hi
    split
    · rename_i h4
      have := r2.getLo h3 (by omega)
      rwa [show 2*(i+1)/2 = i+1 by omega] at this
    · rename_i h4
      have h5 := (r2.getHi h3 (by omega)).2
      show misc.LLOOKUP (t2.stack.drop (t2.stack_space + (f - (ys.length+1-k)))) _ = _
      unfold misc.LLOOKUP
      rw [Aux.oEL_eq, List.getElem?_drop, ← h5]
      congr 1; omega

/-! ### `Raise` -/

theorem ev_StackSetSize {r : Nat} {w : word α} (hu : t.use_stack = true) (hw : stackSem.get_var r t = some (.Word w))
    (h : w2n w < t.stack.length) :
    stackSem.evaluate (.StackSetSize r,t) =
      (none,stackSem.set_var r (.Word (w <<< backend_common.word_shift (HOL.dimindex α))) {t with stack_space := w2n w}) := by
  rw [stackSem.evaluate]; simp [hu, hw, Nat.not_le.2 h]

theorem comp_Raise (ac : asm_config) (perf) (n : Nat) (bs) (kf : Nat × Nat × Nat) :
    comp ac perf (.Raise n) bs kf = (.Call none (.inl raise_stub_location) none,bs) := by
  rw [comp.eq_def]

theorem jump_get (h : wordSem.jump_exc s = some (s1,l1,l2)) :
    ∃ m e0 e n xs, s.handler < s.stack.length ∧
      s.stack.drop (s.stack.length - (s.handler+1)) = .StackFrame m e0 e (some (n,l1,l2)) :: xs ∧
      s1 = {s with handler := n, locals := sptree.union (sptree.fromAList e) (sptree.fromAList e0), stack := xs, locals_size := m} := by
  unfold wordSem.jump_exc at h
  split at h
  · rename_i h0
    rw [LASTN_drop] at h
    split at h
    · rename_i m e0 e n a b xs heq
      cases h
      exact ⟨m, e0, e, n, xs, h0, heq, rfl⟩
    · cases h
  · cases h

theorem n2w_lt {n : Nat} (h : n < dimword α) : w2n (n2w n : word α) = n := by
  show (BitVec.ofNat (dimindex α) n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- Running the raise stub. -/
theorem raise_sim (h : SRel ac k f f' s t lens 0) (hj : wordSem.jump_exc s = some (s1,l1,l2))
    {y} (hy : stackSem.get_var 1 t = some y) :
    ∃ t1 l0 l, stackSem.evaluate (raise_stub false k,t) = (some (.Exception (.Loc l1 l2)),t1) ∧
      SRel ac k 0 0 (push_locals l0 l s1) t1 (LASTN (s.handler+1) lens) 0 ∧
      s1.locals = sptree.union (sptree.fromAList l) (sptree.fromAList l0) ∧ stackSem.get_var 1 t1 = some y := by
  have hk := h.k4
  have hslen := h.slen
  have hsp := h.sp
  have hu := h.use_stack
  obtain ⟨m, e0, e, n, xs, h0, hd, rfl⟩ := jump_get hj
  obtain ⟨g1, st, g2, g3, g4⟩ := h.stack
  have hl := abs_lens _ _ _ _ _ g2
  let M := s.stack.length - (s.handler+1)
  have hd : s.stack.drop M = _ := hd
  have a2 := abs_drop M g2
  have a4 := aux_drop M g4
  have hvle := hv_drop M st
  have hvp := hv_pos (st.drop M)
  rw [hd] at a2 a4
  -- the handler value
  have hEL : EL M s.stack = .StackFrame m e0 e (some (n,l1,l2)) := by
    apply EL_get
    have := congrArg (fun l => l[0]?) hd
    simpa using this
  have hH := g3 ⟨h0, by rw [hEL]; rfl⟩
  rw [LASTN_drop, hl.2.1] at hH
  have hH : FLOOKUP t.store .Handler = some (.Word (n2w (t.stack.length - handler_val (st.drop M)))) := hH
  -- position of the handler frame
  let A := t.stack.length - handler_val (st.drop M)
  have hrl := hl.2.2
  rw [List.length_drop, List.length_drop] at hrl
  have hdrop : (List.drop f (List.drop (t.stack_space + 0) t.stack)).drop
      ((List.drop f (List.drop (t.stack_space + 0) t.stack)).length - handler_val (st.drop M)) = t.stack.drop A := by
    rw [List.drop_drop, List.drop_drop]
    congr 1
    simp only [List.length_drop]; omega
  rw [hdrop] at a2
  obtain ⟨loc, hv, w, st', bits, ls', ys, q1, q2, q3, q4, q5, q6⟩ := abs_some a2
  rw [q6, stack_rel_aux] at a4
  obtain ⟨b1, rfl, b3, b4, b5, b6⟩ := a4
  have hA : w2n (n2w A : word α) = A := n2w_lt (by omega)
  have hAlt : A < t.stack.length := by omega
  have hcell : ∀ i x, (t.stack.drop A)[i]? = some x → t.stack[A+i]? = some x := by
    intro i x hx; rwa [List.getElem?_drop] at hx
  have c1 : t.stack[A+1]? = some (.Loc l1 l2) := hcell 1 _ (by rw [q1]; rfl)
  have c2 : t.stack[A+2]? = some hv := hcell 2 _ (by rw [q1]; rfl)
  have hlenA : A + (4 + st'.length) = t.stack.length := by
    have := congrArg List.length q1
    simp only [List.length_drop, List.length_cons] at this; omega
  -- run
  let t2 := stackSem.set_var k (.Word (n2w A)) t
  let t3 := stackSem.set_var k (.Word ((n2w A : word α) <<< backend_common.word_shift (HOL.dimindex α))) {t2 with stack_space := A}
  let t4 := stackSem.set_var k hv t3
  let t5 := stackSem.set_store stackLang.Handler hv t4
  let t6 := stackSem.set_var k (.Loc l1 l2) t5
  let t7 : stackSem.state α C F := {t6 with stack_space := A + 3}
  have r1 : stackSem.evaluate (.Get k .Handler,t) = (none,t2) := ev_Get h.use_store hH
  have r2 : stackSem.evaluate (.StackSetSize k,t2) = (none,t3) := by
    have := ev_StackSetSize (t := t2) (r := k) (w := n2w A) hu (sget_set _ _ _) (by rw [hA]; exact hAlt)
    rw [this, hA]
  have r3 : stackSem.evaluate (.StackLoad k 2,t3) = (none,t4) := by
    have := ev_StackLoad (s := t3) (r := k) (n := 2) hu (by show A + 2 < t.stack.length; omega)
    rw [this]; show (none,stackSem.set_var k (EL (A+2) t.stack) t3) = _; rw [EL_get c2]
  have r4 : stackSem.evaluate (.Set .Handler k,t4) = (none,t5) := ev_Set (s := t4) h.use_store (sget_set _ _ _)
  have r5 : stackSem.evaluate (.StackLoad k 1,t5) = (none,t6) := by
    have := ev_StackLoad (s := t5) (r := k) (n := 1) hu (by show A + 1 < t.stack.length; omega)
    rw [this]; show (none,stackSem.set_var k (EL (A+1) t.stack) t5) = _; rw [EL_get c1]
  have r6 : stackSem.evaluate (.StackFree 3,t6) = (none,t7) :=
    ev_StackFree (s := t6) hu (by show A + 3 ≤ t.stack.length; omega)
  have r7 : stackSem.evaluate (.Raise k,t7) = (some (.Exception (.Loc l1 l2)),t7) := by
    have : stackSem.get_var k t7 = some (.Loc l1 l2) := sget_set k (.Loc l1 l2) t5
    rw [stackSem.evaluate]; simp only [this]
  refine ⟨t7, e0, e, ?_, ?_, rfl, ?_⟩
  · show stackSem.evaluate (.Seq (.Get k .Handler) (.Seq (.StackSetSize k) (.Seq .Skip (.Seq (.StackLoad k 2)
      (.Seq (.Set .Handler k) (.Seq (.StackLoad k 1) (.Seq (.StackFree 3) (.Raise k))))))),t) = _
    rw [ev_Seq_none r1, ev_Seq_none r2, ev_Skip_Seq, ev_Seq_none r3, ev_Seq_none r4, ev_Seq_none r5,
      ev_Seq_none r6, r7]
  · have hdrop2 : t.stack.drop (A+3) = w :: st' := by rw [← List.drop_drop, q1]; rfl
    have hnew := abs_none_intro (n := m) (l0 := e0) (l := e) q3 q4 q5
    have hrelaux : stack_rel_aux k t.stack.length (.StackFrame m e0 e none :: xs) ((none, bits, st'.take bits.length) :: ys) := by
      rw [stack_rel_aux]; exact ⟨b3, b4, b5, b6⟩
    have hlx := (abs_lens _ _ _ _ _ q5).2.1
    refine { h with store := ?_, handler := ?_, sp := ?_, ff := rfl, wf := trivial, size := ?_, stack := ?_, locals := ?_ }
    · exact h.store.trans (fdomsub_FUPDATE_eq _ _ _).symm
    · show HOL.FDOM (HOL.FUPDATE t.store _) _
      rw [Aux.FDOM_iff, Aux.look_FUPDATE]; simp
    · show A + 3 + 0 ≤ t.stack.length; omega
    · obtain ⟨_, z2, z3⟩ := h.size
      refine ⟨fun hh => absurd rfl hh, z2, fun sm hsm => ?_⟩
      obtain ⟨z4, _, ss, z5, z6⟩ := z3 sm hsm
      have z7 := ss_drop M (xs := s.stack) (by rw [z5]; rfl)
      rw [hd] at z7
      have z8 := stack_rel_aux_stack_size _ _ _ _ hrelaux
      have z9 : (stack_size (.StackFrame m e0 e none :: xs)).isSome := by
        rw [ss_cons] at z7 ⊢
        cases m <;> cases hx : stack_size xs <;> simp [stack_size_frame, hx] at z7 ⊢
      obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 z9
      rw [hu'] at z8
      have z8 : u = _ := z8
      rw [(abs_lens _ _ _ _ _ hnew).2.2, List.length_cons] at z8
      refine ⟨?_, rfl, u, hu', ?_⟩
      · show t.stack.length - (A+3) - 0 - 0 ≤ sm; omega
      · show u = t.stack.length - (A+3) - 0 - 0; omega
    · show stack_rel k n (.StackFrame m e0 e none :: xs) (HOL.FLOOKUP (HOL.FUPDATE t.store (.Handler,hv)) .Handler)
        ((t.stack.drop (A+3+0)).drop 0) t.stack.length t.bitmaps (LASTN (s.handler+1) lens)
      rw [List.drop_zero, Nat.add_zero, hdrop2, look_upd, if_pos rfl, LASTN_drop, hl.1]
      have hsub : ∀ f ∈ xs, f ∈ s.stack := fun f hf => List.mem_of_mem_drop (i := M) (by rw [hd]; simp [hf])
      refine ⟨?_, _, ?_, ?_, hrelaux⟩
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact g1 (.StackFrame m e0 e (some (n,l1,l2))) (List.mem_of_mem_drop (i := M) (by rw [hd]; simp))
        · exact g1 f (hsub f hf)
      · show abs_stack t.bitmaps _ _ (lens.drop M) = _
        rw [q2]; exact hnew
      · rintro ⟨w1, w2⟩
        -- the frame on top is no handler frame
        have w3 : n < xs.length := by
          rcases Nat.lt_or_ge n xs.length with h | h
          · exact h
          · exfalso
            have : n = xs.length := by simp only [List.length_cons] at w1; omega
            subst this
            simp only [List.length_cons, Nat.sub_self] at w2
            cases w2
        have w4 := b1 ⟨by omega, by
          rw [List.length_cons, show xs.length + 1 - (n+1) = (xs.length - (n+1)) + 1 by omega, EL_succ] at w2
          rw [hlx]; exact w2⟩
        rw [LASTN_cons _ (by omega), w4]
    · intro n v hv
      have hv : sptree.lookup n (LN : HOL.num_map (word_loc α)) = some v := hv
      rw [Aux.lookup_LN] at hv; cases hv
  · have hne : (1:Nat) ≠ k := by omega
    show stackSem.get_var 1 t6 = some y
    rw [sget_set_ne _ t5 hne]
    show stackSem.get_var 1 t4 = some y
    rw [sget_set_ne _ t3 hne, sget_set_ne _ _ hne]
    show stackSem.get_var 1 t2 = some y
    rw [sget_set_ne _ _ hne]; exact hy

theorem CC_Raise (v : Nat) : CC ac (.Raise v) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc _ _ hm
  rw [comp_Raise] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  have hv : v = 2 := hp.2.2
  subst hv
  have hk := h.k4
  rw [wordSem.evaluate] at he
  rcases h1 : wordSem.get_var 2 s with _ | y
  · simp only [h1] at he; cases he; exact absurd rfl hr
  rcases h2 : wordSem.jump_exc s with _ | ⟨s', l1, l2⟩
  · simp only [h1, h2] at he; cases he; exact absurd rfl hr
  simp only [h1, h2] at he; cases he
  obtain ⟨t1, l0, l, e1, r1, e2, g⟩ := raise_sim h h2 (h.getLo h1 (by omega))
  refine .of_eval1 (ck := 1) (t1 := t1) ?_ ⟨l0, l, r1, e2, g⟩
  obtain ⟨md, hmd⟩ := h.raise_stub
  have hfc : stackSem.find_code (.inl raise_stub_location) (Aux.M13PartM.ack 1 t).regs (Aux.M13PartM.ack 1 t).code =
      some (raise_stub false k) := by
    show (sptree.lookup _ t.code).map Prod.fst = _
    rw [hmd]; rfl
  have hd : stackSem.dec_clock (Aux.M13PartM.ack 1 t) = t := rfl
  rw [ev_Call_tail, hfc, hd]
  dsimp only
  rw [e1]
  dsimp only
  rw [if_neg (by simp), if_neg (show ¬ (Aux.M13PartM.ack 1 t).clock = 0 from Nat.succ_ne_zero _),if_neg (show ¬ stackSem.bad_fun_return (some (.Exception _)) from id)]
  rfl

end
end Aux.M13PartM
