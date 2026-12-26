/-
  Getting the frame of the caller back after a call, for `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompEnter
import CakeML.Aux.M13PartM.CompMove

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

theorem idx_mem {β : Type} : ∀ (fr : List β) (n j : Nat) (v : β), (j,v) ∈ index_list fr n →
    n ≤ j ∧ j < n + fr.length ∧ fr[fr.length-1-(j-n)]? = some v
  | [], _, _, _, h => by cases h
  | x :: xs, n, j, v, h => by
    rw [index_list] at h
    rcases List.mem_cons.1 h with h | h
    · cases h
      refine ⟨Nat.le_add_right _ _, by simp, ?_⟩
      rw [List.length_cons, show xs.length + 1 - 1 - (n + xs.length - n) = 0 by omega]; rfl
    · obtain ⟨h1, h2, h3⟩ := idx_mem xs n j v h
      refine ⟨h1, by rw [List.length_cons]; omega, ?_⟩
      rw [List.length_cons, show xs.length + 1 - 1 - (j-n) = (xs.length - 1 - (j-n)) + 1 by omega,
        List.getElem?_cons_succ]
      exact h3

theorem flt_mem {β : Type} : ∀ (bits : List Bool) (l r rest : List β), stackSem.filter_bitmap bits l = some (r,rest) →
    ∀ x, x ∈ r → x ∈ l
  | [], l, r, rest, h, x, hx => by rw [stackSem.filter_bitmap] at h; cases h; cases hx
  | false :: bs, [], r, rest, h, x, hx => by simp [stackSem.filter_bitmap] at h
  | true :: bs, [], r, rest, h, x, hx => by simp [stackSem.filter_bitmap] at h
  | false :: bs, a :: l, r, rest, h, x, hx => by
    rw [stackSem.filter_bitmap] at h
    exact List.mem_cons_of_mem _ (flt_mem bs l r rest h x hx)
  | true :: bs, a :: l, r, rest, h, x, hx => by
    rw [stackSem.filter_bitmap] at h
    obtain ⟨⟨r', rest'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (flt_mem bs l r' _ h1 x hx)

/-- Saved variables are found in the frame. -/
theorem frame_locals {α : Type} {k : Nat} {bits : List Bool} {fr : List (word_loc α)} {e0 e : List (Nat × word_loc α)}
    {regs : HOL.fmap Nat (word_loc α)} {w : word_loc α}
    (h1 : ∀ x v, HOL.ALOOKUP e0 x = some v ∧ HOL.ALOOKUP e x = none →
        adjust_names x < k + bits.length ∧ HOL.oEL (k + bits.length - (adjust_names x + 1)) bits = some false ∧
        HOL.ALOOKUP (index_list fr k) (x / 2) = some v)
    (h2 : stackSem.filter_bitmap bits (index_list fr k) = some (MAP_FST adjust_names e, []))
    (hev : ∀ n v, sptree.lookup n (sptree.union (sptree.fromAList e) (sptree.fromAList e0)) = some v → EVEN n) :
    LocalsRel k (fr.length+1) fr.length regs (w :: fr) (sptree.union (sptree.fromAList e) (sptree.fromAList e0)) := by
  intro n v hv
  refine ⟨hev n v hv, ?_⟩
  have hm : (n/2,v) ∈ index_list fr k := by
    rw [Aux.lookup_union, Aux.lookup_fromAList, Aux.lookup_fromAList] at hv
    rcases h3 : HOL.ALOOKUP e n with _ | v'
    · rw [h3] at hv
      exact Aux.ALOOKUP_some_mem _ _ _ (h1 n v ⟨hv, h3⟩).2.2
    · rw [h3] at hv
      have hv : some v' = some v := hv
      cases hv
      exact flt_mem _ _ _ _ h2 _ (List.mem_map.2 ⟨(n,v), Aux.ALOOKUP_some_mem _ _ _ h3, rfl⟩)
  obtain ⟨g1, g2, g3⟩ := idx_mem _ _ _ _ hm
  rw [if_neg (by omega)]
  refine ⟨?_, by omega⟩
  unfold misc.LLOOKUP
  rw [Aux.oEL_eq, show fr.length + 1 - 1 - (n/2-k) = (fr.length - 1 - (n/2-k)) + 1 by omega, List.getElem?_cons_succ]
  exact g3

/-- Values after setting the result variables. -/
theorem alist_get {β : Type} : ∀ (ns : List Nat) (ys : List β) (L : HOL.num_map β) (n : Nat) (v : β),
    ys.length = ns.length → sptree.lookup n (sptree.alist_insert ns ys L) = some v →
    (∃ i : Nat, ns[i]? = some n ∧ ys[i]? = some v) ∨ (n ∉ ns ∧ sptree.lookup n L = some v)
  | [], _, _, _, _, _, h => .inr ⟨by simp, h⟩
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | a :: ns, y :: ys, L, n, v, hl, h => by
    have h : sptree.lookup n (sptree.insert a y (sptree.alist_insert ns ys L)) = some v := h
    rw [Aux.lookup_insert] at h
    split at h
    · rename_i h1; cases h; subst h1; exact .inl ⟨0, rfl, rfl⟩
    · rename_i h1
      rcases alist_get ns ys L n v (by simpa using hl) h with ⟨i, h2, h3⟩ | ⟨h2, h3⟩
      · exact .inl ⟨i+1, h2, h3⟩
      · refine .inr ⟨?_, h3⟩
        intro hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact h1 rfl
        · exact h2 hm

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

/-- Dropping the frame of the callee, no handler. -/
theorem SRel.popNone (h : SRel ac k 0 0 s t (f' :: lens) extra) {m e0 e xs}
    (hs : s.stack = .StackFrame m e0 e none :: xs) (h0 : 0 < f')
    (hev : ∀ n v, sptree.lookup n (sptree.union (sptree.fromAList e) (sptree.fromAList e0)) = some v → EVEN n) :
    SRel ac k (f'+1) f' {s with locals := sptree.union (sptree.fromAList e) (sptree.fromAList e0), stack := xs, locals_size := m}
      {t with stack_space := t.stack_space + extra} lens 0 := by
  have hst := h.stack
  rw [hs, List.drop_zero] at hst
  have hl := stack_rel_cons_LEN_NONE hst
  have hsz := stack_rel_cons_locals_size hst
  rw [List.length_drop] at hl
  refine { h with
    sp := by show t.stack_space + extra + (f'+1) ≤ t.stack.length; omega
    ff := by rw [if_neg (by omega)]
    wf := Aux.M12PartA.wf_union _ _ (Aux.M12PartE.wf_fromAList _) (Aux.M12PartE.wf_fromAList _)
    size := ?_, stack := ?_, locals := ?_ }
  · obtain ⟨_, g2, g3⟩ := h.size
    refine ⟨fun _ => hsz, g2, fun sm hsm => ?_⟩
    obtain ⟨g4, _, x, g5, g6⟩ := g3 sm hsm
    rw [hs, ss_cons] at g5
    rcases m with _ | m
    · cases g5
    rcases h2 : stack_size xs with _ | b
    · rw [h2] at g5; cases g5
    rw [h2] at g5
    have g5 : some (m+b) = some x := g5
    cases g5
    have hsz : m = f'+1 := hsz
    refine ⟨?_, rfl, b, rfl, ?_⟩
    · show t.stack.length - (t.stack_space + extra) - (f'+1) - 0 ≤ sm; omega
    · show b = t.stack.length - (t.stack_space + extra) - (f'+1) - 0; omega
  · exact stack_rel_DROP_NONE hst
  · obtain ⟨_, st, h2, _, h4⟩ := hst
    obtain ⟨w, st', bits, ls', ys, h5, h6, _, h7, h8, rfl⟩ := abs_none h2
    obtain ⟨rfl, _⟩ := List.cons.inj h6
    rw [stack_rel_aux] at h4
    show LocalsRel k (bits.length+1) bits.length t.regs ((t.stack.drop (t.stack_space + extra)).take (bits.length+1)) _
    rw [h5, List.take_succ_cons]
    have := frame_locals (w := w) (regs := t.regs) h4.1 h4.2.1 hev
    rwa [List.length_take_of_le h7] at this

/-- Dropping the frame of the callee and the handler. -/
theorem SRel.popSome (h : SRel ac k 0 0 s t (f' :: lens) extra) {m e0 e h' l1 l2 xs}
    (hs : s.stack = .StackFrame m e0 e (some (h',l1,l2)) :: xs) (h0 : 0 < f')
    (hev : ∀ n v, sptree.lookup n (sptree.union (sptree.fromAList e) (sptree.fromAList e0)) = some v → EVEN n) :
    ∃ hv, t.stack[t.stack_space + extra + 2]? = some hv ∧
    SRel ac k (f'+1) f' {s with locals := sptree.union (sptree.fromAList e) (sptree.fromAList e0), stack := xs, locals_size := m, handler := h'}
      {t with stack_space := t.stack_space + extra + 3, store := HOL.FUPDATE t.store (stackLang.Handler,hv)} lens 0 := by
  have hst := h.stack
  rw [hs, List.drop_zero] at hst
  have hl := stack_rel_cons_LEN_SOME hst
  have hsz := stack_rel_cons_locals_size hst
  have hd := stack_rel_DROP_SOME hst
  rw [List.length_drop] at hl
  have hEL := EL_drop (l := t.stack) (n := t.stack_space + extra) (m := 2) (by omega)
  rw [hEL] at hd
  refine ⟨_, get_EL (by omega), ?_⟩
  refine { h with
    store := h.store.trans (fdomsub_FUPDATE_eq _ _ _).symm
    handler := by
      show HOL.FDOM (HOL.FUPDATE t.store _) _
      rw [Aux.FDOM_iff, Aux.look_FUPDATE]; simp
    sp := by show t.stack_space + extra + 3 + (f'+1) ≤ t.stack.length; omega
    ff := by rw [if_neg (by omega)]
    wf := Aux.M12PartA.wf_union _ _ (Aux.M12PartE.wf_fromAList _) (Aux.M12PartE.wf_fromAList _)
    size := ?_, stack := ?_, locals := ?_ }
  · obtain ⟨_, g2, g3⟩ := h.size
    refine ⟨fun _ => hsz, g2, fun sm hsm => ?_⟩
    obtain ⟨g4, _, x, g5, g6⟩ := g3 sm hsm
    rw [hs, ss_cons] at g5
    rcases m with _ | m
    · cases g5
    rcases h2 : stack_size xs with _ | b
    · rw [h2] at g5; cases g5
    rw [h2] at g5
    have g5 : some (m+3+b) = some x := g5
    cases g5
    have hsz : m = f'+1 := hsz
    refine ⟨?_, rfl, b, rfl, ?_⟩
    · show t.stack.length - (t.stack_space + extra + 3) - (f'+1) - 0 ≤ sm; omega
    · show b = t.stack.length - (t.stack_space + extra + 3) - (f'+1) - 0; omega
  · show stack_rel k h' xs (HOL.FLOOKUP (HOL.FUPDATE t.store _) _) ((t.stack.drop (t.stack_space + extra + 3 + 0)).drop (f'+1)) _ _ _
    rw [look_upd, if_pos rfl, List.drop_drop]
    have hd : stack_rel k h' xs _ (List.drop (f'+4) (List.drop (t.stack_space + extra) t.stack)) _ _ _ := hd
    rw [List.drop_drop] at hd
    rw [show t.stack_space + extra + 3 + 0 + (f'+1) = t.stack_space + extra + (f'+4) by omega]
    exact hd
  · obtain ⟨_, st, h2, _, h4⟩ := hst
    obtain ⟨loc, hv, w, st', bits, ls', ys, h5, h6, _, h7, h8, rfl⟩ := abs_some h2
    obtain ⟨rfl, _⟩ := List.cons.inj h6
    rw [stack_rel_aux] at h4
    show LocalsRel k (bits.length+1) bits.length t.regs ((t.stack.drop (t.stack_space + extra + 3)).take (bits.length+1)) _
    rw [← List.drop_drop, h5]
    show LocalsRel k (bits.length+1) bits.length t.regs ((w :: st').take (bits.length+1)) _
    rw [List.take_succ_cons]
    have := frame_locals (w := w) (regs := t.regs) h4.2.2.1 h4.2.2.2.1 hev
    rwa [List.length_take_of_le h7] at this

/-- Only the registers below `k` matter. -/
theorem SRel.regs (h : SRel ac k f f' s t lens extra) {rg : HOL.fmap Nat (word_loc α)}
    (he : ∀ i, i < k → HOL.FLOOKUP rg i = HOL.FLOOKUP t.regs i) : SRel ac k f f' s {t with regs := rg} lens extra :=
  { h with
    locals := by
      intro n v hv
      obtain ⟨h1, h2⟩ := h.locals n v hv
      refine ⟨h1, ?_⟩
      split
      · rename_i h3; rw [if_pos h3] at h2; exact (he _ h3).trans h2
      · rename_i h3; rw [if_neg h3] at h2; exact h2 }

/-- Setting the variables of the results. -/
theorem SRel.setRet (h : SRel ac k f f' s t lens 0) {ns : List Nat} {ys : List (word_loc α)}
    (hns : ns = GENLIST (fun x => 2*(x+1)) ns.length) (hl : ys.length = ns.length) (hb : ns.length + 1 - k ≤ f')
    {st : List (word_loc α)} {rg : HOL.fmap Nat (word_loc α)}
    (h1 : ∀ i, i ≠ k → HOL.FLOOKUP rg i = HOL.FLOOKUP t.regs i) (h2 : st.length = t.stack.length)
    (h3 : ∀ (i : Nat) v, ys[i]? = some v → if i+1 < k then HOL.FLOOKUP t.regs (i+1) = some v
      else st[t.stack_space + (f-1-(i+1-k))]? = some v)
    (h4 : ∀ j : Nat, (j < t.stack_space + (f-(ns.length+1-k)) ∨ t.stack_space + f ≤ j) → st[j]? = t.stack[j]?) :
    SRel ac k f f' (wordSem.set_vars ns ys s) {t with stack := st, regs := rg} lens 0 := by
  have hk := h.k4
  have hf := h.f_eq
  have r := h.setFrame (st := st) (s' := wordSem.set_vars ns ys s) (l := sptree.alist_insert ns ys s.locals) rfl
    (wf_alist _ _ _ h.wf) h2 (by
      rw [List.drop_drop, List.drop_drop]
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_drop, List.getElem?_drop]
      exact h4 _ (.inr (by omega))) (by
      intro n v hv
      rcases alist_get ns ys _ n v hl hv with ⟨i, g1, g2⟩ | ⟨g1, g2⟩
      · have gi := (List.getElem?_eq_some_iff.1 g1).1
        have g3 : ns[i]? = some (2*(i+1)) := by rw [hns]; exact GENLIST_get _ _ _ gi
        rw [g1] at g3
        have g3 : n = 2*(i+1) := Option.some.inj g3
        have g4 := h3 i v g2
        have e : n/2 = i+1 := by omega
        rw [e]
        refine ⟨even_mod.2 (by omega), ?_⟩
        split
        · rename_i g5; rw [if_pos g5] at g4; exact g4
        · rename_i g5; rw [if_neg g5] at g4
          refine ⟨?_, by omega⟩
          unfold misc.LLOOKUP
          rw [Aux.oEL_eq, List.getElem?_take, if_pos (by omega), List.getElem?_drop]
          exact g4
      · obtain ⟨g3, g4⟩ := h.locals n v g2
        refine ⟨g3, ?_⟩
        split
        · rename_i g5; rw [if_pos g5] at g4; exact g4
        · rename_i g5; rw [if_neg g5] at g4
          refine ⟨?_, g4.2⟩
          have g6 : ns.length < n/2 := by
            rcases Nat.lt_or_ge ns.length (n/2) with q | q
            · exact q
            · exfalso
              have q1 := even_mod.1 g3
              have : ns[n/2-1]? = some (2*(n/2-1+1)) := by rw [hns]; exact GENLIST_get _ _ _ (by omega)
              rw [show 2*(n/2-1+1) = n by omega] at this
              exact g1 (List.mem_of_getElem? this)
          unfold misc.LLOOKUP
          rw [Aux.oEL_eq, List.getElem?_take, if_pos (by omega), List.getElem?_drop, h4 _ (.inl (by omega))]
          exact (h.getHi g2 g5).2)
  exact r.regs (fun i hi => h1 i (by omega))

/-- Copying the results that are on the stack. -/
theorem copy_ret_sim (k g : Nat) : ∀ (n : Nat) (t : stackSem.state α C F), t.use_stack = true → n ≤ g →
    t.stack_space + g + n ≤ t.stack.length →
    ∃ (st : List (word_loc α)) (rg : HOL.fmap Nat (word_loc α)),
      stackSem.evaluate (copy_ret_aux k g n,t) = (none,{t with stack := st, regs := rg}) ∧
      (∀ i, i ≠ k → HOL.FLOOKUP rg i = HOL.FLOOKUP t.regs i) ∧ st.length = t.stack.length ∧
      (∀ j, j < n → st[t.stack_space+g+j]? = t.stack[t.stack_space+j]?) ∧
      (∀ j : Nat, (j < t.stack_space+g ∨ t.stack_space+g+n ≤ j) → st[j]? = t.stack[j]?)
  | 0, t, _, _, _ => ⟨t.stack, t.regs, ev_Skip t, fun _ _ => rfl, rfl, fun j hj => absurd hj (by omega), fun _ _ => rfl⟩
  | n+1, t, hu, hn, hl => by
    let x := EL (t.stack_space+n) t.stack
    let t2 : stackSem.state α C F := stackSem.set_var k x {t with stack := t.stack.set (t.stack_space+(n+g)) x}
    have e1 : stackSem.evaluate (.StackLoad k n,t) = (none,stackSem.set_var k x t) := ev_StackLoad hu (by omega)
    have e2 : stackSem.evaluate (.StackStore k (n+g),stackSem.set_var k x t) = (none,t2) :=
      ev_store_set hu (by omega)
    have hlen : t2.stack.length = t.stack.length := List.length_set
    obtain ⟨st, rg, e3, h1, h2, h3, h4⟩ := copy_ret_sim k g n t2 hu (by omega)
      (by rw [hlen]; show t.stack_space + g + n ≤ _; omega)
    have h3 : ∀ j, j < n → st[t.stack_space+g+j]? = (t.stack.set (t.stack_space+(n+g)) x)[t.stack_space+j]? := h3
    have h4 : ∀ j : Nat, (j < t.stack_space+g ∨ t.stack_space+g+n ≤ j) →
      st[j]? = (t.stack.set (t.stack_space+(n+g)) x)[j]? := h4
    refine ⟨st, rg, ?_, ?_, h2.trans hlen, ?_, ?_⟩
    · show stackSem.evaluate (.Seq (.StackLoad k n) (.Seq (.StackStore k (n+g)) (copy_ret_aux k g n)),t) = _
      rw [ev_Seq_none e1, ev_Seq_none e2, e3]; rfl
    · intro i hi
      rw [h1 i hi]
      show HOL.FLOOKUP (HOL.FUPDATE t.regs (k,x)) i = _
      rw [look_upd, if_neg hi]
    · intro j hj
      rcases Nat.lt_or_ge j n with q | q
      · rw [h3 j q, List.getElem?_set_ne (by omega)]
      · have : j = n := by omega
        subst this
        rw [h4 _ (.inr (Nat.le_refl _)), show t.stack_space + g + j = t.stack_space + (j+g) by omega,
          List.getElem?_set_self (by omega)]
        exact (get_EL (by omega)).symm
    · intro j hj
      rw [h4 j (by omega), List.getElem?_set_ne (by omega)]

end
end Aux.M13PartM
