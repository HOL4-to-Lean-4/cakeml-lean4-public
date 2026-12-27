import CakeML.Aux.M20PartE.Lists
noncomputable section
namespace Aux.M20PartE
open Classical HOL stackSem stackLang asm stack_alloc backend_common
open wordSem (word_loc Word)
open word_gcFunctions
open data_to_word (config shift_length small_shift_length)
variable {α C F : Type} {s t u : state α C F} {p q : prog}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048


theorem bit2 {w : word α} (hd : 2 < dimindex α) :
    word_bit 2 w ↔ (w &&& n2w 4) ≠ n2w 0 := by
  simp only [word_bit, show 2 ≤ dimindex α - 1 by omega,true_and, fcp_index, if_pos hd]
  have hh (i : Nat) (hi : i < dimindex α) : (n2w 4 : word α).getLsbD i = decide (2 = i) := by
    simp only [n2w,BitVec.getLsbD_ofNat,hi, show 4 = 2^2 by rfl, Nat.testBit_two_pow,decide_true,Bool.true_and]
  constructor
  · intro hb he
    have h := congrArg (fun x : word α => x.getLsbD 2) he
    simp [hh 2 hd, hb] at h
  · intro he
    by_cases hb : w.getLsbD 2 = true
    · exact hb
    apply False.elim (he _)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : 2 = i
    · subst i; simp [hb]
    · simp [hh i hi, h]

theorem loopStep (k : Nat) (conf : config) (pb i pa old : word α)
    (m : word α → word_loc α) (dm : word α → Prop) (c : Prop) :
    word_gc_move_loop (k+1) conf (pb,i,pa,old,m,dm,c) =
      if pb = pa then (i,pa,m,c) else
      let flag := c ∧ dm pb ∧ wordSem.isWord (m pb)
      let l := decode_length conf (wordSem.theWord (m pb))
      if word_bit 2 (wordSem.theWord (m pb)) then
        word_gc_move_loop k conf (pb + (l+1)*bytes_in_word,i,pa,old,m,dm,flag)
      else
        let (pb2,i1,pa1,m1,c1) := word_gc_move_list conf (pb+bytes_in_word,l,i,pa,old,m,dm)
        word_gc_move_loop k conf (pb2,i1,pa1,old,m1,dm,flag ∧ c1) := by rfl

theorem loopZero (conf : config) (pb i pa old : word α)
    (m : word α → word_loc α) (dm : word α → Prop) (c : Prop) :
    word_gc_move_loop 0 conf (pb,i,pa,old,m,dm,c) =
      if pb = pa then (i,pa,m,c) else (i,pa,m,False) := by rfl

variable {conf : config} {old : word α} {aw : arch_width}


theorem word_gc_move_loopRun (b : Base s aw conf old)
    {k : Nat} {i pa pb i2 pa2 : word α} {c : Prop}
    {m m2 : word α → word_loc α}
    (hm : word_gc_move_loop k conf (pb,i,pa,old,m,s.mdomain,c) = (i2,pa2,m2,True)) :
    c ∧ ∀ x r7, ∃ y r, Run (frame s false (heap i pa m) x r7 (Word pb))
      (word_gc_move_loop_code aw conf) (frame s false (heap i2 pa2 m2) y r (Word pa2)) := by
  have hp := b.params
  have hlen : arch_width_bits aw - conf.len_size < dimindex α := by
    have := hp.width; have := hp.nz; have := hp.two; omega
  induction k generalizing i pa pb m c with
  | zero =>
    rw [loopZero] at hm
    split at hm
    next he =>
      simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at hm
      obtain ⟨rfl,rfl,rfl,hc⟩ := hm
      refine ⟨hc,fun x r7 => ⟨x,r7,?_⟩⟩
      subst pb
      exact stop (cmpReg (x := Word pa) (y := Word pa) (P := pa ≠ pa) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) (by simp )
    · simp at hm
  | succ k ih =>
    rw [loopStep] at hm
    split at hm
    next he =>
      simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at hm
      obtain ⟨rfl,rfl,rfl,hc⟩ := hm
      refine ⟨hc,fun x r7 => ⟨x,r7,?_⟩⟩
      subst pb
      exact stop (cmpReg (x := Word pa) (y := Word pa) (P := pa ≠ pa) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) (by simp )
    next he =>
      dsimp only at hm
      split at hm
      next hbit =>
        obtain ⟨⟨hflag,hd,hw⟩,ih'⟩ := ih hm
        cases hv : m pb with
        | Loc => simp [hv,wordSem.isWord] at hw
        | Word v =>
          have hl : wordSem.theWord (m pb) = v := by rw [hv]; rfl
          rw [hl] at ih' hbit
          let l := decode_length conf v + 1
          have hsh : arch_shift aw < dimindex α := (arch aw hp.width).2.1 ▸ hp.sh
          have heq : word_lsr v (arch_width_bits aw - conf.len_size) + 1 = l := by rw [hp.width]; rfl
          refine ⟨hflag,?_⟩
          intro x r7
          obtain ⟨z,r,hz⟩ := ih' x (Word (l * bytes_in_word))
          refine ⟨z,r,step (cmpReg (x := Word pa) (y := Word pb) (P := pa ≠ pb) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) (Ne.symm he) ?_ hz⟩
          simp only [list_Seq]
          refine seq (load (x := pb) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hd) ?_
          simp (disch := decide) only [hv, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
          refine no (cmpImm (x := Word v) (n := 4) (P := (v &&& n2w 4) = n2w 0) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl)
            ((bit2 hp.two).mp hbit) ?_
          refine seq (rightR (x := v) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hlen) ?_
          refine seq (addOne (x := word_lsr v (arch_width_bits aw - conf.len_size)) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
          rw [heq]
          refine seq (leftR (x := l) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hsh) ?_
          rw [(arch aw hp.width).2.1,hp.mul]
          refine finish (addR (x := pb) (y := l * bytes_in_word) (by simp [word_mul,get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
          simp (disch := decide) only [l, word_mul, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
      next hbit =>
        generalize hc : word_gc_move_list _ _ = z at hm
        obtain ⟨pb',i',pa',m',c'⟩ := z
        obtain ⟨⟨⟨hflag,hd,hw⟩,hc'⟩,ih'⟩ := ih hm
        have : c' = True := eq_true hc'
        subst c'
        cases hv : m pb with
        | Loc => simp [hv,wordSem.isWord] at hw
        | Word v =>
          have hl : wordSem.theWord (m pb) = v := by rw [hv]; rfl
          rw [hl] at hc
          let l := decode_length conf v
          have heq : word_lsr v (arch_width_bits aw - conf.len_size) = l := by rw [hp.width]; rfl
          refine ⟨hflag,?_⟩
          intro x r7
          obtain ⟨y,hy⟩ := word_gc_moveCopies b hc s rfl rfl rfl x
          obtain ⟨z,r,hz⟩ := ih' y (Word (n2w 0))
          refine ⟨z,r,step (cmpReg (x := Word pa) (y := Word pb) (P := pa ≠ pb) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) (Ne.symm he) ?_ hz⟩
          simp only [list_Seq]
          refine seq (load (x := pb) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hd) ?_
          simp (disch := decide) only [hv, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
          rw [hl] at hbit
          refine yes (cmpImm (x := Word v) (n := 4) (P := (v &&& n2w 4) = n2w 0) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl)
            (Classical.byContradiction (fun h => hbit ((bit2 hp.two).mpr h))) ?_
          refine seq (rightR (x := v) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hlen) ?_
          refine seq (bump (x := pb) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hp.width) ?_
          rw [heq]
          simp (disch := decide) only [set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
          exact hy

theorem word_gen_gc_partial_move_ref_listRun (b : Base s aw conf old)
    {gs rs re : word α}
    (hg : FLOOKUP s.store (Temp (n2w 0)) = some (Word gs))
    (hr : FLOOKUP s.store (Temp (n2w 1)) = some (Word rs))
    {k : Nat} {i pa pb i2 pa2 : word α} {c : Prop}
    {m m2 : word α → word_loc α}
    (hm : word_gen_gc_partial_move_ref_list k conf (pb,i,pa,old,m,s.mdomain,c,gs,rs,re) = (i2,pa2,m2,True)) :
    c ∧ ∀ x r7, ∃ y r, Run (frame (extra s (Word re)) false (heap i pa m) x r7 (Word pb))
      (word_gen_gc_partial_move_ref_list_code aw conf) (frame (extra s (Word re)) false (heap i2 pa2 m2) y r (Word re)) := by
  have hp := b.params
  have hlen : arch_width_bits aw - conf.len_size < dimindex α := by
    have := hp.width; have := hp.nz; have := hp.two; omega
  induction k generalizing i pa pb m c with
  | zero =>
    rw [refZero] at hm
    split at hm
    next he =>
      simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at hm
      obtain ⟨rfl,rfl,rfl,hc⟩ := hm
      refine ⟨hc,fun x r7 => ⟨x,r7,?_⟩⟩
      subst pb
      exact stop (cmpReg (x := Word re) (y := Word re) (P := re ≠ re) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) (by simp )
    · simp at hm
  | succ k ih =>
    rw [refStep] at hm
    split at hm
    next he =>
      simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at hm
      obtain ⟨rfl,rfl,rfl,hc⟩ := hm
      refine ⟨hc,fun x r7 => ⟨x,r7,?_⟩⟩
      subst pb
      exact stop (cmpReg (x := Word re) (y := Word re) (P := re ≠ re) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) (by simp )
    next he =>
      dsimp only at hm
      generalize hc : word_gen_gc_partial_move_list _ _ = z at hm
      obtain ⟨pb',i',pa',m',c'⟩ := z
      obtain ⟨⟨⟨hflag,hd,hw⟩,hc'⟩,ih'⟩ := ih hm
      have : c' = True := eq_true hc'
      subst c'
      cases hv : m pb with
      | Loc => simp [hv,wordSem.isWord] at hw
      | Word v =>
        have hl : wordSem.theWord (m pb) = v := by rw [hv]; rfl
        rw [hl] at hc
        let l := decode_length conf v
        have heq : word_lsr v (arch_width_bits aw - conf.len_size) = l := by rw [hp.width]; rfl
        refine ⟨hflag,?_⟩
        intro x r7
        obtain ⟨y,hy⟩ := word_gen_gc_partial_moveCopies b hg hr hc (extra s (Word re)) rfl rfl rfl x
        obtain ⟨z,r,hz⟩ := ih' y (Word (n2w 0))
        refine ⟨z,r,step (cmpReg (x := Word re) (y := Word pb) (P := re ≠ pb) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) (Ne.symm he) ?_ hz⟩
        simp only [list_Seq]
        refine seq (load (x := pb) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hd) ?_
        simp (disch := decide) only [hv, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
        refine seq (rightR (x := v) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hlen) ?_
        refine seq (bump (x := pb) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hp.width) ?_
        rw [heq]
        simp (disch := decide) only [set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut] at hy ⊢
        exact hy

end Aux.M20PartE
