import CakeML.Aux.M20PartE.Move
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


theorem word_gc_moveProof {aw : arch_width} {conf : config}
    (hp : Params α aw conf) (cp : CopySpec aw α C F)
    (s : state α C F) (m m' : word α → word_loc α)
    (i pa old i1 pa1 : word α) (x0 x1 x2 x6 w w1 : word_loc α)
    (hs : s.use_store = true) (ho : FLOOKUP s.store CurrHeap = some (Word old))
    (h : word_gc_move conf (w,i,pa,old,m,s.mdomain) = (w1,i1,pa1,m',True)) :
    ∃ r0 r1 r2 r6 , Run (bank s m x0 x1 x2 (Word pa) (Word i) w x6)
      (word_gc_move_code aw conf) (bank s m' r0 r1 r2 (Word pa1) (Word i1) w1 r6) := by
  unfold word_gc_move_code
  cases w with
  | Loc z n =>
    simp [word_gc_move] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    refine ⟨x0,x1,x2,x6,?_⟩
    refine yes (cmpImm (n := 1) (P := True) (x := wordSem.Loc z 0) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) ?_) trivial (skip _)
    simp [wordSem.word_cmp]
  | Word w =>
    have htest := cmpImm (n := 1) (c := asm.cmp.Test) (r := 5)
      (s := bank s m x0 x1 x2 (Word pa) (Word i) (Word w) x6)
      (P := (w &&& n2w 1) = 0) (x := Word w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl
    rw [word_gc_move] at h
    split at h
    next hz =>
      simp only [Prod.mk.injEq, and_true] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      refine ⟨x0,x1,x2,x6,?_⟩
      exact yes htest hz (skip _)
    next hn =>
      let a := ptr_to_addr conf old w
      have sh : arch_shift aw < dimindex α := (arch aw hp.width).2.1 ▸ hp.sh
      have hl : arch_width_bits aw - conf.len_size < dimindex α := by
        have := hp.width; have := hp.nz; have := hp.two; omega
      have haddr : word_lsl (word_lsr w (shift_length conf)) (arch_shift aw) + old = a := by
        rw [(arch aw hp.width).2.1, hp.mul, BitVec.add_comm]; rfl
      cases hv : m a with
      | Loc z n =>
        simp [show m (ptr_to_addr conf old w) = _ from hv,wordSem.is_fwd_ptr,wordSem.isWord] at h
      | Word v =>
        have hv' : m (ptr_to_addr conf old w) = Word v := hv
        simp only [hv',wordSem.is_fwd_ptr,wordSem.isWord,wordSem.theWord,and_true] at h
        split at h
        next hfw =>
          simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at h
          obtain ⟨rfl,rfl,rfl,rfl,hd⟩ := h
          refine ⟨Word a,Word (word_lsl (word_lsr v 2) (shift_length conf)),x2,x6,?_⟩
          refine no htest hn (front hp hs ho (show a = ptr_to_addr conf old w from rfl) hd hv ?_)
          exact yes (cmpImm (n := 3) (x := Word v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl) hfw (forward hp)
        next hnf =>
          let l := decode_length conf v + 1
          have hlen : word_lsr v (arch_width_bits aw - conf.len_size) + 1 = l := by
            rw [hp.width]; rfl
          generalize hc : memcpy _ _ _ _ _ = z at h
          obtain ⟨b,m2,c⟩ := z
          simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at h
          obtain ⟨rfl,rfl,rfl,rfl,⟨hd,_⟩,_,hc'⟩ := h
          have := eq_true hc'
          subst c
          refine ⟨Word (word_lsl i 2), Word (word_lsl i (shift_length conf)), Word a, Word l,?_⟩
          refine no htest hn (front hp hs ho (show a = ptr_to_addr conf old w from rfl) hd hv ?_)
          refine no (cmpImm (n := 3) (x := Word v) (P := (v &&& n2w 3) = n2w 0) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl) hnf ?_
          simp only [list_Seq]
          refine seq (rightR (x := v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hl) ?_
          refine seq (addOne (x := word_lsr v (arch_width_bits aw - conf.len_size)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
          rw [hlen]
          simp (disch := decide) only [BitVec.add_assoc, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
          exact copyTail (x6 := x6) (x2 := x2) (i := i) (w := w) (s := s) (l := l) (a := a) hp cp hc hd

theorem word_gen_gc_partial_moveProof {aw : arch_width} {conf : config}
    (hp : Params α aw conf) (cp : CopySpec aw α C F)
    (s : state α C F) (m m' : word α → word_loc α)
    (i pa old gs rs i1 pa1 : word α) (x0 x1 x2 x6 w w1 : word_loc α)
    (hs : s.use_store = true) (ho : FLOOKUP s.store CurrHeap = some (Word old))
    (hg : FLOOKUP s.store (Temp (n2w 0)) = some (Word gs))
    (hr : FLOOKUP s.store (Temp (n2w 1)) = some (Word rs))
    (h : word_gen_gc_partial_move conf (w,i,pa,old,m,s.mdomain, gs, rs) = (w1,i1,pa1,m',True)) :
    ∃ r0 r1 r2 r6 , Run (bank s m x0 x1 x2 (Word pa) (Word i) w x6)
      (word_gen_gc_partial_move_code aw conf) (bank s m' r0 r1 r2 (Word pa1) (Word i1) w1 r6) := by
  unfold word_gen_gc_partial_move_code
  cases w with
  | Loc z n =>
    simp [word_gen_gc_partial_move] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    refine ⟨x0,x1,x2,x6,?_⟩
    refine yes (cmpImm (n := 1) (P := True) (x := wordSem.Loc z 0) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) ?_) trivial (skip _)
    simp [wordSem.word_cmp]
  | Word w =>
    have htest := cmpImm (n := 1) (c := asm.cmp.Test) (r := 5)
      (s := bank s m x0 x1 x2 (Word pa) (Word i) (Word w) x6)
      (P := (w &&& n2w 1) = 0) (x := Word w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl
    rw [word_gen_gc_partial_move] at h
    split at h
    next hz =>
      simp only [Prod.mk.injEq, and_true] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      refine ⟨x0,x1,x2,x6,?_⟩
      exact yes htest hz (skip _)
    next hn =>
      let a := ptr_to_addr conf old w
      have sh : arch_shift aw < dimindex α := (arch aw hp.width).2.1 ▸ hp.sh
      have hl : arch_width_bits aw - conf.len_size < dimindex α := by
        have := hp.width; have := hp.nz; have := hp.two; omega
      have haddr : word_lsl (word_lsr w (shift_length conf)) (arch_shift aw) + old = a := by
        rw [(arch aw hp.width).2.1, hp.mul, BitVec.add_comm]; rfl
      let off := word_lsl (word_lsr w (shift_length conf)) (arch_shift aw)
      have hoff : a - old = off := by rw [← haddr, BitVec.add_sub_cancel]
      dsimp only at h
      rw [hoff] at h
      split at h
      next hout =>
        simp only [Prod.mk.injEq, and_true] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        by_cases hgs : word_lo off gs
        · refine ⟨Word off, Word rs,x2,Word gs,no htest hn ?_⟩
          simp only [list_Seq]
          refine seq (mov (x := Word w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
          refine seq (readS hs hg) ?_
          refine seq (rightR (x := w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hp.len) ?_
          refine seq (leftR (x := word_lsr w (shift_length conf)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) sh) ?_
          refine seq (readS hs hr) ?_
          refine yes (cmpReg (x := Word off) (y := Word gs) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) rfl) hgs (finish (skip _) ?_)
          simp (disch := decide) only [off, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
        · have hrs : ¬word_lo off rs := Nat.not_lt.mpr (hout.resolve_left hgs)
          refine ⟨Word off, Word rs,x2,Word rs,no htest hn ?_⟩
          simp only [list_Seq]
          refine seq (mov (x := Word w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
          refine seq (readS hs hg) ?_
          refine seq (rightR (x := w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hp.len) ?_
          refine seq (leftR (x := word_lsr w (shift_length conf)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) sh) ?_
          refine seq (readS hs hr) ?_
          refine no (cmpReg (x := Word off) (y := Word gs) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) rfl) hgs ?_
          refine seq (readS hs hr) ?_
          refine yes (cmpReg (x := Word off) (y := Word rs) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) rfl) hrs (finish (skip _) ?_)
          simp (disch := decide) only [off, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
      next hin =>
        have hgs : ¬word_lo off gs := fun h => hin (Or.inl h)
        have hrs : ¬¬word_lo off rs := fun h => hin (Or.inr (Nat.le_of_not_lt h))
        have entry (v : word α) (hd : s.mdomain a) (hv : m a = Word v)
            (p : prog) (t : state α C F)
            (g : Run (bank s m (Word a) (Word v) x2 (Word pa) (Word i) (Word w) (Word rs)) p t) :
            Run (bank s m x0 x1 x2 (Word pa) (Word i) (Word w) x6)
              (list_Seq [move 0 5, Get 6 (Temp 0), right_shift_inst 0 (shift_length conf),
                left_shift_inst 0 (arch_shift aw), Get 1 (Temp 1), If Lower 0 (Reg 6) Skip
                  (Seq (Get 6 (Temp 1)) (If NotLower 0 (Reg 1) Skip
                    (list_Seq [Get 1 CurrHeap, add_inst 0 1, load_inst 1 0,p])))]) t := by
          simp only [list_Seq]
          refine seq (mov (x := Word w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
          refine seq (readS hs hg) ?_
          refine seq (rightR (x := w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hp.len) ?_
          refine seq (leftR (x := word_lsr w (shift_length conf)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) sh) ?_
          refine seq (readS hs hr) ?_
          refine no (cmpReg (x := Word off) (y := Word gs) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) rfl) hgs ?_
          refine seq (readS hs hr) ?_
          refine no (cmpReg (x := Word off) (y := Word rs) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) rfl) hrs ?_
          refine seq (readS hs ho) ?_
          refine seq (addR (x := off) (y := old) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, off, FUPDATE_LIST, lookUpd])) ?_
          rw [show off + old = a from haddr]
          refine seq (load (x := a) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hd) ?_
          simp (disch := decide) only [hv, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
          exact g
        cases hv : m a with
        | Loc z n =>
          simp [show m (ptr_to_addr conf old w) = _ from hv,wordSem.is_fwd_ptr,wordSem.isWord] at h
        | Word v =>
          have hv' : m (ptr_to_addr conf old w) = Word v := hv
          simp only [hv',wordSem.is_fwd_ptr,wordSem.isWord,wordSem.theWord,and_true] at h
          split at h
          next hfw =>
            simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at h
            obtain ⟨rfl,rfl,rfl,rfl,hd⟩ := h
            refine ⟨Word a,Word (word_lsl (word_lsr v 2) (shift_length conf)),x2,Word rs,?_⟩
            refine no htest hn (entry v hd hv _ _ ?_)
            exact yes (cmpImm (n := 3) (x := Word v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl) hfw (forward hp)
          next hnf =>
            let l := decode_length conf v + 1
            have hlen : word_lsr v (arch_width_bits aw - conf.len_size) + 1 = l := by
              rw [hp.width]; rfl
            generalize hc : memcpy _ _ _ _ _ = z at h
            obtain ⟨b,m2,c⟩ := z
            simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at h
            obtain ⟨rfl,rfl,rfl,rfl,⟨hd,_⟩,_,hc'⟩ := h
            have := eq_true hc'
            subst c
            refine ⟨Word (word_lsl i 2), Word (word_lsl i (shift_length conf)), Word a, Word l,?_⟩
            refine no htest hn (entry v hd hv _ _ ?_)
            refine no (cmpImm (n := 3) (x := Word v) (P := (v &&& n2w 3) = n2w 0) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl) hnf ?_
            simp only [list_Seq]
            refine seq (mov (x := Word v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (rightR (x := v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hl) ?_
            refine seq (addOne (x := word_lsr v (arch_width_bits aw - conf.len_size)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            rw [hlen]
            simp (disch := decide) only [BitVec.add_assoc, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
            exact copyTail (x6 := Word v) (x2 := x2) (i := i) (w := w) (s := s) (l := l) (a := a) hp cp hc hd

end Aux.M20PartE
