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


theorem tempEq (x y : Nat) (hx : x < 32) (hy : y < 32) :
    (Temp (n2w x) = Temp (n2w y)) = (x = y) := by
  apply propext
  constructor
  · intro h
    have e := congrArg BitVec.toNat (store_name.Temp.inj h)
    simp [n2w,Aux.dimindex_fin 5 (by decide)] at e
    omega
  · exact fun e => by rw [e]


theorem word_gen_gc_moveProof {aw : arch_width} {conf : config}
    (hp : Params α aw conf) (cp : CopySpec aw α C F)
    (s : state α C F) (m m' : word α → word_loc α)
    (i pa ib pb old i1 pa1 ib1 pb1 : word α) (x0 x1 x2 x6 w w1 : word_loc α)
    (hs : s.use_store = true) (ho : FLOOKUP s.store CurrHeap = some (Word old)) (t0 t1 : word_loc α)
    (ht0 : FLOOKUP s.store (Temp (n2w 0)) = some t0) (ht1 : FLOOKUP s.store (Temp (n2w 1)) = some t1)
    (ht2 : FLOOKUP s.store (Temp (n2w 2)) = some (Word pb))
    (ht3 : FLOOKUP s.store (Temp (n2w 3)) = some (Word ib))
    (h : word_gen_gc_move conf (w,i,pa,ib, pb, old,m,s.mdomain) = (w1,i1,pa1,ib1, pb1, m',True)) :
    ∃ r0 r1 r2 r6 z0 z1 , Run (bank s m x0 x1 x2 (Word pa) (Word i) w x6)
      (word_gen_gc_move_code aw conf) (bank {s with store := FUPDATE_LIST s.store [(Temp (n2w 0),z0),(Temp (n2w 1),z1),(Temp (n2w 2),Word pb1),(Temp (n2w 3),Word ib1)]} m' r0 r1 r2 (Word pa1) (Word i1) w1 r6) := by
  unfold word_gen_gc_move_code
  cases w with
  | Loc z n =>
    simp [word_gen_gc_move] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    refine ⟨x0,x1,x2,x6,t0,t1,?_⟩
    simp only [FUPDATE_LIST, List.foldl_cons, List.foldl_nil, putSame ht0, putSame ht1, putSame ht2, putSame ht3]
    refine yes (cmpImm (n := 1) (P := True) (x := wordSem.Loc z 0) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) ?_) trivial (skip _)
    simp [wordSem.word_cmp]
  | Word w =>
    have htest := cmpImm (n := 1) (c := asm.cmp.Test) (r := 5)
      (s := bank s m x0 x1 x2 (Word pa) (Word i) (Word w) x6)
      (P := (w &&& n2w 1) = 0) (x := Word w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl
    rw [word_gen_gc_move] at h
    rw [BitVec.and_comm] at h
    split at h
    next hz =>
      simp only [Prod.mk.injEq, and_true] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
      refine ⟨x0,x1,x2,x6,t0,t1,?_⟩
      simp only [FUPDATE_LIST, List.foldl_cons, List.foldl_nil, putSame ht0, putSame ht1, putSame ht2, putSame ht3]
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
        split at h <;> simp at h
      | Word v =>
        have hv' : m (ptr_to_addr conf old w) = Word v := hv
        simp only [hv',wordSem.is_fwd_ptr,wordSem.isWord,wordSem.theWord,and_true] at h
        split at h
        next hfw =>
          simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at h
          obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hd⟩ := h
          refine ⟨Word a,Word (word_lsl (word_lsr v 2) (shift_length conf)),x2,x6,t0,t1,?_⟩
          simp only [FUPDATE_LIST, List.foldl_cons, List.foldl_nil, putSame ht0, putSame ht1, putSame ht2, putSame ht3]
          refine no htest hn (front hp hs ho (show a = ptr_to_addr conf old w from rfl) hd hv ?_)
          exact yes (cmpImm (n := 3) (x := Word v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl) hfw (forward hp)
        next hnf =>
          let l := decode_length conf v + 1
          have hlen : word_lsr v (arch_width_bits aw - conf.len_size) + 1 = l := by
            rw [hp.width]; rfl
          split at h
          next href =>
            generalize hc : memcpy _ _ _ _ _ = z at h
            obtain ⟨b,m2,c⟩ := z
            simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at h
            obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨hd,_⟩,_,hc'⟩ := h
            have := eq_true hc'
            subst c
            refine ⟨Word (word_lsl (ib - l) 2),Word (word_lsl (ib - l) (shift_length conf)),
              Word (a + l * bytes_in_word),Word l,Word pa,Word i,?_⟩
            refine no htest hn (front hp hs ho (show a = ptr_to_addr conf old w from rfl) hd hv ?_)
            refine no (cmpImm (n := 3) (x := Word v) (P := (v &&& n2w 3) = n2w 0) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl) hnf ?_
            simp only [list_Seq]
            refine seq (mov (x := Word v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (rightR (x := v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hl) ?_
            refine seq (addOne (x := word_lsr v (arch_width_bits aw - conf.len_size)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (constant (n := 12)) ?_
            refine seq (andR (x := v) (y := n2w 12) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            rw [hlen]
            refine yes (cmpImm (n := 8) (x := Word (v &&& n2w 12)) (P := is_ref_header v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl) href ?_
            refine seq (writeS (n := Temp (n2w 0)) (x := Word (pa)) hs (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (writeS (n := Temp (n2w 1)) (x := Word (i)) hs (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (readS (n := Temp (n2w 2)) (x := Word (pb)) hs (by simp (disch := decide) only [set_var, set_store, bank, lookUpd, tempEq, ht2, ht3, reduceCtorEq, Nat.reduceEqDiff, if_true, if_false])) ?_
            refine seq (readS (n := Temp (n2w 3)) (x := Word (ib)) hs (by simp (disch := decide) only [set_var, set_store, bank, lookUpd, tempEq, ht2, ht3, reduceCtorEq, Nat.reduceEqDiff, if_true, if_false])) ?_
            refine seq (mov (x := Word l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (leftR (x := l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) sh) ?_
            refine seq (subR (x := ib) (y := l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (subR (x := pb) (y := word_lsl l (arch_shift aw)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            rw [(arch aw hp.width).2.1, hp.mul]
            refine seq (writeS (n := Temp (n2w 2)) (x := Word (pb - l * bytes_in_word)) hs (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (writeS (n := Temp (n2w 3)) (x := Word (ib - l)) hs (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (mov (x := Word a) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (mov (x := Word a) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (mov (x := Word l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            let st := {s with store := FUPDATE_LIST s.store [(Temp (n2w 0),Word pa),(Temp (n2w 1),Word i),(Temp (n2w 2),Word (pb - l * bytes_in_word)),(Temp (n2w 3),Word (ib - l))]}
            let sc := bank st m (Word l) (Word (word_lsl l (arch_shift aw))) (Word a) (Word (pb - l * bytes_in_word)) (Word a) (Word w) (Word l)
            obtain ⟨y,hy⟩ := cp l a (pb - l * bytes_in_word) m s.mdomain b m2 sc
              ⟨hc,rfl,rfl,by simp [sc,get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd],regDom (v := Word (word_lsl l (arch_shift aw))) (by simp [sc,get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]),
                by simp [sc,get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd],by simp [sc,get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd],hp.width⟩
            have hcpy : Run sc (memcpy_code aw)
                (bank st m2 (Word (n2w 0)) y (Word (a + l * bytes_in_word)) (Word b) (Word a) (Word w) (Word l)) := by
              refine ⟨rfl,w2n l,?_⟩
              rw [hy]
              simp (disch := decide) only [sc,set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
            simp (disch := decide) only [word_mul, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
            simp (disch := decide) only [sc,st,bank,FUPDATE_LIST,List.foldl_cons,List.foldl_nil,(arch aw hp.width).2.1,hp.mul,word_mul] at hcpy
            refine seq hcpy ?_
            refine seq (readS (n := Temp (n2w 3)) (x := Word (ib - l)) hs (by simp (disch := decide) only [set_var, set_store, bank, lookUpd, tempEq, ht2, ht3, reduceCtorEq, Nat.reduceEqDiff, if_true, if_false])) ?_
            refine seq (leftR (x := ib - l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hp.two) ?_
            refine seq (save (x := a) (v := Word (word_lsl (ib - l) 2)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hd) ?_
            refine seq (readS (n := Temp (n2w 3)) (x := Word (ib - l)) hs (by simp (disch := decide) only [set_var, set_store, bank, lookUpd, tempEq, ht2, ht3, reduceCtorEq, Nat.reduceEqDiff, if_true, if_false])) ?_
            refine seq (clearR hp (w := w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (leftR (x := ib - l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hp.len) ?_
            refine seq (orR (x := word_bits (small_shift_length conf - 1) 0 w) (y := word_lsl (ib - l) (shift_length conf)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by decide)) ?_
            refine seq (readS (n := Temp (n2w 0)) (x := Word (pa)) hs (by simp (disch := decide) only [set_var, set_store, bank, lookUpd, tempEq, ht2, ht3, reduceCtorEq, Nat.reduceEqDiff, if_true, if_false])) ?_
            refine finish (readS (n := Temp (n2w 1)) (x := Word (i)) hs (by simp (disch := decide) only [set_var, set_store, bank, lookUpd, tempEq, ht2, ht3, reduceCtorEq, Nat.reduceEqDiff, if_true, if_false])) ?_
            rw [BitVec.or_comm]
            simp (disch := decide) only [a,l,update_addr, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
          next hnref =>
            generalize hc : memcpy _ _ _ _ _ = z at h
            obtain ⟨b,m2,c⟩ := z
            simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at h
            obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨hd,_⟩,_,hc'⟩ := h
            have := eq_true hc'
            subst c
            refine ⟨Word (word_lsl i 2), Word (word_lsl i (shift_length conf)), Word a, Word l,t0,t1,?_⟩
            simp only [FUPDATE_LIST, List.foldl_cons, List.foldl_nil, putSame ht0, putSame ht1, putSame ht2, putSame ht3]
            refine no htest hn (front hp hs ho (show a = ptr_to_addr conf old w from rfl) hd hv ?_)
            refine no (cmpImm (n := 3) (x := Word v) (P := (v &&& n2w 3) = n2w 0) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl) hnf ?_
            simp only [list_Seq]
            refine seq (mov (x := Word v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (rightR (x := v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hl) ?_
            refine seq (addOne (x := word_lsr v (arch_width_bits aw - conf.len_size)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            refine seq (constant (n := 12)) ?_
            refine seq (andR (x := v) (y := n2w 12) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
            rw [hlen]
            refine no (cmpImm (n := 8) (x := Word (v &&& n2w 12)) (P := is_ref_header v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) rfl) hnref ?_
            simp (disch := decide) only [BitVec.add_assoc, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
            exact copyTail (x6 := Word (v &&& n2w 12)) (x2 := Word (n2w 12)) (i := i) (w := w) (s := s) (l := l) (a := a) hp cp hc hd

end Aux.M20PartE
