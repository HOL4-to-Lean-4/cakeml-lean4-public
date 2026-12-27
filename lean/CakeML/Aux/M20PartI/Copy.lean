import CakeML.Aux.M20PartI.Slots

noncomputable section
namespace Aux.M20PartI
open Classical HOL
open asm (arch_bytes arch_shift arch_width arch_width_bits int_offset_ok)
open backend_common (metadata stack_num_stubs word_shift)
open ffi (FFI_return call_FFI ffi_state ffiname)
open misc (good_dimindex read_bytearray word_list word_list_exists)
open set_sep (STAR emp fun2set one)
open sptree (lookup domain)
open stackLang stackSem
open stackProps (reg_bound reg_bound_inst)
open stack_remove (comp compile copy_loop downshift halt_inst max_stack_alloc prog_comp stack_alloc stack_err_lab stack_free store_list store_offset upshift word_offset)
open wordSem (Loc Word buffer code_buffer_install mem_load_byte_aux word_loc write_bytearray)
open Aux.M5PartB
variable {α β γ : Type} [Nonempty α] {M : View} {aw : arch_width}
  {jump : Prop} {off : Int × Int} {k : Nat} {s t : state α β γ}

def restHeap (M : View) (s : state α β γ) (b : word α) :=
  STAR (word_list (atIndex (bp M s) s.bitmaps.length) (MAP Word s.data_buffer.buffer))
    (STAR (word_list_exists (atIndex (bp M s) (items s).length) s.data_buffer.space_left)
      (STAR (M.slots b s.store) (word_list b s.stack)))

theorem heapEq (M : View) (s : state α β γ) (b : word α) :
    heap M s b = STAR (STAR (word_list (bp M s) (MAP Word s.bitmaps)) (restHeap M s b))
      (region s.memory s.mdomain) := by
  unfold heap restHeap items MAP
  rw [List.map_append,wlAppend,List.length_map]
  have e : word_add (bp M s) (word_mul (n2w s.bitmaps.length) bytes_in_word) =
      atIndex (bp M s) s.bitmaps.length := by unfold atIndex word_mul; rw [BitVec.mul_comm]
  rw [e,starComm _ (region _ _)]
  simp only [starAssoc]

theorem memChange (h : holds M aw jump off k s t) (b : word α) (gb : FLOOKUP t.regs (k+1) = some (Word b))
    {m n : word α → word_loc α}
    (hp : STAR (STAR (word_list (bp M s) (MAP Word s.bitmaps)) (restHeap M s b))
      (region m s.mdomain) (fun2set (n,t.mdomain))) :
    holds M aw jump off k {s with memory := m} {t with memory := n} := by
  obtain ⟨b',gb',lo,bd,gk,_⟩ := layoutOf h
  rw [gb] at gb'
  cases gb'
  obtain ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,regs,code,err,cur,saved,bitmap,space,pos,layout⟩ := h
  refine ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,
    regs,code,err,cur,saved,bitmap,space,pos,?_⟩
  dsimp only
  rw [gb]
  refine ⟨lo,bd,gk,?_⟩
  rw [heapEq]
  exact hp

omit [Nonempty α] in
theorem copyRegs (g : fmap Nat (word_loc α)) (i j : Nat) (e : j ≠ i) (b : Prop) (x y z u : word_loc α) :
    let g' := FUPDATE g (j,x)
    let f := FUPDATE (FUPDATE (FUPDATE (if b then g' else FUPDATE g' (i,y)) (2,u)) (1,Word 1)) (j,z)
    FUPDATE (FUPDATE f (i,Word 1)) (j,Word 1) =
      FUPDATE (FUPDATE (FUPDATE (FUPDATE g (2,u)) (1,Word 1)) (j,Word 1)) (i,Word 1) := by
  dsimp only
  unfold FUPDATE
  congr 1
  funext n
  by_cases a : n = i
  · simp [a,Ne.symm e]
  by_cases c : n = j
  · simp [c,e]
  by_cases hb : b <;> simp [a,c,hb]

theorem prepCopy (D : Facts M) (h : holds M aw jump off k s t) (j : Nat) (hj : j ≠ 1)
    (x : word α) (gx : get_var 1 t = some (Word x)) :
    evaluate (list_Seq [.Inst (.Mem .Load j (.Addr (k+1) (store_offset aw BitmapBase))),
      add_inst j 1,left_shift_inst j (arch_shift aw)],t) =
      (none,set_var j (Word (atIndex (bp M s) (w2n x))) t) := by
  have start := storeLoad D h (show BitmapBase ≠ CurrHeap by intro e; cases e)
    (D.bitmap _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) j
  let p := M.ptr (FLOOKUP s.store BitmapBase)
  let z := set_var j (Word p) t
  have ad := addEv z j 1 (setHere ..) ((setThere _ _ (Ne.symm hj)).trans gx)
  have sh := lslEv (set_var j (Word (p+x)) z) j (setHere ..) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show (p+x) <<< arch_shift aw = _ from bitmapAddr D h x] at sh
  have endEq : set_var j (Word (atIndex (bp M s) (w2n x))) (set_var j (Word (p+x)) z) =
      set_var j (Word (atIndex (bp M s) (w2n x))) t := by simp only [z,setTwice]
  rw [endEq] at sh
  simp only [list_Seq]
  exact (seqStep _ _ _ _ start rfl).trans ((seqStep _ _ _ _ ad rfl).trans sh)

omit [Nonempty α] in
theorem listThree (p q r u : prog) (s : state α β γ) :
    evaluate (.Seq p (.Seq q (.Seq r u)),s) = evaluate (.Seq (list_Seq [p,q,r]) u,s) := by
  simp only [list_Seq,evalSeq]
  by_cases h : (evaluate (p,s)).1 = none
  · rw [if_pos h,if_pos h]
    by_cases e : (evaluate (q,(evaluate (p,s)).2)).1 = none
    · simp only [if_pos e]
    · simp only [if_neg e]
  · simp only [if_neg h]

theorem simCopy (D : Facts M) (h : holds M aw jump off k s t) (i j : Nat) (stub : Option Nat)
    (lk : 3 < k) (hi : i < k) (hj : j < k) :
    Sim (holds M aw jump off k) (.StoreConsts i j stub)
      (comp aw jump off k (.StoreConsts i j stub)) s t := by
  intro o u ev ne
  rw [evaluate] at ev
  split at ev
  · cases ev; exact (ne rfl).elim
  unfold store_const_sem at ev
  split at ev
  · cases ev; exact (ne rfl).elim
  rename_i hn
  have pair := not_not.mp hn
  have dist : ALL_DISTINCT [1,2,3,i,j] := (Aux.ALL_DISTINCT_iff _).mpr pair.tail
  have ji : j ≠ i := by simp at pair; omega
  have j1 : j ≠ 1 := by simp at pair; omega
  have j2 : j ≠ 2 := by simp at pair; omega
  have j3 : j ≠ 3 := by simp at pair; omega
  have i1 : i ≠ 1 := by simp at pair; omega
  split at ev
  · rename_i x a diff hx ha hf
    split at ev
    · cases ev; exact (ne rfl).elim
    rename_i a' m' copied
    simp only [if_neg h.2.2.2.2.2.1] at ev
    cases ev
    have gx := ((links D).get h (show 1 < k by omega)).trans hx
    have ga := ((links D).get h (show 2 < k by omega)).trans ha
    have gf := ((links D).get h lk).trans hf
    have pre := prepCopy D h j j1 x gx
    let p := atIndex (bp M s) (w2n x)
    let z := set_var j (Word p) t
    obtain ⟨b,gb,_,_,_,hp⟩ := layoutOf h
    rw [heapEq] at hp
    have sub : SUBSET s.mdomain t.mdomain := by
      rw [starComm] at hp
      obtain ⟨l,hl,sub⟩ := graphSubset hp
      intro w hw
      have e : l (w,s.memory w) := by rw [show l = _ from hl]; exact ⟨w,rfl,hw⟩
      exact ((graphMem ..).mp (sub _ e)).2
    obtain ⟨c,q,y,y',m,loop,write⟩ := D.copy_loop_thm i j aw (restHeap M s b) (w2n x)
      a diff s.bitmaps s.mdomain s.memory t.mdomain () a' m' (bp M s) z
      ⟨copied,dist,rfl,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,sub,
        (setThere _ _ (Ne.symm j2)).trans ga,(setThere _ _ (Ne.symm j3)).trans gf,setHere ..,hp⟩
    let g := FUPDATE (FUPDATE (FUPDATE (if q then z.regs else FUPDATE z.regs (i,Word y))
      (2,Word a')) (1,Word (n2w 1))) (j,Word y')
    let v := {z with regs := g,memory := m}
    have one : get_var 1 v = some (Word 1) := by
      simp [get_var,v,g,FLOOKUP,FUPDATE,Ne.symm j1,n2w]
    have mi := moveEv v i 1 one
    have mj := moveEv (set_var i (Word 1) v) j 1 ((setThere _ _ (Ne.symm i1)).trans one)
    have l := links (α := α) (β := β) (γ := γ) (aw := aw) (jump := jump) (off := off) (k := k) D
    have post := l.setReg (Word 1) (l.setReg (Word 1) (l.setReg (Word 1)
      (l.setReg (Word a') (memChange h b gb write) (show 2 < k by omega)) (show 1 < k by omega)) hj) hi
    have fin : set_var j (Word 1) (set_var i (Word 1) v) =
        set_var i (Word 1) (set_var j (Word 1) (set_var 1 (Word 1)
          (set_var 2 (Word a') {t with memory := m}))) := by
      exact congrArg (fun regs => {t with regs := regs,memory := m})
        (copyRegs t.regs i j ji q (Word p) (Word y) (Word y') (Word a'))
    refine ⟨c,_,?_,post⟩
    have start := stackProps.evaluate_add_clock _ _ _ _ c pre (by simp)
    simp only [comp,list_Seq]
    rw [listThree]
    refine (seqStep _ _ _ _ start rfl).trans ?_
    rw [evalSeq]
    change evaluate (copy_loop aw i j,{z with clock := z.clock+c}) = _ at loop
    rw [loop]
    simp only [if_true]
    rw [← fin]
    exact (seqStep _ _ _ _ mi rfl).trans mj
  · cases ev; exact (ne rfl).elim
end Aux.M20PartI
