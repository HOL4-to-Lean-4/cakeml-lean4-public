import CakeML.Aux.M20PartI.Machine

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

theorem stackCell (h : holds M aw jump off k s t) (n : Nat)
    (hi : s.stack_space + n < s.stack.length) :
    ∃ w, get_var k t = some (Word w) ∧ t.mdomain (atIndex w n) ∧
      mem_load (atIndex w n) t = some (EL (s.stack_space+n) s.stack) := by
  obtain ⟨b,_,_,_,e,l⟩ := layoutOf h
  unfold heap at l
  rw [starComm] at l
  have hit := listRead l hi
  rw [atAdd] at hit
  exact ⟨_,e,((graphMem ..).mp hit).2,memOfGraph hit⟩

theorem stackWrite (D : Facts M) (h : holds M aw jump off k s t) (n : Nat)
    (hi : s.stack_space + n < s.stack.length) {w : word α} (e : get_var k t = some (Word w))
    (x : word_loc α) :
    holds M aw jump off k {s with stack := s.stack.set (s.stack_space+n) x}
      {t with memory := UPDATE (atIndex w n) x t.memory} := by
  have hh := D.state_rel_stack_store aw jump off k s t s.stack w n (atIndex w n) x
    ⟨h,rfl,e,hi,rfl⟩
  rwa [Aux.LUPDATE_eq,Nat.add_comm n] at hh

theorem simLoad (D : Facts M) (h : holds M aw jump off k s t) (r n : Nat) (hr : r < k) :
    Sim (holds M aw jump off k) (.StackLoad r n) (comp aw jump off k (.StackLoad r n)) s t := by
  intro o u ev ne
  rw [evaluate] at ev
  simp only [if_neg (not_not_intro h.1)] at ev
  split at ev
  · rename_i hi
    cases ev
    obtain ⟨w,e,_,hit⟩ := stackCell h n hi
    have eq := D.word_offset_eq (α := α) aw n (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : arch_width_bits aw = dimindex α)
    let x := EL (s.stack_space+n) s.stack
    refine ⟨0,set_var r x t,?_,(links D).setReg x h hr⟩
    change evaluate (_,t) = _
    simp only [comp]
    split
    · exact loadEv t _ _ _ e (by rw [eq]; exact hit)
    · let z := set_var r (Word w) t
      have up := D.evaluate_upshift aw r n z w (setHere ..)
      rw [eq] at up
      rw [seqStep _ _ _ _ (moveEv t r k e) rfl]
      refine (seqStep _ _ _ (load_inst r r) up rfl).trans ?_
      have el := loadZero (set_var r (Word (atIndex w n)) z) r r (setHere ..)
        (v := x) hit
      rw [setTwice] at el
      rw [setTwice] at el
      change evaluate (_,set_var r (Word (atIndex w n)) z) = _
      unfold z
      rw [setTwice]
      exact el
  · cases ev; exact (ne rfl).elim

theorem simStore (D : Facts M) (h : holds M aw jump off k s t) (r n : Nat) (hr : r < k) :
    Sim (holds M aw jump off k) (.StackStore r n) (comp aw jump off k (.StackStore r n)) s t := by
  intro o u ev ne
  rw [evaluate] at ev
  simp only [if_neg (not_not_intro h.1)] at ev
  split at ev
  · cases ev; exact (ne rfl).elim
  · rename_i hi
    split at ev
    · rename_i x hx
      cases ev
      obtain ⟨w,e,hd,_⟩ := stackCell h n (Nat.lt_of_not_ge hi)
      have eq := D.word_offset_eq (α := α) aw n (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : arch_width_bits aw = dimindex α)
      have gx := ((links D).get h hr).trans hx
      refine ⟨0,{t with memory := UPDATE (atIndex w n) x t.memory},?_,
        stackWrite D h n (Nat.lt_of_not_ge hi) e x⟩
      change evaluate (_,t) = _
      simp only [comp]
      split
      · have st := storeEv t r k (word_offset aw n) e gx (by rw [eq]; exact hd)
        rw [eq] at st
        exact st
      · unfold stack_remove.stack_store
        have up := D.evaluate_upshift aw k n t w e
        rw [eq] at up
        let z := set_var k (Word (atIndex w n)) t
        have st := storeZero z r k (setHere ..) ((setThere _ _ (Nat.ne_of_lt hr)).trans gx) hd
        let y := {z with memory := UPDATE (atIndex w n) x t.memory}
        have dn := D.evaluate_downshift aw k n y (atIndex w n) (setHere ..)
        rw [eq] at dn
        have ea : word_sub (atIndex w n) (word_mul bytes_in_word (n2w n)) = w :=
          BitVec.add_sub_cancel ..
        rw [ea] at dn
        rw [seqStep _ _ _ _ up rfl]
        refine (seqStep _ _ _ (downshift aw k n) st rfl).trans ?_
        have er : set_var k (Word w) y = {t with memory := UPDATE (atIndex w n) x t.memory} := by
          change set_var k (Word w) (set_var k (Word (atIndex w n)) {t with memory := UPDATE (atIndex w n) x t.memory}) = _
          rw [setTwice,setGet _ _ (show get_var k {t with memory := UPDATE (atIndex w n) x t.memory} =
            some (Word w) from e)]
        exact dn.trans (congrArg (Prod.mk none) er)
    · cases ev; exact (ne rfl).elim

omit [Nonempty α] in
theorem offsetAny (D : Facts M) (gd : good_dimindex α) (w x : word α)
    (e : (x >>> word_shift (dimindex α)) <<< word_shift (dimindex α) = x) :
    atIndex w (w2n (x >>> word_shift (dimindex α) : word α)) = w+x := by
  have ee := (D.lsl_word_shift (x >>> word_shift (dimindex α)) gd).symm.trans e
  unfold atIndex word_add word_mul n2w w2n
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [BitVec.mul_comm,show _ * _ = x from ee]

theorem simLoadAny (D : Facts M) (h : holds M aw jump off k s t) (r i : Nat)
    (hr : r < k) (hi : i < k) :
    Sim (holds M aw jump off k) (.StackLoadAny r i) (comp aw jump off k (.StackLoadAny r i)) s t := by
  intro o u ev ne
  rw [evaluate] at ev
  simp only [if_neg (not_not_intro h.1)] at ev
  split at ev
  · rename_i x hx
    split at ev
    · rename_i ok
      cases ev
      obtain ⟨w,e,_,hit⟩ := stackCell h _ ok.1
      rw [offsetAny D h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w x ok.2] at hit
      have gx := ((links D).get h hi).trans hx
      let y := EL (s.stack_space+w2n (x >>> word_shift (dimindex α))) s.stack
      refine ⟨0,set_var r y t,?_,(links D).setReg y h hr⟩
      have ad := addEv (set_var r (Word x) t) r k (setHere ..)
        ((setThere _ _ (Nat.ne_of_gt hr)).trans e)
      have mv := moveEv t r i gx
      have p := (seqStep _ _ _ _ mv rfl).trans ad
      rw [setTwice] at p
      have ld := loadZero (set_var r (Word (x+w)) t) r r (setHere ..)
        (v := y) (by rw [BitVec.add_comm]; exact hit)
      rw [setTwice] at ld
      simp only [comp]
      exact (seqStep _ _ _ _ p rfl).trans ld
    · cases ev; exact (ne rfl).elim
  · cases ev; exact (ne rfl).elim
theorem simGetSize (D : Facts M) (h : holds M aw jump off k s t) (r : Nat) (hr : r < k) :
    Sim (holds M aw jump off k) (.StackGetSize r) (comp aw jump off k (.StackGetSize r)) s t := by
  intro o u ev ne
  rw [evaluate,if_neg (not_not_intro h.1)] at ev
  cases ev
  obtain ⟨b,gb,_,bd,gk,_⟩ := layoutOf h
  have hw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have gd := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lt : s.stack_space < dimword α := by
    rw [byteVal gd] at bd
    rcases gd with gd|gd <;> rw [gd] at bd <;> omega
  have lim : w2n (bytes_in_word : word α) * w2n (n2w s.stack_space : word α) < dimword α := by
    rw [M13PartM.n2w_lt lt]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ sp) (Nat.lt_of_le_of_lt (Nat.le_add_left ..) bd)
  have ret := D.bytes_in_word_word_shift (n2w s.stack_space : word α) ⟨gd,lim⟩
  rw [← hw,← (D.arch_size aw).2] at ret
  refine ⟨0,set_var r (Word (n2w s.stack_space)) t,?_,(links D).setReg _ h hr⟩
  let v := atIndex b s.stack_space
  have mv := moveEv t r k gk
  have sub := subEv (set_var r (Word v) t) r (k+1) (setHere ..)
    ((setThere _ _ (show k+1 ≠ r by omega)).trans (show get_var (k+1) t = _ from gb))
  have p := (seqStep _ _ _ _ mv rfl).trans sub
  have eq : v-b = word_mul bytes_in_word (n2w s.stack_space) := by
    unfold v atIndex word_add
    rw [BitVec.add_comm,BitVec.add_sub_cancel]
  rw [eq,setTwice] at p
  have sh := lsrEv (set_var r (Word (word_mul bytes_in_word (n2w s.stack_space))) t) r (setHere ..) hw
  unfold word_lsr at ret
  rw [ret,setTwice] at sh
  simp only [comp]
  exact (seqStep _ _ _ _ p rfl).trans sh

theorem simSetSize (D : Facts M) (h : holds M aw jump off k s t) (r : Nat) (hr : r < k) :
    Sim (holds M aw jump off k) (.StackSetSize r) (comp aw jump off k (.StackSetSize r)) s t := by
  intro o u ev ne
  rw [evaluate,if_neg (not_not_intro h.1)] at ev
  split at ev
  · rename_i x hx
    split at ev
    · cases ev; exact (ne rfl).elim
    · rename_i lt
      cases ev
      have gx := ((links D).get h hr).trans hx
      obtain ⟨b,gb,lo,bd,_,hp⟩ := layoutOf h
      have hw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have gd := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have eq := (D.arch_size aw).2.trans (congrArg word_shift hw)
      let v := x <<< word_shift (dimindex α)
      have hv : b+v = atIndex b (w2n x) := by
        rw [show v = _ from D.lsl_word_shift x gd]
        simp [atIndex,word_mul,word_add,n2w,w2n,BitVec.mul_comm]
      let t' := set_var k (Word (b+v)) t
      have new : holds M aw jump off k {s with stack_space := w2n x} t' := by
        obtain ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,regs,code,err,cur,saved,bitmap,space,pos,layout⟩ := h
        have ge : FLOOKUP t'.regs (k+1) = some (Word b) :=
          (setThere _ _ (by omega : k+1 ≠ k)).trans gb
        refine ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,
          fun i hi => (setThere _ _ (Nat.ne_of_lt hi)).trans (regs i hi),code,err,
          (setThere _ _ (by omega : k+2 ≠ k)).trans cur,saved,bitmap,Nat.le_of_lt (Nat.lt_of_not_ge lt),pos,?_⟩
        rw [ge]
        exact ⟨lo,bd,(setHere ..).trans (congrArg (fun z => some (Word z)) hv),hp⟩
      refine ⟨0,set_var r (Word v) t',?_,(links D).setReg _ new hr⟩
      have sh := lslEv t r gx hw
      rw [eq] at sh
      let z := set_var r (Word v) t
      have mv := moveEv z k (k+1) ((setThere _ _ (by omega : k+1 ≠ r)).trans gb)
      have ad := addEv (set_var k (Word b) z) k r (setHere ..)
        ((setThere _ _ (Nat.ne_of_lt hr)).trans (setHere ..))
      rw [setTwice] at ad
      have swap : set_var k (Word (b+v)) z = set_var r (Word v) t' := by
        unfold z t' set_var FUPDATE
        congr 2
        funext i
        by_cases hi : i = r
        · simp [hi,Nat.ne_of_lt hr]
        · simp [hi]
      rw [swap] at ad
      simp only [comp,eq]
      exact (seqStep _ _ _ _ sh rfl).trans ((seqStep _ _ _ _ mv rfl).trans ad)
  · cases ev; exact (ne rfl).elim

theorem simStoreAny (D : Facts M) (h : holds M aw jump off k s t) (r i : Nat)
    (hr : r < k) (hi : i < k) :
    Sim (holds M aw jump off k) (.StackStoreAny r i) (comp aw jump off k (.StackStoreAny r i)) s t := by
  intro o u ev ne
  rw [evaluate] at ev
  simp only [if_neg (not_not_intro h.1)] at ev
  split at ev
  · rename_i y x hy hx
    split at ev
    · rename_i ok
      cases ev
      obtain ⟨w,e,hd,_⟩ := stackCell h _ ok.1
      have post := stackWrite D h _ ok.1 e y
      rw [offsetAny D h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w x ok.2] at hd post
      have gx := ((links D).get h hi).trans hx
      have gy := ((links D).get h hr).trans hy
      let t' := {t with memory := UPDATE (w+x) y t.memory}
      refine ⟨0,t',?_,post⟩
      have ad := addEv t k i e gx
      have st := storeZero (set_var k (Word (w+x)) t) r k (setHere ..)
        ((setThere _ _ (Nat.ne_of_lt hr)).trans gy) hd
      have sub := subEv (set_var k (Word (w+x)) t') k i (setHere ..)
        ((setThere _ _ (Nat.ne_of_lt hi)).trans (show get_var i t' = some (Word x) from gx))
      rw [BitVec.add_sub_cancel,setTwice,setGet _ _ (show get_var k t' = some (Word w) from e)] at sub
      simp only [comp]
      exact (seqStep _ _ _ _ ad rfl).trans ((seqStep _ _ _ _ st rfl).trans sub)
    · cases ev; exact (ne rfl).elim
  · cases ev; exact (ne rfl).elim
end Aux.M20PartI
