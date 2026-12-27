import CakeML.Aux.M20PartI.Model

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
variable {α β γ : Type} {M : View} {aw : arch_width}
  {jump : Prop} {off : Int × Int} {k : Nat} {s t : state α β γ}

theorem setGet (s : state α β γ) (n : Nat) {x : word_loc α} (h : get_var n s = some x) :
    set_var n x s = s := by
  have e : FUPDATE s.regs (n,x) = s.regs := by
    change s.regs.look n = _ at h
    unfold FUPDATE
    change _ = HOL.fmap.mk s.regs.look s.regs.finite
    congr 1
    funext i
    by_cases hi : i = n <;> simp [hi,h]
  simp [set_var,e]

theorem setTwice (s : state α β γ) (n : Nat) (x y : word_loc α) :
    set_var n x (set_var n y s) = set_var n x s := by
  unfold set_var FUPDATE
  congr 2
  funext i
  by_cases h : i = n <;> simp [h]

theorem setHere (s : state α β γ) (n : Nat) (x : word_loc α) :
    get_var n (set_var n x s) = some x := by simp [get_var,set_var,FLOOKUP,FUPDATE]

theorem setThere (s : state α β γ) {n i : Nat} (x : word_loc α) (h : i ≠ n) :
    get_var i (set_var n x s) = get_var i s := by simp [get_var,set_var,FLOOKUP,FUPDATE,h]

theorem moveEv (s : state α β γ) (r n : Nat) {x : word_loc α} (h : get_var n s = some x) :
    evaluate (move r n,s) = (none,set_var r x s) := by
  rw [evaluate]
  simp [stackSem.inst,h]

theorem addEv (s : state α β γ) (r n : Nat) {x y : word α}
    (a : get_var r s = some (Word x)) (b : get_var n s = some (Word y)) :
    evaluate (add_inst r n,s) = (none,set_var r (Word (x+y)) s) := by
  rw [evaluate]
  have e : word_exp s (.Op .Add [.Var r,.Var n]) = some (x+y) := by
    simp [word_exp,a,b,wordSem.word_op,word_add,n2w]
  simp only [stackSem.inst,assign,e]
  rfl

theorem subEv (s : state α β γ) (r n : Nat) {x y : word α}
    (a : get_var r s = some (Word x)) (b : get_var n s = some (Word y)) :
    evaluate (sub_inst r n,s) = (none,set_var r (Word (x-y)) s) := by
  rw [evaluate]
  have e : word_exp s (.Op .Sub [.Var r,.Var n]) = some (x-y) := by
    simp [word_exp,a,b,wordSem.word_op]
  simp only [stackSem.inst,assign,e]
  rfl

theorem loadEv (s : state α β γ) (r n : Nat) (i : Int) {x : word α} {v : word_loc α}
    (a : get_var n s = some (Word x)) (h : mem_load (x+i2w i) s = some v) :
    evaluate (.Inst (.Mem .Load r (.Addr n i)),s) = (none,set_var r v s) := by
  rw [evaluate]
  simp [stackSem.inst,addExp _ _ _ _ a,h]

theorem storeEv (s : state α β γ) (r n : Nat) (i : Int) {x : word α} {v : word_loc α}
    (a : get_var n s = some (Word x)) (b : get_var r s = some v) (h : s.mdomain (x+i2w i)) :
    evaluate (.Inst (.Mem .Store r (.Addr n i)),s) =
      (none,{s with memory := UPDATE (x+i2w i) v s.memory}) := by
  rw [evaluate]
  simp [stackSem.inst,addExp _ _ _ _ a,b,mem_store,h]

theorem loadZero (s : state α β γ) (r n : Nat) {x : word α} {v : word_loc α}
    (a : get_var n s = some (Word x)) (h : mem_load x s = some v) :
    evaluate (load_inst r n,s) = (none,set_var r v s) := by
  exact loadEv _ _ _ _ a (by simpa [M13PartM.i2w_zero] using h)

theorem storeZero (s : state α β γ) (r n : Nat) {x : word α} {v : word_loc α}
    (a : get_var n s = some (Word x)) (b : get_var r s = some v) (h : s.mdomain x) :
    evaluate (store_inst r n,s) = (none,{s with memory := UPDATE x v s.memory}) := by
  simpa [M13PartM.i2w_zero] using storeEv s r n 0 a b (by simpa [M13PartM.i2w_zero] using h)

theorem lslEv (s : state α β γ) (r : Nat) {x : word α} (a : get_var r s = some (Word x))
    (hw : arch_width_bits aw = dimindex α) :
    evaluate (left_shift_inst r (arch_shift aw),s) =
      (none,set_var r (Word (x <<< arch_shift aw)) s) := by
  have lt : arch_shift aw < dimindex α := by rw [← hw]; cases aw <;> decide
  have e : w2n (i2w (Int.ofNat (arch_shift aw)) : word α) = arch_shift aw := by
    rw [M13PartM.i2w_nat,w2n,n2w,BitVec.toNat_ofNat,← hw]; cases aw <;> decide
  have h : word_exp s (.Shift .Lsl (.Var r) (.Const (Int.ofNat (arch_shift aw)))) =
      some (x <<< arch_shift aw) := by
    simp only [word_exp,a,e]
    simp [wordSem.word_sh,Nat.not_le.mpr lt]
  rw [evaluate]
  simp only [stackSem.inst,assign,h]
  rfl

theorem lsrEv (s : state α β γ) (r : Nat) {x : word α} (a : get_var r s = some (Word x))
    (hw : arch_width_bits aw = dimindex α) :
    evaluate (right_shift_inst r (arch_shift aw),s) =
      (none,set_var r (Word (x >>> arch_shift aw)) s) := by
  have lt : arch_shift aw < dimindex α := by rw [← hw]; cases aw <;> decide
  have e : w2n (i2w (Int.ofNat (arch_shift aw)) : word α) = arch_shift aw := by
    rw [M13PartM.i2w_nat,w2n,n2w,BitVec.toNat_ofNat,← hw]; cases aw <;> decide
  have h : word_exp s (.Shift .Lsr (.Var r) (.Const (Int.ofNat (arch_shift aw)))) =
      some (x >>> arch_shift aw) := by
    simp only [word_exp,a,e]
    simp [wordSem.word_sh,Nat.not_le.mpr lt]
  rw [evaluate]
  simp only [stackSem.inst,assign,h]
  rfl

theorem memOfGraph {a : word α} {x : word_loc α}
    (h : fun2set (t.memory,t.mdomain) (a,x)) : mem_load a t = some x := by
  obtain ⟨e,d⟩ := (graphMem ..).mp h
  simp [mem_load,e,d]

end Aux.M20PartI
