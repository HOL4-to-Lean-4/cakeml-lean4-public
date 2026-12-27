import CakeML.Aux.M20PartI.Stack
import CakeML.Aux.M20PartI.Copy
import CakeML.Aux.M20PartI.Buffer
import CakeML.Aux.M20PartI.Install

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

set_option maxHeartbeats 1200000 in
theorem simple (D : Facts M) (p : prog) (h : holds M aw jump off k s t)
    (lf : leaf p) (b : reg_bound p k) :
    Sim (holds M aw jump off k) p (comp aw jump off k p) s t := by
  have L := links (α := α) (β := β) (γ := γ) (aw := aw) (jump := jump) (off := off) (k := k) D
  cases p with
  | StackLoad r n => exact simLoad D h r n (by simpa only [reg_bound] using b)
  | StackStore r n => exact simStore D h r n (by simpa only [reg_bound] using b)
  | StackLoadAny r i =>
    simp only [reg_bound] at b
    exact simLoadAny D h r i b.1 b.2
  | StackStoreAny r i =>
    simp only [reg_bound] at b
    exact simStoreAny D h r i b.1 b.2
  | StackGetSize r => exact simGetSize D h r (by simpa only [reg_bound] using b)
  | StackSetSize r => exact simSetSize D h r (by simpa only [reg_bound] using b)
  | Get r n => exact simGet D h r n (by simpa only [reg_bound] using b)
  | Set n r =>
    simp only [reg_bound] at b
    exact simSet D h r n b.1 b.2
  | OpCurrHeap op r n =>
    simp only [reg_bound] at b
    exact simOp D h op r n b.1 b.2
  | BitmapLoad r i =>
    simp only [reg_bound] at b
    exact simBitmap D h r i b.1 b.2
  | StoreConsts i j stub =>
    simp only [reg_bound] at b
    exact simCopy D h i j stub b.1 b.2.1 b.2.2
  | FFI idx p l q m r =>
    simp only [reg_bound] at b
    simp only [comp]
    exact simFFI D h idx p l q m r b.1 b.2.1 b.2.2.1 b.2.2.2.1
  | Install p l c d e r =>
    simp only [reg_bound] at b
    simp only [comp]
    exact simInstall D h p l c d e r b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
  | DataBufferWrite r i =>
    simp only [reg_bound] at b
    simp only [comp]
    exact simBuffer D h r i b.1 b.2
  | ShMemOp op r addr =>
    cases addr with
    | Addr n i =>
      simp only [reg_bound] at b
      simp only [comp]
      exact simShared D h op r n i b.1 b.2
  | StackAlloc n =>
    intro r u ev ne
    obtain ⟨c,v,hv,hp⟩ := D.evaluate_stack_alloc off aw jump k n r s u t ⟨ev,ne,h⟩
    simp only [comp]
    rw [Nat.add_comm] at hv
    refine ⟨c,v,hv,?_⟩
    split at hp
    · exact postOf D hp
    · rename_i ex
      cases r with
      | none => simp at ex
      | some a => cases a <;> first | exact hp | simp at ex
  | StackFree n =>
    intro r u ev ne
    obtain ⟨c,v,hv,hp⟩ := D.evaluate_stack_free jump off aw k n r s u t ⟨ev,ne,h⟩
    simp only [comp]
    rw [Nat.add_comm] at hv
    exact ⟨c,v,hv,postOf D hp⟩
  | Skip | Break _ | Continue _ =>
    intro r u ev ne
    rw [evaluate] at ev
    cases ev
    simp only [comp]
    exact ⟨0,t,by rw [evaluate]; rfl,h⟩
  | Alloc n =>
    intro r u ev ne
    rw [evaluate,if_pos h.2.2.2.2.2.1] at ev
    cases ev
    exact (ne rfl).elim
  | Inst i =>
    intro r u ev ne
    simp only [reg_bound] at b
    rw [evaluate] at ev
    split at ev
    · rename_i u' e
      cases ev
      obtain ⟨v,hv,post⟩ := D.state_rel_inst _ _ _ _ _ _ _ _ ⟨h,b,e⟩
      simp only [comp]
      refine ⟨0,v,?_,post⟩
      change evaluate (_,t) = _
      rw [evaluate,hv]
    · cases ev; exact (ne rfl).elim
  | Halt n | Raise n | Return n =>
    intro r u ev ne
    simp only [reg_bound] at b
    rw [evaluate] at ev
    split at ev
    · rename_i hx
      cases ev
      simp only [comp]
      have eq := (L.get h b).trans hx
      first
      | refine ⟨0,t,?_,h⟩
      | refine ⟨0,empty_env t,?_,L.ffi (s := s) (t := t) h⟩
      change evaluate (_,t) = _
      rw [evaluate,eq]
    · cases ev; exact (ne rfl).elim
  | LocValue r a c =>
    intro o u ev ne
    simp only [reg_bound] at b
    rw [evaluate] at ev
    split at ev
    · rename_i loc
      cases ev
      have loc' := D.code_rel_loc_check aw jump off k s.code t.code a c ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,loc⟩
      simp only [comp]
      refine ⟨0,set_var r (Loc a c) t,?_,L.setReg _ h b⟩
      change evaluate (_,t) = _
      rw [evaluate,if_pos loc']
    · cases ev; exact (ne rfl).elim
  | Tick =>
    intro r u ev ne
    rw [evaluate] at ev
    simp only [comp]
    split at ev
    · rename_i e
      cases ev
      refine ⟨0,empty_env t,?_,L.ffi (s := s) (t := t) h⟩
      change evaluate (_,t) = _
      rw [evaluate,if_pos ((L.clk h).trans e)]
    · rename_i e
      cases ev
      refine ⟨0,dec_clock t,?_,L.dec h⟩
      change evaluate (_,t) = _
      rw [evaluate,if_neg (show t.clock ≠ 0 by rwa [L.clk h])]
  | _ => exact False.elim lf

theorem simulation (D : Facts M) (p : prog) (h : holds M aw jump off k s t)
    (b : reg_bound p k) : Sim (holds M aw jump off k) p (comp aw jump off k p) s t :=
  whole (links D) (fun q _ _ lf rel bound => simple D q rel lf bound) p s t h b

end Aux.M20PartI
