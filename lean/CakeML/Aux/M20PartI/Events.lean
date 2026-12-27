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

def cutRegs (s : state α β γ) :=
  {s with regs := restrict_regs s.regs s.ffi_save_regs,fp_regs := FEMPTY}

theorem holdsCut (h : holds M aw jump off k s t) :
    holds M aw jump off k (cutRegs s) (cutRegs t) := by
  obtain ⟨b,gb,lo,bd,gk,hp⟩ := layoutOf h
  obtain ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,regs,code,err,cur,saved,bitmap,space,pos,layout⟩ := h
  have keep (n : Nat) (hn : n = k ∨ n = k+1 ∨ n = k+2) :
      FLOOKUP (cutRegs t).regs n = FLOOKUP t.regs n := by
    have h : t.ffi_save_regs n := saved _ (by simp [INSERT,EMPTY,hn])
    simp [cutRegs,restrict_regs,DRESTRICT,FLOOKUP,h]
  refine ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,rfl,cb,sh,compile,oracle,goodCode,gd,width,
    ?_,code,err,(keep _ (by omega)).trans cur,saved,bitmap,space,pos,?_⟩
  · intro n hn
    have e := regs n hn
    unfold FLOOKUP at e
    simp [cutRegs,restrict_regs,FLOOKUP,DRESTRICT,e,save]
  · rw [keep _ (by omega),gb]
    exact ⟨lo,bd,(keep _ (by omega)).trans gk,hp⟩

theorem holdsWrite (D : Facts M) (h : holds M aw jump off k s t)
    (a : word α) (bs xs : List (word (Fin 8)))
    (hr : read_bytearray a bs.length (mem_load_byte_aux s.memory s.mdomain (s.be = true)) = some xs) :
    holds M aw jump off k
      {s with memory := write_bytearray a bs s.memory s.mdomain (s.be = true)}
      {t with memory := write_bytearray a bs t.memory t.mdomain (t.be = true)} := by
  obtain ⟨b,gb,lo,bd,gk,hp⟩ := layoutOf h
  obtain ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,regs,code,err,cur,saved,bitmap,space,pos,layout⟩ := h
  refine ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,
    regs,code,err,cur,saved,bitmap,space,pos,?_⟩
  dsimp only
  rw [gb]
  refine ⟨lo,bd,gk,?_⟩
  simp only [heap,starAssoc,be] at hp ⊢
  exact D.write_bytearray_lemma _ _ _ _ _ _ _ _ _ ⟨hp,hr⟩

theorem simFFI (D : Facts M) (h : holds M aw jump off k s t)
    (index : mlstring.mlstring) (p l q m r : Nat) (a : p < k) (b : l < k) (c : q < k) (d : m < k) :
    Sim (holds M aw jump off k) (.FFI index p l q m r) (.FFI index p l q m r) s t := by
  intro o u ev ne
  have L := links (α := α) (β := β) (γ := γ) (aw := aw) (jump := jump) (off := off) (k := k) D
  rw [evaluate] at ev
  split at ev
  · rename_i w x y z hl hp hm hq
    split at ev
    · rename_i conf bs hc hb
      have ct := D.read_bytearray_IMP_read_bytearray _ _ _ _ _ _ _ _ _ ⟨h,hc⟩
      have bt := D.read_bytearray_IMP_read_bytearray _ _ _ _ _ _ _ _ _ ⟨h,hb⟩
      split at ev
      · rename_i e he
        cases ev
        refine ⟨0,t,?_,L.ffi h⟩
        change evaluate (_,t) = _
        rw [evaluate]
        simp only [L.get h b,L.get h a,L.get h d,L.get h c,hl,hp,hm,hq,ct,bt,L.ffi h,he]
      · rename_i f ys he
        cases ev
        have hl' := (D.call_FFI_LENGTH _ _ _ _ _ _ he).trans (misc.read_bytearray_LENGTH _ _ _ _ hb)
        have write := holdsWrite D h z ys bs (by rw [show ys.length = _ from hl']; exact hb)
        have post := holdsFfi (holdsCut write) f
        refine ⟨0,_,?_,post⟩
        change evaluate (_,t) = _
        rw [evaluate]
        simp only [L.get h b,L.get h a,L.get h d,L.get h c,hl,hp,hm,hq,ct,bt,L.ffi h,he]
        <;> rfl
    · cases ev; exact (ne rfl).elim
  · cases ev; exact (ne rfl).elim

def sameStep (R : Rel α β γ) (x y : Option (result α) × state α β γ) : Prop :=
  x.1 = y.1 ∧ R x.2 y.2

theorem shared (D : Facts M) (h : holds M aw jump off k s t) (op : asm.memop) (r : Nat)
    (a : word α) (hr : r < k) :
    sameStep (holds M aw jump off k) (sh_mem_op op r a s) (sh_mem_op op r a t) := by
  have sh := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sh' (x : word α) : t.sh_mdomain x = s.sh_mdomain x := congrFun sh x
  have new (f : ffi_state γ) (x : word_loc α) := holdsFfi ((links D).setReg x h hr) f
  have old (f : ffi_state γ) := holdsFfi h f
  cases op <;>
    simp only [sh_mem_op,sh_mem_load,sh_mem_load_byte,sh_mem_load16,sh_mem_load32,sh_mem_store,
      sh_mem_store_byte,sh_mem_store16,sh_mem_store32,sh',(links D).get h hr,(links D).ffi h] <;>
    repeat' first | exact ⟨rfl,h⟩ | split
  all_goals
    rename_i f bs _
    first | exact ⟨rfl,old f⟩ | exact ⟨rfl,new f (Word (word_of_bytes False 0 bs))⟩

theorem postOf (D : Facts M) {o : Option (result α)} (h : holds M aw jump off k s t) :
    Post (holds M aw jump off k) o s t := by
  cases o with
  | none => exact h
  | some r => cases r <;> first | exact h | exact (links D).ffi h

theorem simShared (D : Facts M) (h : holds M aw jump off k s t)
    (op : asm.memop) (r n : Nat) (i : Int) (hr : r < k) (hn : n < k) :
    Sim (holds M aw jump off k) (.ShMemOp op r (.Addr n i)) (.ShMemOp op r (.Addr n i)) s t := by
  intro o u ev ne
  have e : word_exp t (.Op .Add [.Var n,.Const i]) = word_exp s (.Op .Add [.Var n,.Const i]) := by
    simp only [word_exp,List.map_cons,List.map_nil,(links D).get h hn]
  rw [evaluate] at ev
  split at ev
  · rename_i a ha
    split at ev
    · rename_i z
      cases ev
      refine ⟨0,empty_env t,?_,(links D).ffi (s := s) (t := t) h⟩
      change evaluate (_,t) = _
      rw [evaluate]
      simp only [e,ha,if_pos (((links D).clk h).trans z)]
    · rename_i z
      have both := shared D ((links D).dec h) op r a hr
      rw [ev] at both
      refine ⟨0,(sh_mem_op op r a (dec_clock t)).2,?_,postOf D both.2⟩
      change evaluate (_,t) = _
      rw [evaluate]
      simp only [e,ha,if_neg (show t.clock ≠ 0 by rwa [(links D).clk h])]
      exact Prod.ext both.1.symm rfl
  · cases ev; exact (ne rfl).elim
end Aux.M20PartI
