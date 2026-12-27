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

omit [Nonempty α] in
theorem reserve {δ : Type} (a : word α) (n : Nat) (hn : 0 < n)
    (p : set (set (word α × δ))) (m : word α → δ) (d : set (word α))
    (x : δ) (h : STAR (word_list_exists a n) p (fun2set (m,d))) :
    d a ∧ STAR (STAR (word_list a [x]) (word_list_exists (a+bytes_in_word) (n-1))) p
      (fun2set (UPDATE a x m,d)) := by
  obtain ⟨u,v,e,⟨ys,y,z,⟨ey,_⟩,hy,hz,len⟩,hv⟩ := h
  have ez : UNION y z = y := by rw [hz]; funext w; simp [UNION,EMPTY]
  have eu : y = u := ez.symm.trans ey
  rw [← eu] at e
  cases ys with
  | nil => simp [LENGTH] at len; omega
  | cons w ws =>
    have a1 : STAR (word_list a (w::ws)) p (fun2set (m,d)) := ⟨y,v,e,hy,hv⟩
    rw [word_list,starAssoc] at a1
    obtain ⟨hd,hh⟩ := writeCell x a1
    rw [← starAssoc] at hh
    rw [word_list,word_list,starEmp]
    obtain ⟨u,v,sp,⟨q,l,sl,hq,hl⟩,hv⟩ := hh
    refine ⟨hd,u,v,sp,⟨q,l,sl,hq,⟨ws,l,EMPTY,⟨?_,?_⟩,hl,rfl,?_⟩⟩,hv⟩
    · funext z; simp [UNION,EMPTY]
    · unfold DISJOINT; funext z; simp [INTER,EMPTY]
    · simp [LENGTH] at len ⊢; omega

omit [Nonempty α] in
theorem extendHeap {δ : Type} (a : word α) (xs : List δ) (n : Nat) (hn : 0 < n)
    (p q : set (set (word α × δ))) (m : word α → δ) (d : set (word α)) (x : δ)
    (h : STAR (STAR (STAR p (word_list a xs))
      (word_list_exists (atIndex a xs.length) n)) q (fun2set (m,d))) :
    d (atIndex a xs.length) ∧
    STAR (STAR (STAR p (word_list a (xs++[x])))
      (word_list_exists (atIndex a (xs++[x]).length) (n-1))) q
      (fun2set (UPDATE (atIndex a xs.length) x m,d)) := by
  rw [rotate] at h
  obtain ⟨hd,h'⟩ := reserve _ _ hn _ _ _ x h
  refine ⟨hd,?_⟩
  rw [wlAppend, List.length_append, List.length_singleton,atSucc,
      show word_add a (word_mul (n2w xs.length) bytes_in_word) = atIndex a xs.length by
        unfold atIndex word_mul; rw [BitVec.mul_comm],
      ← starAssoc, starAssoc (STAR p _),rotate]
  exact h'

theorem simBuffer (D : Facts M) (h : holds M aw jump off k s t) (r i : Nat) (hr : r < k) (hi : i < k) :
    Sim (holds M aw jump off k) (.DataBufferWrite r i) (store_inst i r) s t := by
  intro o u ev ne
  rw [evaluate,if_neg (not_not_intro h.1)] at ev
  split at ev
  · rename_i x y hx hy
    split at ev
    · rename_i db e
      cases ev
      unfold wordSem.buffer_write at e
      split at e
      · rename_i ok
        cases e
        have gx := ((links D).get h hr).trans hx
        have gy := ((links D).get h hi).trans hy
        obtain ⟨b,gb,lo,bd,gk,hp⟩ := layoutOf h
        obtain ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,regs,code,err,cur,saved,bitmap,space,pos,layout⟩ := h
        have addr : atIndex (bp M s) (MAP Word (items s)).length = x := by
          simp only [MAP,items,List.length_map,List.length_append,atAdd,← pos]
          exact ok.1
        unfold heap at hp
        rw [starAssoc] at hp
        have hm : (items s).length = (MAP Word (items s)).length := by simp [MAP]
        rw [hm] at hp
        obtain ⟨hit,upd⟩ := extendHeap _ _ _ ok.2 _ _ _ _ (Word y) hp
        rw [addr] at hit
        rw [addr,← starAssoc] at upd
        refine ⟨0,_,storeZero t i r gx gy hit,?_⟩
        simp only [Post,holds]
        refine ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,
          regs,code,err,cur,saved,bitmap,space,pos,?_⟩
        rw [gb]
        refine ⟨lo,bd,gk,?_⟩
        simp only [heap,bp,items,MAP,List.map_append,List.map_cons,List.map_nil,List.length_map,
          List.length_append,List.length_cons,List.length_nil,List.append_assoc] at upd ⊢
        exact upd
      · cases e
    · cases ev; exact (ne rfl).elim
  · cases ev; exact (ne rfl).elim

end Aux.M20PartI
