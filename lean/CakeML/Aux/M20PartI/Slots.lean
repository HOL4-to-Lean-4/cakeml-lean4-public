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

theorem storeLoad (D : Facts M) (h : holds M aw jump off k s t)
    {name : store_name} (hn : name ≠ CurrHeap) {x : word_loc α} (hx : FLOOKUP s.store name = some x)
    (r : Nat) :
    evaluate (.Inst (.Mem .Load r (.Addr (k+1) (store_offset aw name))),t) =
      (none,set_var r x t) := by
  obtain ⟨b,hw,gb,_,_,_,hp⟩ := D.state_rel_get_var_k _ _ _ _ _ _ h
  exact loadEv _ _ _ _ gb (D.mem_load_lemma aw name s x b t ⟨hw,D.name_cases name hn,hx,hp⟩)

theorem simGet (D : Facts M) (h : holds M aw jump off k s t) (r : Nat) (name : store_name)
    (hr : r < k) :
    Sim (holds M aw jump off k) (.Get r name) (comp aw jump off k (.Get r name)) s t := by
  intro o u ev ne
  rw [evaluate,if_neg (not_not_intro h.2.1)] at ev
  split at ev
  · rename_i x hx
    cases ev
    refine ⟨0,set_var r x t,?_,(links D).setReg x h hr⟩
    by_cases hn : name = CurrHeap
    · subst name
      simp only [comp]
      exact moveEv t r (k+2) (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx)
    have eq : comp aw jump off k (.Get r name) =
        .Inst (.Mem .Load r (.Addr (k+1) (store_offset aw name))) := by
      cases name <;> first | exact (hn rfl).elim | simp only [comp]
    rw [eq]
    exact storeLoad D h hn hx r
  · cases ev; exact (ne rfl).elim

theorem simSet (D : Facts M) (h : holds M aw jump off k s t) (r : Nat) (name : store_name)
    (hr : r < k) (hbm : name ≠ BitmapBase) :
    Sim (holds M aw jump off k) (.Set name r) (comp aw jump off k (.Set name r)) s t := by
  intro o u ev ne
  rw [evaluate,if_neg (not_not_intro h.2.1)] at ev
  split at ev
  · rename_i x hx
    cases ev
    have gx := ((links D).get h hr).trans hx
    have bm : FLOOKUP (set_store name x s).store BitmapBase = FLOOKUP s.store BitmapBase := by
      simp [FLOOKUP,set_store,FUPDATE,Ne.symm hbm]
    have ptr : bp M (set_store name x s) = bp M s := by unfold bp; rw [bm]
    obtain ⟨b,hw,gb,lo,bd,gk,hp⟩ := D.state_rel_get_var_k _ _ _ _ _ _ h
    have base : FLOOKUP t.regs (k+1) = some (Word b) := gb
    obtain ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,regs,code,err,cur,saved,bitmap,space,pos,layout⟩ := h
    by_cases hn : name = CurrHeap
    · subst name
      simp only [comp]
      let v := set_var (k+2) x t
      refine ⟨0,v,moveEv _ _ _ gx,?_⟩
      have gb' : FLOOKUP v.regs (k+1) = some (Word b) :=
        (setThere t x (by omega : k+1 ≠ k+2)).trans base
      have gc' : FLOOKUP v.regs (k+2) = FLOOKUP (set_store CurrHeap x s).store CurrHeap := by
        simp [FLOOKUP,set_store,v,set_var,FUPDATE]
      refine show holds M aw jump off k (set_store CurrHeap x s) v from
        ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,
        fun i hi => (setThere t x (by omega : i ≠ k+2)).trans (regs i hi),code,err,gc',saved,
        by rw [bm]; exact bitmap,space,by rw [ptr]; exact pos,?_⟩
      rw [gb']
      refine show baseOk M k (set_store CurrHeap x s) v b from
        ⟨lo,bd,(setThere t x (by omega : k ≠ k+2)).trans gk,?_⟩
      unfold heap
      rw [ptr]
      simp only [set_store,D.word_store_CurrHeap,items,atIndex,MAP,List.map_append,
        List.length_append,Nat.add_comm s.bitmaps.length]
      exact hp
    · have eq : comp aw jump off k (.Set name r) =
          .Inst (.Mem .Store r (.Addr (k+1) (store_offset aw name))) := by
        cases name <;> first | exact (hn rfl).elim | simp only [comp]
      have mem := D.name_cases name hn
      have hit := D.mem_load_lemma2 aw name s b t ⟨hw,mem,hp⟩
      have upd := D.store_write_lemma aw name s b t.memory t.mdomain x ⟨hw,mem,hp⟩
      let v := {t with memory := UPDATE (b+i2w (store_offset aw name)) x t.memory}
      rw [eq]
      refine ⟨0,v,storeEv t _ _ _ gb gx hit,?_⟩
      have gc' : FLOOKUP v.regs (k+2) = FLOOKUP (set_store name x s).store CurrHeap := by
        simpa [FLOOKUP,set_store,v,FUPDATE,Ne.symm hn] using cur
      refine show holds M aw jump off k (set_store name x s) v from
        ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,
        regs,code,err,gc',saved,by rw [bm]; exact bitmap,space,by rw [ptr]; exact pos,?_⟩
      rw [show FLOOKUP v.regs (k+1) = _ from base]
      refine show baseOk M k (set_store name x s) v b from ⟨lo,bd,gk,?_⟩
      unfold heap
      rw [ptr]
      simp only [set_store,items,atIndex,MAP,List.map_append,List.length_append,Nat.add_comm s.bitmaps.length]
      exact upd
  · cases ev; exact (ne rfl).elim

theorem simOp (D : Facts M) (h : holds M aw jump off k s t) (op : asm.binop) (r n : Nat)
    (hr : r < k) (hn : n < k) :
    Sim (holds M aw jump off k) (.OpCurrHeap op r n) (comp aw jump off k (.OpCurrHeap op r n)) s t := by
  intro o u ev ne
  rw [evaluate,if_neg (not_not_intro h.2.1)] at ev
  split at ev
  · rename_i x hx
    cases ev
    have e : word_exp t (.Op op [.Var n,.Var (k+2)]) = some x := by
      have c : get_var (k+2) t = FLOOKUP s.store CurrHeap := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [word_exp,List.map_cons,List.map_nil,(links D).get h hn,c] at hx ⊢
      exact hx
    refine ⟨0,set_var r (Word x) t,?_,(links D).setReg _ h hr⟩
    change evaluate (_,t) = _
    simp only [comp]
    rw [evaluate]
    cases op <;> simp only [stackSem.inst,if_neg (show n ≠ k+2 by omega),assign,e] <;> rfl
  · cases ev; exact (ne rfl).elim

theorem bitmapAddr (D : Facts M) (h : holds M aw jump off k s t) (x : word α) :
    (M.ptr (FLOOKUP s.store BitmapBase) + x) <<< arch_shift aw = atIndex (bp M s) (w2n x) := by
  have gd := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [(D.arch_size aw).2,hw]
  unfold bp
  rw [D.lsl_word_shift _ gd]
  change word_lsl _ _ = _
  rw [D.lsl_word_shift _ gd]
  simp only [word_mul,word_add,atIndex,n2w,w2n,BitVec.add_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [BitVec.mul_comm x]

theorem simBitmap (D : Facts M) (h : holds M aw jump off k s t) (r i : Nat) (hr : r < k) (hi : i < k) :
    Sim (holds M aw jump off k) (.BitmapLoad r i) (comp aw jump off k (.BitmapLoad r i)) s t := by
  intro o u ev ne
  rw [evaluate] at ev
  split at ev
  · cases ev; exact (ne rfl).elim
  · rename_i ok
    have ri : i ≠ r := fun eq => ok (Or.inr eq.symm)
    split at ev
    · rename_i x hx
      split at ev
      · cases ev; exact (ne rfl).elim
      · rename_i lt
        cases ev
        have little := Nat.lt_of_not_ge lt
        have gx := ((links D).get h hi).trans hx
        have start := storeLoad D h (show BitmapBase ≠ CurrHeap by intro e; cases e)
          (D.bitmap _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) r
        obtain ⟨b,_,_,_,_,mem⟩ := layoutOf h
        unfold heap at mem
        rw [starAssoc,starAssoc,rotate] at mem
        have hit := listRead (i := w2n x) mem (by simp [MAP,items]; omega)
        have el : EL (w2n x) (MAP Word (items s)) = Word (EL (w2n x) s.bitmaps) := by
          have a := M13PartM.EL_get (List.getElem?_eq_getElem little)
          rw [a]
          apply M13PartM.EL_get
          simp only [MAP,items,List.getElem?_map,List.getElem?_append_left little,List.getElem?_eq_getElem little]
          rfl
        rw [el] at hit
        let p := M.ptr (FLOOKUP s.store BitmapBase)
        let y := Word (EL (w2n x) s.bitmaps)
        let z := set_var r (Word p) t
        have ad := addEv z r i (setHere ..) ((setThere _ _ ri).trans gx)
        have sh := lslEv (set_var r (Word (p+x)) z) r (setHere ..) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [show (p+x) <<< arch_shift aw = _ from bitmapAddr D h x] at sh
        let w := set_var r (Word (atIndex (bp M s) (w2n x))) (set_var r (Word (p+x)) z)
        have ld := loadZero w r r (setHere ..) (v := y) (memOfGraph (t := t) hit)
        have eql : set_var r y w = set_var r y t := by simp only [w,z,setTwice]
        rw [eql] at ld
        refine ⟨0,set_var r y t,?_,(links D).setReg y h hr⟩
        simp only [comp,list_Seq]
        exact (seqStep _ _ _ _ start rfl).trans ((seqStep _ _ _ _ ad rfl).trans
          ((seqStep _ _ _ _ sh rfl).trans ld))
    · cases ev; exact (ne rfl).elim
end Aux.M20PartI
