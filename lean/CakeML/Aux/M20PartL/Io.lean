import CakeML.Aux.M20PartL.Shared

open Classical HOL
open backend_common (metadata)
open ffi (ffiname)
open labLang (Section_num line sec Label LabAsm Lab Jump)
open labProps (sec_labels_ok)
open labSem (loc_to_pc asm_fetch_aux is_Label upd_pc upd_reg inc_pc)
open misc (good_dimindex app_list append)
open sptree (domain lookup)
open stackLang (prog)
open stackProps (call_args)
open stackSem (result evaluate)
open stack_alloc (next_lab)
open stack_to_lab (flatten find_lab compile_jump prog_to_section)
open targetSem (machine_result)
open wordSem (word_loc Word Loc)
namespace Aux.M20PartL
variable {α β γ : Type} {I : Layout} {s u : stackSem.state α β γ}
    {t v w : labSem.state α β γ} {p q : prog} {n l pc : Nat} {cs bs : List Nat}
    {r : Option (result α)} {top : Prop} {ls : List line} {code : List sec}

open ffi (ffi_state FFI_final FFI_return call_FFI ExtCall)
open wordSem (mem_load_byte_aux write_bytearray)
open misc (shift_seq read_bytearray)
open targetSem (get_reg_value)

theorem safeReg (h : Rel I s t) {i x} (hx : stackSem.get_var i s = some x)
    (hi : t.link_reg ≠ i) (a b : Nat) :
    (inc_pc (upd_reg t.link_reg (Loc a b) t)).regs i = x := by
  simpa [inc_pc,upd_reg,UPDATE,hi] using h.1 _ _ hx

theorem saved (h : Rel I s t) {g : Nat → Option (word α)} (hg : ∀ i, s.ffi_save_regs i → g i = none)
    (a b : Nat) {i x} (hx : FLOOKUP (stackSem.restrict_regs s.regs s.ffi_save_regs) i = some x) :
    get_reg_value (g i) ((inc_pc (upd_reg t.link_reg (Loc a b) t)).regs i) Word = x := by
  simp only [stackSem.restrict_regs,FLOOKUP,DRESTRICT] at hx
  split at hx
  · rename_i hi
    rw [hg i hi]
    exact safeReg h hx (fun e => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (e.symm ▸ hi)) a b
  · contradiction

noncomputable def ioNext (t : labSem.state α β γ) (name : mlstring.mlstring) (pc : Nat)
    (f : ffi_state γ) (mem : word α → word_loc α) :=
  {t with
    regs := fun i => get_reg_value (t.io_regs 0 (.ExtCall name) i) (t.regs i) Word,
    fp_regs := t.io_fp_regs 0, mem := mem, pc := pc, ffi := f,
    io_regs := shift_seq 1 t.io_regs, io_fp_regs := shift_seq 1 t.io_fp_regs}

theorem ioRel (h : Rel I s t) (name : mlstring.mlstring) (pc a b : Nat)
    (f : ffi_state γ) (mem : word α → word_loc α) :
    Rel I {s with
        memory := mem, ffi := f, regs := stackSem.restrict_regs s.regs s.ffi_save_regs,
        fp_regs := FEMPTY}
      (ioNext (inc_pc (upd_reg t.link_reg (Loc a b) t)) name pc f mem) := by
  have hg := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr := @saved _ _ _ _ _ _ h (t.io_regs 0 (.ExtCall name)) (fun i hi => hg i _ _ hi) a b
  obtain ⟨_,_,_,d,e,g,_,k,i,j,l,m,o,p,q,r,x,y,z⟩ := h
  exact ⟨fun _ _ => hr,fun _ _ hx => (by cases hx),rfl,d,e,g,rfl,k,i,j,l,m,o,p,q,r,x,
    fun _ _ n => y _ _ (n+1),z⟩

theorem ioEval {name : mlstring.mlstring} {x y z w : word α} {xs ys : List word8} {a b : Nat}
    (hf : asm_fetch_aux t.pc t.code = some (.LabAsm (.CallFFI name) 0 [] 0))
    (hx : t.regs t.len_reg = Word x) (hy : t.regs t.ptr_reg = Word y)
    (hz : t.regs t.len2_reg = Word z) (hw : t.regs t.ptr2_reg = Word w)
    (hr : t.regs t.link_reg = Loc a b) (hp : loc_to_pc a b t.code = some pc)
    (hs : read_bytearray y (w2n x) (mem_load_byte_aux t.mem t.mem_domain t.be) = some xs)
    (hu : read_bytearray w (w2n z) (mem_load_byte_aux t.mem t.mem_domain t.be) = some ys)
    (k : Nat) :
    labSem.evaluate (more t (1+k)) =
      match call_FFI t.ffi (ExtCall name) xs ys with
      | FFI_final e => (.Halt (.FFI_outcome e),more t (1+k))
      | FFI_return f bytes =>
        labSem.evaluate (more (ioNext t name pc f (write_bytearray w bytes t.mem t.mem_domain t.be)) k) := by
  have hk : (more t (1+k)).clock ≠ 0 := by change t.clock+(1+k) ≠ 0; omega
  have hfetch : labSem.asm_fetch (more t (1+k)) = _ := hf
  rw [labSem.evaluate,if_neg hk,hfetch]
  simp only [more,hx,hy,hz,hw,hr,hp,hs,hu,show t.clock+(1+k)-1 = t.clock+k by omega]
  cases call_FFI t.ffi (ExtCall name) xs ys <;> rfl

theorem doIo (L : Rules I) (name : mlstring.mlstring) (p a q b lr : Nat) :
    Correct I (.FFI name p a q b lr) s := by
  intro r u top n l cs bs t he hn h ha hi ht
  simp only [Args,call_args] at ha
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ha
  simp only [lines,flatten,appSingle] at hi ⊢
  obtain ⟨hf,hc⟩ := fetch L hi (by simp [is_Label])
  obtain ⟨hg,hl⟩ := fetch L hc (by simp [is_Label])
  have hp := (label L hl).1
  let v := inc_pc (upd_reg t.link_reg (Loc n l) t)
  have hstep : Path t v := locStep hf hp
  apply pre hstep
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he <;> try (cases he; contradiction)
  rename_i x y z w hx hy hz hw
  split at he <;> try (cases he; contradiction)
  rename_i xs ys hs hu
  have hlink : v.regs v.link_reg = Loc n l := by simp [v,inc_pc,upd_reg,UPDATE]
  have heval := ioEval (t := v) hg (safeReg h hx h.2.2.2.2.2.2.2.2.2.2.2.2.1 n l) (safeReg h hy h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n l)
    (safeReg h hz h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n l) (safeReg h hw h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n l) hlink hp
      (xs := xs) (ys := ys)
      (by change read_bytearray _ _ (mem_load_byte_aux t.mem t.mem_domain t.be) = _
          rw [h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1]; exact hs)
      (by change read_bytearray _ _ (mem_load_byte_aux t.mem t.mem_domain t.be) = _
          rw [h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1]; exact hu)
  have heq : v.ffi = s.ffi := h.2.2.2.2.2.2.1
  split at he
  · rename_i e hfinal
    cases he
    apply now
    refine ⟨1+0,_,?_,show (more v (1+0)).ffi = s.ffi from heq⟩
    rw [heval,heq,hfinal]
  · rename_i f bytes hret
    cases he
    let m := write_bytearray w bytes t.mem t.mem_domain t.be
    have hm : m = write_bytearray w bytes s.memory s.mdomain (s.be = true) := by
      unfold m
      rw [h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1]
    refine ⟨ioNext v name (t.pc+1+1) f m,?_,?_,?_⟩
    · apply stepOne
      · exact frameRefl v
      intro j
      rw [heval,heq,hret]
      rfl
    · change t.pc+1+1 = _
      simp [width,LENGTH,FILTER,is_Label,Nat.add_assoc]
    · rw [←hm]
      exact ioRel h name _ n l f m

end Aux.M20PartL
