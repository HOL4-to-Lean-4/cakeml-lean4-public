import CakeML.Aux.M20PartL.Call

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

open ffi (ffi_state FFI_final FFI_return call_FFI)

noncomputable def shiftIO (v : labSem.state α β γ) :=
  {v with io_regs := misc.shift_seq 1 v.io_regs, io_fp_regs := misc.shift_seq 1 v.io_fp_regs}

theorem shiftRel (h : Rel I s t) (f : ffi_state γ) :
    Rel I {(stackSem.dec_clock s) with ffi := f}
      (shiftIO (inc_pc (labSem.dec_clock {t with ffi := f}))) := by
  obtain ⟨a,b,c,d,e,g,_,k,i,j,l,m,o,p,q,r,x,y,z⟩ := h
  exact ⟨a,b,c,d,e,g,rfl,congrArg (· - 1) k,i,j,l,m,o,p,q,r,x,
    fun _ _ n => y _ _ (n+1),z⟩

theorem shFinal {a : asm.addr} {op : asm.memop} {i : Nat} {e : ffi.final_event}
    (h : Rel I s t) (hz : t.clock ≠ 0)
    (hf : asm_fetch_aux t.pc t.code = some (.Asm (.ShareMem op i a) [] 0))
    (ho : labSem.share_mem_op op i a t = some (FFI_final e,t)) :
    Run I t n cs bs pc (some (.FinalFFI e)) (stackSem.dec_clock s) := by
  apply now
  refine ⟨0,t,?_,h.2.2.2.2.2.2.1⟩
  have he : more t 0 = t := by simp [more]
  rw [he,labSem.evaluate,if_neg hz,labSem.asm_fetch,hf]
  simp only
  split <;> rename_i hh <;> rw [ho] at hh <;> cases hh <;> rfl

theorem shReturn {a : asm.addr} {op : asm.memop} {i : Nat} {f : ffi_state γ} {bytes}
    (hz : t.clock ≠ 0)
    (hf : asm_fetch_aux t.pc t.code = some (.Asm (.ShareMem op i a) [] 0))
    (ho : labSem.share_mem_op op i a t = some (FFI_return f bytes,v))
    (ha : Frame t v) (hp : v.pc = t.pc+1)
    (hr : Rel I u (shiftIO v)) :
    Run I t n cs bs (t.pc+1) none u := by
  refine ⟨shiftIO v,⟨ha,0,fun j => ?_⟩,hp,hr⟩
  have he := (labProps.share_mem_op_add_clock_same t op i a j f bytes v default t).2.1 ⟨hz,ho⟩
  rw [Nat.add_comm j t.clock,Nat.add_comm j v.clock] at he
  have hk : (more t j).clock ≠ 0 := by change t.clock+j ≠ 0; omega
  have hx : labSem.asm_fetch (more t j) = _ := hf
  rw [Nat.zero_add,labSem.evaluate,if_neg hk,hx]
  simp only
  change labSem.share_mem_op op i a (more t j) = _ at he
  split <;> rename_i hh <;> rw [he] at hh <;> cases hh <;> rfl

theorem headByte (w : word α) (hw : good_dimindex α) :
    TAKE 1 (word_to_bytes w False) = [get_byte 0 w False] := by
  unfold word_to_bytes
  rcases hw with h|h
  · rw [show dimindex α / 8 = 4 by omega]; rfl
  · rw [show dimindex α / 8 = 8 by omega]; rfl

theorem addrOk {a : Nat} {k : Int} {w : word α} (h : Rel I s t)
    (he : stackSem.word_exp s (.Op .Add [.Var a,.Const k]) = some w) :
    labSem.addr (.Addr a k) t = some w := by
  obtain ⟨x,y,hx,hy,ho⟩ := opArgs he
  rw [stackSem.word_exp] at hx
  split at hx
  · rename_i x' hx'
    cases hx
    rw [labSem.addr,h.1 _ _ hx']
    simp [stackSem.word_exp] at hy
    subst y
    simpa [wordSem.word_op] using ho
  · contradiction

set_option maxHeartbeats 1200000 in
theorem doShared (L : Rules I) (op : asm.memop) (i a : Nat) (k : Int) :
    Correct I (.ShMemOp op i (.Addr a k)) s := by
  intro r u top n l cs bs t he hn h ha hi ht
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he <;> try (cases he; contradiction)
  rename_i x hx
  split at he
  · cases he
    exact zeroRun h (by assumption) rfl
  rename_i hz
  have hz' : t.clock ≠ 0 := by rw [cl h]; exact hz
  have hw := addrOk h hx
  simp only [lines,flatten,appSingle] at hi ⊢
  have hf := (fetch L hi (by simp [is_Label])).1
  rw [show width [labLang.Asm (labLang.ShareMem op i (.Addr a k)) [] 0] = 1 by
    simp [width,LENGTH,FILTER,is_Label]]
  have hdom : t.shared_mem_domain = s.sh_mdomain := h.2.2.2.2.1
  have halign : s.sh_mdomain x → w2n x % (dimindex α / 8) = 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x
  have hbyte (w : word α) := headByte w h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases op <;> rw [stackSem.sh_mem_op] at he
  case Store | Store8 | Store16 | Store32 =>
    first | unfold stackSem.sh_mem_store at he | unfold stackSem.sh_mem_store_byte at he |
      unfold stackSem.sh_mem_store16 at he | unfold stackSem.sh_mem_store32 at he
    split at he <;> try (cases he; contradiction)
    rename_i w hv
    have hreg : t.regs i = Word w := h.1 i _ hv
    split at he <;> try (cases he; contradiction)
    rename_i hm
    change s.sh_mdomain _ at hm
    split at he
    · rename_i e ho
      cases he
      apply shFinal h hz' hf
      change call_FFI s.ffi _ _ _ = FFI_final e at ho
      simp only [labSem.share_mem_op,labSem.share_mem_store,hreg,hw,IN,
        hbyte,↓reduceIte]
      rw [if_pos (by rw [hdom]; first | exact hm | exact ⟨halign hm,hm⟩),ff h]
      split <;> rename_i hh <;> have eq := hh.symm.trans ho <;> cases eq <;> rfl
    · rename_i f bytes ho
      cases he
      apply shReturn (v := inc_pc (labSem.dec_clock {t with ffi := f})) (f := f) (bytes := bytes)
        hz' hf _ (frameRefl t) rfl (shiftRel h f)
      change call_FFI s.ffi _ _ _ = FFI_return f bytes at ho
      simp only [labSem.share_mem_op,labSem.share_mem_store,hreg,hw,IN,
        hbyte,↓reduceIte]
      rw [if_pos (by rw [hdom]; first | exact hm | exact ⟨halign hm,hm⟩),ff h]
      split <;> rename_i hh <;> have eq := hh.symm.trans ho <;> cases eq <;> rfl
  all_goals
    first | unfold stackSem.sh_mem_load at he | unfold stackSem.sh_mem_load_byte at he |
      unfold stackSem.sh_mem_load16 at he | unfold stackSem.sh_mem_load32 at he
    split at he <;> try (cases he; contradiction)
    rename_i hm
    change s.sh_mdomain _ at hm
    split at he
    · rename_i e ho
      cases he
      apply shFinal h hz' hf
      change call_FFI s.ffi _ _ _ = FFI_final e at ho
      simp only [labSem.share_mem_op,labSem.share_mem_load,hw,IN,
        ↓reduceIte]
      rw [if_pos (by rw [hdom]; first | exact hm | exact ⟨halign hm,hm⟩),ff h]
      split <;> rename_i hh <;> have eq := hh.symm.trans ho <;> cases eq <;> rfl
    · rename_i f bytes ho
      cases he
      let y : word_loc α := Word (word_of_bytes False 0 bytes)
      apply shReturn (v := upd_reg i y (inc_pc (labSem.dec_clock {t with ffi := f})))
        (f := f) (bytes := bytes) hz' hf _ (frameRefl t) rfl (writeRel (shiftRel h f) i y)
      change call_FFI s.ffi _ _ _ = FFI_return f bytes at ho
      simp only [labSem.share_mem_op,labSem.share_mem_load,hw,IN,
        ↓reduceIte]
      rw [if_pos (by rw [hdom]; first | exact hm | exact ⟨halign hm,hm⟩),ff h]
      split <;> rename_i hh <;> have eq := hh.symm.trans ho <;> cases eq <;> rfl

end Aux.M20PartL
