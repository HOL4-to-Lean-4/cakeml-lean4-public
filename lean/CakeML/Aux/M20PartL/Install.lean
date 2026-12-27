import CakeML.Aux.M20PartL.Extend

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

open wordSem (buffer mem_load_byte_aux code_buffer_install)
open misc (shift_seq)

theorem installStep {a b key} {md : metadata} {ps : Blocks}
    {cfg cfg' : β} {bytes : List word8} {cb : buffer α (Fin 8)}
    (hf : asm_fetch_aux t.pc t.code = some (.LabAsm .Install 0 [] 0))
    (hr : t.regs t.link_reg = Loc a b) (hp : loc_to_pc a b t.code = some pc)
    (hb : code_buffer_install (some (t.regs t.ptr_reg)) (some (t.regs t.len_reg))
      (some (t.regs t.ptr2_reg)) (mem_load_byte_aux t.mem t.mem_domain t.be) t.code_buffer =
        some (bytes,cb))
    (ho : t.compile_oracle 0 = (cfg,MAP prog_to_section ((key,p,md)::ps)))
    (hc : t.compile cfg (MAP prog_to_section ((key,p,md)::ps)) = some (bytes,cfg'))
    (hn : (shift_seq 1 t.compile_oracle 0).1 = cfg') :
    Path t (installed t ((key,p,md)::ps) cb key pc) := by
  apply stepOne
  · exact ⟨rfl,rfl,rfl,rfl,rfl,grow _ _⟩
  intro j
  have hk : (more t (1+j)).clock ≠ 0 := by change t.clock+(1+j) ≠ 0; omega
  have hfetch : labSem.asm_fetch (more t (1+j)) = _ := hf
  rw [labSem.evaluate,if_neg hk,hfetch]
  simp only [more,hr,hp,hb,ho,hc]
  simp only [MAP,List.map_cons,prog_to_section,hn,if_true,true_and,
    show t.clock+(1+j)-1 = t.clock+j by omega]
  rfl

theorem toBuffer {a b} {cb : buffer α (Fin 8)} {bytes : List word8} (h : Rel I s t)
    (hb : code_buffer_install (stackSem.get_var t.ptr_reg s) (stackSem.get_var t.len_reg s)
      (stackSem.get_var t.ptr2_reg s) (mem_load_byte_aux s.memory s.mdomain (s.be = true)) s.code_buffer =
        some (bytes,cb)) :
    let v := inc_pc (upd_reg t.link_reg (Loc a b) t)
    code_buffer_install (some (v.regs v.ptr_reg)) (some (v.regs v.len_reg))
      (some (v.regs v.ptr2_reg)) (mem_load_byte_aux v.mem v.mem_domain v.be) v.code_buffer = some (bytes,cb) := by
  cases hx : stackSem.get_var t.ptr_reg s with
  | none => simp [hx,code_buffer_install] at hb
  | some x =>
    cases hy : stackSem.get_var t.len_reg s with
    | none => simp [hy,code_buffer_install] at hb
    | some y =>
      cases hz : stackSem.get_var t.ptr2_reg s with
      | none => simp [hz,code_buffer_install] at hb
      | some z =>
        change code_buffer_install _ _ _ (mem_load_byte_aux t.mem t.mem_domain t.be) t.code_buffer = _
        rw [h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1,←h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [hx,hy,hz] at hb
        rw [←safeReg h hx h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b,←safeReg h hy h.2.2.2.2.2.2.2.2.2.2.2.2.1 a b,
          ←safeReg h hz h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b] at hb
        exact hb

theorem doInstall (L : Rules I) (E : Extend I) (p r q d e lr : Nat) :
    Correct I (.Install p r q d e lr) s := by
  intro res u top n l cs bs t he hn h ha hi ht
  simp only [Args,call_args] at ha
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
  simp only [lines,flatten,appSingle] at hi ⊢
  obtain ⟨hf,hc⟩ := fetch L hi (by simp [is_Label])
  obtain ⟨hg,hl⟩ := fetch L hc (by simp [is_Label])
  have hp := (label L hl).1
  let v := inc_pc (upd_reg t.link_reg (Loc n l) t)
  have hstep : Path t v := locStep hf hp
  apply pre hstep
  rw [stackSem.evaluate_def] at he
  have hz : ¬s.use_stack = true := by simp [(flags h).1]
  obtain ⟨cfg,ps,bm,ho⟩ : ∃ cfg ps bm, s.compile_oracle 0 = (cfg,ps,bm) := ⟨_,_,_,rfl⟩
  simp only [ho,if_neg hz] at he
  split at he <;> try (cases he; contradiction)
  rename_i bytes cb hb
  split at he <;> try (cases he; contradiction)
  split at he <;> try (cases he; contradiction)
  rename_i bytes' cfg' key f md rest hc
  split at he <;> try (cases he; contradiction)
  rename_i hcond
  obtain ⟨rfl,_,hc'⟩ := hcond
  cases he
  have htco : v.compile_oracle = fun j =>
      ((s.compile_oracle j).1,MAP prog_to_section (s.compile_oracle j).2.1) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht0 : v.compile_oracle 0 = (cfg,MAP prog_to_section ((key,f,md)::rest)) := by
    simp only [htco,ho]
  have ht1 : (shift_seq 1 v.compile_oracle 0).1 = cfg' := by rw [htco]; exact hc'
  rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hc
  have hlink : v.regs v.link_reg = Loc n l := by simp [v,inc_pc,upd_reg,UPDATE]
  refine ⟨_,installStep (t := v) hg hlink hp (toBuffer (a := n) (b := l) h hb) ht0 hc ht1,?_,?_⟩
  · change t.pc+1+1 = _
    simp [width,LENGTH,FILTER,is_Label,Nat.add_assoc]
  · have hm (ps : Blocks) : ps.map (fun x => (x.1,x.2.1,x.2.2)) = ps := List.map_id ps
    rw [hm]
    exact installRel L E h ho cb key (t.pc+1+1) n l

end Aux.M20PartL
