import CakeML.Aux.M20PartI.Events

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

abbrev Entry := Nat × prog × metadata

def entries (xs : List Entry) := sptree.fromAList (xs.map (fun (n,p,md) => (n,(p,md))))

def admissible (k : Nat) (xs : List Entry) :=
  ∀ i p md, MEM (i,p,md) xs → reg_bound p k ∧ stack_num_stubs ≤ i+1

theorem entriesSpec (aw : arch_width) (jump : Prop) (off : Int × Int) (xs : List Entry)
    (ok : admissible k xs) (n : Nat) :
    lookup n (entries (MAP (prog_comp aw jump off k) xs)) =
      (lookup n (entries xs)).map (fun x => (comp aw jump off k x.1,x.2)) ∧
    ∀ p md, lookup n (entries xs) = some (p,md) → reg_bound p k ∧ 2 < n := by
  unfold entries MAP
  rw [Aux.lookup_fromAList,Aux.lookup_fromAList]
  induction xs with
  | nil => simp [ALOOKUP]
  | cons x xs ih =>
    obtain ⟨i,p,md⟩ := x
    by_cases e : i = n
    · subst i
      have ⟨hp,hn⟩ := ok n p md (by simp [MEM])
      unfold stack_num_stubs at hn
      simp [prog_comp,ALOOKUP,hp,show 2 < n by omega]
    · simp only [List.map_cons,prog_comp,ALOOKUP,if_neg e]
      exact ih (fun a b c h => ok a b c (List.mem_cons_of_mem _ h))

theorem extendCode {a b : spt (prog × metadata)} {xs : List Entry}
    (ok : admissible k xs) (h : codes aw jump off k a b) :
    codes aw jump off k (sptree.union a (entries xs))
      (sptree.union b (entries (MAP (prog_comp aw jump off k) xs))) := by
  have absent (i : Nat) (e : lookup i a = none) (gt : 2 < i) : lookup i b = none := by
    cases f : lookup i b with
    | none => rfl
    | some x =>
      have d := (Aux.domain_iff b i).mpr ⟨x,f⟩
      rw [h.2] at d
      simp [UNION,INSERT,EMPTY,Aux.domain_iff,e] at d
      omega
  constructor
  · rintro n ⟨p,md⟩ he
    rw [Aux.lookup_union] at he ⊢
    obtain ⟨eq,good⟩ := entriesSpec aw jump off xs ok n
    cases ha : lookup n a with
    | none =>
      rw [ha] at he
      have ⟨reg,gt⟩ := good p md he
      rw [absent n ha gt,eq,show lookup n (entries xs) = some (p,md) from he]
      exact ⟨reg,rfl⟩
    | some v =>
      rw [ha] at he
      cases he
      have ⟨reg,ht⟩ := h.1 n _ ha
      rw [ht]
      exact ⟨reg,rfl⟩
  · have dom (c d : spt (prog × metadata)) (n : Nat) :
        domain (sptree.union c d) n = (domain c n ∨ domain d n) := by
      simp only [Aux.domain_iff,Aux.lookup_union]
      cases lookup n c <;> simp
    funext n
    have eq : domain (entries (MAP (prog_comp aw jump off k) xs)) n = domain (entries xs) n := by
      simp only [Aux.domain_iff,(entriesSpec aw jump off xs ok n).1]
      cases lookup n (entries xs) <;> simp
    rw [dom,h.2,eq]
    simp only [UNION,dom,or_assoc,or_comm]

def installed (s : state α β γ) (ps : List Entry) (bm : List (word α))
    (cb : buffer α (Fin 8)) (db : buffer α α) :=
  {s with
    bitmaps := s.bitmaps ++ bm,code_buffer := cb,data_buffer := db,
    code := sptree.union s.code (entries ps),compile_oracle := misc.shift_seq 1 s.compile_oracle}

theorem installPost (h : holds M aw jump off k s t)
    (ps : List Entry) (cb : buffer α (Fin 8)) (a b : word α) (bm : List (word α)) (db : buffer α α)
    (ok : admissible k ps) (fl : wordSem.buffer_flush s.data_buffer a b = some (bm,db)) :
    holds M aw jump off k (installed s ps bm cb db)
      (installed t (MAP (prog_comp aw jump off k) ps) bm cb t.data_buffer) := by
  obtain ⟨base,gb,lo,bd,gk,hp⟩ := layoutOf h
  obtain ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,regs,code,err,cur,saved,bitmap,space,pos,layout⟩ := h
  unfold wordSem.buffer_flush at fl
  split at fl
  · rename_i e
    cases fl
    refine ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,rfl,sh,compile,?_,
      fun n => goodCode (n+1),gd,width,regs,extendCode ok code,?_,cur,saved,bitmap,space,?_,?_⟩
    · funext n
      exact congrFun oracle (n+1)
    · obtain ⟨md,err⟩ := err
      refine ⟨md,?_⟩
      simp only [installed,Aux.lookup_union,err]
    · simp only [installed,bp,List.length_append,atAdd]
      unfold bp at pos
      rw [← pos]
      exact e.2.symm
    · simp only [installed,gb]
      refine ⟨lo,bd,gk,?_⟩
      simpa only [heap,bp,items,installed,List.append_nil] using hp
  · cases fl

set_option maxHeartbeats 1000000 in
theorem simInstall (D : Facts M) (h : holds M aw jump off k s t) (p l c d e r : Nat)
    (ap : p < k) (al : l < k) (ac : c < k) (ad : d < k) (ae : e < k) :
    Sim (holds M aw jump off k) (.Install p l c d e r) (.Install p l c d e r) s t := by
  intro o u ev ne
  have L := links (α := α) (β := β) (γ := γ) (aw := aw) (jump := jump) (off := off) (k := k) D
  have cbEq := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ts := h.2.2.1
  have oracle := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have compiler := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [evaluate] at ev
  split at ev
  · cases ev; exact (ne rfl).elim
  rename_i bytes cb hc
  have hct := D.code_buffer_install_IMP_code_buffer_install _ _ _ _ _ _ _ _ _ _ _ _ ⟨h,hc⟩
  split at ev
  · rename_i a b ha hb
    obtain ⟨cfg,ps,bm,ho⟩ : ∃ cfg ps bm, s.compile_oracle 0 = (cfg,ps,bm) :=
      ⟨_,_,_,rfl⟩
    have ok : admissible k ps := by
      have gg := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
      rw [ho] at gg
      exact gg
    have ot : t.compile_oracle 0 = (cfg,MAP (prog_comp aw jump off k) ps,bm) := by simp only [oracle,ho]; rfl
    have next : (misc.shift_seq 1 t.compile_oracle 0).1 = (misc.shift_seq 1 s.compile_oracle 0).1 := by
      rw [oracle]; rfl
    simp only [ho,if_pos h.1] at ev
    split at ev
    · cases ev; exact (ne rfl).elim
    rename_i data db fl
    split at ev
    · rename_i out cfg' label body md tail hc'
      split at ev
      · rename_i good
        cases ev
        have hit : t.compile cfg (MAP (prog_comp aw jump off k) ((label,body,md)::tail)) = some (out,cfg') := by
          rw [compiler] at hc'
          exact hc'
        have flush : wordSem.buffer_flush s.data_buffer a b = some (bm,db) := by
          rw [← good.2.1]; exact fl
        have post := L.setReg (Loc label 0) (holdsCut (installPost h _ cb a b bm db ok flush)) ap
        refine ⟨0,_,?_,post⟩
        change evaluate (_,t) = _
        rw [evaluate]
        simp only [MAP,List.map_cons,prog_comp] at hit
        simp only [L.get h ap,L.get h al,L.get h ac,L.get h ad,L.get h ae,ha,hb,cbEq,hct,
          ot,if_neg ts,hit,next,good.1,good.2.2,MAP,List.map_cons,prog_comp,and_self,if_true]
        <;> rfl
      · cases ev; exact (ne rfl).elim
    · cases ev; exact (ne rfl).elim
  · cases ev; exact (ne rfl).elim
end Aux.M20PartI
