import CakeML.Aux.M20PartL.Steps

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

theorem flags (h : Rel I s t) :
    s.use_stack = false ∧ s.use_store = false ∧ s.use_alloc = false := by
  exact ⟨Bool.eq_false_iff.mpr h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,Bool.eq_false_iff.mpr h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,Bool.eq_false_iff.mpr h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem noFail (h : Rel I s t) : ¬t.failed := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem cl (h : Rel I s t) : t.clock = s.clock := h.2.2.2.2.2.2.2.1
theorem ff (h : Rel I s t) : t.ffi = s.ffi := h.2.2.2.2.2.2.1

theorem doInst (L : Rules I) (i : asm.inst) : Correct I (.Inst i) s := by
  intro r u top n l cs bs t he hn h _ hi _
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he
  · rename_i s' hs
    cases he
    have hw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    unfold good_dimindex at hw
    have ha : Laws (fun u v => Rel I u v ∧ Frame t v ∧ v.pc = t.pc) s t := by
      refine ⟨⟨h,frameRefl _,rfl⟩,fun {_ _} => h.1 _ _,fun {_ _} => h.2.1 _ _,
        fun {_ _ _ _} hu => ⟨writeRel hu.1 _ _,hu.2⟩,?_,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun _ => ⟨⟨h.1,h.2.1,rfl,h.2.2.2⟩,frameRefl _,rfl⟩,by omega⟩
      intro a b
      refine ⟨⟨h.1,?_,h.2.2⟩,frameRefl _,rfl⟩
      intro x y hy
      by_cases he : x = a
      · subst x
        simpa [stackSem.set_fp_var, FLOOKUP, FUPDATE, labSem.upd_fp_reg, UPDATE] using hy
      · simp only [stackSem.set_fp_var, FLOOKUP, FUPDATE, if_neg he] at hy
        simpa [labSem.upd_fp_reg, UPDATE, Ne.symm he] using h.2.1 x y hy
    obtain ⟨hr,hf,hp⟩ := simulate ha i hs
    simp only [lines,flatten,appSingle] at hi ⊢
    exact ⟨_,instStep i (fetch L hi (by simp [is_Label])).1 hf (noFail hr),
      by simpa [inc_pc,width,FILTER,is_Label,LENGTH] using hp,hr⟩
  · cases he
    contradiction

theorem doTick (L : Rules I) : Correct I .Tick s := by
  intro r u top n l cs bs t he hn h _ hi _
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he
  · cases he
    exact zeroRun h (by assumption) rfl
  · cases he
    simp only [lines,flatten,appSingle] at hi ⊢
    exact ⟨_,tickStep (by rw [cl h]; assumption) (noFail h)
      (fetch L hi (by simp [is_Label])).1,by simp [inc_pc,labSem.dec_clock,width,FILTER,is_Label,LENGTH],relDec h⟩

theorem doHalt (L : Rules I) (a : Nat) : Correct I (.Halt a) s := by
  intro r u top n l cs bs t he hn h ha hi _
  change a = t.ptr_reg at ha
  subst a
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he
  · rename_i x hx
    cases he
    simp only [lines,flatten,appSingle] at hi
    have hf := (fetch L hi (by simp [is_Label])).1
    have hk : (more t 1).clock ≠ 0 := Nat.succ_ne_zero _
    have hv := h.1 _ _ hx
    apply now
    cases x <;> simp only [Post] <;> refine ⟨1,more t 1,?_,h.2.2.2.2.2.2.1⟩ <;>
      rw [labSem.evaluate,if_neg hk,labSem.asm_fetch] <;> simp only [more,hf,hv] <;>
      split <;> rfl
  · cases he
    contradiction

theorem toReg {a m k} (h : Rel I s t)
    (hf : asm_fetch_aux t.pc t.code = some (.Asm (.Asmi (.JumpReg a)) [] 0))
    (hr : t.regs a = Loc m k) : ∃ v, Path t v ∧ ToLoc I s v m k := by
  cases he : loc_to_pc m k t.code with
  | none =>
    exact ⟨t,pathRefl t,relLook h,fun w hw => by rw [he] at hw; contradiction⟩
  | some p =>
    refine ⟨_,regStep hf hr he,relLook (relPc h p),fun w hw => ?_⟩
    exact ⟨Option.some.inj (hw.symm.trans he),h⟩

theorem doRaise (L : Rules I) (a : Nat) : Correct I (.Raise a) s := by
  intro r u top n l cs bs t he hn h _ hi _
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he
  · rename_i m k hx
    cases he
    simp only [lines,flatten,appSingle] at hi
    exact toReg h (fetch L hi (by simp [is_Label])).1 (h.1 _ _ hx)
  · cases he
    contradiction

theorem doReturn (L : Rules I) (a : Nat) : Correct I (.Return a) s := by
  intro r u top n l cs bs t he hn h _ hi _
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he
  · rename_i m k hx
    cases he
    simp only [lines,flatten,appSingle] at hi
    exact toReg h (fetch L hi (by simp [is_Label])).1 (h.1 _ _ hx)
  · cases he
    contradiction

theorem doLoc (L : Rules I)
    (lookupLoc : ∀ {s : stackSem.state α β γ} {t : labSem.state α β γ} {a b},
      Rel I s t → stackSem.loc_check s.code (a,b) → Has t.code a b)
    (a m k : Nat) : Correct I (.LocValue a m k) s := by
  intro r u top n l cs bs t he hn h _ hi _
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he
  · cases he
    obtain ⟨pc,hp⟩ := lookupLoc h (by assumption : stackSem.loc_check s.code (m,k))
    simp only [lines,flatten,appSingle] at hi ⊢
    exact ⟨_,locStep (fetch L hi (by simp [is_Label])).1 hp,by simp [inc_pc,upd_reg,width,FILTER,is_Label,LENGTH],writeRel h _ _⟩
  · cases he
    contradiction

theorem doBreak (L : Rules I) (a : Nat) : Correct I (.Break a) s := by
  intro r u top n l cs bs t he hn h _ hi ht
  rw [stackSem.evaluate_def] at he
  cases he
  have hmem : find_lab a bs ∈ bs ∨ find_lab a bs = 0 := by
    clear ht hi hn
    induction bs generalizing a with
    | nil => simp [find_lab,oEL]
    | cons b bs ih =>
      cases a with
      | zero => simp [find_lab,oEL]
      | succ a =>
        change find_lab a bs ∈ b::bs ∨ find_lab a bs = 0
        exact (ih a (by simp [Args,call_args])).imp (List.mem_cons_of_mem _) id
  obtain ⟨pc,hp⟩ := ht (find_lab a bs) (by simp; grind)
  simp only [lines,flatten,appSingle] at hi
  refine ⟨_,jumpStep (fetch L hi (by simp [is_Label])).1 hp,relLook (relPc h pc),fun w hw => ?_⟩
  exact ⟨Option.some.inj (hw.symm.trans hp),h⟩

theorem doContinue (a : Nat) : Correct I (.Continue a) s := by
  intro r u top n l cs bs t he hn h _ hi ht
  rw [stackSem.evaluate_def] at he
  cases he
  simp only [lines,flatten,appSingle] at hi
  exact now ⟨h,hi⟩

theorem doSkip : Correct I .Skip s := by
  intro r u top n l cs bs t he hn h _ hi ht
  rw [stackSem.evaluate_def] at he
  cases he
  simp only [lines,flatten,appSingle]
  exact now ⟨rfl,h⟩

end Aux.M20PartL
