/-
  Facts about the compiler functions of `WordToStack.lean`.
-/
import CakeML.Aux.M13PartM.Rel

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

theorem append_Append {α : Type} (a b : misc.app_list α) :
    misc.append (.Append a b) = misc.append a ++ misc.append b := by
  simp only [misc.append, misc.append_aux]; rw [misc.append_aux_thm]

theorem append_List {α : Type} (a : List α) : misc.append (.List a) = a := by
  simp [misc.append, misc.append_aux]

/-- `bs'` is `bs` with some more words at the end. -/
def Ext (bs bs' : misc.app_list Nat × Nat) : Prop :=
  ∃ ws, misc.append bs'.1 = misc.append bs.1 ++ ws ∧ bs'.2 = bs.2 + ws.length

theorem Ext.refl (bs) : Ext bs bs := ⟨[], by simp, by simp⟩
theorem Ext.trans {a b c} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  obtain ⟨w1, h1, h2'⟩ := h1
  obtain ⟨w2, h3, h4⟩ := h2
  exact ⟨w1 ++ w2, by rw [h3, h1, List.append_assoc], by rw [h4, h2', List.length_append]; omega⟩

theorem Ext.len {bs bs'} (h : Ext bs bs') (hl : (misc.append bs.1).length ≤ bs.2) :
    (misc.append bs'.1).length ≤ bs'.2 ∧ bs.2 - (misc.append bs.1).length = bs'.2 - (misc.append bs'.1).length := by
  obtain ⟨ws, h1, h2⟩ := h
  rw [h1, h2, List.length_append]; omega

theorem ext_insert (ws : List Nat) (bs) : Ext bs (insert_bitmap ws bs).1 :=
  ⟨ws, by simp [insert_bitmap, append_Append, append_List], by simp [insert_bitmap]⟩

theorem ext_wLive (bits : Nat) (a : cutsets) (bs) (kf) : Ext bs (wLive bits a bs kf).2 := by
  unfold wLive
  split
  · exact Ext.refl _
  · exact ext_insert _ _

theorem ext_comp (ac : asm_config) (perf : Bool) : ∀ (p : wordLang.prog) bs kf, Ext bs (comp ac perf p bs kf).2
  | .Skip, bs, kf => by rw [comp]; exact Ext.refl _
  | .Move _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .Inst _, bs, kf => by rw [comp]; exact Ext.refl _
  | .Return _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .Raise _, bs, kf => by rw [comp]; exact Ext.refl _
  | .OpCurrHeap _ _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .Tick, bs, kf => by rw [comp]; exact Ext.refl _
  | .Break _, bs, kf => by rw [comp]; exact Ext.refl _
  | .Continue _, bs, kf => by rw [comp]; exact Ext.refl _
  | .MustTerminate p, bs, kf => by rw [comp]; exact ext_comp ac perf p bs kf
  | .Seq p q, bs, kf => by
    rw [comp]; exact (ext_comp ac perf p bs kf).trans (ext_comp ac perf q _ kf)
  | .If c r ri p q, bs, kf => by
    rw [comp]
    have := (ext_comp ac perf p bs kf).trans (ext_comp ac perf q _ kf)
    cases ri with
    | Reg _ => exact this
    | Imm i => dsimp only; split <;> exact this
  | .Loop _ p _, bs, kf => by rw [comp]; exact ext_comp ac perf p bs kf
  | .Assign _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .Store _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .Set _ e, bs, kf => by
    rw [comp.eq_def]; dsimp only; split
    · exact Ext.refl _
    · cases e <;> exact Ext.refl _
  | .Get _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .Call none dest args h, bs, kf => by rw [comp]; exact Ext.refl _
  | .Call (some (vs,live,p,l1,l2)) dest args none, bs, kf => by
    rw [comp]; exact (ext_wLive _ _ _ _).trans (ext_comp ac perf p _ kf)
  | .Call (some (vs,live,p,l1,l2)) dest args (some (v,q,h1,h2)), bs, kf => by
    rw [comp]; exact ((ext_wLive _ _ _ _).trans (ext_comp ac perf p _ kf)).trans (ext_comp ac perf q _ kf)
  | .Alloc _ _, bs, kf => by rw [comp]; exact ext_wLive _ _ _ _
  | .StoreConsts _ _ _ _ _, bs, kf => by rw [comp]; exact ext_insert _ _
  | .LocValue _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .Install _ _ _ _ _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .DataBufferWrite _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .FFI _ _ _ _ _ _, bs, kf => by rw [comp]; exact Ext.refl _
  | .ShareInst _ _ _, bs, kf => by
    rw [comp.eq_def]; dsimp only; split <;> exact Ext.refl _
  | .PtrEq _ _ _ _ _, bs, kf => by rw [comp]; exact Ext.refl _
termination_by p => sizeOf p

theorem ext_compile_prog (ac : asm_config) (perf : Bool) (p : wordLang.prog) (n k : Nat) (bs) :
    Ext bs (compile_prog ac perf p n k bs).2.2 := by
  unfold compile_prog; exact ext_comp _ _ _ _ _

theorem ext_compile (ac : asm_config) (perf : Bool) (k : Nat) :
    ∀ ps bs, Ext bs (compile_word_to_stack ac perf k ps bs).2.2
  | [], bs => by rw [compile_word_to_stack]; exact Ext.refl _
  | (i,n,p,md)::ps, bs => by
    rw [compile_word_to_stack]
    exact (ext_compile_prog ac perf p n k bs).trans (ext_compile ac perf k ps _)

/-! ### Theorems about `compile_word_to_stack` -/

theorem MAP_FST_compile_word_to_stack : ∀ ac perf k ps bm ps' bm',
    compile_word_to_stack ac perf k ps bm = (ps',bm') → MAP Prod.fst ps' = MAP Prod.fst ps := by
  intro ac perf k ps
  induction ps with
  | nil => intro bm ps' bm' h; rw [compile_word_to_stack] at h; cases h; rfl
  | cons x ps ih =>
    intro bm ps' bm' h
    obtain ⟨i,n,p,md⟩ := x
    rw [compile_word_to_stack] at h
    cases h
    exact congrArg (i :: ·) (ih _ _ _ rfl)

theorem wLive_LENGTH {bits} : ∀ a bs c q bs',
    wLive bits a bs c = (q,bs') ∧ (misc.append bs.1).length ≤ bs.2 →
    (misc.append bs'.1).length ≤ bs'.2 ∧ bs.2 - (misc.append bs.1).length = bs'.2 - (misc.append bs'.1).length := by
  rintro a bs c q bs' ⟨h, hl⟩
  have := ext_wLive bits a bs c
  rw [h] at this; exact this.len hl

theorem comp_IMP_LENGTH : ∀ ac perf c1 bs r q1 bs',
    comp ac perf c1 bs r = (q1,bs') ∧ (misc.append bs.1).length ≤ bs.2 →
    (misc.append bs'.1).length ≤ bs'.2 ∧ bs.2 - (misc.append bs.1).length = bs'.2 - (misc.append bs'.1).length := by
  rintro ac perf p bs r q bs' ⟨h, hl⟩
  have := ext_comp ac perf p bs r
  rw [h] at this; exact this.len hl

theorem compile_prog_LENGTH {ac perf} {prog : wordLang.prog} {arg reg : Nat} {bm i prog' fs' bm' i'} :
    compile_prog ac perf prog arg reg (bm,i) = (prog',fs',bm',i') ∧ (misc.append bm).length ≤ i →
    (misc.append bm').length ≤ i' ∧ i - (misc.append bm).length = i' - (misc.append bm').length := by
  rintro ⟨h, hl⟩
  have := ext_compile_prog ac perf prog arg reg (bm,i)
  rw [h] at this; exact this.len hl

theorem compile_word_to_stack_IMP_LENGTH {ac perf} : ∀ code k bm i progs fs bm' i',
    compile_word_to_stack ac perf k code (bm,i) = (progs,fs,bm',i') ∧ (misc.append bm).length ≤ i →
    (misc.append bm').length ≤ i' ∧ i - (misc.append bm).length = i' - (misc.append bm').length := by
  rintro code k bm i progs fs bm' i' ⟨h, hl⟩
  have := ext_compile ac perf k code (bm,i)
  rw [h] at this; exact this.len hl

theorem compile_word_to_stack_bitmaps {c p bitmaps c2 prog1} : word_to_stack.compile c false p = (bitmaps,c2,prog1) →
    (match bitmaps with | [] => False | h::_ => 4 = h) ∧ c2.bitmaps_length = bitmaps.length := by
  intro h
  unfold word_to_stack.compile at h
  simp only [Bool.false_eq_true, if_false, Prod.mk.injEq] at h
  obtain ⟨h1, h2, _⟩ := h
  obtain ⟨ws, h3, h4⟩ := ext_compile c false (c.reg_count - (5 + c.avoid_regs.length)) p (.List [4],1)
  rw [h3, append_List] at h1
  subst h1 h2
  refine ⟨rfl, ?_⟩
  show _ = _
  simp only at h4
  rw [h4]; simp; omega

theorem compile_word_to_stack_IMP_ALOOKUP {α : Type} {ac perf} : ∀ code k bs i progs fs bs' i' n arg_count word_prog md (x : List (word α)),
    compile_word_to_stack ac perf k code (bs,i) = (progs,fs,bs',i') ∧
      ALOOKUP code n = some (arg_count,word_prog,md) ∧ (misc.append bs).length ≤ i ∧
      i - (misc.append bs).length ≤ x.length ∧
      isPREFIX (MAP n2w (misc.append bs')) (DROP (i - (misc.append bs).length) x) →
    ∃ bs i bs2 i2 f stack_prog,
      compile_prog ac perf word_prog arg_count k (bs,i) = (stack_prog,f,(bs2,i2)) ∧
      (misc.append bs).length ≤ i ∧ i - (misc.append bs).length ≤ x.length ∧
      isPREFIX (MAP n2w (misc.append bs2)) (DROP (i - (misc.append bs).length) x) ∧
      ALOOKUP progs n = some (stack_prog,md) := by
  intro code
  induction code with
  | nil => rintro k bs i progs fs bs' i' n ac wp md x ⟨_, h, _⟩; simp [ALOOKUP] at h
  | cons a code ih =>
    rintro k bs i progs fs bs' i' n ac wp md x ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨m, n', p, md'⟩ := a
    rw [compile_word_to_stack] at h1
    rcases hc : compile_prog ‹_› perf p n' k (bs,i) with ⟨q, f, bs1, i1⟩
    rcases hd : compile_word_to_stack ‹_› perf k code (bs1,i1) with ⟨qs, fs1, bs2, i2⟩
    simp only [hc, hd, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    rw [Aux.ALOOKUP_cons] at h2
    have hl := compile_prog_LENGTH ⟨hc, h3⟩
    by_cases hm : m = n
    · simp only [hm, if_true, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      refine ⟨bs, i, bs1, i1, f, q, hc, h3, h4, ?_, by simp [Aux.ALOOKUP_cons, hm]⟩
      obtain ⟨ws, h6, _⟩ := ext_compile ‹_› perf k code (bs1,i1)
      rw [hd] at h6
      rw [Aux.isPREFIX_iff] at h5 ⊢
      simp only at h6
      rw [h6, MAP, List.map_append] at h5
      exact (List.prefix_append _ _).trans h5
    · simp only [hm, if_false] at h2
      obtain ⟨b, i3, b2, i4, f3, sp, h6, h7, h8, h9, h10⟩ := ih k bs1 i1 qs fs1 bs2 i2 n ac wp md x
        ⟨hd, h2, hl.1, by rw [← hl.2]; exact h4, by rw [← hl.2]; exact h5⟩
      exact ⟨b, i3, b2, i4, f3, sp, h6, h7, h8, h9, by simp [Aux.ALOOKUP_cons, hm, h10]⟩

end Aux.M13PartM
