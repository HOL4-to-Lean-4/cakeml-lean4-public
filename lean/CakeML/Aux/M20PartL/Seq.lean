import CakeML.Aux.M20PartL.Leaf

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

theorem wLabel (n l : Nat) : width [Label n l 0] = 0 := by
  simp [width,LENGTH,FILTER,is_Label]
theorem wLab (i : labLang.asm_with_lab) : width [LabAsm i 0 [] 0] = 1 := by
  simp [width,LENGTH,FILTER,is_Label]

theorem seqInfo (L : Rules I) (h : I pc (lines top (.Seq p q) n l cs bs) code) :
    let x := lines False p n l cs bs
    let y := lines False q n (flatten False p n l cs bs).2.2 cs bs
    I pc x code ∧ I (pc+width x) y code ∧
      width (lines top (.Seq p q) n l cs bs) = width x + width y ∧
      (top → loc_to_pc n 1 code = some (pc+width x)) := by
  simp only [lines,flatten] at h ⊢
  split at h
  · rename_i ht
    simp only [ht,if_true,appJoin,appSingle,widthApp,wLabel,Nat.add_zero] at h ⊢
    obtain ⟨ha,hb⟩ := L.split h
    obtain ⟨hx,hy⟩ := L.split ha
    rw [widthApp,wLabel,Nat.add_zero] at hb
    exact ⟨hx,hb,trivial,fun _ => (label L hy).1⟩
  · rename_i ht
    simp only [ht,if_false,appJoin,widthApp] at h ⊢
    exact ⟨(L.split h).1,(L.split h).2,trivial,fun g => g.elim⟩

theorem doSeq (L : Rules I) (ih : Earlier I (.Seq p q) s) : Correct I (.Seq p q) s := by
  intro r u top n l cs bs t he hn h ha hi ht
  obtain ⟨ha,hb⟩ := (show Args p t ∧ Args q t by simpa only [Args,call_args] using ha)
  obtain ⟨hx,hy,hw,_⟩ := seqInfo L hi
  rw [hw,←Nat.add_assoc]
  have h1 := ih p s (.inr ⟨Nat.le_refl _,by simp [stackLang.prog_size]; omega⟩)
  rw [stackSem.evaluate_def] at he
  simp only at he
  cases hp : evaluate (p,s) with
  | mk a v =>
    rw [hp] at he
    cases a with
    | some x =>
      simp only [reduceCtorEq,if_false] at he
      cases he
      exact changePc (by simp) (h1 hp hn h ha hx ht)
    | none =>
      simp only [if_true] at he
      have h2 := ih q v (.inr ⟨stackSem.evaluate_clock _ _ _ _ hp,by simp [stackLang.prog_size]; omega⟩)
      obtain ⟨w,hw,heq,hr⟩ := h1 hp (by simp) h ha hx ht
      have hpref := hw.1.2.2.2.2.2
      apply pre hw
      rw [←heq]
      exact h2 he hn hr (frameArgs hw.1 hb) (by rw [heq]; exact L.keep hy hpref)
        (tagsKeep L ht hpref)

theorem codeAt {m : metadata} (h : Rel I s t) (hp : lookup n s.code = some (p,m)) :
    Args p t ∧ ∃ pc, I pc (lines True p n (next_lab p 2) [] []) t.code ∧ loc_to_pc n 0 t.code = some pc :=
  h.2.2.2.2.2.2.2.2.1 n p m hp

theorem baseTags (hl : loc_to_pc n 0 code = some pc) : Tags code n [] [] := by
  intro k hk
  simp at hk
  subst k
  exact ⟨_,hl⟩

theorem outOfFun {m d} (hb : ¬stackSem.bad_fun_return r)
    (h : Run I t m [] [] d r u) : Run I t n cs bs pc r u := by
  rcases r with _|x
  · exact False.elim (hb True.intro)
  cases x <;> try exact h
  all_goals first | exact False.elim (hb True.intro) | (rename_i a; cases a <;> exact h)

theorem doRaw (L : Rules I) (m : Nat) (ih : Earlier I (.RawCall m) s) : Correct I (.RawCall m) s := by
  intro r u top n l cs bs t he hn h ha hi ht
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he <;> try (cases he; contradiction)
  rename_i body md hp
  split at he <;> try (cases he; contradiction)
  rename_i a b hab
  split at he
  · cases he
    exact zeroRun h (by assumption) rfl
  rename_i hz
  split at he
  · cases he
    contradiction
  rename_i hb
  cases body <;> simp [stackSem.dest_Seq] at hab
  obtain ⟨rfl,rfl⟩ := hab
  rename_i a b
  obtain ⟨ha,pc,hc,hl⟩ := codeAt h hp
  obtain ⟨_,hy,_,hy'⟩ := seqInfo L hc
  simp only [lines,flatten,appSingle] at hi
  have step : Path t (upd_pc (pc + width (lines False a m (next_lab (.Seq a b) 2) [] [])) (labSem.dec_clock t)) := by
    apply clockStep (by rw [cl h]; exact hz)
    intro j
    have hk : (more t j).clock ≠ 0 := by change t.clock+j ≠ 0; rw [cl h]; omega
    have hf : labSem.asm_fetch (more t j) = _ := (fetch L hi (by simp [is_Label])).1
    rw [labSem.evaluate,if_neg hk,hf]
    simp only [labSem.get_pc_value,more,hy' trivial]
  apply pre step
  rw [he] at hb
  have hb' := ih b (stackSem.dec_clock s) (.inl (by simp [stackSem.dec_clock]; omega))
  simp only [Args,call_args] at ha
  exact outOfFun hb (hb' he hn (relPc (relDec h) _) ha.2 hy (baseTags hl))

end Aux.M20PartL
