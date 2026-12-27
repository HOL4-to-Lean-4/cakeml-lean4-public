import CakeML.Aux.M20PartL.Loop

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

def Test (t : labSem.state α β γ) (c : asm.cmp) (a : Nat) (b : asm.reg_imm) (z : Prop) :=
  wordSem.word_cmp c (t.regs a) (labSem.reg_imm b t) = some z

def TakeBranch (I : Layout) (t : labSem.state α β γ) (n : Nat) (cs bs : List Nat)
    (r : Option (result α)) (u : stackSem.state α β γ) (xs : List line) :=
  ∀ pc, I pc xs t.code → Run I (upd_pc pc t) n cs bs (pc + width xs) r u

theorem afterJump (L : Rules I) {d k} (hx : I pc [LabAsm (Jump (Lab n k)) 0 [] 0] t.code)
    (hl : loc_to_pc n k t.code = some d) (hr : Run I t n cs bs pc r u) : Run I t n cs bs d r u := by
  by_cases hz : r = none
  · subst r
    obtain ⟨v,hv,heq,hrel⟩ := hr
    subst pc
    have hpr := hv.1.2.2.2.2.2
    have hf := (fetch L (L.keep hx hpr) (by simp [is_Label])).1
    exact ⟨_,pathTrans hv (jumpStep hf (L.loc hl hpr)),rfl,hrel⟩
  · exact changePc hz hr

variable {c : asm.cmp} {a : Nat} {b : asm.reg_imm} {z : Prop} {x y : List line}

theorem branchShort (L : Rules I) (ht : Test t c a b z)
    (hy : z → TakeBranch I t n cs bs r u y) (hx : ¬z → TakeBranch I t n cs bs r u x)
    (hn : ¬z → r ≠ none ∨ width y = 0)
    (hi : I t.pc (([LabAsm (.JumpCmp c a b (Lab n l)) 0 [] 0] ++ x) ++ [Label n l 0] ++ y) t.code) :
    Run I t n cs bs (t.pc + width (([LabAsm (.JumpCmp c a b (Lab n l)) 0 [] 0] ++ x) ++ [Label n l 0] ++ y)) r u := by
  obtain ⟨h1,h2⟩ := L.split hi
  obtain ⟨h3,h4⟩ := L.split h1
  obtain ⟨hf,h5⟩ := fetch L h3 (by simp [is_Label])
  have hp := (label L h4).1
  simp only [widthApp,wLab,wLabel,Nat.add_zero,←Nat.add_assoc] at h2 hp ⊢
  have hstep := cmpStep hf ht hp
  by_cases hz : z
  · rw [if_pos hz] at hstep
    exact pre hstep (hy hz _ h2)
  · rw [if_neg hz] at hstep
    have hr := pre hstep (hx hz _ h5)
    rcases hn hz with hr'|h0
    · exact changePc hr' hr
    · rw [h0,Nat.add_zero]
      exact hr

theorem branchLong (L : Rules I) (ht : Test t c a b z)
    (hx : z → TakeBranch I t n cs bs r u x) (hy : ¬z → TakeBranch I t n cs bs r u y)
    (hi : I t.pc (([LabAsm (.JumpCmp c a b (Lab n l)) 0 [] 0] ++ y) ++
      [LabAsm (Jump (Lab n (l+1))) 0 [] 0,Label n l 0] ++ x ++ [Label n (l+1) 0]) t.code) :
    Run I t n cs bs (t.pc + width (([LabAsm (.JumpCmp c a b (Lab n l)) 0 [] 0] ++ y) ++
      [LabAsm (Jump (Lab n (l+1))) 0 [] 0,Label n l 0] ++ x ++ [Label n (l+1) 0])) r u := by
  obtain ⟨h1,h2⟩ := L.split hi
  obtain ⟨h3,h4⟩ := L.split h1
  obtain ⟨h5,h6⟩ := L.split h3
  obtain ⟨hf,h7⟩ := fetch L h5 (by simp [is_Label])
  have hp := (label L (fetch L h6 (by simp [is_Label])).2).1
  have he := (label L h2).1
  have hw : width [LabAsm (Jump (Lab n (l+1))) 0 [] 0,Label n l 0] = 1 := by
    simp [width,FILTER,LENGTH,is_Label]
  simp only [widthApp,wLab,wLabel,hw,Nat.add_zero,←Nat.add_assoc] at h4 hp he h6 ⊢
  have hstep := cmpStep hf ht hp
  by_cases hz : z
  · rw [if_pos hz] at hstep
    exact pre hstep (hx hz _ h4)
  · rw [if_neg hz] at hstep
    have hr := pre hstep (hy hz _ h7)
    exact afterJump L (L.split (xs := [_]) (ys := [_]) h6).1 he hr

theorem doIf (L : Rules I)
    (neg : ∀ c (x y : word_loc α), wordSem.word_cmp (stack_to_lab.negate c) x y =
      OPTION_MAP (fun z => ¬z) (wordSem.word_cmp c x y))
    (ih : Earlier I (.If c a b p q) s) : Correct I (.If c a b p q) s := by
  intro r u top n l cs bs t he hn h ha hi ht
  simp only [Args,call_args] at ha
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he <;> try (cases he; contradiction)
  rename_i x hx
  split at he <;> try (cases he; contradiction)
  rename_i y hy
  split at he <;> try (cases he; contradiction)
  rename_i z hz
  have htst : Test t c a b z := by
    have hi' : labSem.reg_imm b t = y := by
      cases b with
      | Reg m => exact h.1 _ _ hy
      | Imm w => exact Option.some.inj hy
    unfold Test
    rw [hi',h.1 _ _ hx,hz]
  have hneg : Test t (stack_to_lab.negate c) a b (¬z) := by
    unfold Test at *
    rw [neg,htst]
    rfl
  have hp (v : z) : evaluate (p,s) = (r,u) := by simpa only [if_pos v] using he
  have hq (v : ¬z) : evaluate (q,s) = (r,u) := by simpa only [if_neg v] using he
  let m := (flatten False p n l cs bs).2.2
  have tx (v : z) : TakeBranch I t n cs bs r u (lines False p n l cs bs) := by
    intro pc hi'
    exact ih p s (.inr ⟨Nat.le_refl _,by simp [stackLang.prog_size]; omega⟩)
      (hp v) hn (relPc h pc) ha.1 hi' ht
  have ty (v : ¬z) : TakeBranch I t n cs bs r u (lines False q n m cs bs) := by
    intro pc hi'
    exact ih q s (.inr ⟨Nat.le_refl _,by simp [stackLang.prog_size]; omega⟩)
      (hq v) hn (relPc h pc) ha.2 hi' ht
  have tx' (v : ¬¬z) := tx (not_not.mp v)
  have np (v : z) (h1 : (flatten False p n l cs bs).2.1) : r ≠ none := by
    have hs := noRet _ _ _ _ _ _ h1 s
    rw [hp v] at hs
    rintro rfl
    exact hs
  have nq (v : ¬z) (h1 : (flatten False q n m cs bs).2.1) : r ≠ none := by
    have hs := noRet _ _ _ _ _ _ h1 s
    rw [hq v] at hs
    rintro rfl
    exact hs
  simp only [lines,flatten] at hi ⊢
  split at hi
  · rename_i hh
    rw [if_pos hh,appSingle]
    obtain ⟨rfl,rfl⟩ := hh
    simp [stackSem.evaluate_def] at he
    obtain ⟨rfl,rfl⟩ := he
    exact now ⟨rfl,h⟩
  · rename_i hh
    rw [if_neg hh]
    split at hi
    · rename_i hx'
      rw [if_pos hx']
      subst p
      simp only [appJoin,appSingle] at hi ⊢
      have tx0 : z → TakeBranch I t n cs bs r u [] := by
        simpa only [lines,flatten,appSingle] using tx
      simpa only [List.append_nil] using
        branchShort L htst tx0 ty (fun _ => .inr rfl)
          (l := (flatten False q n m cs bs).2.2) (by simpa only [List.append_nil] using hi)
    · rename_i hx'
      rw [if_neg hx']
      split at hi
      · rename_i hy'
        rw [if_pos hy']
        subst q
        simp only [appJoin,appSingle] at hi ⊢
        have ty0 : ¬z → TakeBranch I t n cs bs r u [] := by
          simpa only [lines,flatten,appSingle] using ty
        simpa only [List.append_nil] using
          branchShort L hneg ty0 tx' (fun _ => .inr rfl)
            (l := (flatten False .Skip n m cs bs).2.2) (by simpa only [List.append_nil] using hi)
      · rename_i hy'
        rw [if_neg hy']
        split at hi
        · rename_i hn1
          rw [if_pos hn1]
          simp only [appJoin,appSingle] at hi ⊢
          exact branchShort L hneg ty tx' (fun v => .inl (np (not_not.mp v) hn1)) hi
        · rename_i hn1
          rw [if_neg hn1]
          split at hi
          · rename_i hn2
            rw [if_pos hn2]
            simp only [appJoin,appSingle] at hi ⊢
            exact branchShort L htst tx ty (fun v => .inl (nq v hn2)) hi
          · rename_i hn2
            rw [if_neg hn2]
            simp only [appJoin,appSingle] at hi ⊢
            exact branchLong L htst tx ty hi

theorem doLower (L : Rules I) (a b m : Nat)
    (ih : Earlier I (.JumpLower a b m) s) : Correct I (.JumpLower a b m) s := by
  intro r u top n l cs bs t he hn h ha hi ht
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he <;> try (cases he; contradiction)
  rename_i x y hx hy
  simp only [lines,flatten,appSingle,wLab] at hi ⊢
  have hf := (fetch L hi (by simp [is_Label])).1
  have hc : Test t .Lower a (.Reg b) (word_lo x y) := by
    unfold Test
    rw [labSem.reg_imm,h.1 _ _ hx,h.1 _ _ hy]
    rfl
  split at he
  · rename_i hxy
    split at he <;> try (cases he; contradiction)
    rename_i q hq
    split at he
    · cases he
      exact zeroRun h (by assumption) rfl
    rename_i hz
    split at he
    · cases he
      contradiction
    rename_i hb
    rw [he] at hb
    rw [stackSem.find_code] at hq
    obtain ⟨⟨_,md⟩,hm,heq⟩ := Option.map_eq_some_iff.mp hq
    simp only at heq
    subst q
    obtain ⟨ha,pc,hi,hl⟩ := codeAt h hm
    have hs : Path t (upd_pc pc (labSem.dec_clock t)) := by
      apply clockStep (by rw [cl h]; exact hz)
      intro j
      have hk : (more t j).clock ≠ 0 := by change t.clock+j ≠ 0; rw [cl h]; omega
      have hf' : labSem.asm_fetch (more t j) = _ := hf
      rw [labSem.evaluate,if_neg hk,hf']
      unfold Test at hc
      simp only [more,labSem.reg_imm, h.1 _ _ hx,h.1 _ _ hy,wordSem.word_cmp,hxy,
        if_true,labSem.get_pc_value,hl]
    apply pre hs
    exact outOfFun hb (ih _ _ (.inl (by simp [stackSem.dec_clock]; omega))
      he hn (relPc (relDec h) pc) ha hi (baseTags hl))
  · rename_i hxy
    cases he
    have hs : Path t (inc_pc t) := by
      apply stepOne
      · exact frameRefl t
      intro j
      have hk : (more t (1+j)).clock ≠ 0 := by change t.clock+(1+j) ≠ 0; omega
      have hf' : labSem.asm_fetch (more t (1+j)) = _ := hf
      rw [labSem.evaluate,if_neg hk,hf']
      simp only [more,labSem.reg_imm,h.1 _ _ hx,h.1 _ _ hy,wordSem.word_cmp,hxy,
        if_false,inc_pc,labSem.dec_clock,show t.clock+(1+j)-1 = t.clock+j by omega]
    exact ⟨_,hs,rfl,h⟩

end Aux.M20PartL
