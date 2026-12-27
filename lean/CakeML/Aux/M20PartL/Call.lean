import CakeML.Aux.M20PartL.Branch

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

variable {d : Nat ⊕ Nat} {lr m k : Nat} {handler : Option (prog × Nat × Nat)}

theorem enter {rs : fmap Nat (word_loc α)}
    (h : Rel I s t) (hr : ∀ i v, FLOOKUP rs i = some v → t.regs i = v)
    (hd : stackSem.find_code d rs s.code = some q)
    (hz : s.clock ≠ 0) (hf : asm_fetch_aux t.pc t.code = some (compile_jump d))
    (ih : Correct I q (stackSem.dec_clock s))
    (he : evaluate (q, stackSem.dec_clock s) = (r,u)) (hn : r ≠ some .Error) :
    ∃ i pc, Run I t i [] [] pc r u := by
  have hdest : ∃ i md, lookup i s.code = some (q,md) ∧
      (∀ j, d = .inl j → j = i) ∧ (∀ j, d = .inr j → t.regs j = Loc i 0) := by
    cases d with
    | inl i =>
      rw [stackSem.find_code] at hd
      obtain ⟨⟨p,md⟩,hp,eq⟩ := Option.map_eq_some_iff.mp hd
      exact ⟨i,md,by rw [←eq]; exact hp,by simp,by simp⟩
    | inr j =>
      rw [stackSem.find_code] at hd
      split at hd <;> try contradiction
      rename_i i hi
      obtain ⟨⟨p,md⟩,hp,eq⟩ := Option.map_eq_some_iff.mp hd
      refine ⟨i,md,by rw [←eq]; exact hp,by simp,?_⟩
      intro k hk
      cases hk
      exact hr _ _ hi
  obtain ⟨i,md,hi,ha,hb⟩ := hdest
  obtain ⟨hargs,pc,hc,hl⟩ := codeAt h hi
  have ht := targetStep (t := t) (pc := pc) (by rw [cl h]; exact hz) hf
    ⟨fun j hj => by rw [ha j hj]; exact hl,fun j hj => ⟨_,hb j hj,hl⟩⟩
  exact ⟨i,_,pre ht (ih he hn (relPc (relDec h) pc) hargs hc (baseTags hl))⟩

theorem noLabel (d : Nat ⊕ Nat) : ¬is_Label (compile_jump d) := by
  cases d <;> simp [compile_jump,is_Label]

theorem doTail (L : Rules I) (ih : Earlier I (.Call none d handler) s) :
    Correct I (.Call none d handler) s := by
  intro r u top n l cs bs t he hn h ha hi ht
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he <;> try (cases he; contradiction)
  rename_i q hq
  split at he <;> try (cases he; contradiction)
  split at he
  · cases he
    exact zeroRun h (by assumption) rfl
  rename_i hz
  split at he
  · cases he
    contradiction
  rename_i hb
  rw [he] at hb
  simp only [lines,flatten,appSingle] at hi
  obtain ⟨i,j,hj⟩ := enter h h.1 hq hz (fetch L hi (noLabel d)).1
    (ih _ _ (.inl (by simp [stackSem.dec_clock]; omega))) he hn
  exact outOfFun hb hj

theorem linked {a b} (h : Rel I s t) (hz : s.clock ≠ 0)
    (hq : stackSem.find_code d (fdomsub s.regs lr) s.code = some q)
    (hf : asm_fetch_aux t.pc t.code = some (LabAsm (.LocValue lr (Lab a b)) 0 [] 0))
    (hg : asm_fetch_aux (t.pc+1) t.code = some (compile_jump d))
    (hl : loc_to_pc a b t.code = some (t.pc+1+1))
    (ih : Correct I q (stackSem.dec_clock (stackSem.set_var lr (Loc a b) s)))
    (he : evaluate (q,stackSem.dec_clock (stackSem.set_var lr (Loc a b) s)) = (r,u))
    (hn : r ≠ some .Error) :
    ∃ v i j, Path t v ∧ Post I u v i [] [] j r := by
  let w := inc_pc (upd_reg lr (Loc a b) t)
  have hstep : Path t w := locStep hf hl
  have hw : Rel I (stackSem.set_var lr (Loc a b) s) w := writeRel h _ _
  have hr (j : Nat) (x : word_loc α) (hx : FLOOKUP (fdomsub s.regs lr) j = some x) : w.regs j = x := by
    by_cases hne : j = lr
    · simp [fdomsub,DRESTRICT,FLOOKUP,COMPL,INSERT,EMPTY,hne] at hx
    · simp [fdomsub,DRESTRICT,FLOOKUP,COMPL,INSERT,EMPTY,hne] at hx
      simpa [w,inc_pc,upd_reg,UPDATE,Ne.symm hne] using h.1 j x hx
  obtain ⟨i,j,v,hv,hp⟩ := enter hw hr hq hz hg ih he hn
  exact ⟨v,i,j,pathTrans hstep hv,hp⟩

noncomputable def tailLines (n m : Nat) (cs bs : List Nat) :
    Option (prog × Nat × Nat) → List line
  | none => []
  | some (q,a,b) =>
    let j := (flatten False q n m cs bs).2.2
    [LabAsm (Jump (Lab n j)) 0 [] 0,Label a b 0] ++ lines False q n m cs bs ++ [Label n j 0]

theorem tailInfo (L : Rules I) {a b}
    (h : I pc (tailLines n m cs bs (some (q,a,b))) code) :
    let j := (flatten False q n m cs bs).2.2
    I pc [LabAsm (Jump (Lab n j)) 0 [] 0] code ∧
    loc_to_pc n j code = some (pc+width (tailLines n m cs bs (some (q,a,b)))) ∧
    loc_to_pc a b code = some (pc+1) ∧ I (pc+1) (lines False q n m cs bs) code ∧
    pc+width (tailLines n m cs bs (some (q,a,b))) = pc+1+width (lines False q n m cs bs) := by
  simp only [tailLines] at h ⊢
  obtain ⟨h1,h2⟩ := L.split h
  obtain ⟨h3,h4⟩ := L.split h1
  have hh := (label L (fetch L h3 (by simp [is_Label])).2).1
  have hl := (label L h2).1
  have ww (j : Nat) : width [LabAsm (Jump (Lab n j)) 0 [] 0,Label a b 0] = 1 := by
    simp [width,LENGTH,FILTER,is_Label]
  simp only [widthApp,wLabel,Nat.add_zero,ww,←Nat.add_assoc] at hl h4 ⊢
  exact ⟨(L.split (xs := [_]) (ys := [_]) h3).1,hl,hh,h4,trivial⟩

theorem callLayout {a b} (top : Prop) (p : prog) (lr : Nat) (d : Nat ⊕ Nat) (n l : Nat)
    (cs bs : List Nat) (handler : Option (prog × Nat × Nat)) :
    lines top (.Call (some (p,lr,a,b)) d handler) n l cs bs =
      LabAsm (.LocValue lr (Lab a b)) 0 [] 0 :: compile_jump d :: Label a b 0 ::
        (lines False p n l cs bs ++ tailLines n (flatten False p n l cs bs).2.2 cs bs handler) := by
  rcases handler with _|⟨q,c,e⟩ <;>
    simp [lines,flatten,tailLines,appJoin,appSingle]

theorem callWidth {a b} (xs ys : List line) (pc : Nat) :
    pc + width (LabAsm (.LocValue lr (Lab a b)) 0 [] 0 :: compile_jump d :: Label a b 0 :: (xs ++ ys)) =
      pc+1+1+width xs+width ys := by
  have hh : width (LabAsm (.LocValue lr (Lab a b)) 0 [] 0 :: compile_jump d :: Label a b 0 :: (xs ++ ys)) =
      width (xs ++ ys)+1+1 := by
    cases d <;> simp [width,LENGTH,FILTER,is_Label,compile_jump]
  rw [hh,widthApp]
  omega

theorem doCall (L : Rules I) {a b : Nat}
    (ih : Earlier I (.Call (some (p,lr,a,b)) d handler) s) :
    Correct I (.Call (some (p,lr,a,b)) d handler) s := by
  intro r u top n l cs bs t he hn h ha hi ht
  rw [stackSem.evaluate_def] at he
  simp only at he
  split at he <;> try (cases he; contradiction)
  rename_i f hq
  split at he
  · cases he
    exact zeroRun h (by assumption) rfl
  rename_i hz
  let s0 := stackSem.dec_clock (stackSem.set_var lr (Loc a b) s)
  have hs0 : s0.clock < s.clock := by change s.clock - 1 < s.clock; omega
  obtain ⟨z,w,hz'⟩ : ∃ z w, evaluate (f,s0) = (z,w) := ⟨_,_,rfl⟩
  have hw : w.clock < s.clock := Nat.lt_of_le_of_lt (stackSem.evaluate_clock _ _ _ _ hz') hs0
  have heq : evaluate (f,{stackSem.set_var lr (Loc a b) s with clock := s.clock - 1}) = (z,w) := hz'
  rw [heq] at he
  have hne : z ≠ some .Error := by
    rintro rfl
    cases he
    contradiction
  rw [callLayout] at hi ⊢
  rw [callWidth]
  obtain ⟨hf,hg⟩ := fetch L hi (by simp [is_Label])
  obtain ⟨hg,hl⟩ := fetch L hg (noLabel d)
  obtain ⟨hl,hrest⟩ := label L hl
  obtain ⟨hx,hy⟩ := L.split hrest
  obtain ⟨v,i,j,hv,hpost⟩ := linked h hz hq hf hg hl (ih _ _ (.inl hs0)) hz' hne
  have hf := hv.1
  have hpref := hf.2.2.2.2.2
  apply pre hv
  rw [Args,call_args.eq_def] at ha
  simp only at ha
  rcases z with _ | z
  · cases he; contradiction
  cases z <;> try (cases he; contradiction)
  case Result x =>
    simp only at he
    split at he
    · cases he; contradiction
    rename_i hx'
    have hx'' := not_not.mp hx'
    subst x
    obtain ⟨hpc,hr⟩ := hpost.2 _ (L.loc hl hpref)
    have hret := ih p w (.inl hw) he hn hr (frameArgs hf ha.1)
      (by rw [←hpc]; exact L.keep hx hpref : I v.pc (lines False p n l cs bs) v.code)
      (tagsKeep L ht hpref)
    rw [←hpc] at hret
    rcases handler with _|⟨q,c,e⟩
    · exact hret
    · obtain ⟨hi',hl',_⟩ := tailInfo L hy
      exact afterJump L (L.keep hi' hpref) (L.loc hl' hpref) hret
  case Exception x =>
    rcases handler with _|⟨q,c,e⟩
    · cases he
      cases x <;> exact now hpost
    · simp only at he ha
      split at he
      · cases he; contradiction
      rename_i hx'
      have hx'' := not_not.mp hx'
      subst x
      obtain ⟨_,_,hl',hi',heq⟩ := tailInfo L hy
      obtain ⟨hpc,hr⟩ := hpost.2 _ (L.loc hl' hpref)
      rw [heq,hpc]
      exact ih q w (.inl hw) he hn hr (frameArgs hf ha.2.2)
        (by rw [←hpc]; exact L.keep hi' hpref) (tagsKeep L ht hpref)
  all_goals cases he
  all_goals first | exact now hpost | (rename_i x; cases x <;> exact now hpost)

end Aux.M20PartL
