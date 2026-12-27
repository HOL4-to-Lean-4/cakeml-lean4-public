import CakeML.Aux.M20PartL.Seq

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

theorem back (hz : t.clock ≠ 0)
    (hf : asm_fetch_aux t.pc t.code = some (.LabAsm (.Jump (.Lab n l)) 0 [] 0))
    (hp : loc_to_pc n l t.code = some pc) :
    Path t (upd_pc pc (labSem.dec_clock t)) := by
  apply clockStep hz
  intro j
  have hk : (more t j).clock ≠ 0 := by change t.clock+j ≠ 0; omega
  have hx : labSem.asm_fetch (more t j) = _ := hf
  rw [labSem.evaluate,if_neg hk,hx]
  simp only [labSem.get_pc_value,more,hp]

theorem loopLayout (L : Rules I) (h : I pc (lines top (.Loop p) n l cs bs) code) :
    let x := lines False p n (l+2) (l::cs) ((l+1)::bs)
    I pc x code ∧ I (pc+width x) [LabAsm (Jump (Lab n l)) 0 [] 0,Label n (l+1) 0] code ∧
    loc_to_pc n l code = some pc ∧ loc_to_pc n (l+1) code = some (pc+width x+1) ∧
    width (lines top (.Loop p) n l cs bs) = width x+1 := by
  simp only [lines,flatten,appJoin,appSingle] at h ⊢
  simp only [List.singleton_append] at h
  obtain ⟨h1,h2⟩ := L.split h
  obtain ⟨hl,hx⟩ := label L h1
  have hw (ls : List line) : width (Label n l 0::ls) = width ls := by
    simp [width,FILTER,is_Label]
  rw [hw] at h2
  have hf := (label L (fetch L h2 (by simp [is_Label])).2).1
  refine ⟨hx,h2,hl,hf,?_⟩
  rw [widthApp,widthApp,wLabel,Nat.zero_add]
  simp [width,FILTER,is_Label,LENGTH]

theorem doLoop (L : Rules I) (ih : Earlier I (.Loop p) s) : Correct I (.Loop p) s := by
  intro r u top n l cs bs t he hn h ha hi ht
  obtain ⟨hx,hj,hstart,hend,hw⟩ := loopLayout L hi
  rw [hw,←Nat.add_assoc]
  have hmore : Tags t.code n (l::cs) ((l+1)::bs) := by
    intro k hk
    by_cases h0 : k = l
    · subst k; exact ⟨_,hstart⟩
    by_cases h1 : k = l+1
    · subst k; exact ⟨_,hend⟩
    apply ht
    simp at hk ⊢
    grind
  rw [stackSem.evaluate_def] at he
  simp only at he
  obtain ⟨z,a,hp⟩ : ∃ z a, evaluate (p,s) = (z,a) := ⟨_,_,rfl⟩
  rw [hp] at he
  have hne : z ≠ some .Error := by
    rintro rfl
    simp [stackSem.cont_loop,stackSem.exit_loop] at he
    exact hn he.1.symm
  have h1 := ih p s (.inr ⟨Nat.le_refl _,by simp [stackLang.prog_size]⟩)
  obtain ⟨v,hv,hpost⟩ := h1 hp hne h (by simpa only [Args,call_args] using ha) hx hmore
  have hpr := hv.1.2.2.2.2.2
  apply pre hv
  simp only at he
  split at he
  · rename_i hc
    have hc' : Rel I a v ∧ I v.pc [LabAsm (Jump (Lab n l)) 0 [] 0] v.code := by
      rcases z with _|z
      · obtain ⟨hpc,hr⟩ := hpost
        rw [hpc]
        exact ⟨hr,L.keep (L.split (xs := [_]) (ys := [_]) hj).1 hpr⟩
      cases z <;> simp [stackSem.cont_loop] at hc
      subst_vars
      exact hpost
    split at he
    · cases he
      exact zeroRun hc'.1 (by assumption) rfl
    · rename_i hz
      have hstep := back (t := v) (by rw [cl hc'.1]; assumption)
        (fetch L hc'.2 (by simp [is_Label])).1 (L.loc hstart hpr)
      have hlt : (stackSem.dec_clock a).clock < s.clock := by
        have := stackSem.evaluate_clock _ _ _ _ hp
        unfold stackSem.dec_clock
        simp only
        omega
      apply pre hstep
      have h2 := ih (.Loop p) _ (.inl hlt)
      rw [Nat.add_assoc,← hw]
      exact h2 he hn (relPc (relDec hc'.1) t.pc) (frameArgs hv.1 ha)
        (L.keep hi hpr) (tagsKeep L ht hpr)
  · rename_i hc
    cases he
    apply now
    rcases z with _ | z
    · exact (hc True.intro).elim
    cases z <;> try exact hpost
    case Break k =>
      cases k with
      | zero =>
        obtain ⟨heq,hr⟩ := hpost.2 _ (L.loc hend hpr)
        exact ⟨heq.symm,hr⟩
      | succ k =>
        simp [stackSem.exit_loop]
        exact hpost
    case Continue k =>
      cases k with
      | zero => exact (hc rfl).elim
      | succ k =>
        simp [stackSem.exit_loop]
        exact hpost
    all_goals rename_i x; cases x <;> exact hpost

end Aux.M20PartL
