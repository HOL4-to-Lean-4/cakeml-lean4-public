import CakeML.Aux.M12PartJ.SsaCall

/-! The simulation for the whole SSA translation. The facts about renaming, the monotonicity of `every_var`
and the case of loops are hypotheses here; `word_allocProof` has them. -/

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc reg_alloc wordProps
set_option pp.structureInstances false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3

/-- The translation of `prog` is right for every renaming. -/
def Good (α C F : Type) (bits : Nat) (prog : wordLang.prog) : Prop :=
  ∀ (ssa : HOL.num_map Nat) (na : Nat) (lt : loops), smo na ssa → na % 4 = 1 →
    every_var bits (fun x => x < na) prog → lto lt →
    SSim α C F lt prog (ssa_cc_trans bits prog ssa na lt).1 ssa na
      (ssa_cc_trans bits prog ssa na lt).2.1 (ssa_cc_trans bits prog ssa na lt).2.2

theorem good_if {α C F : Type} (K : Facts α C F) (bits : Nat)
    (hmono : ∀ (p : wordLang.prog) (m n : Nat), m ≤ n → every_var bits (fun x => x < m) p → every_var bits (fun x => x < n) p)
    (c : asm.cmp) (r : Nat) (ri : asm.reg_imm) (p q : wordLang.prog) (hp : Good α C F bits p) (hq : Good α C F bits q) :
    Good α C F bits (.If c r ri p q) := by
  intro ssa na lt hm ha hv hlt
  obtain ⟨_,_,v1,v2⟩ := hv
  obtain ⟨b1,b2,b3⟩ := K.props bits p ssa na lt _ _ _ rfl ⟨hm,ha⟩
  obtain ⟨c1,c2,c3⟩ := K.props bits q ssa (ssa_cc_trans bits p ssa na lt).2.2 lt _ _ _ rfl ⟨smo_more hm b1,b2⟩
  have h1 := hp ssa na lt hm ha v1 hlt
  have h2 := hq ssa (ssa_cc_trans bits p ssa na lt).2.2 lt (smo_more hm b1) b2 (hmono _ _ _ b1 v2) hlt
  let t2 := ssa_cc_trans bits p ssa na lt
  let t3 := ssa_cc_trans bits q ssa t2.2.2 lt
  let fx := fix_inconsistencies (mk_prio t2.1 t3.1) t2.2.1 t3.2.1 t3.2.2
  have g1 : SSim α C F lt p (.Seq t2.1 fx.1) ssa na fx.2.2.2 fx.2.2.1 :=
    ssim_cons h1 (fun st cst h => K.fixL t3.2.2 t2.2.1 t3.2.1 (mk_prio t2.1 t3.1) ⟨c2,smo_more b3 c1⟩ st cst (slr_more h c1))
  have g2 : SSim α C F lt q (.Seq t3.1 fx.2.1) ssa t2.2.2 fx.2.2.2 fx.2.2.1 :=
    ssim_cons h2 (fun st cst h => K.fixR t3.2.2 t2.2.1 t3.2.1 (mk_prio t2.1 t3.1) ⟨c2,c3⟩ st cst h)
  have g := ssim_if b1 c r ri g1 g2
  cases ri <;> exact g

theorem good_call {α C F : Type} (K : Facts α C F) (bits : Nat)
    (hmono : ∀ (p : wordLang.prog) (m n : Nat), m ≤ n → every_var bits (fun x => x < m) p → every_var bits (fun x => x < n) p)
    (rets : List Nat) (names : wordLang.cutsets) (rh : wordLang.prog) (l1 l2 : Nat) (dest : Option Nat) (args : List Nat)
    (h : Option (Nat × wordLang.prog × Nat × Nat)) (hr : Good α C F bits rh)
    (he : ∀ n hp a b, h = some (n,hp,a,b) → Good α C F bits hp) :
    Good α C F bits (.Call (some (rets,names,rh,l1,l2)) dest args h) := by
  intro ssa na lt hm ha hv hlt
  obtain ⟨m5,m6,m7⟩ := restore_names K hm ha names
  let R := list_next_var_rename rets (rmov ssa na names).2.1 (rmov ssa na names).2.2
  obtain ⟨r1,r2,_,r4⟩ := K.list_props rets (rmov ssa na names).2.1 (rmov ssa na names).2.2 _ _ _ rfl ⟨Or.inl m6,m5⟩
  have r2 := r2 m6
  have hle : na ≤ R.2.2 := Nat.le_trans (Nat.le_trans (Nat.le_add_right na 4) m7) r1
  let t2 := ssa_cc_trans bits rh R.2.1 R.2.2 lt
  obtain ⟨b1,b2,b3⟩ := K.props bits rh R.2.1 R.2.2 lt _ _ _ rfl ⟨r4,r2⟩
  cases h with
  | none =>
    obtain ⟨_,v1,_,v3,_⟩ := hv
    have h1 : SSim α C F lt rh t2.1 R.2.1 R.2.2 t2.2.1 t2.2.2 := hr R.2.1 R.2.2 lt r4 r2 (hmono _ _ _ hle v3) hlt
    exact ssim_call K hm ha rets names rh _ l1 l2 dest args none none t2.2.1 t2.2.2
      (fun hd => back_sim K hm ha names rets ((Aux.EVERY_iff _ _).mp v1) hd _ (Nat.le_refl _) m6 h1) trivial
  | some h =>
    obtain ⟨n,hp,l1',l2'⟩ := h
    obtain ⟨_,v1,_,v3,v4,v5⟩ := hv
    have h1 : SSim α C F lt rh t2.1 R.2.1 R.2.2 t2.2.1 t2.2.2 := hr R.2.1 R.2.2 lt r4 r2 (hmono _ _ _ hle v3) hlt
    have hnb : (rmov ssa na names).2.2 ≤ t2.2.2 := Nat.le_trans r1 b1
    have b2' : t2.2.2 % 4 = 1 := b2
    let s3 := sptree.insert n t2.2.2 (rmov ssa na names).2.1
    have k1 : smo (t2.2.2+4) s3 := smo_set (smo_more m5 hnb) b2'
    have k2 : (t2.2.2+4) % 4 = 1 := by omega
    let t3 := ssa_cc_trans bits hp s3 (t2.2.2+4) lt
    have h2 : SSim α C F lt hp t3.1 s3 (t2.2.2+4) t3.2.1 t3.2.2 :=
      he n hp l1' l2' rfl s3 (t2.2.2+4) lt k1 k2
        (hmono _ _ _ (Nat.le_trans (Nat.le_trans hle b1) (Nat.le_add_right _ 4)) v5) hlt
    obtain ⟨c1,c2,c3⟩ := K.props bits hp s3 (t2.2.2+4) lt _ _ _ rfl ⟨k1,k2⟩
    have c1' : t2.2.2 ≤ t3.2.2 := Nat.le_trans (Nat.le_add_right _ 4) c1
    let mr : wordLang.prog := .Seq (rmov ssa na names).1 (.Seq (.Move 1 (R.1.zip (rets.mapIdx fun i _ => 2*(i+1)))) t2.1)
    let me : wordLang.prog := .Seq (rmov ssa na names).1 (.Seq (.Move 1 [(t2.2.2,2)]) t3.1)
    let fx := fix_inconsistencies (mk_prio mr me) t2.2.1 t3.2.1 t3.2.2
    have g1 : rets.Nodup → Back α C F lt ssa na names rets (rets.mapIdx fun i _ => 2*(i+1)) rh (.Seq mr fx.1) fx.2.2.2 fx.2.2.1 :=
      fun hd => back_cons (back_sim K hm ha names rets ((Aux.EVERY_iff _ _).mp v1) hd _ (Nat.le_refl _) m6 h1)
        (fun st cst h => K.fixL t3.2.2 t2.2.1 t3.2.1 (mk_prio mr me) ⟨c2,smo_more b3 c1'⟩ st cst (slr_more h c1'))
    have g2 : Back α C F lt ssa na names [n] [2] hp (.Seq me fx.2.1) fx.2.2.2 fx.2.2.1 :=
      back_cons (p' := me) (back_sim K hm ha names [n] (by simpa using v4) (by simp) t2.2.2 hnb b2' h2)
        (fun st cst h => K.fixR t3.2.2 t2.2.1 t3.2.1 (mk_prio mr me) ⟨c2,c3⟩ st cst h)
    exact ssim_call K hm ha rets names rh _ l1 l2 dest args (some (n,hp,l1',l2')) (some (2,.Seq me fx.2.1,l1',l2'))
      fx.2.2.2 fx.2.2.1 g1 ⟨rfl,rfl,rfl,g2⟩

theorem ssa_main {α C F : Type} (K : Facts α C F) (bits : Nat) (hb : bits = HOL.dimindex α)
    (hmono : ∀ (p : wordLang.prog) (m n : Nat), m ≤ n → every_var bits (fun x => x < m) p → every_var bits (fun x => x < n) p)
    (hloop : ∀ names body exits, Good α C F bits body → Good α C F bits (.Loop names body exits)) :
    ∀ (fuel : Nat) (prog : wordLang.prog), sizeOf prog ≤ fuel → Good α C F bits prog := by
  intro fuel
  induction fuel with
  | zero => intro prog hsz; cases prog <;> simp at hsz
  | succ fuel ih =>
    intro prog hsz
    cases prog with
    | If c r ri p q => exact good_if K bits hmono c r ri p q (ih p (by simp at hsz; omega)) (ih q (by simp at hsz; omega))
    | Loop names body exits => exact hloop names body exits (ih body (by simp at hsz; omega))
    | Call r dest args h =>
      cases r with
      | none => intro ssa na lt hm ha hv hlt; exact ssim_call_none bits dest args h
      | some r =>
        obtain ⟨rets,names,rh,l1,l2⟩ := r
        apply good_call K bits hmono rets names rh l1 l2 dest args h (ih rh (by simp at hsz; omega))
        rintro n hp a b rfl
        exact ih hp (by simp at hsz; omega)
    | Skip => intro ssa na lt hm ha hv hlt; exact ssim_skip _ _ _ _ _ _
    | Move pri ls => intro ssa na lt hm ha hv hlt; exact ssim_move K bits hm ha pri ls hv
    | Inst i => intro ssa na lt hm ha hv hlt; exact ssim_inst K bits hb hm ha i hv
    | Assign n e => intro ssa na lt hm ha hv hlt; exact ssim_assign K hm n e hv.1
    | Store e n => intro ssa na lt hm ha hv hlt; exact ssim_store K n e
    | Get n name => intro ssa na lt hm ha hv hlt; exact ssim_get hm n name hv
    | OpCurrHeap b n src => intro ssa na lt hm ha hv hlt; exact ssim_heap K hm b n src hv.1
    | LocValue r l => intro ssa na lt hm ha hv hlt; exact ssim_locvalue hm r l hv
    | «Set» name e => intro ssa na lt hm ha hv hlt; exact ssim_set K name e
    | PtrEq a b c tw fw => intro ssa na lt hm ha hv hlt; exact ssim_ptreq hm a b c tw fw hv.1
    | StoreConsts a b c d ws => intro ssa na lt hm ha hv hlt; exact ssim_consts hm ha a b c d ws hv.2.2.1 hv.2.2.2
    | ShareInst op v e => intro ssa na lt hm ha hv hlt; exact ssim_share K bits hm op v e hv.1
    | Raise n => intro ssa na lt hm ha hv hlt; exact ssim_raise n
    | Return n ns => intro ssa na lt hm ha hv hlt; exact ssim_return bits hm n ns
    | Tick => intro ssa na lt hm ha hv hlt; exact ssim_tick _ _ _ _ _ _
    | DataBufferWrite a b => intro ssa na lt hm ha hv hlt; exact ssim_dbw a b
    | FFI i a b c d names => intro ssa na lt hm ha hv hlt; exact ssim_ffi K bits hm ha i a b c d names
    | Install a b c d e names => intro ssa na lt hm ha hv hlt; exact ssim_install K bits hm ha a b c d e names hv.1
    | Alloc n names => intro ssa na lt hm ha hv hlt; exact ssim_alloc K bits hm ha n names
    | Break n =>
      intro ssa na lt hm ha hv hlt
      have h := ssim_break K bits (ssa := ssa) (na := na) hlt n
      have e : (ssa_cc_trans bits (.Break n) ssa na lt).2 = (ssa,na) := by simp only [ssa_cc_trans]; split <;> rfl
      rw [e]; exact h
    | Continue n =>
      intro ssa na lt hm ha hv hlt
      have h := ssim_continue K bits (ssa := ssa) (na := na) hlt n
      have e : (ssa_cc_trans bits (.Continue n) ssa na lt).2 = (ssa,na) := by simp only [ssa_cc_trans]; split <;> rfl
      rw [e]; exact h
    | MustTerminate p => intro ssa na lt hm ha hv hlt; exact ssim_must (ih p (by simp at hsz; omega) ssa na lt hm ha hv hlt)
    | Seq p q =>
      intro ssa na lt hm ha hv hlt
      obtain ⟨b1,b2,b3⟩ := K.props bits p ssa na lt _ _ _ rfl ⟨hm,ha⟩
      exact ssim_seq (ih p (by simp at hsz; omega) ssa na lt hm ha hv.1 hlt)
        (ih q (by simp at hsz; omega) _ _ lt b3 b2 (hmono _ _ _ b1 hv.2) hlt)

/-! ### Between `SSim` and the form of the statements in `word_allocProof` -/

theorem good_run {α C F : Type} {bits : Nat} {prog : wordLang.prog} (h : Good α C F bits prog)
    (st cst : state α C F) (ssa : HOL.num_map Nat) (na : Nat) (lt : loops) (hw : wrel st cst)
    (hl : slr na ssa st.locals cst.locals) (hm : smo na ssa) (ha : na % 4 = 1)
    (hv : every_var bits (fun x => x < na) prog) (hlt : lto lt) :
    ∃ q, (evaluate (prog,{st with permute := q})).1 = some .Error ∨
      ((evaluate (prog,{st with permute := q})).1 = (evaluate ((ssa_cc_trans bits prog ssa na lt).1,cst)).1 ∧
        wrel (evaluate (prog,{st with permute := q})).2 (evaluate ((ssa_cc_trans bits prog ssa na lt).1,cst)).2 ∧
        post lt (evaluate (prog,{st with permute := q})).1 (ssa_cc_trans bits prog ssa na lt).2.1
          (ssa_cc_trans bits prog ssa na lt).2.2 (evaluate (prog,{st with permute := q})).2.locals
          (evaluate ((ssa_cc_trans bits prog ssa na lt).1,cst)).2.locals) := by
  obtain ⟨q,h⟩ := h ssa na lt hm ha hv hlt st cst.locals cst.permute hl
  refine ⟨q,h.imp id ?_⟩
  rintro ⟨l',q',h1,h2⟩
  rw [← wrel_eq hw] at h1
  rw [h1]
  exact ⟨rfl,wrel_with _ _ _,h2⟩

theorem ssim_of_run {α C F : Type} {lt : loops} {p : wordLang.prog} {st : state α C F} {tp : wordLang.prog × state α C F}
    {ssa' : HOL.num_map Nat} {na' : Nat}
    (h : ∃ q, (evaluate (p,{st with permute := q})).1 = some .Error ∨
      ((evaluate (p,{st with permute := q})).1 = (evaluate tp).1 ∧ wrel (evaluate (p,{st with permute := q})).2 (evaluate tp).2 ∧
        post lt (evaluate (p,{st with permute := q})).1 ssa' na' (evaluate (p,{st with permute := q})).2.locals (evaluate tp).2.locals)) :
    ∃ q, (evaluate (p,{st with permute := q})).1 = some .Error ∨
      ∃ l' q', evaluate tp = ((evaluate (p,{st with permute := q})).1,
          {(evaluate (p,{st with permute := q})).2 with locals := l', permute := q'}) ∧
        post lt (evaluate (p,{st with permute := q})).1 ssa' na' (evaluate (p,{st with permute := q})).2.locals l' := by
  obtain ⟨q,h⟩ := h
  refine ⟨q,h.imp id ?_⟩
  rintro ⟨h1,h2,h3⟩
  exact ⟨(evaluate tp).2.locals,(evaluate tp).2.permute,Prod.ext h1.symm (wrel_eq h2),h3⟩

end Aux.M12PartJ
