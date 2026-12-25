import CakeML.Aux.M12PartJ.SsaDefs

/-! The SSA translation of instructions. -/

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc reg_alloc wordProps
set_option pp.structureInstances false

theorem get_vars_cons {α C F : Type} (a : Nat) (ls : List Nat) (s : state α C F) (x : word_loc α) (xs : List (word_loc α)) :
    get_vars (a::ls) s = some (x::xs) ↔ sptree.lookup a s.locals = some x ∧ get_vars ls s = some xs := by
  simp only [get_vars,get_var]
  cases sptree.lookup a s.locals <;> cases get_vars ls s <;> simp

theorem get_vars_nil {α C F : Type} (s : state α C F) (xs : List (word_loc α)) :
    get_vars [] s = some xs ↔ xs = [] := by
  simp only [get_vars,Option.some.injEq]
  exact eq_comm

theorem inst_ev {α C F : Type} {i : asm.inst} {s t : state α C F} (h : inst i s = some t) :
    evaluate (.Inst i,s) = (none,t) := by rw [evaluate,h]

theorem run3 {α C F : Type} {p : wordLang.prog} {i : asm.inst} {q : wordLang.prog} {s s1 s2 s3 : state α C F}
    (h1 : evaluate (p,s) = (none,s1)) (h2 : inst i s1 = some s2) (h3 : evaluate (q,s2) = (none,s3))
    (c1 : s1.clock = s.clock) (d1 : s1.termdep = s.termdep) (c2 : s2.clock = s1.clock) (d2 : s2.termdep = s1.termdep) :
    evaluate (.Seq p (.Seq (.Inst i) q),s) = (none,s3) := by
  rw [seq_none _ h1 c1 d1,seq_none _ (inst_ev h2) c2 d2,h3]

theorem run2 {α C F : Type} {i : asm.inst} {q : wordLang.prog} {s s2 s3 : state α C F}
    (h2 : inst i s = some s2) (h3 : evaluate (q,s2) = (none,s3))
    (c2 : s2.clock = s.clock) (d2 : s2.termdep = s.termdep) :
    evaluate (.Seq (.Inst i) q,s) = (none,s3) := by
  rw [seq_none _ (inst_ev h2) c2 d2,h3]

theorem slr_set2 {β : Type} {na n m : Nat} {ssa : HOL.num_map Nat} {s t t' : HOL.num_map β} (w v : β)
    (h : slr na ssa s t) (hm : smo na ssa) (ha : na % 4 = 1) (hn : n < na) (hk : m < na)
    (he : ∀ y, y % 2 ≠ 0 → sptree.lookup y t' =
      if y = na+4 then some v else if y = na then some w else sptree.lookup y t) :
    slr (na+4+4) (sptree.insert m (na+4) (sptree.insert n na ssa)) (sptree.insert m v (sptree.insert n w s)) t' := by
  have h1 := slr_set w h hm hn
  have m1 := smo_set (n := n) hm ha
  have h2 := slr_set v h1 m1 (show m < na+4 by omega)
  apply slr_tgt h2 (smo_set (n := m) m1 (by omega))
  intro y hy _
  rw [he y hy]
  simp only [Aux.lookup_insert]

/-- An instruction that assigns an expression. -/
theorem sim_assign {α C F : Type} (K : Facts α C F) {lt : loops} {ssa : HOL.num_map Nat} {na r : Nat} (hm : smo na ssa)
    (hr : r < na) {p p' : wordLang.prog} {e : wordLang.exp}
    (h : ∀ s : state α C F, evaluate (p,s) = match word_exp s e with | some w => (none,set_var r w s) | none => (some .Error,s))
    (h' : ∀ s : state α C F, evaluate (p',s) =
      match word_exp s (ssa_cc_trans_exp ssa e) with | some w => (none,set_var na w s) | none => (some .Error,s)) :
    SSim α C F lt p p' ssa na (sptree.insert r na ssa) (na+4) := by
  apply ssim_none
  intro st l hl
  rw [h,h']
  cases hw : word_exp st e with
  | none => exact Or.inl rfl
  | some w =>
    rw [facts_exp K hl hw]
    exact Or.inr ⟨set_var r w st,sptree.insert na w l,rfl,rfl,slr_set w hl hm hr⟩

theorem inst_assign {α C F : Type} (r : Nat) (e : wordLang.exp) (i : asm.inst)
    (h : ∀ s : state α C F, inst i s = assign r e s) (s : state α C F) :
    evaluate (.Inst i,s) = match word_exp s e with | some w => (none,set_var r w s) | none => (some .Error,s) := by
  rw [evaluate,h,assign]
  cases word_exp s e <;> rfl

/-- A read of a source variable on the target side. -/
theorem read_tgt {β : Type} {na : Nat} {ssa : HOL.num_map Nat} {s t : HOL.num_map β} (h : slr na ssa s t)
    (hm : smo na ssa) {x : Nat} {v : β} (hv : sptree.lookup x s = some v) :
    sptree.lookup (option_lookup ssa x) t = some v ∧ option_lookup ssa x % 2 ≠ 0 ∧ option_lookup ssa x < na :=
  ⟨slr_get h hv,slr_opt h hm hv⟩

theorem inst_error {α C F : Type} {i : asm.inst} {s : state α C F} (h : inst i s = none) :
    (evaluate (.Inst i,s)).1 = some .Error := by rw [evaluate,h]

theorem sim_arith {α C F : Type} (K : Facts α C F) (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat}
    {na : Nat} (hm : smo na ssa) (ha : na % 4 = 1) (a : asm.arith)
    (hv : every_var_inst bits (fun x => x < na) (.Arith a)) :
    SSim α C F lt (.Inst (.Arith a)) (ssa_cc_trans_inst bits (.Arith a) ssa na).1 ssa na
      (ssa_cc_trans_inst bits (.Arith a) ssa na).2.1 (ssa_cc_trans_inst bits (.Arith a) ssa na).2.2 := by
  have ho : ∀ x : Nat, x % 2 ≠ 0 → x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 6 ∧ x ≠ 8 := by intro x hx; omega
  cases a with
  | Binop b r1 r2 ri =>
    cases ri with
    | Reg r3 =>
      refine sim_assign K hm hv.1 (inst_assign r1 (.Op b [.Var r2,.Var r3]) _ (fun _ => rfl)) ?_
      simp only [ssa_cc_trans_exp,List.map_cons,List.map_nil]
      exact inst_assign na _ _ (fun _ => rfl)
    | Imm j =>
      refine sim_assign K hm hv.1 (inst_assign r1 (.Op b [.Var r2,.Const j]) _ (fun _ => rfl)) ?_
      simp only [ssa_cc_trans_exp,List.map_cons,List.map_nil]
      exact inst_assign na _ _ (fun _ => rfl)
  | Shift b r1 r2 ri =>
    cases ri with
    | Imm j =>
      refine sim_assign K hm hv.1 (inst_assign r1 (.Shift b (.Var r2) (.Const j)) _ (fun _ => rfl)) ?_
      simp only [ssa_cc_trans_exp]
      exact inst_assign na _ _ (fun _ => rfl)
    | Reg r3 =>
      apply ssim_none
      intro st l hl
      rw [inst_assign r1 (.Shift b (.Var r2) (.Var r3)) _ (fun _ => rfl)]
      cases hw : word_exp st (.Shift b (.Var r2) (.Var r3)) with
      | none => exact Or.inl rfl
      | some w =>
        refine Or.inr ⟨set_var r1 w st,sptree.insert na w (sptree.insert 8
          ((sptree.lookup r3 st.locals).getD (.Word 0)) l),rfl,?_,?_⟩
        · simp only [word_exp,get_var] at hw
          split at hw
          next x1 x2 h2 h3 =>
            injection h3 with e1 e2
            obtain ⟨t2,o2,_⟩ := read_tgt hl hm e1
            obtain ⟨t3,o3,_⟩ := read_tgt hl hm e2
            simp only [ssa_cc_trans_inst,next_var_rename]
            rw [seq_none_loc _ (move1_eq 1 8 _ {st with locals := l} _ t3)]
            apply inst_ev
            simp only [inst,assign,word_exp,get_var,Aux.lookup_insert,if_neg (ho _ o2).2.2.2,t2,if_true,hw,Option.map_some,e2,
              Option.getD_some]
            rfl
          next => cases hw
        · apply slr_tgt (slr_set w hl hm hv.1) (smo_set (n := r1) hm ha)
          intro y hy _
          simp only [Aux.lookup_insert,if_neg (ho y hy).2.2.2]
  | Div r1 r2 r3 =>
    apply ssim_none
    intro st l hl
    cases hi : inst (.Arith (.Div r1 r2 r3)) st with
    | none => exact Or.inl (inst_error hi)
    | some s1 =>
      rw [inst_ev hi]
      simp only [inst] at hi
      split at hi
      case h_2 => cases hi
      rename_i q w hg
      split at hi
      next => cases hi
      next hq =>
      cases hi
      simp only [get_vars_cons] at hg
      obtain ⟨t3,o3,_⟩ := read_tgt hl hm hg.1
      obtain ⟨t2,o2,_⟩ := read_tgt hl hm hg.2.1
      refine Or.inr ⟨_,_,rfl,?_,slr_set _ hl hm hv.1⟩
      apply inst_ev
      simp only [inst,get_vars,get_var,t2,t3,if_neg hq]
      rfl
  | AddCarry r1 r2 r3 r4 =>
    apply ssim_none
    intro st l hl
    cases hi : inst (.Arith (.AddCarry r1 r2 r3 r4)) st with
    | none => exact Or.inl (inst_error hi)
    | some s1 =>
      rw [inst_ev hi]
      simp only [inst] at hi
      split at hi
      case h_2 => cases hi
      rename_i x y c hg
      cases hi
      simp only [get_vars_cons] at hg
      obtain ⟨t2,o2,_⟩ := read_tgt hl hm hg.1
      obtain ⟨t3,o3,_⟩ := read_tgt hl hm hg.2.1
      obtain ⟨t4,o4,_⟩ := read_tgt hl hm hg.2.2.1
      refine Or.inr ⟨_,_,rfl,run3 (move1_eq 1 0 _ {st with locals := l} _ t4)
        (s2 := set_var 0 (.Word (word_add_carry x y c).2) (set_var na (.Word (word_add_carry x y c).1)
          {st with locals := sptree.insert 0 (.Word c) l})) ?_
        (move1_eq 1 _ 0 _ (.Word (word_add_carry x y c).2) (Aux.lookup_insert_same _ _ _)) rfl rfl rfl rfl,?_⟩
      · simp only [inst,get_vars,get_var,Aux.lookup_insert,if_neg (ho _ o2).1,if_neg (ho _ o3).1,t2,t3,if_true]
      · apply slr_set2 _ _ hl hm ha hv.1 hv.2.2.2
        intro y hy
        simp only [set_var,Aux.lookup_insert,if_neg (ho y hy).1]
  | AddOverflow r1 r2 r3 r4 =>
    apply ssim_none
    intro st l hl
    cases hi : inst (.Arith (.AddOverflow r1 r2 r3 r4)) st with
    | none => exact Or.inl (inst_error hi)
    | some s1 =>
      rw [inst_ev hi]
      simp only [inst] at hi
      split at hi
      case h_2 => cases hi
      rename_i x y hg
      cases hi
      simp only [get_vars_cons] at hg
      obtain ⟨t2,o2,_⟩ := read_tgt hl hm hg.1
      obtain ⟨t3,o3,_⟩ := read_tgt hl hm hg.2.1
      refine Or.inr ⟨_,_,rfl,run2 (s2 := set_var 0 (.Word (if HOL.w2i (x+y) ≠ HOL.w2i x + HOL.w2i y then HOL.n2w 1 else HOL.n2w 0))
          (set_var na (.Word (x+y)) {st with locals := l})) (by simp only [inst,get_vars,get_var,t2,t3])
        (move1_eq 1 _ 0 _ _ (Aux.lookup_insert_same _ _ _)) rfl rfl,?_⟩
      apply slr_set2 _ _ hl hm ha hv.1 hv.2.2.2
      intro y hy
      simp only [set_var,Aux.lookup_insert,if_neg (ho y hy).1]
  | SubOverflow r1 r2 r3 r4 =>
    apply ssim_none
    intro st l hl
    cases hi : inst (.Arith (.SubOverflow r1 r2 r3 r4)) st with
    | none => exact Or.inl (inst_error hi)
    | some s1 =>
      rw [inst_ev hi]
      simp only [inst] at hi
      split at hi
      case h_2 => cases hi
      rename_i x y hg
      cases hi
      simp only [get_vars_cons] at hg
      obtain ⟨t2,o2,_⟩ := read_tgt hl hm hg.1
      obtain ⟨t3,o3,_⟩ := read_tgt hl hm hg.2.1
      refine Or.inr ⟨_,_,rfl,run2 (s2 := set_var 0 (.Word (if HOL.w2i (x-y) ≠ HOL.w2i x - HOL.w2i y then HOL.n2w 1 else HOL.n2w 0))
          (set_var na (.Word (x-y)) {st with locals := l})) (by simp only [inst,get_vars,get_var,t2,t3])
        (move1_eq 1 _ 0 _ _ (Aux.lookup_insert_same _ _ _)) rfl rfl,?_⟩
      apply slr_set2 _ _ hl hm ha hv.1 hv.2.2.2
      intro y hy
      simp only [set_var,Aux.lookup_insert,if_neg (ho y hy).1]
  | IMul r1 r2 r3 r4 =>
    apply ssim_none
    intro st l hl
    cases hi : inst (.Arith (.IMul r1 r2 r3 r4)) st with
    | none => exact Or.inl (inst_error hi)
    | some s1 =>
      rw [inst_ev hi]
      simp only [inst] at hi
      split at hi
      case h_2 => cases hi
      rename_i x y hg
      cases hi
      simp only [get_vars_cons] at hg
      obtain ⟨t2,o2,_⟩ := read_tgt hl hm hg.1
      obtain ⟨t3,o3,_⟩ := read_tgt hl hm hg.2.1
      refine Or.inr ⟨_,_,rfl,run2 (s2 := set_var 0 (.Word (if HOL.w2i (x*y) ≠ HOL.w2i x * HOL.w2i y then HOL.n2w 1 else HOL.n2w 0))
          (set_var na (.Word (x*y)) {st with locals := l})) (by simp only [inst,get_vars,get_var,t2,t3])
        (move1_eq 1 _ 0 _ _ (Aux.lookup_insert_same _ _ _)) rfl rfl,?_⟩
      apply slr_set2 _ _ hl hm ha hv.1 hv.2.2.2
      intro y hy
      simp only [set_var,Aux.lookup_insert,if_neg (ho y hy).1]
  | LongMul r1 r2 r3 r4 =>
    apply ssim_none
    intro st l hl
    cases hi : inst (.Arith (.LongMul r1 r2 r3 r4)) st with
    | none => exact Or.inl (inst_error hi)
    | some s1 =>
      rw [inst_ev hi]
      simp only [inst] at hi
      split at hi
      case h_2 => cases hi
      rename_i x y hg
      cases hi
      simp only [get_vars_cons] at hg
      obtain ⟨t2,o2,_⟩ := read_tgt hl hm hg.1
      obtain ⟨t3,o3,_⟩ := read_tgt hl hm hg.2.1
      refine Or.inr ⟨_,_,rfl,run3 (move2_eq 1 0 _ 4 _ {st with locals := l} _ _ (by decide) t2 t3)
        (s2 := set_var 0 (.Word (HOL.n2w (HOL.w2n x * HOL.w2n y)))
          (set_var 6 (.Word (HOL.n2w (HOL.w2n x * HOL.w2n y / HOL.dimword α)))
            {st with locals := sptree.insert 0 (.Word x) (sptree.insert 4 (.Word y) l)}))
        (by simp only [inst,get_vars,get_var,Aux.lookup_insert,if_true,if_neg (show (4:Nat) ≠ 0 by decide)])
        (move2_eq 1 _ 0 _ 6 _ _ _ (by omega) (Aux.lookup_insert_same _ _ _)
          ((Aux.lookup_insert_ne _ _ _ _ (by decide)).trans (Aux.lookup_insert_same _ _ _))) rfl rfl rfl rfl,?_⟩
      apply slr_set2 _ _ hl hm ha hv.1 hv.2.1
      intro y hy
      simp only [set_var,Aux.lookup_insert,if_neg (ho y hy).1,if_neg (ho y hy).2.1,if_neg (ho y hy).2.2.1]
  | LongDiv r1 r2 r3 r4 r5 =>
    apply ssim_none
    intro st l hl
    cases hi : inst (.Arith (.LongDiv r1 r2 r3 r4 r5)) st with
    | none => exact Or.inl (inst_error hi)
    | some s1 =>
      rw [inst_ev hi]
      simp only [inst] at hi
      split at hi
      case h_2 => cases hi
      rename_i x y d hg
      split at hi
      next => cases hi
      next hq =>
      cases hi
      simp only [get_vars_cons] at hg
      obtain ⟨t3,o3,_⟩ := read_tgt hl hm hg.1
      obtain ⟨t4,o4,_⟩ := read_tgt hl hm hg.2.1
      obtain ⟨t5,o5,_⟩ := read_tgt hl hm hg.2.2.1
      refine Or.inr ⟨_,_,rfl,run3 (move2_eq 1 6 _ 0 _ {st with locals := l} _ _ (by decide) t3 t4)
        (s2 := set_var 0 (.Word (HOL.n2w ((HOL.w2n x * HOL.dimword α + HOL.w2n y) / HOL.w2n d)))
          (set_var 6 (.Word (HOL.n2w ((HOL.w2n x * HOL.dimword α + HOL.w2n y) % HOL.w2n d)))
            {st with locals := sptree.insert 6 (.Word x) (sptree.insert 0 (.Word y) l)}))
        (by simp only [inst,get_vars,get_var,Aux.lookup_insert,if_true,if_neg (show (0:Nat) ≠ 6 by decide),
              if_neg (ho _ o5).1,if_neg (ho _ o5).2.2.1,t5,if_neg hq])
        (move2_eq 1 _ 6 _ 0 _ _ _ (by omega)
          ((Aux.lookup_insert_ne _ _ _ _ (by decide)).trans (Aux.lookup_insert_same _ _ _))
          (Aux.lookup_insert_same _ _ _)) rfl rfl rfl rfl,?_⟩
      apply slr_set2 _ _ hl hm ha hv.2.1 hv.1
      intro y hy
      simp only [set_var,Aux.lookup_insert,if_neg (ho y hy).1,if_neg (ho y hy).2.2.1]
      grind
  | IDiv r1 r2 r3 r4 =>
    apply ssim_none
    intro st l hl
    cases hi : inst (.Arith (.IDiv r1 r2 r3 r4)) st with
    | none => exact Or.inl (inst_error hi)
    | some s1 =>
      rw [inst_ev hi]
      simp only [inst] at hi
      split at hi
      case h_2 => cases hi
      rename_i x y hg
      split at hi
      next => cases hi
      next hq =>
      split at hi
      case isFalse => cases hi
      rename_i hq2
      cases hi
      simp only [get_vars_cons] at hg
      obtain ⟨t3,o3,_⟩ := read_tgt hl hm hg.1
      obtain ⟨t4,o4,_⟩ := read_tgt hl hm hg.2.1
      refine Or.inr ⟨_,_,rfl,run3 (move1_eq 1 0 _ {st with locals := l} _ t3)
        (s2 := set_var 0 (.Word (HOL.i2w (HOL.int_quot (HOL.w2i x) (HOL.w2i y))))
          (set_var 6 (.Word (HOL.i2w (HOL.int_rem (HOL.w2i x) (HOL.w2i y))))
            {st with locals := sptree.insert 0 (.Word x) l}))
        (by simp only [inst,get_vars,get_var,Aux.lookup_insert,if_true,
              if_neg (ho _ o4).1,t4,if_neg hq,if_pos hq2])
        (move2_eq 1 _ 6 _ 0 _ _ _ (by omega)
          ((Aux.lookup_insert_ne _ _ _ _ (by decide)).trans (Aux.lookup_insert_same _ _ _))
          (Aux.lookup_insert_same _ _ _)) rfl rfl rfl rfl,?_⟩
      apply slr_set2 _ _ hl hm ha hv.2.1 hv.1
      intro y hy
      simp only [set_var,Aux.lookup_insert,if_neg (ho y hy).1,if_neg (ho y hy).2.2.1]
      grind

/-- One instruction against one instruction, one register assigned. -/
theorem sim_set1 {α C F : Type} {lt : loops} {ssa : HOL.num_map Nat} {na r : Nat} (hm : smo na ssa) (hr : r < na)
    {i i' : asm.inst}
    (h : ∀ (st : state α C F) (l : HOL.num_map (word_loc α)), slr na ssa st.locals l → ∀ s1, inst i st = some s1 →
      ∃ w, s1 = set_var r w st ∧ inst i' {st with locals := l} = some (set_var na w {st with locals := l})) :
    SSim α C F lt (.Inst i) (.Inst i') ssa na (sptree.insert r na ssa) (na+4) := by
  apply ssim_none
  intro st l hl
  cases hi : inst i st with
  | none => exact Or.inl (inst_error hi)
  | some s1 =>
    obtain ⟨w,rfl,h2⟩ := h st l hl s1 hi
    exact Or.inr ⟨_,sptree.insert na w l,inst_ev hi,inst_ev h2,slr_set w hl hm hr⟩

/-- One instruction against one instruction, no register assigned. -/
theorem sim_set0 {α C F : Type} {lt : loops} {ssa : HOL.num_map Nat} {na : Nat} {i i' : asm.inst}
    (h : ∀ (st : state α C F) (l : HOL.num_map (word_loc α)), slr na ssa st.locals l → ∀ s1, inst i st = some s1 →
      s1.locals = st.locals ∧ inst i' {st with locals := l} = some {s1 with locals := l}) :
    SSim α C F lt (.Inst i) (.Inst i') ssa na ssa na := by
  apply ssim_none
  intro st l hl
  cases hi : inst i st with
  | none => exact Or.inl (inst_error hi)
  | some s1 =>
    obtain ⟨h1,h2⟩ := h st l hl s1 hi
    exact Or.inr ⟨_,l,inst_ev hi,inst_ev h2,by rw [h1]; exact hl⟩

theorem addr_tgt {α C F : Type} (K : Facts α C F) {st : state α C F} {l : HOL.num_map (word_loc α)}
    {ssa : HOL.num_map Nat} {na : Nat} (h : slr na ssa st.locals l) {a : Nat} {c : Int} {w : word_loc α}
    (hw : word_exp st (.Op .Add [.Var a,.Const c]) = some w) :
    word_exp {st with locals := l} (.Op .Add [.Var (option_lookup ssa a),.Const c]) = some w := by
  have := facts_exp K h hw
  simpa only [ssa_cc_trans_exp,List.map_cons,List.map_nil] using this

theorem sim_mem {α C F : Type} (K : Facts α C F) (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat}
    {na : Nat} (hm : smo na ssa) (m : asm.memop) (r : Nat) (a : asm.addr)
    (hv : every_var_inst bits (fun x => x < na) (.Mem m r a)) :
    SSim α C F lt (.Inst (.Mem m r a)) (ssa_cc_trans_inst bits (.Mem m r a) ssa na).1 ssa na
      (ssa_cc_trans_inst bits (.Mem m r a) ssa na).2.1 (ssa_cc_trans_inst bits (.Mem m r a) ssa na).2.2 := by
  obtain ⟨a,c⟩ := a
  have herr : ∀ i : asm.inst, (∀ s : state α C F, inst i s = none) → SSim α C F lt (.Inst i) (.Inst i) ssa na ssa na := by
    intro i h
    apply ssim_none
    intro st l hl
    exact Or.inl (inst_error (h st))
  cases m with
  | Load16 => exact herr _ (fun _ => rfl)
  | Store16 => exact herr _ (fun _ => rfl)
  | Load =>
    apply sim_set1 hm hv.1
    intro st l hl s1 hi
    simp only [inst] at hi ⊢
    split at hi
    case h_2 => cases hi
    next w hw =>
      rw [addr_tgt K hl hw]
      cases hx : mem_load w st with
      | none => rw [hx] at hi; cases hi
      | some x =>
        rw [hx] at hi; cases hi
        have hx' : mem_load w {st with locals := l} = some x := hx
        exact ⟨x,rfl,by simp only [hx',Option.map_some]⟩
  | Load8 =>
    apply sim_set1 hm hv.1
    intro st l hl s1 hi
    simp only [inst] at hi ⊢
    split at hi
    case h_2 => cases hi
    next w hw =>
      rw [addr_tgt K hl hw]
      cases hx : mem_load_byte_aux st.memory st.mdomain st.be w with
      | none => rw [hx] at hi; cases hi
      | some x =>
        rw [hx] at hi; cases hi
        exact ⟨_,rfl,by simp only [hx,Option.map_some]⟩
  | Load32 =>
    apply sim_set1 hm hv.1
    intro st l hl s1 hi
    simp only [inst] at hi ⊢
    split at hi
    case h_2 => cases hi
    next w hw =>
      rw [addr_tgt K hl hw]
      cases hx : mem_load_32 st.memory st.mdomain st.be w with
      | none => rw [hx] at hi; cases hi
      | some x =>
        rw [hx] at hi; cases hi
        exact ⟨_,rfl,by simp only [hx,Option.map_some]⟩
  | Store =>
    apply sim_set0
    intro st l hl s1 hi
    simp only [inst] at hi ⊢
    split at hi
    case h_2 => cases hi
    next w x hw hr =>
      have hr' : get_var (option_lookup ssa r) {st with locals := l} = some x := slr_get hl hr
      rw [addr_tgt K hl hw,hr']
      simp only [mem_store] at hi ⊢
      split at hi
      next h => cases hi; exact ⟨rfl,by rw [if_pos h]⟩
      next => cases hi
  | Store8 =>
    apply sim_set0
    intro st l hl s1 hi
    simp only [inst] at hi ⊢
    split at hi
    case h_2 => cases hi
    next w x hw hr =>
      have hr' : get_var (option_lookup ssa r) {st with locals := l} = some (.Word x) := slr_get hl hr
      rw [addr_tgt K hl hw,hr']
      dsimp only
      cases hx : mem_store_byte_aux st.memory st.mdomain st.be w (HOL.w2w x) with
      | none => rw [hx] at hi; cases hi
      | some m => rw [hx] at hi; cases hi; exact ⟨rfl,rfl⟩
  | Store32 =>
    apply sim_set0
    intro st l hl s1 hi
    simp only [inst] at hi ⊢
    split at hi
    case h_2 => cases hi
    next w x hw hr =>
      have hr' : get_var (option_lookup ssa r) {st with locals := l} = some (.Word x) := slr_get hl hr
      rw [addr_tgt K hl hw,hr']
      dsimp only
      cases hx : mem_store_32 st.memory st.mdomain st.be w (HOL.w2w x) with
      | none => rw [hx] at hi; cases hi
      | some m => rw [hx] at hi; cases hi; exact ⟨rfl,rfl⟩

theorem fp_get {α C F : Type} (d : Nat) (s : state α C F) (l : HOL.num_map (word_loc α)) :
    get_fp_var d {s with locals := l} = get_fp_var d s := rfl

theorem sim_fp {α C F : Type} (bits : Nat) (hb : bits = HOL.dimindex α) {lt : loops} {ssa : HOL.num_map Nat}
    {na : Nat} (hm : smo na ssa) (ha : na % 4 = 1) (a : asm.fp)
    (hv : every_var_inst bits (fun x => x < na) (.FP a)) :
    SSim α C F lt (.Inst (.FP a)) (ssa_cc_trans_inst bits (.FP a) ssa na).1 ssa na
      (ssa_cc_trans_inst bits (.FP a) ssa na).2.1 (ssa_cc_trans_inst bits (.FP a) ssa na).2.2 := by
  cases a with
  | FPLess r a b | FPLessEqual r a b | FPEqual r a b =>
    apply sim_set1 hm hv
    intro st l hl s1 hi
    simp only [inst,fp_get] at hi ⊢
    cases h1 : get_fp_var a st <;> cases h2 : get_fp_var b st <;> rw [h1,h2] at hi <;> cases hi
    exact ⟨_,rfl,rfl⟩
  | FPMov a b | FPAbs a b | FPNeg a b | FPSqrt a b =>
    apply sim_set0
    intro st l hl s1 hi
    simp only [inst,fp_get] at hi ⊢
    cases h1 : get_fp_var b st <;> rw [h1] at hi <;> cases hi
    exact ⟨rfl,rfl⟩
  | FPAdd a b c | FPSub a b c | FPMul a b c | FPDiv a b c =>
    apply sim_set0
    intro st l hl s1 hi
    simp only [inst,fp_get] at hi ⊢
    cases h1 : get_fp_var b st <;> cases h2 : get_fp_var c st <;> rw [h1,h2] at hi <;> cases hi
    exact ⟨rfl,rfl⟩
  | FPFma a b c =>
    apply sim_set0
    intro st l hl s1 hi
    simp only [inst,fp_get] at hi ⊢
    cases h1 : get_fp_var a st <;> cases h2 : get_fp_var b st <;> cases h3 : get_fp_var c st <;>
      rw [h1,h2,h3] at hi <;> cases hi
    exact ⟨rfl,rfl⟩
  | FPToInt a b =>
    apply sim_set0
    intro st l hl s1 hi
    simp only [inst,fp_get] at hi ⊢
    cases h1 : get_fp_var b st with
    | none => rw [h1] at hi; cases hi
    | some f =>
      rw [h1] at hi
      dsimp only at hi ⊢
      cases h2 : HOL.fp64_to_int .roundTiesToEven f with
      | none => rw [h2] at hi; cases hi
      | some i =>
        rw [h2] at hi
        dsimp only at hi ⊢
        by_cases h3 : HOL.w2i (HOL.i2w i : HOL.word32) = i
        · rw [if_pos h3] at hi ⊢
          by_cases h4 : HOL.dimindex α = 64
          · rw [if_pos h4] at hi ⊢; cases hi; exact ⟨rfl,rfl⟩
          · rw [if_neg h4] at hi ⊢
            cases h5 : get_fp_var (a/2) st <;> rw [h5] at hi <;> cases hi
            exact ⟨rfl,rfl⟩
        · rw [if_neg h3] at hi; cases hi
  | FPFromInt a b =>
    apply sim_set0
    intro st l hl s1 hi
    simp only [inst,fp_get] at hi ⊢
    by_cases h4 : HOL.dimindex α = 64
    · rw [if_pos h4] at hi ⊢
      cases h5 : get_fp_var b st <;> rw [h5] at hi <;> cases hi
      exact ⟨rfl,rfl⟩
    · rw [if_neg h4] at hi ⊢
      cases h5 : get_fp_var (b/2) st <;> rw [h5] at hi <;> cases hi
      exact ⟨rfl,rfl⟩
  | FPMovToReg r1 r2 d =>
    simp only [every_var_inst] at hv
    simp only [ssa_cc_trans_inst,next_var_rename]
    by_cases h4 : bits = 64
    · have h5 : HOL.dimindex α = 64 := hb ▸ h4
      rw [if_pos h4] at hv
      simp only [if_pos h4]
      apply sim_set1 hm hv
      intro st l hl s1 hi
      simp only [inst,fp_get,if_pos h5] at hi ⊢
      cases h6 : get_fp_var d st <;> rw [h6] at hi <;> cases hi
      exact ⟨_,rfl,rfl⟩
    · have h5 : ¬ HOL.dimindex α = 64 := hb ▸ h4
      rw [if_neg h4] at hv
      simp only [if_neg h4]
      apply ssim_none
      intro st l hl
      cases h6 : get_fp_var d st with
      | none => exact Or.inl (inst_error (by simp only [inst,h6]; rfl))
      | some v =>
        refine Or.inr ⟨_,_,inst_ev (by simp only [inst,h6,Option.map_some,if_neg h5]; rfl),
          inst_ev (by simp only [inst,fp_get,h6,Option.map_some,if_neg h5]; rfl),
          slr_set2 (.Word (HOL.word_extract 31 0 v)) (.Word (HOL.word_extract 63 32 v)) hl hm ha hv.1 hv.2 ?_⟩
        intro y hy
        simp only [set_var,Aux.lookup_insert]
  | FPMovFromReg d r1 r2 =>
    simp only [every_var_inst] at hv
    simp only [ssa_cc_trans_inst,next_var_rename]
    by_cases h4 : bits = 64
    · have h5 : HOL.dimindex α = 64 := hb ▸ h4
      simp only [if_pos h4]
      apply sim_set0
      intro st l hl s1 hi
      simp only [inst,if_pos h5] at hi ⊢
      split at hi
      case h_2 => cases hi
      next w hr =>
        have hr' : get_var (option_lookup ssa r1) {st with locals := l} = some (.Word w) := slr_get hl hr
        cases hi
        rw [hr']
        exact ⟨rfl,rfl⟩
    · have h5 : ¬ HOL.dimindex α = 64 := hb ▸ h4
      rw [if_neg h4] at hv
      simp only [if_neg h4]
      by_cases h7 : option_lookup ssa r1 = option_lookup ssa r2
      · simp only [if_pos h7]
        apply ssim_none
        intro st l hl
        cases hi : inst (.FP (.FPMovFromReg d r1 r2)) st with
        | none => exact Or.inl (inst_error hi)
        | some s1 =>
          rw [inst_ev hi]
          simp only [inst,if_neg h5] at hi
          split at hi
          case h_2 => cases hi
          next w1 w2 e1 e2 =>
          cases hi
          obtain ⟨t1,_,q1⟩ := read_tgt hl hm e1
          obtain ⟨t2,_,q2⟩ := read_tgt hl hm e2
          refine Or.inr ⟨_,sptree.insert na (.Word w2) l,rfl,?_,?_⟩
          · rw [seq_none_loc _ (move1_eq 0 na _ {st with locals := l} _ t2)]
            apply inst_ev
            have g1 : get_var (option_lookup ssa r1) {st with locals := sptree.insert na (.Word w2) l} = some (.Word w1) :=
              (Aux.lookup_insert_ne _ _ _ _ (Nat.ne_of_lt q1)).trans t1
            have g2 : get_var na {st with locals := sptree.insert na (.Word w2) l} = some (.Word w2) :=
              Aux.lookup_insert_same _ _ _
            simp only [inst,if_neg h5]
            rw [g1,g2]
            rfl
          · apply slr_src (slr_set (.Word w2) hl hm hv.2)
            intro x v hx
            rw [Aux.lookup_insert]
            by_cases hxr : x = r2
            · rw [if_pos hxr,← hx,hxr]; exact e2.symm
            · rw [if_neg hxr]; exact hx
      · simp only [if_neg h7]
        apply sim_set0
        intro st l hl s1 hi
        simp only [inst,if_neg h5] at hi ⊢
        split at hi
        case h_2 => cases hi
        next w1 w2 e1 e2 =>
        have t1 : get_var (option_lookup ssa r1) {st with locals := l} = some (.Word w1) := slr_get hl e1
        have t2 : get_var (option_lookup ssa r2) {st with locals := l} = some (.Word w2) := slr_get hl e2
        cases hi
        rw [t1,t2]
        exact ⟨rfl,rfl⟩

theorem ssim_inst {α C F : Type} (K : Facts α C F) (bits : Nat) (hb : bits = HOL.dimindex α) {lt : loops}
    {ssa : HOL.num_map Nat} {na : Nat} (hm : smo na ssa) (ha : na % 4 = 1) (i : asm.inst)
    (hv : every_var_inst bits (fun x => x < na) i) :
    SSim α C F lt (.Inst i) (ssa_cc_trans_inst bits i ssa na).1 ssa na
      (ssa_cc_trans_inst bits i ssa na).2.1 (ssa_cc_trans_inst bits i ssa na).2.2 := by
  cases i with
  | Skip =>
    apply ssim_none
    intro st l hl
    exact Or.inr ⟨st,l,inst_ev rfl,by simp only [ssa_cc_trans_inst]; rw [evaluate],hl⟩
  | Const r j =>
    refine sim_assign K hm hv (inst_assign r (.Const j) _ (fun _ => rfl)) ?_
    simp only [ssa_cc_trans_exp]
    exact inst_assign na _ _ (fun _ => rfl)
  | Arith a => exact sim_arith K bits hm ha a hv
  | Mem m r a => exact sim_mem K bits hm m r a hv
  | FP a => exact sim_fp bits hb hm ha a hv

end Aux.M12PartJ
