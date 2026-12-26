import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.Semantics.WordConvs

open Classical
noncomputable section
namespace Aux.M13PartA
open HOL wordLang word_simp word_inst wordConvs

/-- Compositional properties of the code that `inst_select_exp` can generate. -/
theorem sel_exp_gen (Q : prog → Prop)
    (hskip : Q .Skip) (hinst : ∀ i, Q (.Inst i)) (hmove : ∀ n l, Q (.Move n l))
    (hget : ∀ v s, Q (.Get v s)) (hheap : ∀ b v w, Q (.OpCurrHeap b v w))
    (hseq : ∀ p q, Q p → Q q → Q (.Seq p q)) :
    ∀ (bits : Nat) (c : asm.asm_config) (tar temp : Nat) (e : exp),
      Q (inst_select_exp bits c tar temp e) := by
  intro bits c tar temp e
  have key : ∀ fuel tar temp e, Q (inst_select_exp_fuel fuel bits c tar temp e) := by
    intro fuel
    induction fuel with
    | zero => intro tar temp e; exact hskip
    | succ fuel ih =>
      intro tar temp e
      unfold inst_select_exp_fuel
      dsimp only
      repeat' split
      all_goals first
        | exact hskip
        | exact hinst _
        | exact hmove _ _
        | exact hget _ _
        | (repeat' first
            | exact ih _ _ _
            | exact hinst _
            | exact hmove _ _
            | exact hheap _ _ _
            | apply hseq)
  exact key _ _ _ _

/-- Side conditions of the instructions that `inst_select_exp` generates. -/
theorem sel_exp_ok (bits : Nat) (c : asm.asm_config)
    (hb : asm.isa_bits c = bits) (h0 : asm.addr_offset_ok c 0) :
    ∀ (tar temp : Nat) (e : exp), full_inst_ok_less c (inst_select_exp bits c tar temp e) := by
  intro tar temp e
  have key : ∀ fuel tar temp e,
      full_inst_ok_less c (inst_select_exp_fuel fuel bits c tar temp e) := by
    intro fuel
    induction fuel with
    | zero => intro tar temp e; trivial
    | succ fuel ih =>
      intro tar temp e
      unfold inst_select_exp_fuel
      dsimp only
      repeat' split
      all_goals simp_all [full_inst_ok_less, inst_ok_less]
      all_goals omega
  exact key _ _ _ _

/-- Induction principle for `inst_select`: a relation between a program and its translation. -/
theorem sel_gen (R : prog → prog → Prop) (bits : Nat) (c : asm.asm_config) (temp : Nat)
    (hassign : ∀ v e x, R (.Assign v e) (inst_select_exp bits c v temp x))
    (hset : ∀ s e x, R (.Set s e) (.Seq (inst_select_exp bits c temp temp x) (.Set s (.Var temp))))
    (hstore : ∀ e v x w, w = 0 ∨ asm.addr_offset_ok c w →
      R (.Store e v) (.Seq (inst_select_exp bits c temp temp x) (.Inst (.Mem .Store v (.Addr temp w)))))
    (hshare : ∀ op v e x, R (.ShareInst op v e)
      (.Seq (inst_select_exp bits c temp temp x) (.ShareInst op v (.Var temp))))
    (hshare' : ∀ op v e x w,
      ((op = .Load ∨ op = .Store) ∧ asm.addr_offset_ok c w) ∨
      ((op = .Load32 ∨ op = .Store32) ∧ asm.addr_offset_ok c w) ∨
      ((op = .Load16 ∨ op = .Store16) ∧ asm.hw_offset_ok c w) ∨
      ((op = .Load8 ∨ op = .Store8) ∧ asm.byte_offset_ok c w) →
      R (.ShareInst op v e) (.Seq (inst_select_exp bits c temp temp x)
        (.ShareInst op v (.Op .Add [.Var temp, .Const w]))))
    (hseq : ∀ p q p' q', R p p' → R q q' → R (.Seq p q) (.Seq p' q'))
    (hmt : ∀ p p', R p p' → R (.MustTerminate p) (.MustTerminate p'))
    (hif : ∀ o r i p q p' q', R p p' → R q q' → R (.If o r i p q) (.If o r i p' q'))
    (hloop : ∀ n p e p', R p p' → R (.Loop n p e) (.Loop n p' e))
    (hcall : ∀ ret d a h (f : prog → prog),
      (∀ v s p l1 l2, ret = some (v,s,p,l1,l2) → R p (f p)) →
      (∀ v p l1 l2, h = some (v,p,l1,l2) → R p (f p)) →
      R (.Call ret d a h) (.Call (ret.map (fun z => (z.1,z.2.1,f z.2.2.1,z.2.2.2.1,z.2.2.2.2))) d a
        (h.map (fun z => (z.1,f z.2.1,z.2.2.1,z.2.2.2)))))
    (hother : ∀ p, (∀ v e, p ≠ .Assign v e) → (∀ v e, p ≠ .Set v e) → (∀ v e, p ≠ .Store v e) →
      (∀ o v e, p ≠ .ShareInst o v e) → (∀ q, p ≠ .MustTerminate q) → (∀ q r, p ≠ .Seq q r) →
      (∀ o r i q q', p ≠ .If o r i q q') → (∀ n q e, p ≠ .Loop n q e) →
      (∀ r d a h, p ≠ .Call r d a h) → R p p) :
    ∀ p, R p (inst_select bits c temp p) := by
  have key : ∀ fuel p, sizeOf p ≤ fuel → R p (inst_select_fuel fuel bits c temp p) := by
    intro fuel
    induction fuel with
    | zero => intro p h; cases p <;> simp at h
    | succ fuel ih =>
      intro p h
      cases p with
      | Assign v e => exact hassign _ _ _
      | Set s e => exact hset _ _ _
      | Store e v =>
        have := Aux.M12PartH.inst_fuel_eq (fuel+1) (sizeOf (prog.Store e v)) bits c temp (.Store e v) h (Nat.le_refl _)
        rw [this]
        change R _ (inst_select bits c temp _)
        rw [inst_select_pmatch]
        dsimp only
        split
        · split
          · rename_i hw; exact hstore _ _ _ _ (Or.inr hw)
          · exact hstore _ _ _ _ (Or.inl rfl)
        · exact hstore _ _ _ _ (Or.inl rfl)
      | ShareInst op v e =>
        have := Aux.M12PartH.inst_fuel_eq (fuel+1) (sizeOf (prog.ShareInst op v e)) bits c temp (.ShareInst op v e) h (Nat.le_refl _)
        rw [this]
        change R _ (inst_select bits c temp _)
        rw [inst_select_pmatch]
        dsimp only
        split
        · split
          · rename_i hw; exact hshare' _ _ _ _ _ hw
          · exact hshare _ _ _ _
        · exact hshare _ _ _ _
      | Seq p q =>
        simp at h
        exact hseq _ _ _ _ (ih _ (by omega)) (ih _ (by omega))
      | If o r i p q =>
        simp at h
        exact hif _ _ _ _ _ _ _ (ih _ (by omega)) (ih _ (by omega))
      | MustTerminate p =>
        simp at h
        exact hmt _ _ (ih _ (by omega))
      | Loop n p e =>
        simp at h
        exact hloop _ _ _ _ (ih _ (by omega))
      | Call ret d a hd =>
        refine hcall ret d a hd _ ?_ ?_
        · intro v s p l1 l2 hr
          subst hr
          apply ih
          simp at h
          omega
        · intro v p l1 l2 hr
          subst hr
          apply ih
          simp at h
          omega
      | _ => apply hother <;> intros <;> simp
  intro p
  exact key _ p (Nat.le_refl _)

end Aux.M13PartA
