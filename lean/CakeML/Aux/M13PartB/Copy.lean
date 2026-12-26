import CakeML.Compiler.Backend.WordCopy
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Aux.M12PartF.Relations

open Classical HOL wordLang wordConvs reg_alloc word_copy
noncomputable section
namespace Aux.M13PartB

/-! ### Copy propagation: the domain of `to_eq` -/

/-- Only allocatable variables have an equivalence class. -/
def AllocOnly (cs : copy_state) : Prop := ∀ x, ¬ is_alloc_var x → sptree.lookup x cs.to_eq = none

theorem ao_empty : AllocOnly empty_eq := fun _ _ => Aux.lookup_LN _

theorem ao_remove {cs : copy_state} (h : AllocOnly cs) (v : Nat) : AllocOnly (remove_eq cs v) := by
  unfold remove_eq; split
  · exact h
  · exact ao_empty

theorem ao_removes (vs : List Nat) : ∀ {cs : copy_state}, AllocOnly cs → AllocOnly (remove_eqs cs vs) := by
  induction vs with
  | nil => intro cs h; exact h
  | cons v vs ih => intro cs h; exact ih (ao_remove h v)

theorem ao_insert {t : HOL.num_map Nat} (h : ∀ x, ¬ is_alloc_var x → sptree.lookup x t = none)
    {k : Nat} (hk : is_alloc_var k) (v : Nat) :
    ∀ x, ¬ is_alloc_var x → sptree.lookup x (sptree.insert k v t) = none := by
  intro x hx
  have hn : x ≠ k := by intro e; subst e; exact hx hk
  rw [Aux.lookup_insert, if_neg hn]
  exact h x hx

theorem ao_set {cs : copy_state} (h : AllocOnly cs) (x y : Nat) : AllocOnly (set_eq cs x y) := by
  unfold set_eq; split
  · next hxy =>
    split
    · split
      · exact ao_insert (ao_insert h hxy.2 _) hxy.1 _
      · exact ao_insert h hxy.1 _
    · exact ao_insert (ao_insert h hxy.2 _) hxy.1 _
  · exact h

theorem ao_set_store {cs : copy_state} (h : AllocOnly cs) (s) (y : Nat) : AllocOnly (set_store_eq cs s y) := by
  unfold set_store_eq; split
  · next hy =>
    split
    · split
      · exact ao_insert h hy _
      · exact h
    · exact ao_insert h hy _
  · exact ao_empty

theorem ao_merge {cs ds : copy_state} (h : AllocOnly cs) : AllocOnly (merge_eqs cs ds) := by
  intro x hx
  show sptree.lookup x (sptree.inter_eq cs.to_eq ds.to_eq) = none
  rw [Aux.M12PartF.lookup_inter_eq, h x hx]
  rfl

theorem ao_move (xs : List (Nat × Nat)) {cs : copy_state} (h : AllocOnly cs) :
    AllocOnly (copy_prop_move xs cs).2 := by
  induction xs with
  | nil => exact h
  | cons p xs ih => exact ao_set (ao_remove ih _) _ _

theorem ao_inst (i : asm.inst) {cs : copy_state} (h : AllocOnly cs) : AllocOnly (copy_prop_inst i cs).2 := by
  cases i with
  | Skip => exact h
  | Const r w => exact ao_remove h _
  | Arith a =>
    cases a <;> first | exact ao_remove h _ | exact ao_removes _ h
  | Mem m r a => cases a; cases m <;> first | exact ao_remove h _ | exact h
  | FP f => cases f <;> first | exact ao_remove h _ | exact ao_removes _ h | exact h

theorem ao_prog (p : wordLang.prog) : ∀ {cs : copy_state}, AllocOnly cs → AllocOnly (copy_prop_prog p cs).2 := by
  match p with
  | .Inst i => intro cs h; rw [copy_prop_prog]; exact ao_inst i h
  | .Move pri xs =>
    intro cs h; rw [copy_prop_prog]; dsimp only; split
    · exact ao_move xs h
    · exact ao_empty
  | .OpCurrHeap _ _ _ | .LocValue _ _ | .ShareInst _ _ _ =>
    intro cs h; rw [copy_prop_prog]; exact ao_remove h _
  | .StoreConsts _ _ _ _ _ => intro cs h; rw [copy_prop_prog]; exact ao_removes _ h
  | .MustTerminate p => intro cs h; rw [copy_prop_prog]; exact ao_prog p h
  | .Seq p q => intro cs h; rw [copy_prop_prog]; exact ao_prog q (ao_prog p h)
  | .If c r i p q => intro cs h; rw [copy_prop_prog]; exact ao_merge (ao_prog p h)
  | .Set s e =>
    intro cs h
    cases e <;> simp only [copy_prop_prog] <;> first | exact ao_empty | exact ao_set_store h _ _
  | .Get n s =>
    intro cs h; rw [copy_prop_prog]; split
    · exact ao_set_store (ao_remove h _) _ _
    · split
      · exact ao_move _ h
      · exact h
  | .Skip | .Return _ _ | .Raise _ | .Tick | .DataBufferWrite _ _ | .Break _ | .Continue _ =>
    intro cs h; simp only [copy_prop_prog]; exact h
  | .Assign _ _ | .Store _ _ | .Call _ _ _ _ | .Alloc _ _ | .Install _ _ _ _ _ _ | .FFI _ _ _ _ _ _
  | .Loop _ _ _ | .PtrEq _ _ _ _ _ =>
    intro cs h; simp only [copy_prop_prog]; exact ao_empty

theorem lookup_eq_fix {cs : copy_state} (h : AllocOnly cs) {v : Nat} (hv : ¬ is_alloc_var v) :
    lookup_eq cs v = v := by
  unfold lookup_eq; rw [h v hv]

theorem even_not_alloc (n : Nat) : ¬ is_alloc_var (2 * n) := by unfold is_alloc_var; omega

theorem ite_ne' {α : Type} {a r r' : α} [Decidable (r' = a)] (h : r ≠ a) :
    (if r' = a then r else r') ≠ a := by
  split
  · exact h
  · assumption

/-! ### Instructions -/

theorem inst_distinct (i : asm.inst) (cs : copy_state) (h : distinct_tar_reg i) :
    every_inst distinct_tar_reg (copy_prop_inst i cs).1 := by
  cases i with
  | Arith a =>
    cases a with
    | Binop _ _ _ _ | Shift _ _ _ _ => exact ite_ne' h
    | AddCarry _ _ _ _ => exact ⟨(ite_ne' (Ne.symm h.1)).symm, h.2⟩
    | AddOverflow _ _ _ _ | SubOverflow _ _ _ _ | IMul _ _ _ _ => exact (ite_ne' (Ne.symm h)).symm
    | _ => trivial
  | Mem m r a => cases a; cases m <;> trivial
  | FP f => cases f <;> trivial
  | _ => trivial

theorem inst_args {cs : copy_state} (hc : AllocOnly cs) (i : asm.inst) (h : inst_arg_convention i) :
    call_arg_convention (copy_prop_inst i cs).1 := by
  have h0 : lookup_eq cs 0 = 0 := lookup_eq_fix hc (even_not_alloc 0)
  have h4 : lookup_eq cs 4 = 4 := lookup_eq_fix hc (even_not_alloc 2)
  have h6 : lookup_eq cs 6 = 6 := lookup_eq_fix hc (even_not_alloc 3)
  have h8 : lookup_eq cs 8 = 8 := lookup_eq_fix hc (even_not_alloc 4)
  cases i with
  | Arith a =>
    cases a with
    | Shift s r1 r2 ri =>
      cases ri with
      | Reg r =>
        have hr : r = 8 := h
        subst hr
        show inst_arg_convention (.Arith (.Shift s r1 (lookup_eq cs r2)
          (if lookup_eq_imm cs (.Reg 8) = .Reg r1 then .Reg 8 else lookup_eq_imm cs (.Reg 8))))
        simp only [lookup_eq_imm, h8, ite_self, inst_arg_convention]
      | Imm w =>
        show inst_arg_convention (.Arith (.Shift s r1 (lookup_eq cs r2)
          (if lookup_eq_imm cs (.Imm w) = .Reg r1 then .Imm w else lookup_eq_imm cs (.Imm w))))
        simp only [lookup_eq_imm, ite_self, inst_arg_convention]
    | IDiv a b c d => exact ⟨h.1, h.2.1, by rw [h.2.2]; exact h0⟩
    | LongDiv a b c d e => exact ⟨h.1, h.2.1, by rw [h.2.2.1]; exact h6, by rw [h.2.2.2]; exact h0⟩
    | _ => first | exact h | trivial
  | Mem m r a => cases a; cases m <;> trivial
  | FP f => cases f <;> trivial
  | _ => trivial

theorem inst_ok (ac : asm.asm_config) (i : asm.inst) (cs : copy_state) (h : inst_ok_less ac i) :
    full_inst_ok_less ac (copy_prop_inst i cs).1 := by
  cases i with
  | Arith a =>
    cases a with
    | Binop b r1 r2 ri =>
      show inst_ok_less ac (.Arith (.Binop b r1 (lookup_eq cs r2)
          (if lookup_eq_imm cs ri = .Reg r1 then ri else lookup_eq_imm cs ri)))
      cases ri with
      | Reg r => simp only [lookup_eq_imm]; split <;> trivial
      | Imm w => simp only [lookup_eq_imm, ite_self]; exact h
    | Shift s r1 r2 ri =>
      show inst_ok_less ac (.Arith (.Shift s r1 (lookup_eq cs r2)
          (if lookup_eq_imm cs ri = .Reg r1 then ri else lookup_eq_imm cs ri)))
      cases ri with
      | Reg r => simp only [lookup_eq_imm]; split <;> trivial
      | Imm w => simp only [lookup_eq_imm, ite_self]; exact h
    | AddCarry _ _ _ _ => exact fun hi => ⟨(ite_ne' (Ne.symm (h hi).1)).symm, (h hi).2⟩
    | AddOverflow _ _ _ _ | SubOverflow _ _ _ _ => exact fun hi => (ite_ne' (Ne.symm (h hi))).symm
    | IDiv _ _ _ _ => exact ⟨h.1, h.2.1, fun hi => ite_ne' (h.2.2 hi)⟩
    | _ => first | exact h | trivial
  | Mem m r a => cases a; cases m <;> exact h
  | FP f =>
    cases f with
    | FPMovFromReg d r1 r2 =>
      show inst_ok_less ac (.FP (.FPMovFromReg d
        (if lookup_eq cs r1 = lookup_eq cs r2 then (r1, r2) else (lookup_eq cs r1, lookup_eq cs r2)).1
        (if lookup_eq cs r1 = lookup_eq cs r2 then (r1, r2) else (lookup_eq cs r1, lookup_eq cs r2)).2))
      split
      · exact h
      · next hn => exact ⟨fun _ => hn, h.2⟩
    | _ => exact h
  | _ => trivial

/-! ### Programs -/

theorem prog_distinct (p : wordLang.prog) : ∀ cs, every_inst distinct_tar_reg p →
    every_inst distinct_tar_reg (copy_prop_prog p cs).1 := by
  match p with
  | .Inst i => intro cs h; rw [copy_prop_prog]; exact inst_distinct i cs h
  | .Move pri xs => intro cs h; rw [copy_prop_prog]; dsimp only; split <;> trivial
  | .OpCurrHeap b r1 r2 =>
    intro cs h; rw [copy_prop_prog]
    have h' : r2 ≠ r1 := fun e => h (congrArg asm.reg_imm.Reg e)
    exact fun e => ite_ne' (r' := lookup_eq cs r2) h' (asm.reg_imm.Reg.inj e)
  | .MustTerminate p => intro cs h; rw [copy_prop_prog]; exact prog_distinct p _ h
  | .Loop _ p _ => intro cs h; rw [copy_prop_prog]; exact prog_distinct p _ h
  | .Seq p q | .If _ _ _ p q =>
    intro cs h; rw [copy_prop_prog]; exact ⟨prog_distinct p _ h.1, prog_distinct q _ h.2⟩
  | .Set s e => intro cs h; cases e <;> simp only [copy_prop_prog] <;> trivial
  | .Get n s =>
    intro cs h; rw [copy_prop_prog]; split
    · trivial
    · split <;> trivial
  | .LocValue _ _ | .ShareInst _ _ _ | .StoreConsts _ _ _ _ _ | .Skip | .Return _ _ | .Raise _ | .Tick
  | .DataBufferWrite _ _ | .Break _ | .Continue _ | .Assign _ _ | .Store _ _ | .Alloc _ _
  | .Install _ _ _ _ _ _ | .FFI _ _ _ _ _ _ | .PtrEq _ _ _ _ _ =>
    intro cs h; simp only [copy_prop_prog]; trivial
  | .Call _ _ _ _ => intro cs h; simp only [copy_prop_prog]; exact h

theorem exp_to_addr_share (e : wordLang.exp) (cs : copy_state) :
    (∀ r w, exp_to_addr e = some (.Addr r w) →
      ∃ r', exp_to_addr (copy_prop_share e cs) = some (.Addr r' w)) := by
  intro r w h
  unfold exp_to_addr at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem prog_inst_ok (ac : asm.asm_config) (p : wordLang.prog) : ∀ cs, full_inst_ok_less ac p →
    full_inst_ok_less ac (copy_prop_prog p cs).1 := by
  match p with
  | .Inst i => intro cs h; rw [copy_prop_prog]; exact inst_ok ac i cs h
  | .Move pri xs => intro cs h; rw [copy_prop_prog]; dsimp only; split <;> trivial
  | .MustTerminate p => intro cs h; rw [copy_prop_prog]; exact prog_inst_ok ac p _ h
  | .Loop _ p _ => intro cs h; rw [copy_prop_prog]; exact prog_inst_ok ac p _ h
  | .Seq p q | .If _ _ _ p q =>
    intro cs h; rw [copy_prop_prog]; exact ⟨prog_inst_ok ac p _ h.1, prog_inst_ok ac q _ h.2⟩
  | .Set s e => intro cs h; cases e <;> simp only [copy_prop_prog] <;> trivial
  | .Get n s =>
    intro cs h; rw [copy_prop_prog]; split
    · trivial
    · split <;> trivial
  | .ShareInst op v e =>
    intro cs h; rw [copy_prop_prog]
    cases ha : exp_to_addr e with
    | none => simp only [full_inst_ok_less, ha] at h
    | some a =>
      cases a with
      | Addr r w =>
        obtain ⟨r', hr⟩ := exp_to_addr_share e cs r w ha
        simp only [full_inst_ok_less, ha] at h
        simp only [full_inst_ok_less, hr]
        exact h
  | .OpCurrHeap _ _ _
  | .LocValue _ _ | .StoreConsts _ _ _ _ _ | .Skip | .Return _ _ | .Raise _ | .Tick
  | .DataBufferWrite _ _ | .Break _ | .Continue _ | .Assign _ _ | .Store _ _ | .Alloc _ _
  | .Install _ _ _ _ _ _ | .FFI _ _ _ _ _ _ | .PtrEq _ _ _ _ _ =>
    intro cs h; simp only [copy_prop_prog]; trivial
  | .Call _ _ _ _ => intro cs h; simp only [copy_prop_prog]; exact h

theorem prog_stack (P : Nat → Prop) (p : wordLang.prog) : ∀ cs, every_stack_var P p →
    every_stack_var P (copy_prop_prog p cs).1 := by
  match p with
  | .Inst i => intro cs h; rw [copy_prop_prog]; cases i <;> trivial
  | .Move pri xs => intro cs h; rw [copy_prop_prog]; dsimp only; split <;> trivial
  | .MustTerminate p => intro cs h; rw [copy_prop_prog]; exact prog_stack P p _ h
  | .Loop _ p _ => intro cs h; rw [copy_prop_prog]; exact prog_stack P p _ h
  | .Seq p q | .If _ _ _ p q =>
    intro cs h; rw [copy_prop_prog]; exact ⟨prog_stack P p _ h.1, prog_stack P q _ h.2⟩
  | .Set s e => intro cs h; cases e <;> simp only [copy_prop_prog] <;> trivial
  | .Get n s =>
    intro cs h; rw [copy_prop_prog]; split
    · trivial
    · split <;> trivial
  | .OpCurrHeap _ _ _ | .ShareInst _ _ _
  | .LocValue _ _ | .StoreConsts _ _ _ _ _ | .Skip | .Return _ _ | .Raise _ | .Tick
  | .DataBufferWrite _ _ | .Break _ | .Continue _ | .Assign _ _ | .Store _ _ | .PtrEq _ _ _ _ _ =>
    intro cs h; simp only [copy_prop_prog]; trivial
  | .Call _ _ _ _ | .Alloc _ _ | .Install _ _ _ _ _ _ | .FFI _ _ _ _ _ _ =>
    intro cs h; simp only [copy_prop_prog]; exact h

theorem prog_args (p : wordLang.prog) : ∀ cs, AllocOnly cs → call_arg_convention p →
    call_arg_convention (copy_prop_prog p cs).1 := by
  match p with
  | .Inst i => intro cs hc h; rw [copy_prop_prog]; exact inst_args hc i h
  | .Move pri xs => intro cs hc h; rw [copy_prop_prog]; dsimp only; split <;> trivial
  | .MustTerminate p => intro cs hc h; rw [copy_prop_prog]; exact prog_args p _ hc h
  | .Loop _ p _ => intro cs hc h; rw [copy_prop_prog]; exact prog_args p _ ao_empty h
  | .Seq p q =>
    intro cs hc h; rw [copy_prop_prog]; exact ⟨prog_args p _ hc h.1, prog_args q _ (ao_prog p hc) h.2⟩
  | .If _ _ _ p q =>
    intro cs hc h; rw [copy_prop_prog]; exact ⟨prog_args p _ hc h.1, prog_args q _ hc h.2⟩
  | .Set s e => intro cs hc h; cases e <;> simp only [copy_prop_prog] <;> trivial
  | .Get n s =>
    intro cs hc h; rw [copy_prop_prog]; split
    · trivial
    · split <;> trivial
  | .Raise v =>
    intro cs hc h; rw [copy_prop_prog]
    have hv : v = 2 := h
    subst hv
    exact lookup_eq_fix hc (even_not_alloc 1)
  | .Return v ys =>
    intro cs hc h; rw [copy_prop_prog]
    have hy : ys = GENLIST (fun x => 2 * (x + 1)) ys.length := h
    have he : ys.map (lookup_eq cs) = ys := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro x hx
      rw [hy, Aux.GENLIST_eq] at hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact lookup_eq_fix hc (even_not_alloc _)
    show ys.map (lookup_eq cs) = GENLIST (fun x => 2 * (x + 1)) (ys.map (lookup_eq cs)).length
    rw [he]; exact hy
  | .OpCurrHeap _ _ _ | .ShareInst _ _ _
  | .LocValue _ _ | .Skip | .Tick
  | .DataBufferWrite _ _ | .Break _ | .Continue _ | .Assign _ _ | .Store _ _ | .PtrEq _ _ _ _ _ =>
    intro cs hc h; simp only [copy_prop_prog]; trivial
  | .Call _ _ _ _ | .Alloc _ _ | .Install _ _ _ _ _ _ | .FFI _ _ _ _ _ _ | .StoreConsts _ _ _ _ _ =>
    intro cs hc h; simp only [copy_prop_prog]; exact h

end Aux.M13PartB
