import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackNames

namespace Aux.M20PartR
open HOL stack_names stackProps stackLang
open misc (tlookup)

-- Move the lookup through the program map before simplifying the list.
@[simp ↓] theorem lookupProg {α β : Type} (f : spt Nat) (l : List (α × prog × β)) (n : α) :
    ALOOKUP (l.map (prog_comp f)) n = OPTION_MAP (PAIR_MAP (comp f) I) (ALOOKUP l n) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨k, p, md⟩ := a
    by_cases e : k = n <;>
      simp [prog_comp, ALOOKUP, e, OPTION_MAP, PAIR_MAP, I] at ih ⊢
    exact ih

theorem labels (f : spt Nat) (p : prog) :
    extract_labels p = extract_labels (comp f p) := by
  cases ep : p
  case Call ret d exc =>
    match er : ret, ee : exc with
    | none, none | none, some (_, _, _) => simp only [comp, extract_labels]
    | some (p, _, _, _), none => simp only [comp, extract_labels, ← labels f p]
    | some (p, _, _, _), some (q, _, _) =>
      simp only [comp, extract_labels, ← labels f p, ← labels f q]
  case Seq p q | If _ _ _ p q =>
    simp only [comp, extract_labels, ← labels f p, ← labels f q]
  case Loop p =>
    simp only [comp, extract_labels, ← labels f p]
  case ShMemOp _ _ a => cases a; simp only [comp, extract_labels]
  all_goals simp only [comp, extract_labels]
termination_by sizeOf p
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem args (f : spt Nat) (p : prog) (h : call_args p 1 2 3 4 0) :
    call_args (comp f p) (tlookup f 1) (tlookup f 2) (tlookup f 3) (tlookup f 4) (tlookup f 0) := by
  cases ep : p <;> rw [ep] at h
  case Call ret d exc =>
    match er : ret, ee : exc with
    | none, none | none, some (_, _, _) => simp only [comp, call_args]
    | some (p, _, _, _), none =>
      simp only [comp, call_args] at h ⊢
      exact ⟨args f p h.1, congrArg (tlookup f) h.2.1, trivial⟩
    | some (p, _, _, _), some (q, _, _) =>
      simp only [comp, call_args] at h ⊢
      exact ⟨args f p h.1, congrArg (tlookup f) h.2.1, args f q h.2.2⟩
  case Seq p q | If _ _ _ p q =>
    simp only [comp, call_args] at h ⊢
    exact ⟨args f p h.1, args f q h.2⟩
  case Loop p =>
    simp only [comp, call_args] at h ⊢
    exact args f p h
  case ShMemOp _ _ a => cases a; simp only [comp, call_args]
  all_goals simp only [comp, call_args, find_name] at h ⊢
  all_goals simp_all
termination_by sizeOf p
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

open asm

variable {f : spt Nat} {c : asm_config}
  (valid : ∀ n, reg_name n c → reg_ok (tlookup f n) c)
  (apart : ∀ {n m}, reg_name n c → reg_name m c → n ≠ m → tlookup f n ≠ tlookup f m)
  (fixed : fixed_names f c)

include valid apart fixed in
theorem arithmetic (a : arith) (h : arith_name a c) :
    inst_ok (inst_find_name f (.Arith a)) c := by
  have fx (x : c.ISA = .x86_64) :
      tlookup f 3 = 2 ∧ tlookup f 4 = 1 ∧ tlookup f 0 = 0 := by
    simpa only [fixed_names, if_pos x] using fixed
  cases a <;> simp only [inst_find_name, inst_ok, arith_name, arith_ok, find_name,
    List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  case Binop b d r ri =>
    obtain ⟨two, hd, hr, hi⟩ := h
    refine ⟨?_, valid _ hd, valid _ hr, ?_⟩
    · intro t
      rcases two t with e | ⟨e, rfl⟩
      · exact .inl (congrArg _ e)
      · exact .inr ⟨e, rfl⟩
    · cases ri with
      | Reg i => exact valid i hi
      | Imm w => exact Or.inr hi
  case Shift op d r ri =>
    cases ri <;> simp only [ri_find_name] at h ⊢ <;>
      obtain ⟨two, hd, hr, hi⟩ := h <;>
      refine ⟨fun t => congrArg _ (two t), valid _ hd, valid _ hr, ?_⟩
    · exact ⟨valid _ hi.1, fun x => (congrArg (tlookup f) (hi.2 x)).trans (fx x).2.1⟩
    · exact hi
  case Div =>
    exact ⟨valid _ h.1, valid _ h.2.1, valid _ h.2.2.1, h.2.2.2⟩
  case LongMul =>
    obtain ⟨ha, hb, hc, hd, x86, arm, other⟩ := h
    refine ⟨valid _ ha, valid _ hb, valid _ hc, valid _ hd, ?_, fun t => apart ha hb (arm t),
      fun t => ⟨apart ha hc (other t).1, apart ha hd (other t).2⟩⟩
    intro x
    obtain ⟨rfl, rfl, rfl⟩ := x86 x
    exact ⟨(fx x).1, (fx x).2.2, (fx x).2.2⟩
  case LongDiv =>
    obtain ⟨x, rfl, rfl, rfl, rfl, he⟩ := h
    exact ⟨x, (fx x).2.2, (fx x).1, (fx x).1, (fx x).2.2, valid _ he⟩
  case AddCarry =>
    obtain ⟨two, ha, hb, hc, hd, ne⟩ := h
    exact ⟨fun t => congrArg _ (two t), valid _ ha, valid _ hb, valid _ hc, valid _ hd,
      fun t => ⟨apart ha hc (ne t).1, apart ha hd (ne t).2⟩⟩
  case AddOverflow | SubOverflow =>
    obtain ⟨two, ha, hb, hc, hd, ne⟩ := h
    exact ⟨fun t => congrArg _ (two t), valid _ ha, valid _ hb, valid _ hc, valid _ hd,
      fun t => apart ha hc (ne t)⟩
  case IMul =>
    obtain ⟨isa, ha, hb, hc, hd, ne, two⟩ := h
    exact ⟨isa, valid _ ha, valid _ hb, valid _ hc, valid _ hd, apart ha hd ne,
      fun t => congrArg _ (two t)⟩
  case IDiv =>
    obtain ⟨isa, ha, hb, hc, hd, ne, x86⟩ := h
    refine ⟨isa, valid _ ha, valid _ hb, valid _ hc, valid _ hd, apart ha hb ne, ?_⟩
    intro x
    obtain ⟨rfl, rfl, rfl, diff⟩ := x86 x
    refine ⟨(fx x).2.2, (fx x).1, (fx x).2.2, ?_⟩
    rw [← (fx x).1]
    exact apart hd hb diff

include valid apart in
theorem floating (a : fp) (h : fp_name a c) :
    inst_ok (inst_find_name f (.FP a)) c := by
  cases a <;> simp only [fp_name, inst_find_name, inst_ok, fp_ok] at h ⊢
  case FPLess | FPLessEqual | FPEqual => exact ⟨valid _ h.1, h.2⟩
  case FPMovToReg | FPMovFromReg =>
    obtain ⟨hr, hi, hd⟩ := h
    exact ⟨valid _ hr, fun b => ⟨apart hr (hi b).2 (hi b).1, valid _ (hi b).2⟩, hd⟩
  case FPFromInt => exact h.symm
  all_goals exact h

include valid apart fixed in
theorem instruction (i : inst) (h : inst_name c i) :
    inst_ok (inst_find_name f i) c := by
  cases i with
  | Skip => trivial
  | Const r _ => exact valid r h
  | Arith a => exact arithmetic valid apart fixed a h
  | FP a => exact floating valid apart a h
  | Mem m r ad =>
    cases ad
    simp only [inst_name, addr_name, inst_find_name, inst_ok] at h ⊢
    refine ⟨valid _ h.1, valid _ h.2.1, ?_⟩
    have word : (m ∈ [Load, Store, Load32, Store32]) =
        (m = Load ∨ m = Store ∨ m = Load32 ∨ m = Store32) := by simp
    have half : (m ∈ [Load16, Store16]) = (m = Load16 ∨ m = Store16) := by simp
    have ok := h.2.2
    split at ok
    · rename_i hw
      rwa [if_pos (word.mpr hw)]
    · rename_i hw
      rw [if_neg (fun e => hw (word.mp e))]
      split at ok
      · rename_i hh
        rwa [if_pos (half.mpr hh)]
      · rename_i hh
        rwa [if_neg (fun e => hh (half.mp e))]

include valid apart fixed in
theorem assembly (p : prog) (h : stack_asm_name c p) : stack_asm_ok c (comp f p) := by
  cases ep : p <;> rw [ep] at h
  case Inst i =>
    rw [comp, stack_asm_ok]
    exact instruction valid apart fixed i h
  case Raise r | Return r =>
    simp only [comp, stack_asm_ok]
    exact valid r h
  case ShMemOp m r a =>
    cases a
    simp only [stack_asm_name, addr_name, comp, stack_asm_ok, addr_ok] at h ⊢
    exact ⟨valid _ h.1, valid _ h.2.1, h.2.2⟩
  case Seq p q | If _ _ _ p q =>
    simp only [stack_asm_name, comp, stack_asm_ok] at h ⊢
    exact ⟨assembly p h.1, assembly q h.2⟩
  case Loop p =>
    simp only [stack_asm_name, comp, stack_asm_ok] at h ⊢
    exact assembly p h
  case Call ret d exc =>
    have target : (match dest_find_name f d with
        | .inr r => r < c.reg_count ∧ ¬ MEM r c.avoid_regs
        | .inl _ => True) := by
      cases d with
      | inl => trivial
      | inr r =>
        rw [stack_asm_name.eq_def] at h
        exact valid r h.1
    match er : ret, ee : exc with
    | none, none | none, some (_, _, _) =>
      simp only [comp, stack_asm_ok]
      exact ⟨target, trivial⟩
    | some (p, _, _, _), none =>
      simp only [comp, stack_asm_name, stack_asm_ok] at h ⊢
      exact ⟨target, assembly p h.2.1, trivial⟩
    | some (p, _, _, _), some (q, _, _) =>
      simp only [comp, stack_asm_name, stack_asm_ok] at h ⊢
      exact ⟨target, assembly p h.2.1, assembly q h.2.2⟩
  all_goals simp only [comp, stack_asm_ok]
termination_by sizeOf p
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

end Aux.M20PartR
