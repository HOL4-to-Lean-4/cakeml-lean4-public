/-
  The clock of `stackSem.evaluate` never grows.
-/
import CakeML.Compiler.Backend.Semantics.StackSem

open Classical
noncomputable section
namespace Aux.M13PartM
open HOL stackLang stackSem wordSem

variable {α C F : Type}

theorem inst_clk (i : asm.inst) (s s' : stackSem.state α C F) (h : stackSem.inst i s = some s') :
    s'.clock = s.clock := by
  unfold stackSem.inst at h
  split at h
  all_goals (try simp only [stackSem.assign, stackSem.mem_store] at h)
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, id] at h)
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (obtain ⟨_, h, rfl⟩ := h; first | rfl | (cases h; done) | (cases h; rfl) | (split <;> rfl))
    | (obtain ⟨_, _, _, _, rfl⟩ := h; rfl)
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl)
    | (obtain ⟨_, _, h⟩ := h; split at h <;> cases h; rfl)

theorem gc_clk (s s' : stackSem.state α C F) (h : stackSem.gc s = some s') : s'.clock = s.clock := by
  unfold stackSem.gc at h
  repeat' split at h
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, rfl⟩ := h; rfl)

theorem alloc_clk (w : word α) (s : stackSem.state α C F) : (stackSem.alloc w s).2.clock = s.clock := by
  unfold stackSem.alloc
  split
  · rfl
  · rename_i s1 h
    have e : s1.clock = s.clock := (gc_clk _ _ h).trans rfl
    repeat' split
    all_goals exact e

theorem store_const_clk {β : Type} (t1 t2 : Nat) (s : stackSem.state α C F) :
    (stackSem.store_const_sem (β := β) t1 t2 s).2.clock = s.clock := by
  unfold stackSem.store_const_sem
  repeat' split
  all_goals first | rfl | (dsimp only; split <;> rfl)

theorem sh_mem_clk (op : asm.memop) (r : Nat) (a : word α) (s : stackSem.state α C F) :
    (stackSem.sh_mem_op op r a s).2.clock = s.clock := by
  cases op
  all_goals simp only [stackSem.sh_mem_op, stackSem.sh_mem_load, stackSem.sh_mem_load_byte,
    stackSem.sh_mem_load16, stackSem.sh_mem_load32, stackSem.sh_mem_store, stackSem.sh_mem_store_byte,
    stackSem.sh_mem_store16, stackSem.sh_mem_store32]
  all_goals (repeat' split)
  all_goals rfl

theorem fix_clk (s : stackSem.state α C F) (x : Option (stackSem.result α) × stackSem.state α C F) :
    (stackSem.fix_clock s x).2.clock ≤ s.clock := Nat.min_le_left _ _

theorem ev_clk_aux : ∀ (n : Nat) (p : stackLang.prog) (s : stackSem.state α C F), s.clock ≤ n →
    (stackSem.evaluate (p,s)).2.clock ≤ s.clock := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro p
  induction p using stackLang.prog.rec
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun _ => True)
  case Seq p q ihp ihq =>
    intro s hs
    rw [stackSem.evaluate]
    have h1 := fix_clk s (stackSem.evaluate (p,s))
    split
    · exact Nat.le_trans (ihq _ (by omega)) h1
    · exact h1
  case If c r ri p q ihp ihq =>
    intro s hs
    rw [stackSem.evaluate]
    repeat' split
    all_goals first | exact Nat.le_refl _ | exact ihp s hs | exact ihq s hs
  case Loop p ihp =>
    intro s hs
    rw [stackSem.evaluate]
    have h1 := fix_clk s (stackSem.evaluate (p,s))
    split
    · split
      · exact h1
      · rename_i hz
        have hd : (stackSem.dec_clock (stackSem.fix_clock s (stackSem.evaluate (p,s))).2).clock =
          (stackSem.fix_clock s (stackSem.evaluate (p,s))).2.clock - 1 := rfl
        have := ihn (n-1) (by omega) (.Loop p)
          (stackSem.dec_clock (stackSem.fix_clock s (stackSem.evaluate (p,s))).2) (by omega)
        omega
    · exact h1
  case Call ret dest handler _ _ =>
    intro s hs
    rw [stackSem.evaluate.eq_def]
    dsimp only
    split
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · generalize hg : stackSem.fix_clock _ _ = z
            have h1 : z.2.clock ≤ s.clock - 1 := by rw [← hg]; exact fix_clk _ _
            split <;> (try dsimp only) <;> omega
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · generalize hg : stackSem.fix_clock _ _ = z
          have h1 : z.2.clock ≤ s.clock - 1 := by rw [← hg]; exact fix_clk _ _
          repeat' split
          all_goals first
            | (dsimp only; omega)
            | exact Nat.le_trans (ihn (n-1) (by omega) _ z.2 (by omega)) (by omega)
  case JumpLower a b dest =>
    intro s hs
    rw [stackSem.evaluate]
    split
    · split
      · split
        · split
          · exact Nat.le_refl _
          · rename_i q _ hz
            have hd : (stackSem.dec_clock s).clock = s.clock - 1 := rfl
            have := ihn (n-1) (by omega) q (stackSem.dec_clock s) (by omega)
            dsimp only
            split <;> (try dsimp only) <;> omega
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  case RawCall dest =>
    intro s hs
    rw [stackSem.evaluate]
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · rename_i q _ hz
          have hd : (stackSem.dec_clock s).clock = s.clock - 1 := rfl
          have := ihn (n-1) (by omega) q (stackSem.dec_clock s) (by omega)
          dsimp only
          split <;> (try dsimp only) <;> omega
  case Inst i =>
    intro s hs
    rw [stackSem.evaluate]
    split
    · rename_i h; exact Nat.le_of_eq (inst_clk _ _ _ h)
    · exact Nat.le_refl _
  case Alloc m =>
    intro s hs
    rw [stackSem.evaluate]
    repeat' split
    all_goals first | exact Nat.le_refl _ | exact Nat.le_of_eq (alloc_clk _ _)
  case StoreConsts a b c =>
    intro s hs
    rw [stackSem.evaluate]
    repeat' split
    all_goals first | exact Nat.le_refl _ | exact Nat.le_of_eq (store_const_clk _ _ _)
  case ShMemOp op r a =>
    intro s hs
    cases a
    rw [stackSem.evaluate]
    repeat' split
    all_goals first
      | exact Nat.le_refl _
      | (rw [sh_mem_clk]; exact Nat.sub_le _ _)
  case Install =>
    intro s hs
    rw [stackSem.evaluate]
    repeat' split
    all_goals (try dsimp only)
    all_goals (repeat' split)
    all_goals exact Nat.le_refl _
  case Tick =>
    intro s hs
    rw [stackSem.evaluate]
    split
    · exact Nat.le_refl _
    · exact Nat.sub_le _ _
  all_goals first
    | trivial
    | (intro s hs
       rw [stackSem.evaluate]
       try dsimp only
       repeat' split
       all_goals exact Nat.le_refl _)

theorem ev_clk (p : stackLang.prog) (s : stackSem.state α C F) :
    (stackSem.evaluate (p,s)).2.clock ≤ s.clock := ev_clk_aux _ p s (Nat.le_refl _)

theorem fix_ev (p : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.fix_clock s (stackSem.evaluate (p,s)) = stackSem.evaluate (p,s) := by
  have h := ev_clk p s
  generalize stackSem.evaluate (p,s) = z at h ⊢
  obtain ⟨r, t⟩ := z
  simp only [stackSem.fix_clock] at h ⊢
  rw [Nat.min_eq_right h]

end Aux.M13PartM
