import CakeML.Aux.M13PartL.Basics
import CakeML.Compiler.Backend.WordToStack

/-! Evaluation equations of `stackSem` and the growth of the bitmap list in `word_to_stack`. -/

open Classical
noncomputable section
namespace Aux.M13PartL
open HOL

section
variable {α C F : Type}

theorem eval_skip (s : stackSem.state α C F) : stackSem.evaluate (stackLang.prog.Skip,s) = (none,s) := by
  rw [stackSem.evaluate]

theorem eval_seq {c1 c2 : stackLang.prog} {s s1 : stackSem.state α C F}
    (h : stackSem.evaluate (c1,s) = (none,s1)) (hc : s1.clock ≤ s.clock) :
    stackSem.evaluate (stackLang.prog.Seq c1 c2,s) = stackSem.evaluate (c2,s1) := by
  rw [stackSem.evaluate, h]
  simp [stackSem.fix_clock, Nat.min_eq_right hc]

theorem eval_seq_err {c1 c2 : stackLang.prog} {s s1 : stackSem.state α C F} {r : stackSem.result α}
    (h : stackSem.evaluate (c1,s) = (some r,s1)) (hc : s1.clock ≤ s.clock) :
    stackSem.evaluate (stackLang.prog.Seq c1 c2,s) = (some r,s1) := by
  rw [stackSem.evaluate, h]
  simp [stackSem.fix_clock, Nat.min_eq_right hc]

theorem eval_seq_skip {c : stackLang.prog} {s : stackSem.state α C F}
    (hc : (stackSem.evaluate (c,s)).2.clock ≤ s.clock) :
    stackSem.evaluate (stackLang.prog.Seq c .Skip,s) = stackSem.evaluate (c,s) := by
  obtain ⟨r, s1, h⟩ : ∃ r s1, stackSem.evaluate (c,s) = (r,s1) := ⟨_, _, rfl⟩
  rw [h] at hc ⊢
  cases r with
  | none => rw [eval_seq h hc, eval_skip]
  | some r => rw [eval_seq_err h hc]

theorem eval_free {s : stackSem.state α C F} {n : Nat} (h : s.use_stack = true)
    (hl : s.stack_space + n ≤ s.stack.length) :
    stackSem.evaluate (stackLang.prog.StackFree n,s) =
      (none,{s with stack_space := s.stack_space + n}) := by
  rw [stackSem.evaluate, if_neg (by simp [h]), if_neg (by omega)]

theorem eval_load {s : stackSem.state α C F} {r n : Nat} (h : s.use_stack = true)
    (hl : s.stack_space + n < s.stack.length) :
    stackSem.evaluate (stackLang.prog.StackLoad r n,s) =
      (none,stackSem.set_var r (EL (s.stack_space + n) s.stack) s) := by
  rw [stackSem.evaluate, if_neg (by simp [h])]
  exact if_pos hl

theorem eval_store {s : stackSem.state α C F} {r n : Nat} {v : wordSem.word_loc α} (h : s.use_stack = true)
    (hl : s.stack_space + n < s.stack.length) (hv : stackSem.get_var r s = some v) :
    stackSem.evaluate (stackLang.prog.StackStore r n,s) =
      (none,{s with stack := s.stack.set (s.stack_space + n) v}) := by
  rw [stackSem.evaluate, if_neg (by simp [h])]
  simp only [hv]
  rw [if_neg (by omega)]

theorem eval_const (s : stackSem.state α C F) (r : Nat) (i : Int) :
    stackSem.evaluate (stackLang.prog.Inst (.Const r i),s) =
      (none,stackSem.set_var r (.Word (i2w i)) s) := by
  rw [stackSem.evaluate]
  simp [stackSem.inst, stackSem.assign, stackSem.word_exp, stackSem.set_word]

theorem eval_mv {s : stackSem.state α C F} {r1 r2 : Nat} {v : wordSem.word_loc α}
    (h : stackSem.get_var r2 s = some v) :
    stackSem.evaluate (stackLang.prog.Inst (.Arith (.Binop .Or r1 r2 (.Reg r2))),s) =
      (none,stackSem.set_var r1 v s) := by
  rw [stackSem.evaluate]
  simp [stackSem.inst, h]

theorem eval_seqStackFree (s : stackSem.state α C F) (n : Nat) (p : stackLang.prog)
    (h : s.use_stack = true) (hl : s.stack_space ≤ s.stack.length) :
    stackSem.evaluate (word_to_stack.SeqStackFree n p,s) =
      stackSem.evaluate (stackLang.prog.Seq (.StackFree n) p,s) := by
  unfold word_to_stack.SeqStackFree
  split
  · rename_i hn
    subst hn
    rw [eval_seq (eval_free (n := 0) h (by omega)) (Nat.le_refl _)]
    rfl
  · rfl

theorem moveSingle_clock (x : Sum Nat Nat × Sum Nat Nat) (kf : Nat × Nat × Nat)
    (s : stackSem.state α C F) :
    (stackSem.evaluate (word_to_stack.wMoveSingle x kf,s)).2.clock ≤ s.clock := by
  have hld : ∀ (r n : Nat) (s : stackSem.state α C F),
      (stackSem.evaluate (stackLang.prog.StackLoad r n,s)).2.clock = s.clock := by
    intro r n s
    rw [stackSem.evaluate]
    split
    · rfl
    · dsimp only
      split <;> rfl
  have hst : ∀ (r n : Nat) (s : stackSem.state α C F),
      (stackSem.evaluate (stackLang.prog.StackStore r n,s)).2.clock = s.clock := by
    intro r n s
    rw [stackSem.evaluate]
    split
    · rfl
    · dsimp only
      split
      · rfl
      · split <;> rfl
  obtain ⟨k, f, f'⟩ := kf
  obtain ⟨a, b⟩ := x
  cases a with
  | inl r1 =>
    cases b with
    | inl r2 =>
      simp only [word_to_stack.wMoveSingle]
      rw [stackSem.evaluate]
      simp only [stackSem.inst, if_pos]
      cases stackSem.get_var r2 s with
      | none => exact Nat.le_refl _
      | some v => exact Nat.le_refl _
    | inr r2 => exact Nat.le_of_eq (hld _ _ _)
  | inr r1 =>
    cases b with
    | inl r2 => exact Nat.le_of_eq (hst _ _ _)
    | inr r2 =>
      simp only [word_to_stack.wMoveSingle]
      obtain ⟨r, s1, h⟩ : ∃ r s1, stackSem.evaluate
        (stackLang.prog.StackLoad k (f - 1 - (r2 - k)),s) = (r,s1) := ⟨_, _, rfl⟩
      have h1 := hld k (f - 1 - (r2 - k)) s
      rw [h] at h1
      simp only at h1
      cases r with
      | none => rw [eval_seq h (Nat.le_of_eq h1), hst]; omega
      | some r => rw [eval_seq_err h (Nat.le_of_eq h1)]; exact Nat.le_of_eq h1

theorem moveAux_cons (x : Sum Nat Nat × Sum Nat Nat) (xs : List (Sum Nat Nat × Sum Nat Nat))
    (kf : Nat × Nat × Nat) (s : stackSem.state α C F) :
    stackSem.evaluate (word_to_stack.wMoveAux (x :: xs) kf,s) =
      stackSem.evaluate (stackLang.prog.Seq (word_to_stack.wMoveSingle x kf)
        (word_to_stack.wMoveAux xs kf),s) := by
  cases xs with
  | nil =>
    simp only [word_to_stack.wMoveAux]
    exact (eval_seq_skip (moveSingle_clock x kf s)).symm
  | cons y ys => simp only [word_to_stack.wMoveAux]

end

/-! ### The bitmap list only grows -/

theorem app_append {α : Type} (a b : misc.app_list α) :
    misc.append (.Append a b) = misc.append a ++ misc.append b :=
  (misc.append_thm (γ := α) a b ([] : List α)).1

theorem app_list {α : Type} (a : List α) : misc.append (.List a) = a :=
  (misc.append_thm (α := α) (γ := α) .Nil .Nil a).2.1

theorem insert_pre (bm : List Nat) (bs : misc.app_list Nat × Nat) :
    misc.append bs.1 <+: misc.append (word_to_stack.insert_bitmap bm bs).1.1 := by
  unfold word_to_stack.insert_bitmap
  rw [app_append]
  exact List.prefix_append _ _

theorem wLive_pre (bits : Nat) (a : wordLang.cutsets) (bs : misc.app_list Nat × Nat)
    (c : Nat × Nat × Nat) :
    misc.append bs.1 <+: misc.append (word_to_stack.wLive bits a bs c).2.1 := by
  unfold word_to_stack.wLive
  split
  · exact List.prefix_refl _
  · exact insert_pre _ _

theorem comp_pre (ac : asm.asm_config) (perf : Bool) (p : wordLang.prog)
    (bs : misc.app_list Nat × Nat) (kf : Nat × Nat × Nat) :
    misc.append bs.1 <+: misc.append (word_to_stack.comp ac perf p bs kf).2.1 := by
  match p with
  | .Skip | .Move _ _ | .Inst _ | .Return _ _ | .Raise _ | .OpCurrHeap _ _ _ | .Tick | .Break _
  | .Continue _ | .Assign _ _ | .Store _ _ | .Get _ _ | .LocValue _ _ | .Install _ _ _ _ _ _
  | .DataBufferWrite _ _ | .FFI _ _ _ _ _ _ | .PtrEq _ _ _ _ _ =>
    unfold word_to_stack.comp; exact List.prefix_refl _
  | .Set _ _ =>
    unfold word_to_stack.comp
    dsimp only
    split
    · exact List.prefix_refl _
    · split <;> exact List.prefix_refl _
  | .ShareInst _ _ _ => simp only [word_to_stack.comp]; split <;> exact List.prefix_refl _
  | .MustTerminate p => simp only [word_to_stack.comp]; exact comp_pre ac perf p bs kf
  | .Seq p1 p2 =>
    simp only [word_to_stack.comp]
    exact (comp_pre ac perf p1 bs kf).trans (comp_pre ac perf p2 _ kf)
  | .If c r ri p1 p2 =>
    have h := (comp_pre ac perf p1 bs kf).trans (comp_pre ac perf p2 _ kf)
    cases ri with
    | Reg => simp only [word_to_stack.comp]; exact h
    | Imm => simp only [word_to_stack.comp]; split <;> exact h
  | .Loop _ p _ => simp only [word_to_stack.comp]; exact comp_pre ac perf p bs kf
  | .Alloc _ _ => simp only [word_to_stack.comp]; exact wLive_pre _ _ _ _
  | .StoreConsts _ _ _ _ _ => simp only [word_to_stack.comp]; exact insert_pre _ _
  | .Call none _ _ _ => simp only [word_to_stack.comp]; exact List.prefix_refl _
  | .Call (some (vs,live,ret_code,l1,l2)) _ _ none =>
    simp only [word_to_stack.comp]
    exact (wLive_pre _ _ _ _).trans (comp_pre ac perf ret_code _ kf)
  | .Call (some (vs,live,ret_code,l1,l2)) _ _ (some (_,handle_code,h1,h2)) =>
    simp only [word_to_stack.comp]
    exact ((wLive_pre _ _ _ _).trans (comp_pre ac perf ret_code _ kf)).trans
      (comp_pre ac perf handle_code _ kf)
termination_by sizeOf p

theorem prog_pre (ac : asm.asm_config) (perf : Bool) (x : wordLang.prog) (y k : Nat)
    (bs : misc.app_list Nat × Nat) :
    misc.append bs.1 <+: misc.append (word_to_stack.compile_prog ac perf x y k bs).2.2.1 := by
  unfold word_to_stack.compile_prog
  exact comp_pre _ _ _ _ _

theorem wts_pre (ac : asm.asm_config) (perf : Bool) (k : Nat) :
    ∀ (ps : List (Nat × Nat × wordLang.prog × backend_common.metadata)) (bs : misc.app_list Nat × Nat),
    misc.append bs.1 <+: misc.append (word_to_stack.compile_word_to_stack ac perf k ps bs).2.2.1 := by
  intro ps
  induction ps with
  | nil => intro bs; exact List.prefix_refl _
  | cons p ps ih =>
    intro bs
    obtain ⟨i, n, p, md⟩ := p
    simp only [word_to_stack.compile_word_to_stack]
    exact (prog_pre _ _ _ _ _ _).trans (ih _)

end Aux.M13PartL
