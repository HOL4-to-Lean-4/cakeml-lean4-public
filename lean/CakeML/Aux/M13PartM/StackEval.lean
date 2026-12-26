/-
  Clean evaluation equations for `stackSem.evaluate`.
-/
import CakeML.Aux.M13PartM.Clock
import CakeML.Compiler.Backend.WordToStack
import CakeML.Aux.PartA.Spt

open Classical
noncomputable section
namespace Aux.M13PartM
open HOL stackLang stackSem wordSem

variable {α C F : Type}

theorem ev_Skip (s : stackSem.state α C F) : stackSem.evaluate (.Skip,s) = (none,s) := by
  rw [stackSem.evaluate]

theorem ev_Seq (p q : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.evaluate (.Seq p q,s) =
      if (stackSem.evaluate (p,s)).1 = none then stackSem.evaluate (q,(stackSem.evaluate (p,s)).2)
      else stackSem.evaluate (p,s) := by
  rw [stackSem.evaluate, fix_ev]

theorem ev_Seq_none {p : stackLang.prog} {s t : stackSem.state α C F}
    (h : stackSem.evaluate (p,s) = (none,t)) (q : stackLang.prog) :
    stackSem.evaluate (.Seq p q,s) = stackSem.evaluate (q,t) := by
  rw [ev_Seq, h]; simp

theorem ev_Seq_some {p : stackLang.prog} {s t : stackSem.state α C F} {r : stackSem.result α}
    (h : stackSem.evaluate (p,s) = (some r,t)) (q : stackLang.prog) :
    stackSem.evaluate (.Seq p q,s) = (some r,t) := by
  rw [ev_Seq, h]; simp

theorem ev_Seq_assoc (p q r : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.evaluate (.Seq (.Seq p q) r,s) = stackSem.evaluate (.Seq p (.Seq q r),s) := by
  rcases h : stackSem.evaluate (p,s) with ⟨_ | a, t⟩
  · rw [ev_Seq_none h, ev_Seq, ev_Seq_none h, ← ev_Seq]
  · rw [ev_Seq_some h, ev_Seq_some (ev_Seq_some h q)]

theorem ev_Seq_Skip (p : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.evaluate (.Seq p .Skip,s) = stackSem.evaluate (p,s) := by
  rcases h : stackSem.evaluate (p,s) with ⟨_ | a, t⟩
  · rw [ev_Seq_none h, ev_Skip]
  · rw [ev_Seq_some h]

theorem ev_Skip_Seq (p : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.evaluate (.Seq .Skip p,s) = stackSem.evaluate (p,s) := ev_Seq_none (ev_Skip s) p

/-- Congruence in the second component. -/
theorem ev_Seq_congr (p : stackLang.prog) {q q' : stackLang.prog}
    (h : ∀ s : stackSem.state α C F, stackSem.evaluate (q,s) = stackSem.evaluate (q',s))
    (s : stackSem.state α C F) :
    stackSem.evaluate (.Seq p q,s) = stackSem.evaluate (.Seq p q',s) := by
  rw [ev_Seq, ev_Seq, h]

theorem ev_StackLoad {s : stackSem.state α C F} {r n : Nat} (hu : s.use_stack = true)
    (h : s.stack_space + n < s.stack.length) :
    stackSem.evaluate (.StackLoad r n,s) = (none,stackSem.set_var r (EL (s.stack_space+n) s.stack) s) := by
  rw [stackSem.evaluate]; simp [hu, h]

theorem ev_StackStore {s : stackSem.state α C F} {r n : Nat} {x : word_loc α} (hu : s.use_stack = true)
    (h : s.stack_space + n < s.stack.length) (hx : stackSem.get_var r s = some x) :
    stackSem.evaluate (.StackStore r n,s) = (none,{s with stack := s.stack.set (s.stack_space+n) x}) := by
  rw [stackSem.evaluate]; simp [hu, h, hx]

theorem ev_StackAlloc {s : stackSem.state α C F} {n : Nat} (hu : s.use_stack = true) (h : n ≤ s.stack_space) :
    stackSem.evaluate (.StackAlloc n,s) = (none,{s with stack_space := s.stack_space - n}) := by
  rw [stackSem.evaluate]; simp [hu, Nat.not_lt.2 h]

theorem ev_StackAlloc_fail {s : stackSem.state α C F} {n : Nat} (hu : s.use_stack = true) (h : s.stack_space < n) :
    stackSem.evaluate (.StackAlloc n,s) = (some (.Halt (.Word 2)),stackSem.empty_env s) := by
  rw [stackSem.evaluate]; simp [hu, h]

theorem ev_StackFree {s : stackSem.state α C F} {n : Nat} (hu : s.use_stack = true)
    (h : s.stack_space + n ≤ s.stack.length) :
    stackSem.evaluate (.StackFree n,s) = (none,{s with stack_space := s.stack_space + n}) := by
  rw [stackSem.evaluate]; simp [hu, Nat.not_lt.2 h]

theorem ev_Inst {s s' : stackSem.state α C F} {i : asm.inst} (h : stackSem.inst i s = some s') :
    stackSem.evaluate (.Inst i,s) = (none,s') := by
  rw [stackSem.evaluate]; simp [h]

theorem ev_LocValue {s : stackSem.state α C F} {r l1 l2 : Nat} (h : stackSem.loc_check s.code (l1,l2)) :
    stackSem.evaluate (.LocValue r l1 l2,s) = (none,stackSem.set_var r (.Loc l1 l2) s) := by
  rw [stackSem.evaluate]; simp [h]

theorem ev_Get {s : stackSem.state α C F} {r : Nat} {n : store_name} {x : word_loc α}
    (hu : s.use_store = true) (h : FLOOKUP s.store n = some x) :
    stackSem.evaluate (.Get r n,s) = (none,stackSem.set_var r x s) := by
  rw [stackSem.evaluate]; simp [hu, h]

theorem ev_Set {s : stackSem.state α C F} {r : Nat} {n : store_name} {x : word_loc α}
    (hu : s.use_store = true) (h : stackSem.get_var r s = some x) :
    stackSem.evaluate (.Set n r,s) = (none,stackSem.set_store n x s) := by
  rw [stackSem.evaluate]; simp [hu, h]

theorem inst_Const (r : Nat) (w : Int) (s : stackSem.state α C F) :
    stackSem.inst (.Const r w) s = some (stackSem.set_var r (.Word (i2w w)) s) := by
  simp [stackSem.inst, stackSem.assign, stackSem.word_exp, stackSem.set_word]

theorem ev_const_inst (r : Nat) (w : Int) (s : stackSem.state α C F) :
    stackSem.evaluate (const_inst r w,s) = (none,stackSem.set_var r (.Word (i2w w)) s) :=
  ev_Inst (inst_Const r w s)

/-! ### programs whose evaluation does not look at the clock -/

/-- Evaluation commutes with overwriting the clock. -/
def ClkFree (α C F : Type) (p : stackLang.prog) : Prop :=
  ∀ (s : stackSem.state α C F) (c : Nat), stackSem.evaluate (p,{s with clock := c}) =
    ((stackSem.evaluate (p,s)).1,{(stackSem.evaluate (p,s)).2 with clock := c})

theorem clkFree_Skip : ClkFree α C F .Skip := by
  intro s c; rw [ev_Skip, ev_Skip]

theorem clkFree_Seq {p q : stackLang.prog} (hp : ClkFree α C F p) (hq : ClkFree α C F q) :
    ClkFree α C F (.Seq p q) := by
  intro s c
  have h1 := hp s c
  rcases h : stackSem.evaluate (p,s) with ⟨_ | a, t⟩
  · rw [h] at h1; rw [ev_Seq_none h, ev_Seq_none h1]; exact hq t c
  · rw [h] at h1; rw [ev_Seq_some h, ev_Seq_some h1]

theorem clkFree_StackLoad (r n : Nat) : ClkFree α C F (.StackLoad r n) := by
  intro s c; rw [stackSem.evaluate, stackSem.evaluate]; dsimp only
  repeat' split
  all_goals rfl

theorem clkFree_StackStore (r n : Nat) : ClkFree α C F (.StackStore r n) := by
  intro s c; rw [stackSem.evaluate, stackSem.evaluate]
  simp only [stackSem.get_var]
  repeat' split
  all_goals rfl

theorem clkFree_StackAlloc (n : Nat) : ClkFree α C F (.StackAlloc n) := by
  intro s c; rw [stackSem.evaluate, stackSem.evaluate]; dsimp only
  repeat' split
  all_goals rfl

theorem clkFree_StackFree (n : Nat) : ClkFree α C F (.StackFree n) := by
  intro s c; rw [stackSem.evaluate, stackSem.evaluate]; dsimp only
  repeat' split
  all_goals rfl

theorem clkFree_StackGetSize (n : Nat) : ClkFree α C F (.StackGetSize n) := by
  intro s c; rw [stackSem.evaluate, stackSem.evaluate]; dsimp only
  repeat' split
  all_goals rfl

theorem clkFree_Get (r : Nat) (n : store_name) : ClkFree α C F (.Get r n) := by
  intro s c; rw [stackSem.evaluate, stackSem.evaluate]; dsimp only
  repeat' split
  all_goals rfl

theorem clkFree_Set (r : Nat) (n : store_name) : ClkFree α C F (.Set n r) := by
  intro s c; rw [stackSem.evaluate, stackSem.evaluate]
  simp only [stackSem.get_var]
  repeat' split
  all_goals rfl

theorem clkFree_LocValue (r l1 l2 : Nat) : ClkFree α C F (.LocValue r l1 l2) := by
  intro s c; rw [stackSem.evaluate, stackSem.evaluate]; dsimp only
  repeat' split
  all_goals rfl

theorem clkFree_const (r : Nat) (w : Int) : ClkFree α C F (const_inst r w) := by
  intro s c; rw [ev_const_inst, ev_const_inst]; rfl

/-! ### `wStackLoad`, `wStackStore`, ... -/

open word_to_stack

theorem clkFree_wStackLoad : ∀ (l : List (Nat × Nat)) {p : stackLang.prog}, ClkFree α C F p →
    ClkFree α C F (wStackLoad l p)
  | [], _, h => h
  | (_, _) :: l, _, h => clkFree_Seq (clkFree_StackLoad _ _) (clkFree_wStackLoad l h)

theorem ev_wStackLoad_seq : ∀ (l : List (Nat × Nat)) (p : stackLang.prog) (s : stackSem.state α C F),
    stackSem.evaluate (wStackLoad l p,s) = stackSem.evaluate (.Seq (wStackLoad l .Skip) p,s)
  | [], p, s => (ev_Skip_Seq p s).symm
  | (r, i) :: l, p, s => by
    show stackSem.evaluate (.Seq (.StackLoad r i) (wStackLoad l p),s) =
      stackSem.evaluate (.Seq (.Seq (.StackLoad r i) (wStackLoad l .Skip)) p,s)
    rw [ev_Seq_assoc]
    exact ev_Seq_congr _ (ev_wStackLoad_seq l p) s

theorem clkFree_wLive (bits : Nat) (x : wordLang.cutsets) (bs : misc.app_list Nat × Nat) (kf : Nat × Nat × Nat) :
    ClkFree α C F (wLive bits x bs kf).1 := by
  unfold wLive
  split
  · exact clkFree_Skip
  · exact clkFree_Seq (clkFree_const _ _) (clkFree_StackStore _ _)

theorem clkFree_call_dest (dest : Option Nat) (args : List Nat) (kf : Nat × Nat × Nat) :
    ClkFree α C F (call_dest dest args kf).1 := by
  unfold call_dest
  split
  · exact clkFree_Skip
  · split
    · exact clkFree_Skip
    · exact clkFree_wStackLoad _ clkFree_Skip

theorem clkFree_PushHandler (a b : Nat) (kf : Nat × Nat × Nat) : ClkFree α C F (PushHandler false a b kf) := by
  unfold PushHandler
  exact clkFree_Seq (clkFree_StackAlloc _) <| clkFree_Seq (clkFree_const _ _) <|
    clkFree_Seq (clkFree_StackStore _ _) <| clkFree_Seq (clkFree_LocValue _ _ _) <|
    clkFree_Seq (clkFree_StackStore _ _) <| clkFree_Seq (clkFree_Get _ _) <|
    clkFree_Seq (clkFree_StackStore _ _) <| clkFree_Seq clkFree_Skip <|
    clkFree_Seq (clkFree_StackGetSize _) (clkFree_Set _ _)

theorem clkFree_PopHandler (kf : Nat × Nat × Nat) {p : stackLang.prog} (h : ClkFree α C F p) :
    ClkFree α C F (PopHandler false kf p) :=
  clkFree_Seq (clkFree_StackLoad _ _) <| clkFree_Seq (clkFree_Set _ _) <| clkFree_Seq (clkFree_StackFree _) h

theorem ev_PopHandler_seq (kf : Nat × Nat × Nat) (p : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.evaluate (PopHandler false kf p,s) =
      stackSem.evaluate (.Seq (PopHandler false kf .Skip) p,s) := by
  unfold PopHandler
  rw [ev_Seq_assoc]
  refine ev_Seq_congr _ (fun s => ?_) s
  rw [ev_Seq_assoc]
  refine ev_Seq_congr _ (fun s => ?_) s
  rw [ev_Seq_assoc]
  exact ev_Seq_congr _ (fun s => (ev_Skip_Seq p s).symm) s

theorem ev_stack_move_seq : ∀ (a b c d : Nat) (p : stackLang.prog) (s : stackSem.state α C F),
    stackSem.evaluate (stack_move a b c d p,s) =
      stackSem.evaluate (.Seq p (stack_move a b c d .Skip),s)
  | 0, _, _, _, p, s => (ev_Seq_Skip p s).symm
  | n+1, b, c, d, p, s => by
    show stackSem.evaluate (.Seq (stack_move n (b+1) c d p) _,s) =
      stackSem.evaluate (.Seq p (.Seq (stack_move n (b+1) c d .Skip) _),s)
    rw [ev_Seq (stack_move n (b+1) c d p), ev_stack_move_seq n, ← ev_Seq, ev_Seq_assoc]

theorem ev_wRegWrite1_seq (g : Nat → stackLang.prog) (r : Nat) (kf : Nat × Nat × Nat)
    (s : stackSem.state α C F) :
    stackSem.evaluate (wRegWrite1 g r kf,s) =
      stackSem.evaluate (.Seq (g (wReg1 r kf).2) (wStackStore (wReg1 r kf).1 .Skip),s) := by
  unfold wRegWrite1 wReg1
  dsimp only
  split
  · exact (ev_Seq_Skip _ s).symm
  · exact ev_Seq_congr _ (fun s => (ev_Skip_Seq _ s).symm) s

theorem ev_wRegWrite2_seq (g : Nat → stackLang.prog) (r : Nat) (kf : Nat × Nat × Nat)
    (s : stackSem.state α C F) :
    stackSem.evaluate (wRegWrite2 g r kf,s) =
      stackSem.evaluate (.Seq (g (wReg2 r kf).2) (wStackStore (wReg2 r kf).1 .Skip),s) := by
  unfold wRegWrite2 wReg2
  dsimp only
  split
  · exact (ev_Seq_Skip _ s).symm
  · exact ev_Seq_congr _ (fun s => (ev_Skip_Seq _ s).symm) s

end Aux.M13PartM
