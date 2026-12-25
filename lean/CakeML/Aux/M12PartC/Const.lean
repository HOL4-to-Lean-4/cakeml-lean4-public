import CakeML.Aux.M12PartC.Clock
import CakeML.Compiler.Backend.Semantics.BackendProps

/-! Constant components of the state, and growth of `stack_max`. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open wordSem wordLang
open stackLang (store_name)

/-- The constant components. -/
def cR {α C F : Type} (s1 s2 : state α C F) : Prop :=
  s1.gc_fun = s2.gc_fun ∧ s1.ptr_eq_rel = s2.ptr_eq_rel ∧
  (s1.ptr_eq_oracle = none → s2.ptr_eq_oracle = none) ∧ s1.mdomain = s2.mdomain ∧
  s1.sh_mdomain = s2.sh_mdomain ∧ (s1.be ↔ s2.be) ∧ s1.compile = s2.compile ∧
  s1.stack_limit = s2.stack_limit

theorem cR_refl {α C F : Type} (s : state α C F) : cR s s :=
  ⟨rfl, rfl, id, rfl, rfl, Iff.rfl, rfl, rfl⟩

theorem ev_cR {α C F : Type} (p : prog) (s : state α C F) : cR s (evaluate (p,s)).2 := by
  refine ev_rel' (R := cR) cR_refl ?_ ?_ ?_ ?_ ?_ (fun s _ => cR_refl s) (fun s _ _ => cR_refl s)
    (fun s _ _ => cR_refl s) (fun _ _ _ _ s => cR_refl s) ?_ ?_ p s
  · rintro s t u ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
    exact ⟨a1.trans b1, a2.trans b2, fun h => b3 (a3 h), a4.trans b4, a5.trans b5, a6.trans b6,
      a7.trans b7, a8.trans b8⟩
  · intro p s h
    rw [leaf_form p s h]
    exact cR_refl s
  · intro a b c d e n s
    simp only [evaluate]
    repeat' split
    all_goals first
      | exact cR_refl s
      | exact ⟨rfl, rfl, fun h => by simp only [h, Option.map_none], rfl, rfl, Iff.rfl, rfl, rfl⟩
  · intro a b c d e s
    simp only [evaluate]
    cases h : s.ptr_eq_oracle with
    | none =>
      dsimp only
      repeat' split
      all_goals exact ⟨rfl, rfl, fun _ => h, rfl, rfl, Iff.rfl, rfl, rfl⟩
    | some po =>
      dsimp only
      repeat' split
      all_goals exact ⟨rfl, rfl, fun h' => (by rw [h] at h'; cases h'), rfl, rfl, Iff.rfl, rfl, rfl⟩
  · intro s; rw [flush_true]; exact cR_refl s
  · intro s t h
    unfold pop_env at h
    split at h
    · cases h; exact cR_refl s
    · cases h; exact cR_refl s
    · cases h
  · intro s args ss envs h; rw [flush_true]; exact cR_refl s

/-! ### `stack_max` -/

open backendProps

theorem ole_max {a b : Option Nat} : option_le a (HOL.OPTION_MAP2 max a b) := by
  cases a <;> cases b <;> simp only [HOL.OPTION_MAP2, option_le] <;> omega

theorem ole_max_r {a b : Option Nat} : option_le b (HOL.OPTION_MAP2 max a b) := by
  cases a <;> cases b <;> simp only [HOL.OPTION_MAP2, option_le] <;> omega

theorem ole_refl (a : Option Nat) : option_le a a := by
  cases a <;> simp only [option_le] <;> omega

theorem ole_none (a : Option Nat) : option_le a none := by
  cases a <;> simp only [option_le]

theorem ole_trans {a b c : Option Nat} (h1 : option_le a b) (h2 : option_le b c) : option_le a c := by
  cases a <;> cases b <;> cases c <;> simp only [option_le] at * <;> omega

/-- `stack_max` only grows. -/
def mR {α C F : Type} (s t : state α C F) : Prop := option_le s.stack_max t.stack_max

theorem mR_refl {α C F : Type} (s : state α C F) : mR s s := ole_refl _

theorem mR_trans {α C F : Type} {s t u : state α C F} (h1 : mR s t) (h2 : mR t u) : mR s u :=
  ole_trans h1 h2

theorem mR_callSt {α C F : Type} (args : List (word_loc α)) (ss : Option Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (h : Option (Nat × prog × Nat × Nat)) (s : state α C F) : mR s (callSt args ss envs h s) :=
  ole_trans (ole_max (a := s.stack_max)) ole_max

theorem mR_call_env {α C F : Type} (args : List (word_loc α)) (ss : Option Nat)
    (s : state α C F) : mR s (call_env args ss s) := ole_max

theorem mR_alloc {α C F : Type} (w : HOL.word α) (names : cutsets) (s : state α C F) :
    mR s (alloc w names s).2 := by
  unfold alloc
  simp only [flush_true]
  split
  · exact mR_refl s
  · rename_i envs _
    have a0 : mR s (push_env envs none (set_store store_name.AllocSize (.Word w) s)) := ole_max
    split
    · exact mR_refl s
    · rename_i s1 h1
      obtain ⟨_, _, a1⟩ := gc_keep h1
      have b1 : mR s s1 := by unfold mR; rw [a1]; exact a0
      split
      · exact b1
      · rename_i s2 h2
        obtain ⟨_, _, a2⟩ := pop_env_keep h2
        have b2 : mR s s2 := by unfold mR; rw [a2]; exact b1
        split
        · split
          · split <;> exact b2
          · exact b2
        · exact b2

theorem share_inst_max {α β C F : Type} (op : asm.memop) (v : Nat) (a : HOL.word α) (s : state α C F) :
    (share_inst op v a s : Option (result β) × state α C F).2.stack_max = s.stack_max := by
  have key : ∀ r : Option (ffi.ffi_result F),
      (sh_mem_set_var r v s : Option (result β) × state α C F).2.stack_max = s.stack_max := by
    intro r; cases r with
    | none => rfl
    | some r => cases r <;> simp only [sh_mem_set_var, flush_true] <;> rfl
  cases op with
  | Load => exact key _
  | Load8 => exact key _
  | Load16 => exact key _
  | Load32 => exact key _
  | Store =>
    simp only [share_inst, sh_mem_store, flush_true]
    repeat' split
    all_goals rfl
  | Store8 =>
    simp only [share_inst, sh_mem_store_byte, flush_true]
    repeat' split
    all_goals rfl
  | Store16 =>
    simp only [share_inst, sh_mem_store16, flush_true]
    repeat' split
    all_goals rfl
  | Store32 =>
    simp only [share_inst, sh_mem_store32, flush_true]
    repeat' split
    all_goals rfl

/-- Leaf programs other than `Alloc` do not change `stack_max`. -/
theorem leaf_max {α C F : Type} : ∀ p, isLeaf p → (∀ n names, p ≠ .Alloc n names) →
    ∀ s : state α C F, (evaluate (p,s)).2.stack_max = s.stack_max := by
  apply leaf_cases
  · intro p h _ s; rw [quiet_form p s h]; rfl
  · intro n names h; exact (h n names rfl).elim
  · intro n _ s
    simp only [evaluate]
    split
    · rfl
    · unfold jump_exc
      split
      · rename_i h
        split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      · rfl
  · intro n ms _ s
    simp only [evaluate, flush_false]
    split <;> rfl
  · intro i a b c d n _ s
    simp only [evaluate, flush_true]
    repeat' split
    all_goals rfl
  · intro op v e _ s
    simp only [evaluate]
    split
    · exact share_inst_max _ _ _ _
    · rfl

theorem ev_mR {α C F : Type} (p : prog) (s : state α C F) : mR s (evaluate (p,s)).2 := by
  refine ev_rel' (R := mR) mR_refl (fun _ _ _ => mR_trans) ?_ ?_ ?_ ?_ (fun s _ => mR_refl s)
    (fun s _ _ => mR_refl s) (fun s _ _ => mR_call_env _ _ (dec_clock s))
    (fun _ _ _ _ s => mR_callSt _ _ _ _ s) ?_ ?_ p s
  · intro p s h
    by_cases ha : ∃ n names, p = .Alloc n names
    · obtain ⟨n, names, rfl⟩ := ha
      simp only [evaluate]
      split
      · exact mR_alloc _ _ _
      · exact mR_refl s
    · unfold mR
      rw [leaf_max p h (fun n names e => ha ⟨n, names, e⟩) s]
      exact ole_refl _
  · intro a b c d e n s
    simp only [evaluate]
    repeat' split
    all_goals first
      | exact mR_refl s
      | exact ole_none _
  · intro a b c d e s
    simp only [evaluate]
    repeat' split
    all_goals exact mR_refl s
  · intro s; rw [flush_true]; exact mR_refl s
  · intro s t h; unfold mR; rw [(pop_env_keep h).2.2]; exact ole_refl _
  · intro s args ss envs h; rw [flush_true]
    exact ole_trans (ole_max (a := s.stack_max)) ole_max

theorem callRet_mR {α C F : Type} (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (rh : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (r : Option (result α) × state α C F) :
    mR r.2 (callRet ns envs rh l1 l2 handler r).2 := by
  obtain ⟨r, t⟩ := r
  rcases r with _ | r
  · exact mR_refl _
  · cases r with
    | Result v ys =>
      simp only [callRet]
      split
      · exact mR_refl _
      · split
        · exact mR_refl _
        · rename_i s1 h1
          have e : t.stack_max = s1.stack_max := (pop_env_keep h1).2.2.symm
          split
          · unfold mR; rw [e]; exact ev_mR rh (set_vars ns ys s1)
          · unfold mR; rw [e]; exact mR_refl s1
    | Exception v w =>
      simp only [callRet]
      split
      · exact mR_refl _
      · split
        · exact mR_refl _
        · split
          · exact ev_mR _ (set_var _ w t)
          · exact mR_refl _
    | _ => exact mR_refl _

end Aux.M12PartC
