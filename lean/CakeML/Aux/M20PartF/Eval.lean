import CakeML.Aux.M20PartF.Basic

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
open wordSem (Word Loc word_loc)
variable {α β γ : Type}

theorem alloc_clock {w : word α} {s t : state α β γ} {r} (ha : alloc w s = (r,t)) :
    t.clock = s.clock := by
  unfold alloc at ha
  split at ha
  · cases ha; rfl
  rename_i s₁ hg
  have hc : s₁.clock = s.clock := by
    unfold gc at hg
    split at hg <;> try contradiction
    split at hg <;> try contradiction
    split at hg <;> try contradiction
    obtain ⟨st, _, rfl⟩ := Option.map_eq_some_iff.mp hg
    rfl
  split at ha
  · cases ha; exact hc
  split at ha <;> cases ha <;> exact hc

theorem stub_call (s t : state α β γ) (p : prog) (n m k : Nat) (r : Option (result α))
    (hf : find_code (.inl gc_stub_location) (fdomsub s.regs 0) s.code = some (.Seq p (.Return 0)))
    (hclk : t.clock ≤ s.clock + k)
    (he : evaluate (p, {set_var 0 (Loc n m) s with clock := s.clock + k}) = (r,t))
    (hr : r ≠ none → r = some (.Halt (Word (n2w 1))))
    (hl : r = none → FLOOKUP t.regs 0 = some (Loc n m)) :
    evaluate (.Call (some (.Skip,0,n,m)) (.inl gc_stub_location) none,
      {s with clock := s.clock + (k+1)}) = (r,t) := by
  rw [evaluate]
  simp only [hf, ← Nat.add_assoc, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel, set_var] 
  rw [evaluate]
  simp only [set_var] at he
  simp only [fix_clock]
  simp only [evaluate,he,fix_clock,Nat.min_eq_right hclk]
  by_cases hr' : r = none
  · subst r
    simp only [↓reduceIte,evaluate,get_var,hl rfl,fix_clock,Nat.min_eq_right hclk,ne_eq,not_true_eq_false]
  · rw [hr hr']
    simp [fix_clock,Nat.min_eq_right hclk]

end Aux.M20PartF
