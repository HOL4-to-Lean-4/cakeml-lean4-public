import CakeML.Aux.M17PartP.Calls

namespace Aux.M17PartP
open HOL dataSem dataLang
open semanticPrimitives (result Rerr Rabort Rtype_error)
open Classical

variable {α β : Type}

abbrev Out (α β : Type) := Option (result (List v) v) × state α β

def Sim (R : spt v → spt v → Prop) (a b : Out α β) : Prop :=
  a.1 ≠ some (Rerr (Rabort Rtype_error)) →
    ∃ w safe peak sm, b = (a.1, if a.1 = none then
        {a.2 with locals := w, stack_max := sm, safe_for_space := safe, peak_heap_length := peak}
      else {a.2 with stack_max := sm, safe_for_space := safe, peak_heap_length := peak}) ∧
      R a.2.locals w

variable {R : spt v → spt v → Prop}

theorem same (refl : ∀ l, R l l) (a b : Out α β)
    (h : a.1 ≠ some (Rerr (Rabort Rtype_error)) → b = a) : Sim R a b := by
  intro hn
  rw [h hn]
  refine ⟨a.2.locals, a.2.safe_for_space, a.2.peak_heap_length, a.2.stack_max, ?_, refl _⟩
  split <;> rfl

theorem bad (s : state α β) (b : Out α β) :
    Sim R (some (Rerr (Rabort Rtype_error)),s) b := fun h => (h rfl).elim

theorem nextState {s t : state α β} (rel : R s.locals t.locals)
    (eq : t = {s with
      locals := t.locals, stack_max := t.stack_max,
      safe_for_space := t.safe_for_space, peak_heap_length := t.peak_heap_length}) :
    Sim R (none,s) (none,t) := by
  intro _
  exact ⟨_, _, _, _, congrArg (fun u => (none,u)) eq, rel⟩

theorem seqSim (a b : Out α β) (q : prog) (hab : Sim R a b)
    (step : ∀ s t : state α β, R s.locals t.locals →
      t = {s with
        locals := t.locals, stack_max := t.stack_max, safe_for_space := t.safe_for_space,
        peak_heap_length := t.peak_heap_length} →
      Sim R (evaluate (q,s)) (evaluate (q,t))) :
    Sim R (if a.1 = none then evaluate (q,a.2) else a)
      (if b.1 = none then evaluate (q,b.2) else b) := by
  by_cases hn : a.1 = none
  · obtain ⟨w, safe, peak, sm, hb, hr⟩ := hab (by rw [hn]; simp)
    rw [if_pos hn, hb]
    rw [if_pos hn]
    simp only [hn, ↓reduceIte]
    exact step _ _ hr rfl
  · rw [if_neg hn]
    intro h
    obtain ⟨w, safe, peak, sm, hb, hr⟩ := hab h
    rw [if_neg (by rw [hb]; exact hn)]
    exact ⟨_, _, _, _, hb, hr⟩

theorem simStats (q : prog) (s t : state α β)
    (ih : Sim R (evaluate (q,s)) (evaluate (q,{s with locals := t.locals})))
    (eq : t = {s with
        locals := t.locals, stack_max := t.stack_max,
        safe_for_space := t.safe_for_space, peak_heap_length := t.peak_heap_length})
    (swap : ∀ (u u' : state α β) r sm safe peak,
      evaluate (q,u) = (r,u') →
        ∃ sm' safe' peak', evaluate (q,{u with stack_max := sm, safe_for_space := safe, peak_heap_length := peak}) =
          (r,{u' with stack_max := sm', safe_for_space := safe', peak_heap_length := peak'})) :
    Sim R (evaluate (q,s)) (evaluate (q,t)) := by
  intro h
  obtain ⟨w,safe,peak,sm,he,hr⟩ := ih h
  obtain ⟨sm',safe',peak',he'⟩ := swap _ _ _ t.stack_max t.safe_for_space t.peak_heap_length he
  refine ⟨w,safe',peak',sm',?_,hr⟩
  conv => lhs; arg 1; arg 2; rw [eq]
  split at he' <;> split <;> first | contradiction | exact he'

end Aux.M17PartP
