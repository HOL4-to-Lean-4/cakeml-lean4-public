import CakeML.Compiler.Backend.Semantics.DataSem

namespace Aux.M17PartP
open HOL dataSem dataLang
open semanticPrimitives (result Rerr Rabort Rtype_error Rraise)
open Classical
variable {α β : Type}

def Cleared (out : Option (result (List v) v) × state α β) : Prop :=
  out.1 ≠ none ∧ out.1 ≠ some (Rerr (Rabort Rtype_error)) →
    out.2.locals = LN ∨ ∃ t, out.1 = some (Rerr (Rraise t))

theorem cleared (c : prog) (s : state α β) : Cleared (evaluate (c,s)) := by
  suffices ∀ n, ∀ p (t : state α β), t.clock ≤ n → Cleared (evaluate (p,t)) from
    this s.clock c s (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n less =>
  intro p
  induction hp : sizeOf p using Nat.strongRecOn generalizing p with
  | ind m smaller =>
  subst m
  intro t ht
  have call : ∀ q (u : state α β), u.clock < t.clock → Cleared (evaluate (q,u)) :=
    fun q u h => less _ (Nat.lt_of_lt_of_le h ht) q u (Nat.le_refl _)
  have ret : ∀ {q} {u w : state α β} {r}, evaluate (q,u) = (r,w) →
      u.clock < t.clock → Cleared (r,w) := by
    intro q u w r h hlt
    rw [← h]
    exact call q u hlt
  have child : ∀ q (u : state α β), sizeOf q < sizeOf p → u.clock ≤ n →
      Cleared (evaluate (q,u)) := fun q u h => smaller _ h q rfl u
  clear less smaller
  cases p with
  | Seq a b =>
    rw [evaluate, evaluateAux_fix_clock]
    generalize ha : evaluate (a,t) = res
    obtain ⟨r,u⟩ := res
    have h := child a t (by simp; omega) ht
    rw [ha] at h
    dsimp only
    split
    · have hl := evaluateAux_clock a t
      rw [ha] at hl
      exact child b u (by simp; omega) (Nat.le_trans hl ht)
    · exact h
  | If i a b =>
    rw [evaluate]
    repeat' split
    all_goals first | exact child _ _ (by simp; omega) ht | simp [Cleared]
  | _ =>
    rw [evaluate]
    try dsimp only
    repeat' split
    all_goals try simp only [evaluateAux_fix_clock] at *
    all_goals first
      | (simp [Cleared, flush_state]; done)
      | (apply ret (by assumption)
         simp only [call_env, evaluateAux_push_env_clock, dec_clock]
         omega)
      | (apply call
         have hle : ∀ {q} {u w : state α β} {r}, evaluate (q,u) = (r,w) →
             w.clock ≤ u.clock := by
           intro q u w r h
           simpa only [h] using evaluateAux_clock q u
         have h := hle (by assumption)
         simp only [call_env, evaluateAux_push_env_clock, dec_clock, set_var] at h ⊢
         omega)

end Aux.M17PartP
