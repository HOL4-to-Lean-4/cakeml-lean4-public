import CakeML.Aux.PartA.PrefixLub
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Aux.M4PartA.Limits

/- Observations of a clocked run: outcome (none = still running) and io events. -/
open Classical
noncomputable section
namespace Aux.M13PartN
open HOL ffi
open ffi.behaviour ffi.outcome

abbrev Run := Nat → Option outcome × List io_event

theorem behaviour_ne : Nonempty behaviour := ⟨Fail⟩
local instance : Nonempty behaviour := behaviour_ne

def term (f : Run) (b : behaviour) : Prop :=
  ∃ k oc, (f k).1 = some oc ∧ b = Terminate oc (f k).2

def obs (f : Run) : behaviour :=
  match option_some (term f) with
  | some b => b
  | none => Diverge (build_lprefix_lub (IMAGE (fun k => llist.fromList (f k).2) UNIV))

theorem obs_pick {f : Run} (h : ∃ b, term f b) : term f (obs f) := by
  have e : option_some (term f) = some (Classical.epsilon (term f)) := by
    unfold option_some
    rw [dif_pos h]
  unfold obs
  rw [e]
  exact Classical.epsilon_spec h

theorem obs_div {f : Run} (h : ∀ k, (f k).1 = none) :
    obs f = Diverge (build_lprefix_lub (IMAGE (fun k => llist.fromList (f k).2) UNIV)) := by
  have e : option_some (term f) = none := by
    unfold option_some
    rw [dif_neg]
    rintro ⟨b, k, oc, hk, _⟩
    rw [h k] at hk
    cases hk
  unfold obs
  rw [e]

/-- With a stable run the behaviour is the one of any finished clock. -/
theorem obs_term {g : Run} (stab : ∀ k c, (g k).1 ≠ none → g (k+c) = g k)
    {k : Nat} {oc : outcome} (h : (g k).1 = some oc) : obs g = Terminate oc (g k).2 := by
  obtain ⟨j, oc', hj, e⟩ := obs_pick ⟨_, k, oc, h, rfl⟩
  have a := stab k j (by rw [h]; simp)
  have b := stab j k (by rw [hj]; simp)
  rw [Nat.add_comm] at b
  have c : g j = g k := b.symm.trans a
  rw [c] at hj e
  rw [hj] at h
  cases h
  exact e

theorem lub_above {f : Run} (mono : ∀ k c, isPREFIX (f k).2 (f (k+c)).2) (k : Nat) :
    LPREFIX (llist.fromList (f k).2)
      (build_lprefix_lub (IMAGE (fun k => llist.fromList (f k).2) UNIV)) := by
  have hc : lprefix_chain (IMAGE (fun k => llist.fromList (f k).2) UNIV) := by
    rintro _ _ ⟨i, rfl, _⟩ ⟨j, rfl, _⟩
    rcases Nat.le_total i j with h | h
    · left
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      exact semanticsProps.isPREFIX_IMP_LPREFIX _ _ (mono i c)
    · right
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      exact semanticsProps.isPREFIX_IMP_LPREFIX _ _ (mono j c)
  have hs : lprefix_lub _ (build_lprefix_lub (IMAGE (fun k => llist.fromList (f k).2) UNIV)) :=
    _root_.Aux.PrefixLub.build_lprefix_lub_thm hc
  exact hs.1 _ ⟨k, rfl, trivial⟩

theorem obs_sim {f g : Run} {bad : Nat → Prop}
    (sim : ∀ k, ∃ c, f k = g (k+c) ∨
      (bad k ∧ (g (k+c)).1 = some Resource_limit_hit ∧ isPREFIX (g (k+c)).2 (f k).2))
    (stab : ∀ k c, (g k).1 ≠ none → g (k+c) = g k)
    (monof : ∀ k c, isPREFIX (f k).2 (f (k+c)).2)
    (monog : ∀ k c, isPREFIX (g k).2 (g (k+c)).2) :
    obs g = obs f ∨ ((∃ k, bad k) ∧
      semanticsProps.extend_with_resource_limit (INSERT (obs f) EMPTY) (obs g)) := by
  by_cases ht : ∃ k oc, (f k).1 = some oc
  · obtain ⟨k0, oc0, h0⟩ := ht
    obtain ⟨k, oc, h, e⟩ := obs_pick (f := f) ⟨_, k0, oc0, h0, rfl⟩
    obtain ⟨c, hs | ⟨hb, hr, hp⟩⟩ := sim k
    · left
      rw [hs] at h e
      rw [obs_term stab h, e]
    · right
      refine ⟨⟨k, hb⟩, .inl (.inr ⟨_, obs_term stab hr, oc, (f k).2, ?_, hp⟩)⟩
      exact .inl e.symm
  · have hn : ∀ k, (f k).1 = none := by
      intro k
      cases h : (f k).1 with
      | none => rfl
      | some oc => exact (ht ⟨k, oc, h⟩).elim
    by_cases hg : ∃ k, (g k).1 ≠ none
    · obtain ⟨k, hk⟩ := hg
      obtain ⟨c, hs | ⟨hb, hr, hp⟩⟩ := sim k
      · rw [stab k c hk] at hs
        rw [← hs] at hk
        exact (hk (hn k)).elim
      · right
        refine ⟨⟨k, hb⟩, .inr ⟨_, obs_term stab hr, _, .inl (obs_div hn).symm, ?_⟩⟩
        exact _root_.Aux.M4PartA.bounded_prefix hp (lub_above monof k)
    · have hg' : ∀ k, (g k).1 = none := fun k => Classical.byContradiction fun h => hg ⟨k, h⟩
      have eq : ∀ k, ∃ c, f k = g (k+c) := by
        intro k
        obtain ⟨c, hs | ⟨_, hr, _⟩⟩ := sim k
        · exact ⟨c, hs⟩
        · rw [hg' _] at hr
          cases hr
      left
      rw [obs_div hn, obs_div hg']
      congr 1
      apply _root_.Aux.M4PartA.lub_eq (fun k => (g k).2) (fun k => (f k).2)
      · intro k
        obtain ⟨c, h⟩ := eq k
        exact ⟨k, by rw [h]; exact monog k c⟩
      · intro k
        obtain ⟨c, h⟩ := eq k
        exact ⟨k+c, by rw [h]; exact monog (k+c) 0⟩

end Aux.M13PartN
