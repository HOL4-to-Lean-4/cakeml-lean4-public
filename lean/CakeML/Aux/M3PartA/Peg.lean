import CakeML.Aux.M3PartA.Updates
import CakeML.Aux.PartA.Basic
import CakeML.Prelude.PegExec

noncomputable section
namespace Aux.M3PartA
open HOL Classical

theorem owhile_step (g : α → Prop) (f : α → α) (x : α) (hg : g x) :
    OWHILE g f x = OWHILE g f (f x) := by
  let P := fun n => ¬ g (FUNPOW f n x)
  let Q := fun n => ¬ g (FUNPOW f n (f x))
  have he : (∃ n, P n) ↔ ∃ n, Q n := by
    constructor
    · rintro ⟨_ | k, hk⟩
      · exact False.elim (hk hg)
      · exact ⟨k,hk⟩
    · exact fun ⟨k,hk⟩ => ⟨k+1,hk⟩
  change (OLEAST P).map _ = (OLEAST Q).map _
  by_cases h : ∃ n, Q n
  · obtain ⟨hq, hmin⟩ := Aux.LEAST_spec Q h
    have hp : LEAST P = LEAST Q + 1 := by
      apply Aux.LEAST_eq
      refine ⟨hq, ?_⟩
      intro m hm
      cases m with
      | zero => exact fun hh => hh hg
      | succ k => exact hmin k (by omega)
    simp [OLEAST, he.mpr h, h, hp, FUNPOW]
  · simp [OLEAST, he, h]

theorem exec_nt {G : peg.peg α β γ δ} {n e} (h : FLOOKUP G.rules n = some e)
    (f : γ → γ) (i r eo errs k fk) :
    pegexec.peg_exec G (.nt n f) i r eo errs k fk =
      pegexec.peg_exec G e i r eo errs (.appf1 f k) fk := by
  unfold pegexec.peg_exec pegexec.coreloop
  rw [owhile_step _ _ (pegexec.EV (.nt n f) i r eo errs k fk) (by trivial)]
  simp only [pegexec.coreloop.step, h]

theorem updated_lookup [DecidableEq α] {xs : List (α × β)} {key : α} {v : β}
    (h : lookupUpdates key xs none = some v) : FLOOKUP (FUPDATE_LIST FEMPTY xs) key = some v :=
  (lookupUpdates_spec key xs FEMPTY).trans h

theorem missing_nt {G : peg.peg α β γ δ} {n} (h : FLOOKUP G.rules n = none)
    (f : γ → γ) (i r eo errs k fk) :
    pegexec.peg_exec G (.nt n f) i r eo errs k fk = .Looped := by
  unfold pegexec.peg_exec pegexec.coreloop
  rw [owhile_step _ _ (pegexec.EV (.nt n f) i r eo errs k fk) (by trivial)]
  simp only [pegexec.coreloop.step, h]
  have pow (n) : FUNPOW (pegexec.coreloop.step G) n .Looped = .Looped := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [FUNPOW, pegexec.coreloop.step] using ih
  simp [OWHILE, OLEAST, pow]

theorem updated_none [DecidableEq α] {xs : List (α × β)} {key : α}
    (h : lookupUpdates key xs none = none) : FLOOKUP (FUPDATE_LIST FEMPTY xs) key = none :=
  (lookupUpdates_spec key xs FEMPTY).trans h

theorem bind_guard (o : Option α) (P : α → Prop) :
    (OPTION_BIND o (fun a => OPTION_GUARD (P a)) = some ()) = (∃ a, o = some a ∧ P a) := by
  cases o with
  | none => simp [OPTION_BIND]
  | some a => by_cases h : P a <;> simp [OPTION_BIND, OPTION_GUARD, h]

theorem bind_pair_guard (o : Option (α × β)) (P : β → Prop) :
    (OPTION_BIND o (fun | (_, b) => OPTION_GUARD (P b)) = some ()) = (∃ a b, o = some (a,b) ∧ P b) := by
  cases o with
  | none => simp [OPTION_BIND]
  | some p => rcases p with ⟨a,b⟩; by_cases h : P b <;> simp [OPTION_BIND, OPTION_GUARD, h, and_assoc]


def ntUses : peg.pegsym α β γ δ → List (grammar.inf β × (γ → γ))
  | .nt n f => [(n,f)]
  | .seq a b _ | .choice a b _ => ntUses a ++ ntUses b
  | .not a _ | .rpt a _ => ntUses a
  | _ => []

theorem ntUses_sub {e : peg.pegsym α β γ δ} (h : (n,f) ∈ ntUses e) :
    peg.subexprs e (.nt n f) := by
  induction e with
  | nt m g => simp [ntUses] at h; obtain ⟨rfl,rfl⟩ := h; exact Or.inl rfl
  | seq a b _ ia ib | choice a b _ ia ib =>
    rcases List.mem_append.mp h with h | h
    · exact Or.inr (Or.inl (ia h))
    · exact Or.inr (Or.inr (ib h))
  | not a _ ih | rpt a _ ih => exact Or.inr (ih h)
  | _ => cases h

theorem nt_in_rule {G : peg.peg α β γ δ} [DecidableEq (grammar.inf β)] {xs}
    (hG : G.rules = FUPDATE_LIST FEMPTY xs) (k : grammar.inf β) {e n f}
    (he : lookupUpdates k xs none = some e) (hn : (n,f) ∈ ntUses e) :
    peg.nt n f ∈ peg.Gexprs G := by
  refine ⟨_,⟨e,rfl,Or.inr ⟨k,?_⟩⟩,ntUses_sub hn⟩
  rw [hG]
  exact updated_lookup he


end Aux.M3PartA
end
