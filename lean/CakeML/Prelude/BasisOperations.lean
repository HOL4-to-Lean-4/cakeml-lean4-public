import CakeML.Prelude.LazyAppend
import CakeML.Prelude.PegExec
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Ieee
noncomputable section
open Classical
namespace HOL
variable {α β : Type}
namespace Aux

/- HOL4: While$WHILE and While$LEAST. The base already chose a value for
   LEAST (λn. F), so the successor loop with no exit must share that value. -/
structure WhileModel (α : Type) where
  run : (α → Prop) → (α → α) → α → α
  step : ∀ p f x, run p f x = if p x then run p f (f x) else x
  noExit : ∀ h : α = Nat,
    run (fun _ => True) (fun x => cast h.symm (Nat.succ (cast h x))) (cast h.symm 0) =
      cast h.symm (LEAST (fun _ => False))

private def stopsAfter (p : α → Prop) (f : α → α) : Nat → α → α → Prop
  | 0, x, y => ¬p x ∧ y = x
  | n+1, x, y => p x ∧ stopsAfter p f n (f x) y

/- Only the witness uses a common fallback. The chosen model can distinguish
   divergent loops whenever the recursion equation permits it. -/
def whileModel (α : Type) [Nonempty α] : WhileModel α := by
  let fallback : α := if h : α = Nat then cast h.symm (LEAST (fun _ => False)) else ARB
  let result := fun (p : α → Prop) (f : α → α) (x y : α) => ∃ n, stopsAfter p f n x y
  apply Classical.choice
  refine ⟨⟨fun p f x => if ∀ z, p z then fallback else Classical.epsilon (result p f x), ?_, ?_⟩⟩
  · intro p f x
    by_cases hall : ∀ z, p z
    · simp only [if_pos hall, if_pos (hall x)]
    simp only [if_neg hall]
    by_cases hx : p x
    · rw [if_pos hx]
      have he : result p f x = result p f (f x) := by
        funext y
        apply propext
        constructor
        · rintro ⟨_ | n, hn⟩
          · exact ((show ¬p x ∧ y = x from hn).1 hx).elim
          · exact ⟨n, (show p x ∧ stopsAfter p f n (f x) y from hn).2⟩
        · rintro ⟨n, hn⟩
          exact ⟨n+1, hx, hn⟩
      rw [he]
    · rw [if_neg hx]
      have hex : ∃ y, result p f x y := ⟨x, 0, hx, rfl⟩
      obtain ⟨_ | n, hn⟩ := Classical.epsilon_spec hex
      · exact (show ¬p x ∧ _ from hn).2
      · exact (hx (show p x ∧ _ from hn).1).elim
  · intro h
    simp only [if_pos (show ∀ _ : α, True from fun _ => trivial), fallback, dif_pos h]

end Aux

/- HOL4: While$WHILE P g x = if P x then WHILE P g (g x) else x -/
def WHILE [Nonempty α] : (α → Prop) → (α → α) → α → α :=
  (Aux.whileModel α).run
/- HOL4: llist$LGENLIST -/
def LGENLIST (f : Nat → α) (n : Option Nat) : llist α :=
  LUNFOLD (fun i => if n = some i then none else some (i+1,f i)) 0
/- HOL4: llist$LREPEAT -/
def LREPEAT (xs : List α) : llist α :=
  LUNFOLD (fun i : Nat => (xs[i % xs.length]?).map fun x => (i+1,x)) 0
/- HOL4: llist$every -/
def llist.every (p : α → Prop) (xs : llist α) := ∀ i x, LNTH i xs = some x → p x
/- HOL4: llist$LFLATTEN -/
def LFLATTEN (xs : llist (llist α)) : llist α :=
  let rec skip : Nat → llist (llist α) → llist (llist α)
    | 0,ys => ys
    | n+1,ys => skip n ((LTL ys).getD LNIL)
  let step := fun ys =>
    let idx := OWHILE (fun i => LNTH i ys = some LNIL) Nat.succ 0
    idx.bind fun i => (LNTH i ys).bind fun row =>
      (LHD row).bind fun h => (LTL row).map fun t => (LCONS t (skip (i+1) ys),h)
  LUNFOLD step xs
/- HOL4: finite_map$FMERGE_WITH_KEY -/
def FMERGE_WITH_KEY (f : α → β → β → β) (s t : fmap α β) : fmap α β :=
  ⟨fun k => match s.look k,t.look k with
    | some x,some y => some (f k x y)
    | some x,none => some x
    | none,y => y, by
      obtain ⟨xs,hx⟩ := s.finite
      obtain ⟨ys,hy⟩ := t.finite
      refine ⟨xs ++ ys,fun k h => ?_⟩
      cases hs : s.look k with
      | some x => exact List.mem_append_left _ (hx k (by simp [hs]))
      | none =>
        apply List.mem_append_right
        apply hy
        simpa [hs] using h⟩
/- HOL4: binary_ieee$next_hi -/
def next_hi (x : float α β) :=
  if word_lo x.Significand word_T then {x with Significand := x.Significand+1}
  else {x with Exponent := x.Exponent+1, Significand := 0}
/- HOL4: binary_ieee$next_lo -/
def next_lo (x : float α β) :=
  if word_lo 0 x.Significand then {x with Significand := x.Significand-1}
  else {x with Exponent := x.Exponent-1, Significand := word_T}
/- HOL4: binary_ieee$ULP -/
def ULP (e : word β) (τ : Type) : real :=
  pow 2 (if e = 0 then 1 else w2n e) / pow 2 (INT_MAX β + dimindex τ)
/- HOL4: binary_ieee$float_ulp -/
def float_ulp (f : float α β) := ULP f.Exponent α
end HOL
