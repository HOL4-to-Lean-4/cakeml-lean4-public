import CakeML.Prelude.Core

noncomputable section
open Classical
namespace HOL

/- HOL4: relation$RESTRICT f R x = λy. if R y x then f y else ARB -/
def RESTRICT {α β : Type} [Nonempty β] (f : α → β) (R : α → α → Prop) (x y : α) :=
  if R y x then f y else ARB

/- HOL4: relation$approx R M x f = (f = RESTRICT (λy. M (RESTRICT f R y) y) R x) -/
def approx {α β : Type} [Nonempty β] (R : α → α → Prop) (M : (α → β) → α → β)
    (x : α) (f : α → β) := f = RESTRICT (fun y => M (RESTRICT f R y) y) R x

/- HOL4: relation$the_fun R M x = @f. approx R M x f -/
def the_fun {α β : Type} [Nonempty β] (R : α → α → Prop) (M : (α → β) → α → β)
    (x : α) := SELECT (approx R M x)

/- HOL4: relation$WFREC R M =
  λx. M (RESTRICT (the_fun (TC R) (λf v. M (RESTRICT f R v) v) x) R x) x -/
def WFREC {α β : Type} [Nonempty β] (R : α → α → Prop) (M : (α → β) → α → β)
    (x : α) := M (RESTRICT (the_fun (TC R) (fun f v => M (RESTRICT f R v) v) x) R x) x

/- HOL4: While$TAILCALL f k x = case f x of INL cv => k cv | INR tv => tv -/
def TAILCALL {α β γ : Type} (f : α → Sum γ β) (k : γ → β) (x : α) : β :=
  (f x).elim k id

namespace Aux

private inductive Returns (f : α → Sum α β) : α → β → Prop where
  | stop : f x = .inr y → Returns f x y
  | next : f x = .inl z → Returns f z y → Returns f x y

private theorem returns_next (h : f x = Sum.inl z) :
    Returns f x y ↔ Returns f z y := by
  constructor
  · intro r
    cases r with
    | stop e => simp [h] at e
    | next e r => simp [h] at e; subst_vars; exact r
  · exact Returns.next h

private theorem returns_stop (h : f x = Sum.inr b) :
    Returns f x y ↔ y = b := by
  constructor
  · intro r
    cases r with
    | stop e => simpa [h] using e.symm
    | next e _ => simp [h] at e
  · rintro rfl
    exact Returns.stop h

theorem tailcall_solution {α β : Type} [Nonempty β] (f : α → Sum α β) :
    Nonempty { k : α → β // ∀ x, k x = TAILCALL f k x } := by
  let k := fun x => SELECT (Returns f x)
  refine ⟨⟨k, fun x => ?_⟩⟩
  cases h : f x with
  | inl z =>
    have e : Returns f x = Returns f z :=
      funext fun _ => propext (returns_next h)
    simpa [k, TAILCALL, h] using congrArg SELECT e
  | inr b =>
    have r := Classical.epsilon_spec (p := Returns f x) ⟨b, Returns.stop h⟩
    simpa [k, SELECT, TAILCALL, h] using (returns_stop h).mp r

end Aux

/- HOL4: While$TAILREC, specified by ∀f x. TAILREC f x =
  case f x of INL z => TAILREC f z | INR y => y -/
opaque TAILREC_pick {α β : Type} [Nonempty β] (f : α → Sum α β) :
    { k : α → β // ∀ x, k x = TAILCALL f k x } :=
  Classical.choice (Aux.tailcall_solution f)

/- HOL4: While$TAILREC f x = case f x of INL z => TAILREC f z | INR y => y -/
def TAILREC {α β : Type} [Nonempty β] (f : α → Sum α β) : α → β :=
  (TAILREC_pick f).val

end HOL

namespace cps
/- HOL4: cps$cwc v k = k v -/
def cwc {α β : Type} (v : α) (k : α → β) := k v

/- HOL4: cps$contify k v = k v -/
def contify {α β : Type} (k : α → β) (v : α) := k v
end cps
end
