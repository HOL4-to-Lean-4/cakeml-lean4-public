import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace HOL
variable {α β γ δ : Type}

/- HOL4: bnfPrelims$optSET NONE = {} ∧ optSET (SOME x) = {x} -/
def optSET : Option α → set α
  | none => EMPTY
  | some x => INSERT x EMPTY

/- HOL4: bnfInitial$bnfFIN sta As = { a | sta a ⊆ As } -/
def bnfFIN (sta : β → set α) (A : set α) : set β := fun a => SUBSET (sta a) A

/- HOL4: bnfInitial$bnfALG sta (A,s) ⇔ ∀x. x ∈ bnfFIN sta A ⇒ s x ∈ A -/
def bnfALG (sta : β → set α) (p : set α × (β → α)) :=
  ∀ x ∈ bnfFIN sta p.1, p.2 x ∈ p.1

/- HOL4: bnfInitial$bnfMINSET sta s = BIGINTER { B | bnfALG sta (B,s) } -/
def bnfMINSET (sta : β → set α) (s : β → α) := BIGINTER (fun B => bnfALG sta (B,s))

/- HOL4: bnfInitial$bnfMKALG sta p = if bnfALG sta p then p else (UNIV, SND p) -/
def bnfMKALG (sta : β → set α) (p : set α × (β → α)) :=
  if bnfALG sta p then p else (UNIV, p.2)

abbrev Aux.AlgProduct (A F : Type) := set A × (F → A) → A

/- HOL4: bnfInitial$bnfBIGPROD mp sta =
  ({ ff | ∀i. ff i ∈ FST (bnfMKALG sta i) },
   λfv i. SND (bnfMKALG sta i) (mp (λff. ff i) fv)) -/
def bnfBIGPROD (mp : (Aux.AlgProduct α β → α) → γ → β) (sta : β → set α) :
    set (Aux.AlgProduct α β) × (γ → Aux.AlgProduct α β) :=
  (fun ff => ∀ i, ff i ∈ (bnfMKALG sta i).1,
   fun fv i => (bnfMKALG sta i).2 (mp (fun ff => ff i) fv))

/- HOL4: bnfInitial$bnfICONS mp sta = SND (bnfBIGPROD mp sta) -/
def bnfICONS (mp : (Aux.AlgProduct α β → α) → γ → β) (sta : β → set α) :=
  (bnfBIGPROD mp sta).2

/- HOL4: bnfInitial$bnfIALG stp mp sta = bnfMINSET stp (bnfICONS mp sta) -/
def bnfIALG (stp : γ → set (Aux.AlgProduct α β)) (mp : (Aux.AlgProduct α β → α) → γ → β)
    (sta : β → set α) := bnfMINSET stp (bnfICONS mp sta)

/- HOL4: bnfInitial$bnfNCONS mp_np s rep abs af = abs (s (mp_np rep af)) -/
def bnfNCONS {ε ζ : Type} (mp : (α → β) → γ → δ) (s : δ → ε) (rep : α → β) (abs : ε → ζ) (af : γ) :=
  abs (s (mp rep af))

end HOL

namespace HOL

/- HOL4: wellorder$inf = num + 'a -/
abbrev inf (α : Type) := Nat ⊕ α

/- HOL4: wellorder$wellorder -/
structure wellorder (α : Type) where
  field : set α
  lt : α → α → Prop
  inside : ∀ x y, lt x y → field x ∧ field y
  trans : ∀ x y z, lt x y → lt y z → lt x z
  total : ∀ x y, field x → field y → lt x y ∨ x = y ∨ lt y x
  wf : WellFounded lt

/- HOL4: wellorder$orderiso -/
def orderiso {α β : Type} (a : wellorder α) (b : wellorder β) :=
  ∃ f, BIJ f a.field b.field ∧
    ∀ x y, a.field x → a.field y → (a.lt x y ↔ b.lt (f x) (f y))

/- HOL4: ordinalBasic$ordinal, quotient of 'a inf wellorder by orderiso -/
def ordinal (α : Type) := Quot (@orderiso (inf α) (inf α))

end HOL
