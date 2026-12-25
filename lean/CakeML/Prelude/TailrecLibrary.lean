import CakeML.Prelude.BasisOperations

open Classical
noncomputable section

namespace tailrec

/- HOL4: tailrec$TAILREC f1 f2 g x = f2 (WHILE g f1 x) -/
def TAILREC {α β : Type} [Nonempty α]
    (f1 : α → α) (f2 : α → β) (g : α → Prop) (x : α) : β :=
  f2 (HOL.WHILE g f1 x)

/- HOL4: tailrec$TAILREC_PRE f1 guard precondition x ⇔
    (∀k. (∀m. m < k ⇒ guard (FUNPOW f1 m x)) ⇒ precondition (FUNPOW f1 k x)) ∧
    ∃n. ¬guard (FUNPOW f1 n x) -/
def TAILREC_PRE {α : Type} (f1 : α → α) (guard precondition : α → Prop) (x : α) : Prop :=
  (∀ k, (∀ m, m < k → guard (HOL.FUNPOW f1 m x)) → precondition (HOL.FUNPOW f1 k x)) ∧
  ∃ n, ¬guard (HOL.FUNPOW f1 n x)

/- HOL4: tailrec$SHORT_TAILREC f =
    TAILREC (OUTL ∘ FST ∘ f) (OUTR ∘ FST ∘ f) (ISL ∘ FST ∘ f) -/
def SHORT_TAILREC {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → Sum α β × Prop) : α → β :=
  TAILREC (fun x => HOL.OUTL (f x).1) (fun x => HOL.OUTR (f x).1)
    (fun x => HOL.ISL (f x).1)

/- HOL4: tailrec$SHORT_TAILREC_PRE f =
    TAILREC_PRE (OUTL ∘ FST ∘ f) (ISL ∘ FST ∘ f) (SND ∘ f) -/
def SHORT_TAILREC_PRE {α β : Type} [Nonempty α]
    (f : α → Sum α β × Prop) : α → Prop :=
  TAILREC_PRE (fun x => HOL.OUTL (f x).1) (fun x => HOL.ISL (f x).1) (fun x => (f x).2)

end tailrec
