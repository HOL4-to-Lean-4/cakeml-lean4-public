/-
  HOL4 library: pred_set (sets as predicates), bag (the constants CakeML uses).
  HOL4 `'a set` is `α → bool`; here `HOL.set α := α → Prop`, membership `x ∈ s` is `s x`.
-/
import CakeML.Prelude.List
open Classical

noncomputable section

namespace HOL

/- HOL4: pred_set$set (type abbreviation 'a set = 'a -> bool) -/
def set (α : Type) : Type := α → Prop
instance {α : Type} : Nonempty (set α) := ⟨fun _ => False⟩

/- HOL4: bool$IN: x IN s = s x -/
def IN {α : Type} (x : α) (s : set α) : Prop := s x
instance {α : Type} : Membership α (set α) := ⟨fun s x => s x⟩

/- HOL4: pred_set$EMPTY (written {} or ∅) -/
def EMPTY {α : Type} : set α := fun _ => False
/- HOL4: pred_set$UNIV (written 𝕌(:α)) -/
def UNIV {α : Type} : set α := fun _ => True
/- HOL4: pred_set$INSERT: x INSERT s = {y | (y = x) \/ y IN s} -/
def INSERT {α : Type} (x : α) (s : set α) : set α := fun y => y = x ∨ s y
/- HOL4: pred_set$SING: SING s = ?x. s = {x} -/
def SING {α : Type} (s : set α) : Prop := ∃ x, s = INSERT x EMPTY
/- HOL4: pred_set$UNION -/
def UNION {α : Type} (s t : set α) : set α := fun x => s x ∨ t x
/- HOL4: pred_set$INTER -/
def INTER {α : Type} (s t : set α) : set α := fun x => s x ∧ t x
/- HOL4: pred_set$DIFF -/
def DIFF {α : Type} (s t : set α) : set α := fun x => s x ∧ ¬ t x
/- HOL4: pred_set$DELETE: s DELETE x = s DIFF {x} -/
def DELETE {α : Type} (s : set α) (x : α) : set α := fun y => s y ∧ ¬ y = x
/- HOL4: pred_set$COMPL: COMPL s = UNIV DIFF s -/
def COMPL {α : Type} (s : set α) : set α := fun x => ¬ s x
/- HOL4: pred_set$SUBSET: s SUBSET t = !x. x IN s ==> x IN t -/
def SUBSET {α : Type} (s t : set α) : Prop := ∀ x, s x → t x
/- HOL4: pred_set$PSUBSET: s PSUBSET t = s SUBSET t /\ ~(s = t) -/
def PSUBSET {α : Type} (s t : set α) : Prop := SUBSET s t ∧ s ≠ t
/- HOL4: pred_set$DISJOINT: DISJOINT s t = (s INTER t = {}) -/
def DISJOINT {α : Type} (s t : set α) : Prop := INTER s t = EMPTY
/- HOL4: pred_set$IMAGE: IMAGE f s = {f x | x IN s} -/
def IMAGE {α β : Type} (f : α → β) (s : set α) : set β := fun y => ∃ x, y = f x ∧ s x
/- HOL4: pred_set$BIGUNION: BIGUNION P = {x | ?s. s IN P /\ x IN s} -/
def BIGUNION {α : Type} (P : set (set α)) : set α := fun x => ∃ s, P s ∧ s x
/- HOL4: pred_set$BIGINTER: BIGINTER P = {x | !s. s IN P ==> x IN s} -/
def BIGINTER {α : Type} (P : set (set α)) : set α := fun x => ∀ s, P s → s x
/- HOL4: pred_set$CROSS: P CROSS Q = {p | FST p IN P /\ SND p IN Q} -/
def CROSS {α β : Type} (P : set α) (Q : set β) : set (α × β) := fun p => P p.1 ∧ Q p.2
/- HOL4: pred_set$count: count n = {m | m < n} -/
def count (n : Nat) : set Nat := fun m => m < n
/- HOL4: pred_set$GSPEC: GSPEC f v = ?x. (v,T) = f x  (set comprehension {f x | P x} = GSPEC (\x. (f x, P x))) -/
def GSPEC {α β : Type} (f : β → α × Prop) : set α := fun v => ∃ x, (v, True) = f x
/- HOL4: pred_set$FINITE: the least set of sets containing {} and closed under INSERT -/
inductive FINITE {α : Type} : set α → Prop
  | empty : FINITE EMPTY
  | insert (e : α) (s : set α) : FINITE s → FINITE (INSERT e s)
/- HOL4: pred_set$INFINITE: INFINITE s = ~FINITE s -/
def INFINITE {α : Type} (s : set α) : Prop := ¬ FINITE s
/-- Unspecified value of `CARD s` for infinite `s`. -/
opaque CARD_unspec {α : Type} : set α → Nat
/- HOL4: pred_set$CARD (a specification): CARD {} = 0 /\
     !s. FINITE s ==> !x. CARD (x INSERT s) = if x IN s then CARD s else SUC (CARD s)
   (CARD of an infinite set is unspecified). For a finite set this is the length of any
   duplicate-free list with the same elements. -/
def CARD {α : Type} (s : set α) : Nat :=
  if FINITE s then
    Classical.epsilon (fun n => ∃ l : List α, ALL_DISTINCT l ∧ (∀ x, s x ↔ x ∈ l) ∧ l.length = n)
  else CARD_unspec s
/- HOL4: pred_set$INJ: INJ f s t = (!x. x IN s ==> f x IN t) /\ !x y. x IN s /\ y IN s ==> (f x = f y) ==> (x = y) -/
def INJ {α β : Type} (f : α → β) (s : set α) (t : set β) : Prop :=
  (∀ x, s x → t (f x)) ∧ ∀ x y, s x → s y → f x = f y → x = y
/- HOL4: pred_set$SURJ: SURJ f s t = (!x. x IN s ==> f x IN t) /\ !x. x IN t ==> ?y. y IN s /\ (f y = x) -/
def SURJ {α β : Type} (f : α → β) (s : set α) (t : set β) : Prop :=
  (∀ x, s x → t (f x)) ∧ ∀ x, t x → ∃ y, s y ∧ f y = x
/- HOL4: pred_set$BIJ: BIJ f s t = INJ f s t /\ SURJ f s t -/
def BIJ {α β : Type} (f : α → β) (s : set α) (t : set β) : Prop := INJ f s t ∧ SURJ f s t
/- HOL4: pred_set$PERMUTES (overload): f PERMUTES s = BIJ f s s -/
abbrev PERMUTES {α : Type} (f : α → α) (s : set α) : Prop := BIJ f s s
/- HOL4: pred_set$LINV_OPT: LINV_OPT f s y = if y IN IMAGE f s then SOME (@x. x IN s /\ (f x = y)) else NONE -/
def LINV_OPT {α β : Type} [Nonempty α] (f : α → β) (s : set α) (y : β) : Option α :=
  if IMAGE f s y then some (Classical.epsilon (fun x => s x ∧ f x = y)) else none
/- HOL4: pred_set$LINV: LINV f s y = THE (LINV_OPT f s y) -/
def LINV {α β : Type} [Nonempty α] (f : α → β) (s : set α) (y : β) : α := THE (LINV_OPT f s y)
/- HOL4: pred_set$SUM_IMAGE (SIGMA): SUM_IMAGE f s = ITSET (\e acc. f e + acc) s 0 (for finite s).
   with ITSET f s b = if FINITE s then ... else ARB.
   Equivalent formulation: the sum of f over a duplicate-free enumeration of s; ARB for infinite s. -/
def SUM_IMAGE {α : Type} (f : α → Nat) (s : set α) : Nat :=
  if FINITE s then
    Classical.epsilon (fun n => ∃ l : List α, ALL_DISTINCT l ∧ (∀ x, s x ↔ x ∈ l) ∧ SUM (l.map f) = n)
  else ARB
/- HOL4: pred_set$SUM_SET: SUM_SET = SUM_IMAGE I -/
def SUM_SET (s : set Nat) : Nat := SUM_IMAGE (fun x => x) s
/- HOL4: list$LIST_TO_SET (overloaded as `set`): LIST_TO_SET l x = MEM x l -/
def LIST_TO_SET {α : Type} (l : List α) : set α := fun x => x ∈ l
/- HOL4: pair$setFST (generated set function of the pair type): setFST (x,y) = {x} -/
def setFST {α β : Type} (p : α × β) : set α := INSERT p.1 EMPTY
/- HOL4: pair$setSND (generated set function of the pair type): setSND (x,y) = {y} -/
def setSND {α β : Type} (p : α × β) : set β := INSERT p.2 EMPTY

/-! bag (only what CakeML milestone 1 uses) -/

/- HOL4: bag$bag (type abbreviation 'a bag = 'a -> num) -/
def bag (α : Type) : Type := α → Nat
/- HOL4: bag$BAG_UNION: BAG_UNION b c = \x. b x + c x -/
def BAG_UNION {α : Type} (b c : bag α) : bag α := fun x => b x + c x
/- HOL4: bag$BAG_IN: BAG_IN e b = BAG_INN e 1 b, i.e. b e >= 1 -/
def BAG_IN {α : Type} (e : α) (b : bag α) : Prop := b e ≥ 1
/- HOL4: bag$BAG_DISJOINT: BAG_DISJOINT b1 b2 = DISJOINT (SET_OF_BAG b1) (SET_OF_BAG b2) -/
def BAG_DISJOINT {α : Type} (b1 b2 : bag α) : Prop := DISJOINT (fun x => BAG_IN x b1) (fun x => BAG_IN x b2)
/- HOL4: bag$BAG_ALL_DISTINCT: BAG_ALL_DISTINCT b = !e. b e <= 1 -/
def BAG_ALL_DISTINCT {α : Type} (b : bag α) : Prop := ∀ e, b e ≤ 1
/- HOL4: bag$EMPTY_BAG: EMPTY_BAG = K 0 -/
def EMPTY_BAG {α : Type} : bag α := fun _ => 0

end HOL

end
