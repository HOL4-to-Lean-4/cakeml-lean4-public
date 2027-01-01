/-
  HOL4 library constants used by the CakeML milestone 1 translation:
  bool, combin, marker, num (arithmetic, prim_rec, While), option, pair, sum, relation.
  Everything lives in `namespace HOL` under the HOL4 constant name.
  See `CONVENTIONS.md` for the type mapping (bool ↦ Prop, num ↦ Nat, ...).
-/
open Classical

noncomputable section

namespace HOL

/-! ## bool -/

/- HOL4: bool$ARB is a constant without a definition. `opaque` says the same: nothing can be proved about its value. -/
opaque ARB {α : Type} [Nonempty α] : α

/- HOL4: bool$@ (Hilbert choice), written `@x. P x` -/
noncomputable def SELECT {α : Type} [Nonempty α] (P : α → Prop) : α := Classical.epsilon P

/- HOL4: marker$Abbrev: Abbrev x = x -/
def Abbrev (x : Prop) : Prop := x

/-! ## combin -/

/- HOL4: combin$I: I x = x -/
def I {α : Type} (x : α) : α := x
/- HOL4: combin$K: K x y = x -/
def K {α β : Type} (x : α) (_ : β) : α := x
/- HOL4: combin$S: S f g x = f x (g x) -/
def S {α β γ : Type} (f : α → β → γ) (g : α → β) (x : α) : γ := f x (g x)
/- HOL4: combin$C (also overloaded as flip): C f x y = f y x -/
def C {α β γ : Type} (f : α → β → γ) (x : β) (y : α) : γ := f y x
/- HOL4: combin$W: W f x = f x x -/
def W {α β : Type} (f : α → α → β) (x : α) : β := f x x
/- HOL4: combin$UPDATE: UPDATE a b = \f c. if a = c then b else f c   (written (a =+ b) f) -/
def UPDATE {α β : Type} (a : α) (b : β) (f : α → β) : α → β := fun c => if a = c then b else f c

/-! ## num -/

/- HOL4: prim_rec$PRE: PRE m = if m = 0 then 0 else @n. m = SUC n  (= m - 1) -/
def PRE (m : Nat) : Nat := m - 1
/- HOL4: arithmetic$EVEN: EVEN 0 = T /\ EVEN (SUC n) = ~EVEN n -/
def EVEN : Nat → Prop
  | 0 => True
  | n + 1 => ¬ EVEN n
/- HOL4: arithmetic$ODD: ODD 0 = F /\ ODD (SUC n) = ~ODD n -/
def ODD : Nat → Prop
  | 0 => False
  | n + 1 => ¬ ODD n
/- HOL4: arithmetic$MIN: MIN m n = if m < n then m else n -/
def MIN (m n : Nat) : Nat := if m < n then m else n
/- HOL4: arithmetic$MAX: MAX m n = if m < n then n else m -/
def MAX (m n : Nat) : Nat := if m < n then n else m
/- HOL4: arithmetic$FUNPOW: FUNPOW f 0 x = x /\ FUNPOW f (SUC n) x = FUNPOW f n (f x) -/
def FUNPOW {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => FUNPOW f n (f x)
/- HOL4: arithmetic$DIV2: DIV2 n = n DIV 2 -/
def DIV2 (n : Nat) : Nat := n / 2
/- HOL4: arithmetic$NRC: NRC R 0 x y = (x = y) /\ NRC R (SUC n) x y = ?z. R x z /\ NRC R n z y -/
def NRC {α : Type} (R : α → α → Prop) : Nat → α → α → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, R x z ∧ NRC R n z y

/-- The value of `LEAST P` when no number satisfies `P` (HOL4: `WHILE ($~ o P) SUC 0`
    for a non-terminating loop, which `WHILE`'s specification leaves unspecified). -/
noncomputable opaque LEAST_unspec : (Nat → Prop) → Nat

/- HOL4: While$LEAST: LEAST P = WHILE ($~ o P) SUC 0
   (equivalently: the least n with P n, if there is one; unspecified otherwise) -/
noncomputable def LEAST (P : Nat → Prop) : Nat :=
  if ∃ n, P n then Classical.epsilon (fun n => P n ∧ ∀ m, m < n → ¬ P m) else LEAST_unspec P

/- HOL4: While$OLEAST: OLEAST P = if ?n. P n then SOME (LEAST n. P n) else NONE -/
noncomputable def OLEAST (P : Nat → Prop) : Option Nat :=
  if ∃ n, P n then some (LEAST P) else none

/- HOL4: bit$LOG2 / logroot$LOG: LOG2 n = LOG 2 n, LOG a n = the k with a ** k <= n < a ** SUC k
   (LOG a n is specified only for 1 < a and 0 < n) -/
noncomputable opaque LOG_unspec : Nat → Nat → Nat
noncomputable def LOG (a n : Nat) : Nat :=
  if 1 < a ∧ 0 < n then Classical.epsilon (fun k => a ^ k ≤ n ∧ n < a ^ (k + 1)) else LOG_unspec a n
noncomputable def LOG2 (n : Nat) : Nat := LOG 2 n

/- HOL4: bit$BIT: BIT b n = (BITS b b n = 1), i.e. bit b of n is set -/
def BIT (b n : Nat) : Prop := (n / 2 ^ b) % 2 = 1
/- HOL4: bit$BITS: BITS h l n = MOD_2EXP (SUC h - l) (DIV_2EXP l n) -/
def BITS (h l n : Nat) : Nat := (n / 2 ^ l) % 2 ^ (h + 1 - l)
/- HOL4: bit$MOD_2EXP: MOD_2EXP x n = n MOD 2 ** x -/
def MOD_2EXP (x n : Nat) : Nat := n % 2 ^ x
/- HOL4: bit$DIV_2EXP: DIV_2EXP x n = n DIV 2 ** x -/
def DIV_2EXP (x n : Nat) : Nat := n / 2 ^ x
/- HOL4: bit$SBIT: SBIT b n = if b then 2 ** n else 0 -/
def SBIT (b : Prop) (n : Nat) : Nat := if b then 2 ^ n else 0

/-! ## option -/

/- HOL4: option$THE: THE (SOME x) = x  (THE NONE is unspecified) -/
noncomputable opaque THE_NONE {α : Type} [Nonempty α] : α
noncomputable def THE {α : Type} [Nonempty α] : Option α → α
  | some x => x
  | none => THE_NONE
/- HOL4: option$IS_SOME -/
def IS_SOME {α : Type} : Option α → Prop
  | some _ => True
  | none => False
/- HOL4: option$IS_NONE -/
def IS_NONE {α : Type} : Option α → Prop
  | some _ => False
  | none => True
/- HOL4: option$OPTION_MAP: OPTION_MAP f (SOME x) = SOME (f x) /\ OPTION_MAP f NONE = NONE -/
def OPTION_MAP {α β : Type} (f : α → β) : Option α → Option β
  | some x => some (f x)
  | none => none
/- HOL4: option$OPTION_MAP2: OPTION_MAP2 f x y = if IS_SOME x /\ IS_SOME y then SOME (f (THE x) (THE y)) else NONE -/
def OPTION_MAP2 {α β γ : Type} (f : α → β → γ) : Option α → Option β → Option γ
  | some x, some y => some (f x y)
  | _, _ => none
/- HOL4: option$OPTION_BIND: OPTION_BIND NONE f = NONE /\ OPTION_BIND (SOME x) f = f x -/
def OPTION_BIND {α β : Type} : Option α → (α → Option β) → Option β
  | none, _ => none
  | some x, f => f x
/- HOL4: option$OPTION_IGNORE_BIND: OPTION_IGNORE_BIND m1 m2 = OPTION_BIND m1 (K m2) -/
def OPTION_IGNORE_BIND {α β : Type} (m1 : Option α) (m2 : Option β) : Option β :=
  OPTION_BIND m1 (fun _ => m2)
/- HOL4: option$OPTION_GUARD: OPTION_GUARD T = SOME () /\ OPTION_GUARD F = NONE -/
noncomputable def OPTION_GUARD (b : Prop) : Option Unit := if b then some () else none
/- HOL4: option$OPTION_CHOICE: OPTION_CHOICE NONE m2 = m2 /\ OPTION_CHOICE (SOME x) m2 = SOME x -/
def OPTION_CHOICE {α : Type} : Option α → Option α → Option α
  | none, m2 => m2
  | some x, _ => some x
/- HOL4: option$OPTION_JOIN -/
def OPTION_JOIN {α : Type} : Option (Option α) → Option α
  | none => none
  | some x => x
/- HOL4: option$OPTION_ALL: OPTION_ALL P NONE = T /\ OPTION_ALL P (SOME x) = P x -/
def OPTION_ALL {α : Type} (P : α → Prop) : Option α → Prop
  | none => True
  | some x => P x
/- HOL4: option$OPTREL: OPTREL R x y = (x = NONE /\ y = NONE) \/ ?x0 y0. x = SOME x0 /\ y = SOME y0 /\ R x0 y0 -/
def OPTREL {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False
/- HOL4: option$option_CASE -/
def option_CASE {α β : Type} (o : Option α) (n : β) (s : α → β) : β :=
  match o with | none => n | some x => s x
/- HOL4: option$some: some P = if ?x. P x then SOME (@x. P x) else NONE  (written `some x. P x`).
   Lean name option_some (`some` is the Option constructor). -/
noncomputable def option_some {α : Type} (P : α → Prop) : Option α :=
  if h : ∃ x, P x then some (@Classical.epsilon α ⟨Classical.choose h⟩ P) else none

/-! ## pair -/

/- HOL4: pair$UNCURRY: UNCURRY f (x,y) = f x y -/
def UNCURRY {α β γ : Type} (f : α → β → γ) (p : α × β) : γ := f p.1 p.2
/- HOL4: pair$CURRY: CURRY f x y = f (x,y) -/
def CURRY {α β γ : Type} (f : α × β → γ) (x : α) (y : β) : γ := f (x, y)
/- HOL4: pair$## (PAIR_MAP): (f ## g) (x,y) = (f x, g y) -/
def PAIR_MAP {α β γ δ : Type} (f : α → γ) (g : β → δ) (p : α × β) : γ × δ := (f p.1, g p.2)
/- HOL4: pair$SWAP -/
def SWAP {α β : Type} (p : α × β) : β × α := (p.2, p.1)
/- HOL4: pair$LEX: (R1 LEX R2) (s,t) (u,v) = R1 s u \/ (s = u) /\ R2 t v -/
def LEX {α β : Type} (R1 : α → α → Prop) (R2 : β → β → Prop) (p q : α × β) : Prop :=
  R1 p.1 q.1 ∨ (p.1 = q.1 ∧ R2 p.2 q.2)
/- HOL4: basicSize$pair_size: pair_size f g (x, y) = 1 + (f x + g y) -/
def pair_size {α β : Type} (f : α → Nat) (g : β → Nat) (p : α × β) : Nat := 1 + (f p.1 + g p.2)

/-! ## sum -/

/- HOL4: sum$ISL / ISR -/
def ISL {α β : Type} : Sum α β → Prop
  | .inl _ => True
  | .inr _ => False
def ISR {α β : Type} : Sum α β → Prop
  | .inl _ => False
  | .inr _ => True
/- HOL4: sum$OUTL: OUTL (INL x) = x (OUTL (INR y) unspecified) -/
noncomputable opaque OUTL_unspec {α β : Type} [Nonempty α] : β → α
noncomputable def OUTL {α β : Type} [Nonempty α] : Sum α β → α
  | .inl x => x
  | .inr y => OUTL_unspec y
noncomputable opaque OUTR_unspec {α β : Type} [Nonempty β] : α → β
/- HOL4: sum$OUTR: OUTR (INR y) = y (OUTR (INL x) unspecified) -/
noncomputable def OUTR {α β : Type} [Nonempty β] : Sum α β → β
  | .inl x => OUTR_unspec x
  | .inr y => y

/-! ## relation -/

/- HOL4: relation$RTC (written R^* ), the reflexive transitive closure -/
inductive RTC {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (x : α) : RTC R x x
  | step (x y z : α) : R x y → RTC R y z → RTC R x z
/- HOL4: relation$TC (written R^+), the transitive closure -/
inductive TC {α : Type} (R : α → α → Prop) : α → α → Prop
  | base (x y : α) : R x y → TC R x y
  | step (x y z : α) : TC R x y → TC R y z → TC R x z
/- HOL4: relation$RC: RC R x y = (x = y) \/ R x y -/
def RC {α : Type} (R : α → α → Prop) (x y : α) : Prop := x = y ∨ R x y
/- HOL4: relation$SC: SC R x y = R x y \/ R y x -/
def SC {α : Type} (R : α → α → Prop) (x y : α) : Prop := R x y ∨ R y x
/- HOL4: relation$EQC: EQC R = RC (TC (SC R)) -/
def EQC {α : Type} (R : α → α → Prop) : α → α → Prop := RC (TC (SC R))
/- HOL4: relation$transitive: transitive R = !x y z. R x y /\ R y z ==> R x z -/
def transitive {α : Type} (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z
/- HOL4: relation$reflexive: reflexive R = !x. R x x -/
def reflexive {α : Type} (R : α → α → Prop) : Prop := ∀ x, R x x
/- HOL4: relation$irreflexive: irreflexive R = !x. ~R x x -/
def irreflexive {α : Type} (R : α → α → Prop) : Prop := ∀ x, ¬ R x x
/- HOL4: relation$symmetric -/
def symmetric {α : Type} (R : α → α → Prop) : Prop := ∀ x y, R x y ↔ R y x
/- HOL4: relation$antisymmetric: antisymmetric R = !x y. R x y /\ R y x ==> (x = y) -/
def antisymmetric {α : Type} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x → x = y
/- HOL4: relation$total: total R = !x y. R x y \/ R y x -/
def total {α : Type} (R : α → α → Prop) : Prop := ∀ x y, R x y ∨ R y x
/- HOL4: relation$trichotomous: trichotomous R = !a b. R a b \/ R b a \/ (a = b) -/
def trichotomous {α : Type} (R : α → α → Prop) : Prop := ∀ a b, R a b ∨ R b a ∨ a = b
/- HOL4: relation$equivalence -/
def equivalence {α : Type} (R : α → α → Prop) : Prop := reflexive R ∧ symmetric R ∧ transitive R
/- HOL4: relation$PreOrder / Order / LinearOrder / StrongOrder / StrongLinearOrder / WeakLinearOrder -/
def PreOrder {α : Type} (R : α → α → Prop) : Prop := reflexive R ∧ transitive R
def Order {α : Type} (R : α → α → Prop) : Prop := antisymmetric R ∧ transitive R
def LinearOrder {α : Type} (R : α → α → Prop) : Prop := Order R ∧ trichotomous R
def StrongOrder {α : Type} (R : α → α → Prop) : Prop := irreflexive R ∧ transitive R
def StrongLinearOrder {α : Type} (R : α → α → Prop) : Prop := StrongOrder R ∧ trichotomous R
def WeakOrder {α : Type} (R : α → α → Prop) : Prop := reflexive R ∧ antisymmetric R ∧ transitive R
def WeakLinearOrder {α : Type} (R : α → α → Prop) : Prop := WeakOrder R ∧ trichotomous R
/- HOL4: relation$inv_image: inv_image R f = \x y. R (f x) (f y) -/
def inv_image {α β : Type} (R : β → β → Prop) (f : α → β) (x y : α) : Prop := R (f x) (f y)
/- HOL4: prim_rec$measure: measure = inv_image $< -/
def measure {α : Type} (f : α → Nat) : α → α → Prop := inv_image (· < ·) f
/- HOL4: relation$WF: WF R = !B. (?w. B w) ==> ?min. B min /\ !b. R b min ==> ~B b -/
def WF {α : Type} (R : α → α → Prop) : Prop :=
  ∀ B : α → Prop, (∃ w, B w) → ∃ min, B min ∧ ∀ b, R b min → ¬ B b
/- HOL4: relation$inv: inv R x y = R y x -/
def inv {α β : Type} (R : α → β → Prop) (x : β) (y : α) : Prop := R y x
/- HOL4: relation$RUNION / RINTER / RSUBSET -/
def RUNION {α β : Type} (R1 R2 : α → β → Prop) (x : α) (y : β) : Prop := R1 x y ∨ R2 x y
def RINTER {α β : Type} (R1 R2 : α → β → Prop) (x : α) (y : β) : Prop := R1 x y ∧ R2 x y
def RSUBSET {α β : Type} (R1 R2 : α → β → Prop) : Prop := ∀ x y, R1 x y → R2 x y
/- HOL4: relation$O (relation composition): (R1 O R2) x z = ?y. R2 x y /\ R1 y z -/
def O {α β γ : Type} (R1 : β → γ → Prop) (R2 : α → β → Prop) (x : α) (z : γ) : Prop :=
  ∃ y, R2 x y ∧ R1 y z

end HOL

end
