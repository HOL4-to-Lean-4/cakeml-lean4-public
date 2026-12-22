/-
  Translation of CakeML `candle/set-theory/setSpecScript.sml` (milestone 2).
  Everything of HOL4 theory `setSpec` is in namespace `setSpec`.
  Ancestors: cardinal (only `INFINITE` is used, from Prelude/PredSet).
  Notes:
  * Every constant takes the membership relation `mem : U → U → Prop` as its first argument, as in
    HOL4 (`^mem`). The HOL4 overloads that hide `mem` are not Lean names; write the constant applied
    to `mem` (CONVENTIONS.md, milestone 2): `x <: s` = `mem x s`, `s suchthat P` = `sub mem s P`,
    `Pow x` = `power mem x`, `x + y` = `upair mem x y`, `∅` = `empty mem`, `Unit x` = `unit mem x`,
    `One` = `one mem`, `Two` / `boolset` = `two mem`, `(x,y)` = `pair mem x y`,
    `x ∪ y` = `binary_union mem x y`, `x × y` = `product mem x y`, `Relspace` = `relspace mem`,
    `Funspace` = `funspace mem`, `f ' x` = `apply mem f x`, `True` / `False` = `true mem` / `false mem`,
    `Boolean b` = `boolean mem b`, `Holds` = `holds mem`, `Abstract` = `abstract mem`,
    `tuple` = `tuple0 mem`, `bigcross` = `bigcross0 mem`, `M` = `(mem, indset, ch)`,
    `inhabited s` (holSemantics overload) = `holSemantics.inhabited mem s` (`∃ x, mem x s`).
  * Constants defined with Hilbert choice (`sub`, `power`, `union`, `upair`, `apply`) and everything
    built on them need `[Nonempty U]` (HOL4 types are non-empty).
-/
import CakeML.Prelude.PredSetExtra
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace setSpec
open HOL

/- HOL4: Definition extensional_def:
  extensional ^mem ⇔ ∀x y. x = y ⇔ ∀a. mem a x ⇔ mem a y -/
def extensional {U : Type} (mem : U → U → Prop) : Prop :=
  ∀ x y, x = y ↔ ∀ a, mem a x ↔ mem a y

/- HOL4: Definition is_separation_def:
  is_separation ^mem sub ⇔ ∀x P. ∀a. mem a (sub x P) ⇔ mem a x ∧ P a -/
def is_separation {U : Type} (mem : U → U → Prop) (sub : U → (U → Prop) → U) : Prop :=
  ∀ x P a, mem a (sub x P) ↔ mem a x ∧ P a

/- HOL4: Definition is_power_def:
  is_power ^mem power ⇔ ∀x. ∀a. mem a (power x) ⇔ ∀b. mem b a ⇒ mem b x -/
def is_power {U : Type} (mem : U → U → Prop) (power : U → U) : Prop :=
  ∀ x a, mem a (power x) ↔ ∀ b, mem b a → mem b x

/- HOL4: Definition is_union_def:
  is_union ^mem union ⇔ ∀x. ∀a. mem a (union x) ⇔ ∃b. mem a b ∧ mem b x -/
def is_union {U : Type} (mem : U → U → Prop) (union : U → U) : Prop :=
  ∀ x a, mem a (union x) ↔ ∃ b, mem a b ∧ mem b x

/- HOL4: Definition is_upair_def:
  is_upair ^mem upair ⇔ ∀x y. ∀a. mem a (upair x y) ⇔ a = x ∨ a = y -/
def is_upair {U : Type} (mem : U → U → Prop) (upair : U → U → U) : Prop :=
  ∀ x y a, mem a (upair x y) ↔ a = x ∨ a = y

/- HOL4: Definition is_set_theory_def:
  is_set_theory ^mem ⇔
    extensional mem ∧
    (∃sub. is_separation mem sub) ∧
    (∃power. is_power mem power) ∧
    (∃union. is_union mem union) ∧
    (∃upair. is_upair mem upair) -/
def is_set_theory {U : Type} (mem : U → U → Prop) : Prop :=
  extensional mem ∧
  (∃ sub, is_separation mem sub) ∧
  (∃ power, is_power mem power) ∧
  (∃ union, is_union mem union) ∧
  (∃ upair, is_upair mem upair)

/- HOL4: Theorem separation_unique:
   extensional ^mem ⇒
    ∀sub1 sub2. is_separation mem sub1 ∧ is_separation mem sub2 ⇒ sub1 = sub2 -/
theorem separation_unique {U : Type} [Nonempty U] (mem : U → U → Prop) :
    extensional mem →
    ∀ (sub1 sub2 : U → (U → Prop) → U),
      is_separation mem sub1 ∧ is_separation mem sub2 → sub1 = sub2 := by
  rintro he f g ⟨hf, hg⟩
  funext x p
  exact (he _ _).2 fun a => (hf x p a).trans (hg x p a).symm

/- HOL4: Theorem power_unique:
   extensional ^mem ⇒
    ∀power1 power2. is_power mem power1 ∧ is_power mem power2 ⇒ power1 = power2 -/
theorem power_unique {U : Type} [Nonempty U] (mem : U → U → Prop) :
    extensional mem →
    ∀ (power1 power2 : U → U), is_power mem power1 ∧ is_power mem power2 → power1 = power2 := by
  rintro he f g ⟨hf, hg⟩
  funext x
  exact (he _ _).2 fun a => (hf x a).trans (hg x a).symm

/- HOL4: Theorem union_unique:
   extensional ^mem ⇒
    ∀union1 union2. is_union mem union1 ∧ is_union mem union2 ⇒ union1 = union2 -/
theorem union_unique {U : Type} [Nonempty U] (mem : U → U → Prop) :
    extensional mem →
    ∀ (union1 union2 : U → U), is_union mem union1 ∧ is_union mem union2 → union1 = union2 := by
  rintro he f g ⟨hf, hg⟩
  funext x
  exact (he _ _).2 fun a => (hf x a).trans (hg x a).symm

/- HOL4: Theorem upair_unique:
   extensional ^mem ⇒
    ∀upair1 upair2. is_upair mem upair1 ∧ is_upair mem upair2 ⇒ upair1 = upair2 -/
theorem upair_unique {U : Type} [Nonempty U] (mem : U → U → Prop) :
    extensional mem →
    ∀ (upair1 upair2 : U → U → U), is_upair mem upair1 ∧ is_upair mem upair2 → upair1 = upair2 := by
  rintro he f g ⟨hf, hg⟩
  funext x y
  exact (he _ _).2 fun a => (hf x y a).trans (hg x y a).symm

/- HOL4: Definition sub_def:
  sub ^mem = @sub. is_separation mem sub -/
def sub {U : Type} [Nonempty U] (mem : U → U → Prop) : U → (U → Prop) → U :=
  SELECT (fun sub => is_separation mem sub)

/- HOL4: Definition power_def:
  power ^mem = @power. is_power mem power -/
def power {U : Type} [Nonempty U] (mem : U → U → Prop) : U → U :=
  SELECT (fun power => is_power mem power)

/- HOL4: Definition union_def:
  union ^mem = @union. is_union mem union -/
def union {U : Type} [Nonempty U] (mem : U → U → Prop) : U → U :=
  SELECT (fun union => is_union mem union)

/- HOL4: Definition upair_def:
  upair ^mem = @upair. is_upair mem upair -/
def upair {U : Type} [Nonempty U] (mem : U → U → Prop) : U → U → U :=
  SELECT (fun upair => is_upair mem upair)

/- HOL4: Theorem is_extensional:
   is_set_theory ^mem ⇒ extensional mem -/
theorem is_extensional {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → extensional mem := by
  exact fun h => h.1

/- HOL4: Theorem is_separation_sub:
   is_set_theory ^mem ⇒ is_separation mem (sub mem) -/
theorem is_separation_sub {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → is_separation mem (sub mem) := by
  exact fun h => Classical.epsilon_spec h.2.1

/- HOL4: Theorem is_power_power:
   is_set_theory ^mem ⇒ is_power mem (power mem) -/
theorem is_power_power {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → is_power mem (power mem) := by
  exact fun h => Classical.epsilon_spec h.2.2.1

/- HOL4: Theorem is_union_union:
   is_set_theory ^mem ⇒ is_union mem (union mem) -/
theorem is_union_union {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → is_union mem (union mem) := by
  exact fun h => Classical.epsilon_spec h.2.2.2.1

/- HOL4: Theorem is_upair_upair:
   is_set_theory ^mem ⇒ is_upair mem (upair mem) -/
theorem is_upair_upair {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → is_upair mem (upair mem) := by
  exact fun h => Classical.epsilon_spec h.2.2.2.2

/- HOL4: Overload suchthat = ``sub ^mem``, Overload Pow = ``power ^mem``, Overload "+" = ``upair ^mem``
   (written `sub mem`, `power mem`, `upair mem`). -/

/- HOL4: Theorem mem_sub:
   is_set_theory ^mem ⇒ ∀x s P. x <: (s suchthat P) ⇔ x <: s ∧ P x -/
theorem mem_sub {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (x s : U) (P : U → Prop), mem x (sub mem s P) ↔ mem x s ∧ P x := by
  exact fun h x s p => is_separation_sub mem h s p x

/- HOL4: Theorem mem_power:
   is_set_theory ^mem ⇒
    ∀x y. x <: (Pow y) ⇔ (∀b. b <: x ⇒ b <: y) -/
theorem mem_power {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (x y : U), mem x (power mem y) ↔ (∀ b, mem b x → mem b y) := by
  exact fun h x y => is_power_power mem h y x

/- HOL4: Theorem mem_union:
   is_set_theory ^mem ⇒
    ∀x s. x <: (union mem s) ⇔ ∃a. x <: a ∧ a <: s -/
theorem mem_union {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (x s : U), mem x (union mem s) ↔ ∃ a, mem x a ∧ mem a s := by
  exact fun h x s => is_union_union mem h s x

/- HOL4: Theorem mem_upair:
   is_set_theory ^mem ⇒ ∀a x y. a <: (x + y) ⇔ a = x ∨ a = y -/
theorem mem_upair {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (a x y : U), mem a (upair mem x y) ↔ a = x ∨ a = y := by
  exact fun h a x y => is_upair_upair mem h x y a

/- HOL4: Definition empty_def:
  empty ^mem = sub mem ARB (K F) -/
def empty {U : Type} [Nonempty U] (mem : U → U → Prop) : U :=
  sub mem ARB (K False)

/- HOL4: Overload "∅" = ``empty ^mem`` -/

/- HOL4: Theorem mem_empty:
   is_set_theory ^mem ⇒ ∀x. ¬(x <: ∅) -/
theorem mem_empty {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (x : U), ¬ mem x (empty mem) := by
  intro h x hx
  exact ((mem_sub mem h x _ _).1 hx).2

/- HOL4: Definition unit_def:
  unit ^mem x = x + x -/
def unit {U : Type} [Nonempty U] (mem : U → U → Prop) (x : U) : U :=
  upair mem x x

/- HOL4: Overload Unit = ``unit ^mem`` -/

/- HOL4: Theorem mem_unit:
   is_set_theory ^mem ⇒
    ∀x y. x <: (Unit y) ⇔ x = y -/
theorem mem_unit {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (x y : U), mem x (unit mem y) ↔ x = y := by
  intro h x y
  simp [unit, mem_upair mem h]

/- HOL4: Theorem unit_inj:
   is_set_theory ^mem ⇒
    ∀x y. Unit x = Unit y ⇔ x = y -/
theorem unit_inj {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (x y : U), unit mem x = unit mem y ↔ x = y := by
  intro h x y
  constructor
  · intro he
    exact (mem_unit mem h x y).1 (he ▸ (mem_unit mem h x x).2 rfl)
  · exact congrArg (unit mem)

/- HOL4: Definition one_def:
  one ^mem = Unit ∅ -/
def one {U : Type} [Nonempty U] (mem : U → U → Prop) : U :=
  unit mem (empty mem)

/- HOL4: Overload One = ``one ^mem`` -/

/- HOL4: Theorem mem_one:
   is_set_theory ^mem ⇒
    ∀x. x <: One ⇔ x = ∅ -/
theorem mem_one {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (x : U), mem x (one mem) ↔ x = empty mem := by
  exact fun h x => mem_unit mem h x _

/- HOL4: Definition two_def:
  two ^mem = ∅ + One -/
def two {U : Type} [Nonempty U] (mem : U → U → Prop) : U :=
  upair mem (empty mem) (one mem)

/- HOL4: Overload Two = ``two ^mem`` -/

/- HOL4: Theorem mem_two:
   is_set_theory ^mem ⇒
    ∀x. x <: Two ⇔ x = ∅ ∨ x = One -/
theorem mem_two {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (x : U), mem x (two mem) ↔ x = empty mem ∨ x = one mem := by
  exact fun h x => mem_upair mem h x _ _

/- HOL4: Definition pair_def:
  pair ^mem x y = (Unit x) + (x + y) -/
def pair {U : Type} [Nonempty U] (mem : U → U → Prop) (x y : U) : U :=
  upair mem (unit mem x) (upair mem x y)

/- HOL4: Overload "," = ``pair ^mem`` -/

/- HOL4: Theorem upair_inj:
   is_set_theory ^mem ⇒
    ∀a b c d. a + b = c + d ⇔ a = c ∧ b = d ∨ a = d ∧ b = c -/
theorem upair_inj {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (a b c d : U), upair mem a b = upair mem c d ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  intro h a b c d
  rw [h.1 _ _]
  simp only [mem_upair mem h]
  constructor
  · intro he
    have ha := he a
    have hb := he b
    have hc := he c
    have hd := he d
    grind
  · grind

/- HOL4: Theorem unit_eq_upair:
   is_set_theory ^mem ⇒
    ∀x y z. Unit x = y + z ⇔ x = y ∧ y = z -/
theorem unit_eq_upair {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (x y z : U), unit mem x = upair mem y z ↔ x = y ∧ y = z := by
  intro h x y z
  rw [unit, upair_inj mem h]
  grind

/- HOL4: Theorem pair_inj:
   is_set_theory ^mem ⇒
    ∀a b c d. (a,b) = (c,d) ⇔ a = c ∧ b = d
   (`(a,b)` here is the set-theory pair `pair mem a b`, overload "," above). -/
theorem pair_inj {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (a b c d : U), pair mem a b = pair mem c d ↔ a = c ∧ b = d := by
  intro h a b c d
  simp only [pair, upair_inj mem h, unit_inj mem h, unit_eq_upair mem h]
  grind [unit_eq_upair mem h]

/- HOL4: Definition binary_union_def:
  binary_union ^mem x y = union mem (upair mem x y) -/
def binary_union {U : Type} [Nonempty U] (mem : U → U → Prop) (x y : U) : U :=
  union mem (upair mem x y)

/- HOL4: Overload UNION = ``binary_union ^mem`` -/

/- HOL4: Theorem mem_binary_union:
   is_set_theory ^mem ⇒
    ∀a x y. a <: (x ∪ y) ⇔ a <: x ∨ a <: y -/
theorem mem_binary_union {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (a x y : U), mem a (binary_union mem x y) ↔ mem a x ∨ mem a y := by
  intro h a x y
  simp only [binary_union, mem_union mem h, mem_upair mem h]
  grind

/- HOL4: Definition product_def:
  product ^mem x y =
    (Pow (Pow (x ∪ y)) suchthat
     λa. ∃b c. b <: x ∧ c <: y ∧ a = (b,c)) -/
def product {U : Type} [Nonempty U] (mem : U → U → Prop) (x y : U) : U :=
  sub mem (power mem (power mem (binary_union mem x y)))
    (fun a => ∃ b c, mem b x ∧ mem c y ∧ a = pair mem b c)

/- HOL4: Overload CROSS = ``product ^mem`` -/

/- HOL4: Theorem mem_product:
   is_set_theory ^mem ⇒
    ∀a x y. a <: (x × y) ⇔ ∃b c. a = (b,c) ∧ b <: x ∧ c <: y -/
theorem mem_product {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (a x y : U), mem a (product mem x y) ↔ ∃ b c, a = pair mem b c ∧ mem b x ∧ mem c y := by
  intro h a x y
  rw [product, mem_sub mem h]
  constructor
  · rintro ⟨_, b, c, hb, hc, rfl⟩
    exact ⟨b, c, rfl, hb, hc⟩
  · rintro ⟨b, c, rfl, hb, hc⟩
    refine ⟨?_, b, c, hb, hc, rfl⟩
    simp only [mem_power mem h, pair, mem_upair mem h, mem_binary_union mem h]
    intro z hz w hw
    rcases hz with rfl | rfl
    · exact Or.inl ((mem_unit mem h _ _).1 hw ▸ hb)
    · rcases (mem_upair mem h _ _ _).1 hw with rfl | rfl
      · exact Or.inl hb
      · exact Or.inr hc

/- HOL4: Definition relspace_def:
  relspace ^mem x y = Pow (x × y) -/
def relspace {U : Type} [Nonempty U] (mem : U → U → Prop) (x y : U) : U :=
  power mem (product mem x y)

/- HOL4: Overload Relspace = ``relspace ^mem`` -/

/- HOL4: Definition funspace_def:
  funspace ^mem x y =
    (Relspace x y suchthat
     λf. ∀a. a <: x ⇒ ∃!b. (a,b) <: f) -/
def funspace {U : Type} [Nonempty U] (mem : U → U → Prop) (x y : U) : U :=
  sub mem (relspace mem x y)
    (fun f => ∀ a, mem a x → EXISTS_UNIQUE (fun b => mem (pair mem a b) f))

/- HOL4: Overload Funspace = ``funspace ^mem`` -/

/- HOL4: Definition apply_def:
  apply ^mem x y = @a. (y,a) <: x -/
def apply {U : Type} [Nonempty U] (mem : U → U → Prop) (x y : U) : U :=
  SELECT (fun a => mem (pair mem y a) x)

/- HOL4: Overload "'" = ``apply ^mem``, Overload boolset = ``Two`` -/

/- HOL4: Definition true_def:
  true ^mem = ∅ -/
def «true» {U : Type} [Nonempty U] (mem : U → U → Prop) : U :=
  empty mem

/- HOL4: Definition false_def:
  false ^mem = One -/
def «false» {U : Type} [Nonempty U] (mem : U → U → Prop) : U :=
  one mem

/- HOL4: Overload True = ``true ^mem``, Overload False = ``false ^mem`` -/

/- HOL4: Theorem true_neq_false:
   is_set_theory ^mem ⇒ True ≠ False -/
theorem true_neq_false {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → setSpec.true mem ≠ setSpec.false mem := by
  intro h he
  have hm := (mem_one mem h _).2 rfl
  change empty mem = one mem at he
  rw [← he] at hm
  exact mem_empty mem h _ hm

/- HOL4: Theorem mem_boolset:
   is_set_theory ^mem ⇒
    ∀x. x <: boolset ⇔ ((x = True) ∨ (x = False)) -/
theorem mem_boolset {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (x : U), mem x (two mem) ↔ (x = setSpec.true mem ∨ x = setSpec.false mem) := by
  exact mem_two mem

/- HOL4: Definition boolean_def:
  boolean ^mem b = if b then True else False -/
def boolean {U : Type} [Nonempty U] (mem : U → U → Prop) (b : Prop) : U :=
  if b then «true» mem else «false» mem

/- HOL4: Overload Boolean = ``boolean ^mem`` -/

/- HOL4: Theorem boolean_in_boolset:
   is_set_theory ^mem ⇒
    ∀b. Boolean b <: boolset -/
theorem boolean_in_boolset {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (b : Prop), mem (boolean mem b) (two mem) := by
  intro h b
  by_cases hb : b <;> simp [boolean, hb, mem_boolset mem h]

/- HOL4: Theorem boolean_eq_true:
   is_set_theory ^mem ⇒ ∀b. Boolean b = True ⇔ b -/
theorem boolean_eq_true {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (b : Prop), boolean mem b = setSpec.true mem ↔ b := by
  intro h b
  by_cases hb : b <;> simp [boolean, hb, Ne.symm (true_neq_false mem h)]

/- HOL4: Definition holds_def:
  holds ^mem s x ⇔ s ' x = True -/
def holds {U : Type} [Nonempty U] (mem : U → U → Prop) (s x : U) : Prop :=
  apply mem s x = «true» mem

/- HOL4: Overload Holds = ``holds ^mem`` -/

/- HOL4: Definition abstract_def:
  abstract ^mem dom rng f = (dom × rng suchthat λx. ∃a. x = (a,f a)) -/
def abstract {U : Type} [Nonempty U] (mem : U → U → Prop) (dom rng : U) (f : U → U) : U :=
  sub mem (product mem dom rng) (fun x => ∃ a, x = pair mem a (f a))

/- HOL4: Overload Abstract = ``abstract ^mem`` -/

end setSpec

namespace Aux.PartC
open setSpec HOL

variable {U : Type} [Nonempty U] {mem : U → U → Prop}

theorem pair_mem_product (h : is_set_theory mem) (a b s t : U) :
    mem (pair mem a b) (product mem s t) ↔ mem a s ∧ mem b t := by
  simp only [mem_product mem h, pair_inj mem h]
  grind

theorem pair_mem_abstract (h : is_set_theory mem) (f : U → U) (a b s t : U) :
    mem (pair mem a b) (abstract mem s t f) ↔ mem a s ∧ mem b t ∧ b = f a := by
  simp only [abstract, mem_sub mem h, pair_mem_product h, pair_inj mem h]
  grind

theorem mem_abstract_iff (h : is_set_theory mem) (f : U → U) (p s t : U) :
    mem p (abstract mem s t f) ↔ ∃ a, mem a s ∧ mem (f a) t ∧ p = pair mem a (f a) := by
  constructor
  · intro hp
    obtain ⟨a, rfl⟩ := ((mem_sub mem h _ _ _).1 hp).2
    obtain ⟨ha, hb, _⟩ := (pair_mem_abstract h _ _ _ _ _).1 hp
    exact ⟨a, ha, hb, rfl⟩
  · rintro ⟨a, ha, hb, rfl⟩
    exact (pair_mem_abstract h _ _ _ _ _).2 ⟨ha, hb, rfl⟩

theorem mem_funspace_iff (h : is_set_theory mem) (f s t : U) :
    mem f (funspace mem s t) ↔
      (∀ p, mem p f → mem p (product mem s t)) ∧
      ∀ a, mem a s → EXISTS_UNIQUE (fun b => mem (pair mem a b) f) := by
  simp only [funspace, mem_sub mem h, relspace, mem_power mem h]

end Aux.PartC

namespace setSpec
open HOL Aux.PartC

/- HOL4: Theorem apply_abstract:
   is_set_theory ^mem ⇒
    ∀f x s t. x <: s ∧ f x <: t ⇒ (Abstract s t f) ' x = f x -/
theorem apply_abstract {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (f : U → U) (x s t : U), mem x s ∧ mem (f x) t → apply mem (abstract mem s t f) x = f x := by
  rintro h f x s t ⟨hx, hf⟩
  have hm := (pair_mem_abstract h f x (f x) s t).2 ⟨hx, hf, rfl⟩
  have hs : mem (pair mem x (apply mem (abstract mem s t f) x)) (abstract mem s t f) :=
    Classical.epsilon_spec (p := fun b => mem (pair mem x b) (abstract mem s t f)) ⟨f x, hm⟩
  exact ((pair_mem_abstract h _ _ _ _ _).1 hs).2.2

/- HOL4: Theorem apply_abstract_matchable:
   ∀f x s t u. x <: s ∧ f x <: t ∧ is_set_theory ^mem ∧ f x = u ⇒ Abstract s t f ' x = u -/
theorem apply_abstract_matchable {U : Type} [Nonempty U] (mem : U → U → Prop) :
    ∀ (f : U → U) (x s t u : U),
      mem x s ∧ mem (f x) t ∧ is_set_theory mem ∧ f x = u → apply mem (abstract mem s t f) x = u := by
  rintro f x s t u ⟨hx, hf, h, rfl⟩
  exact apply_abstract mem h f x s t ⟨hx, hf⟩

/- HOL4: Theorem apply_in_rng:
   is_set_theory ^mem ⇒
    ∀f x s t. x <: s ∧ f <: Funspace s t ⇒
    f ' x <: t -/
theorem apply_in_rng {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (f x s t : U), mem x s ∧ mem f (funspace mem s t) → mem (apply mem f x) t := by
  rintro h f x s t ⟨hx, hf⟩
  obtain ⟨hsub, htotal⟩ := (mem_funspace_iff h _ _ _).1 hf
  have hp : mem (pair mem x (apply mem f x)) f := Classical.epsilon_spec (htotal x hx).1
  exact ((pair_mem_product h _ _ _ _).1 (hsub _ hp)).2

/- HOL4: Theorem abstract_in_funspace:
   is_set_theory ^mem ⇒
    ∀f s t. (∀x. x <: s ⇒ f x <: t) ⇒ Abstract s t f <: Funspace s t -/
theorem abstract_in_funspace {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (f : U → U) (s t : U), (∀ x, mem x s → mem (f x) t) →
      mem (abstract mem s t f) (funspace mem s t) := by
  intro h f s t hf
  apply (mem_funspace_iff h _ _ _).2
  constructor
  · exact fun p hp => ((mem_sub mem h p _ _).1 hp).1
  · intro a ha
    refine ⟨⟨f a, (pair_mem_abstract h _ _ _ _ _).2 ⟨ha, hf a ha, rfl⟩⟩, ?_⟩
    intro b c hb hc
    exact ((pair_mem_abstract h _ _ _ _ _).1 hb).2.2.trans
      ((pair_mem_abstract h _ _ _ _ _).1 hc).2.2.symm

/- HOL4: Theorem abstract_in_funspace_matchable:
   is_set_theory ^mem ⇒
    ∀f s t fs. (∀x. x <: s ⇒ f x <: t) ∧ fs = Funspace s t ⇒ Abstract s t f <: fs -/
theorem abstract_in_funspace_matchable {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (f : U → U) (s t fs : U), (∀ x, mem x s → mem (f x) t) ∧ fs = funspace mem s t →
      mem (abstract mem s t f) fs := by
  rintro h f s t fs ⟨hf, rfl⟩
  exact abstract_in_funspace mem h f s t hf

/- HOL4: Theorem abstract_eq:
   is_set_theory ^mem ⇒
    ∀s t1 t2 f g.
    (∀x. x <: s ⇒ f x <: t1 ∧ g x <: t2 ∧ f x = g x)
    ⇒ Abstract s t1 f = Abstract s t2 g -/
theorem abstract_eq {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (s t1 t2 : U) (f g : U → U),
      (∀ x, mem x s → mem (f x) t1 ∧ mem (g x) t2 ∧ f x = g x) →
      abstract mem s t1 f = abstract mem s t2 g := by
  intro h s t1 t2 f g hf
  apply (h.1 _ _).2
  intro p
  rw [mem_abstract_iff h, mem_abstract_iff h]
  constructor
  · rintro ⟨a, ha, _, rfl⟩
    obtain ⟨_, hg, he⟩ := hf a ha
    exact ⟨a, ha, hg, congrArg (pair mem a) he⟩
  · rintro ⟨a, ha, _, rfl⟩
    obtain ⟨hb, _, he⟩ := hf a ha
    exact ⟨a, ha, hb, congrArg (pair mem a) he.symm⟩

/- HOL4: Theorem in_funspace_abstract:
   is_set_theory ^mem ⇒
    ∀z s t. z <: Funspace s t ⇒
    ∃f. z = Abstract s t f ∧ (∀x. x <: s ⇒ f x <: t) -/
theorem in_funspace_abstract {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (z s t : U), mem z (funspace mem s t) →
      ∃ f : U → U, z = abstract mem s t f ∧ (∀ x, mem x s → mem (f x) t) := by
  intro h z s t hz
  obtain ⟨hsub, ht⟩ := (mem_funspace_iff h _ _ _).1 hz
  have graph (a : U) (ha : mem a s) : mem (pair mem a (apply mem z a)) z :=
    Classical.epsilon_spec (ht a ha).1
  refine ⟨apply mem z, (h.1 _ _).2 ?_, fun a ha => apply_in_rng mem h z a s t ⟨ha, hz⟩⟩
  intro p
  rw [mem_abstract_iff h]
  constructor
  · intro hp
    obtain ⟨a, b, rfl, ha, hb⟩ := (mem_product mem h _ _ _).1 (hsub p hp)
    have he := (ht a ha).2 b _ hp (graph a ha)
    exact ⟨a, ha, he ▸ hb, congrArg (pair mem a) he⟩
  · rintro ⟨a, ha, _, rfl⟩
    exact graph a ha

/- HOL4: Theorem axiom_of_choice (saved with the assumption `is_set_theory mem`, as HOL4 stores it:
   [is_set_theory mem] ⊢ ∀x. (∀a. mem a x ⇒ ∃b. mem b a) ⇒ ∃f. ∀a. mem a x ⇒ mem (f ' a) a).
   The statement in the source:
    is_set_theory ^mem ⇒
    ∀x. (∀a. mem a x ⇒ ∃b. mem b a) ⇒
       ∃f. ∀a. mem a x ⇒ mem (f ' a) a
   The assumption becomes the first hypothesis. -/
theorem axiom_of_choice {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (x : U), (∀ a, mem a x → ∃ b, mem b a) → ∃ f : U, ∀ a, mem a x → mem (apply mem f a) a := by
  intro h x hx
  let f (a : U) := SELECT (fun b => mem b a)
  refine ⟨abstract mem x (union mem x) f, ?_⟩
  intro a ha
  have hf : mem (f a) a := Classical.epsilon_spec (hx a ha)
  have hu := (mem_union mem h (f a) x).2 ⟨a, hf, ha⟩
  rwa [apply_abstract mem h f a x _ ⟨ha, hu⟩]

/- HOL4: Definition is_choice_def:
  is_choice ^mem ch = ∀x. (∃a. a <: x) ⇒ ch x <: x -/
def is_choice {U : Type} (mem : U → U → Prop) (ch : U → U) : Prop :=
  ∀ x, (∃ a, mem a x) → mem (ch x) x

/- HOL4: Definition is_infinite_def:
  is_infinite ^mem s = INFINITE {a | a <: s} -/
def is_infinite {U : Type} (mem : U → U → Prop) (s : U) : Prop :=
  INFINITE (fun a => mem a s)

/- HOL4: Definition is_model_def:
  is_model ^s ⇔
    is_set_theory mem ∧
    is_infinite mem indset ∧
    is_choice mem ch
   where s = (mem, indset, ch); the argument is the triple `M = (mem, indset, ch)`. -/
def is_model {U : Type} (M : (U → U → Prop) × U × (U → U)) : Prop :=
  is_set_theory M.1 ∧
  is_infinite M.1 M.2.1 ∧
  is_choice M.1 M.2.2

/- HOL4: Theorem is_model_is_set_theory:
   is_model M ⇒ is_set_theory ^mem
   (`M` is the overload for `(mem, indset, ch)`; `indset : 'U`, `ch : 'U -> 'U` are free) -/
theorem is_model_is_set_theory {U : Type} [Nonempty U] (mem : U → U → Prop) (indset : U)
    (ch : U → U) :
    is_model (mem, indset, ch) → is_set_theory mem := by
  exact fun h => h.1

/- HOL4: Theorem indset_inhabited:
   is_infinite ^mem indset ⇒ ∃i. i <: indset -/
theorem indset_inhabited {U : Type} [Nonempty U] (mem : U → U → Prop) (indset : U) :
    is_infinite mem indset → ∃ i, mem i indset := by
  intro h
  apply Classical.byContradiction
  intro hn
  apply h
  have he : (fun i => mem i indset) = HOL.EMPTY := by
    funext i
    exact propext ⟨fun hi => hn ⟨i, hi⟩, False.elim⟩
  rw [he]
  exact FINITE.empty

/- HOL4: Theorem funspace_inhabited:
   is_set_theory ^mem ⇒ ∀s t. (∃x. x <: s) ∧ (∃x. x <: t) ⇒ ∃f. f <: Funspace s t -/
theorem funspace_inhabited {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (s t : U), (∃ x, mem x s) ∧ (∃ x, mem x t) → ∃ f, mem f (funspace mem s t) := by
  rintro h s t ⟨_, b, hb⟩
  exact ⟨_, abstract_in_funspace mem h (fun _ => b) s t (fun _ _ => hb)⟩

/- HOL4: Definition tuple_def:
  (tuple0 ^mem [] = ∅) ∧
  (tuple0 ^mem (a::as) = (a, tuple0 ^mem as)) -/
def tuple0 {U : Type} [Nonempty U] (mem : U → U → Prop) : List U → U
  | [] => empty mem
  | a :: as => pair mem a (tuple0 mem as)

/- HOL4: Overload tuple = ``tuple0 ^mem`` -/

/- HOL4: Theorem pair_not_empty:
   is_set_theory ^mem ⇒ (x,y) ≠ ∅
   (`(x,y)` is the set-theory pair `pair mem x y`; `x`, `y` are free) -/
theorem pair_not_empty {U : Type} [Nonempty U] (mem : U → U → Prop) (x y : U) :
    is_set_theory mem → pair mem x y ≠ empty mem := by
  intro h he
  have hx : mem (unit mem x) (pair mem x y) := (mem_upair mem h _ _ _).2 (Or.inl rfl)
  exact mem_empty mem h _ (he ▸ hx)

/- HOL4: Theorem tuple_empty:
   is_set_theory ^mem ⇒ ∀ls. tuple ls = ∅ ⇔ ls = [] -/
theorem tuple_empty {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (ls : List U), tuple0 mem ls = empty mem ↔ ls = [] := by
  intro h ls
  cases ls <;> simp [tuple0, pair_not_empty mem _ _ h]

/- HOL4: Theorem tuple_inj:
   is_set_theory ^mem ⇒
    ∀l1 l2. tuple l1 = tuple l2 ⇔ l1 = l2 -/
theorem tuple_inj {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem → ∀ (l1 l2 : List U), tuple0 mem l1 = tuple0 mem l2 ↔ l1 = l2 := by
  intro h l₁
  induction l₁ with
  | nil =>
    intro l₂
    simpa [tuple0, eq_comm] using tuple_empty mem h l₂
  | cons a as ih =>
    intro l₂
    cases l₂ <;> simp [tuple0, pair_not_empty mem _ _ h, pair_inj mem h, ih]

/- HOL4: Definition bigcross_def:
  (bigcross0 ^mem [] = One) ∧
  (bigcross0 ^mem (a::as) = a × (bigcross0 ^mem as)) -/
def bigcross0 {U : Type} [Nonempty U] (mem : U → U → Prop) : List U → U
  | [] => one mem
  | a :: as => product mem a (bigcross0 mem as)

/- HOL4: Overload bigcross = ``bigcross0 ^mem`` -/

/- HOL4: Theorem mem_bigcross:
   is_set_theory ^mem ⇒
    ∀ls x. (mem x (bigcross ls) ⇔ ∃xs. x = tuple xs ∧ LIST_REL mem xs ls) -/
theorem mem_bigcross {U : Type} [Nonempty U] (mem : U → U → Prop) :
    is_set_theory mem →
    ∀ (ls : List U) (x : U), (mem x (bigcross0 mem ls) ↔ ∃ xs, x = tuple0 mem xs ∧ LIST_REL mem xs ls) := by
  intro h ls
  induction ls with
  | nil =>
    intro x
    rw [bigcross0, mem_one mem h]
    constructor
    · intro he
      exact ⟨[], he, True.intro⟩
    · rintro ⟨xs, he, hr⟩
      cases xs <;> simp_all [LIST_REL, tuple0]
  | cons s ss ih =>
    intro x
    rw [bigcross0, mem_product mem h]
    constructor
    · rintro ⟨a, b, rfl, ha, hb⟩
      obtain ⟨xs, rfl, hr⟩ := (ih b).1 hb
      exact ⟨a :: xs, rfl, ha, hr⟩
    · rintro ⟨xs, rfl, hr⟩
      cases xs with
      | nil => exact False.elim hr
      | cons b bs => exact ⟨b, tuple0 mem bs, rfl, hr.1, (ih _).2 ⟨bs, rfl, hr.2⟩⟩

end setSpec

end
