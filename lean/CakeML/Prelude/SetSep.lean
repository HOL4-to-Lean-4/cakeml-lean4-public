/-
  HOL4 example theory set_sep (separation logic over sets). Assertions are `set (set α)`.
  Constants are in namespace `set_sep` (HOL4 `set_sep$one`, ...); `STAR p q` is HOL4 `p * q`.
-/
import CakeML.Prelude.Words
open Classical

noncomputable section

namespace set_sep
open HOL

/- HOL4: set_sep$one: one x = \s. (s = {x}) -/
def one {α : Type} (x : α) : set (set α) := fun s => s = INSERT x EMPTY
/- HOL4: set_sep$emp: emp = \s. (s = {}) -/
def emp {α : Type} : set (set α) := fun s => s = EMPTY
/- HOL4: set_sep$cond: cond c = \s. (s = {}) /\ c -/
def cond {α : Type} (c : Prop) : set (set α) := fun s => s = EMPTY ∧ c
/- HOL4: set_sep$SEP_F: SEP_F s = F; set_sep$SEP_T: SEP_T s = T. HOL4 gives SEP_T a more general type, 'a -> bool. -/
def SEP_F {α : Type} : set α := fun _ => False
def SEP_T {α : Type} : α → Prop := fun _ => True
/- HOL4: set_sep$SPLIT: SPLIT (s:'a set) (u,v) <=> (u UNION v = s) /\ DISJOINT u v -/
def SPLIT {α : Type} (s : set α) (p : set α × set α) : Prop := UNION p.1 p.2 = s ∧ DISJOINT p.1 p.2
/- HOL4: set_sep$STAR (overloaded as * ): STAR p q = (\s. ?u v. SPLIT s (u,v) /\ p u /\ q v) -/
def STAR {α : Type} (p q : set (set α)) : set (set α) := fun s => ∃ u v, SPLIT s (u, v) ∧ p u ∧ q v
/- HOL4: set_sep$SEP_EQ: SEP_EQ x = \s. s = x -/
def SEP_EQ {α : Type} (x : α) : set α := fun s => s = x
/- HOL4: set_sep$SEP_EXISTS (binder): $SEP_EXISTS = \f s. ?y. f y s -/
def SEP_EXISTS {α β : Type} (f : β → set (set α)) : set (set α) := fun s => ∃ y, f y s
/- HOL4: set_sep$SEP_HIDE: SEP_HIDE p = SEP_EXISTS x. p x -/
def SEP_HIDE {α β : Type} (p : β → set (set α)) : set (set α) := SEP_EXISTS (fun x => p x)
/- HOL4: set_sep$SEP_DISJ: SEP_DISJ p q = (\s. p s \/ q s) -/
def SEP_DISJ {α : Type} (p q : set α) : set α := fun s => p s ∨ q s
/- HOL4: set_sep$SEP_IMP: SEP_IMP p q = !s. p s ==> q s -/
def SEP_IMP {α : Type} (p q : set α) : Prop := ∀ s, p s → q s
/- HOL4: set_sep$fun2set: fun2set (f:'b->'a,d) = { (a,f a) | a IN d } -/
def fun2set {α β : Type} (p : (β → α) × set β) : set (β × α) := fun x => ∃ a, x = (a, p.1 a) ∧ p.2 a
/- HOL4: set_sep$SEP_ARRAY -/
def SEP_ARRAY {α β γ : Type} (p : word α → β → set (set γ)) (i : word α) : word α → List β → set (set γ)
  | _, [] => emp
  | a, x :: xs => STAR (p a x) (SEP_ARRAY p i (a + i) xs)

end set_sep

end
