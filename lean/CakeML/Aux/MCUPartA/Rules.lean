/-
  Auxiliary (certificates of the translated programs, part A): more evaluation rules for `cert_syn`.
-/
import CakeML.Aux.M7PartE.Cert
import CakeML.Translator.StdPrelude

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ ε ζ : Type} {env : sem_env v} {a b c d e : exp} {P Q R S : v → Prop}

/-! integers -/

theorem intAdd {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Arith ast.Add IntT) [a,b]) (INT (i + j)) := Eval_INT_ADD env a b i j h g

theorem intMul {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Arith ast.Mul IntT) [a,b]) (INT (i * j)) := Eval_INT_MULT env a b i j h g

theorem intDiv {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) (hj : j ≠ 0) :
    Eval env (App (Arith (ast.Div RoundDown) IntT) [a,b]) (INT (int_div i j)) := Eval_INT_DIV env a b i j h g hj

theorem intMod {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) (hj : j ≠ 0) :
    Eval env (App (Arith (ast.Mod RoundDown) IntT) [a,b]) (INT (int_mod i j)) := Eval_INT_MOD env a b i j h g hj

theorem intGt {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test (Compare Gt) IntT) [a,b]) (BOOL (i > j)) := Eval_INT_GREATER env a b i j h g

theorem intGe {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test (Compare Geq) IntT) [a,b]) (BOOL (i ≥ j)) := Eval_INT_GREATER_EQ env a b i j h g

theorem intEq {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test ast.Equal IntT) [a,b]) (BOOL (i = j)) := Eval_INT_EQ env a b i j h g

theorem boolEq {p q : Prop} (h : Eval env a (BOOL p)) (g : Eval env b (BOOL q)) :
    Eval env (App (Test ast.Equal BoolT) [a,b]) (BOOL (p ↔ q)) := Eval_BOOL_EQ env a b p q h g

/-- polymorphic equality -/
theorem polyEq {A : α → v → Prop} {x y : α} (hA : EqualityType A) (h : Eval env a (A x)) (g : Eval env b (A y)) :
    Eval env (App Equality [a,b]) (BOOL (x = y)) := Eval_Equality env a b A x y ⟨h, g⟩ hA

theorem eqNum : EqualityType NUM := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).1
theorem eqInt : EqualityType INT := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.1
theorem eqBool : EqualityType BOOL := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.1
theorem eqChar : EqualityType CHAR := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.1
theorem eqString : EqualityType STRING_TYPE := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.2.1

/-- conjunction; the second part may use the first -/
theorem andG {p q : Prop} (h : Eval env a (BOOL p)) (g : p → Eval env b (BOOL q)) :
    Eval env (Log Andalso a b) (BOOL (p ∧ q)) :=
  Eval_And env a b True p p q ⟨fun _ => h, g⟩ ⟨trivial, fun h => h⟩

/-- disjunction; the second part may use the negation of the first -/
theorem orG {p q : Prop} (h : Eval env a (BOOL p)) (g : ¬p → Eval env b (BOOL q)) :
    Eval env (Log Orelse a b) (BOOL (p ∨ q)) :=
  Eval_Or env a b True (¬p) p q ⟨fun _ => h, g⟩ ⟨trivial, fun h => h⟩

/-- a conditional, for any decision procedure; the branches may use the condition -/
theorem ifD {T : α → v → Prop} {p : Prop} {i : Decidable p} {x y : α} (h : Eval env a (BOOL p))
    (g : p → Eval env b (T x)) (k : ¬p → Eval env c (T y)) :
    Eval env (If a b c) (T (@ite α p i x y)) :=
  ifE h (fun h => by rw [if_pos h]; exact g h) (fun h => by rw [if_neg h]; exact k h)

/-- the value of a true or false proposition -/
theorem boolC {p q : Prop} (h : Eval env e (BOOL p)) (hq : p ↔ q) : Eval env e (BOOL q) :=
  congrE h (propext hq)

/-! strings -/

theorem explodeE {s : mlstring} (h : Eval env a (STRING_TYPE s)) :
    Eval env (App Explode [a]) (LIST_TYPE CHAR (explode s)) := Eval_explode s env a () h

/-! constructors of the standard prelude -/

theorem lessE (h : getName env.c (Short (mlit "Less")) = some (0, TypeStamp (mlit "Less") 3 0)) :
    Eval env (ast.Con (some (Short (mlit "Less"))) []) (ORDERING_TYPE LESS) := con0 h rfl
theorem equalE (h : getName env.c (Short (mlit "Equal")) = some (0, TypeStamp (mlit "Equal") 3 1)) :
    Eval env (ast.Con (some (Short (mlit "Equal"))) []) (ORDERING_TYPE EQUAL) := con0 h rfl
theorem greaterE (h : getName env.c (Short (mlit "Greater")) = some (0, TypeStamp (mlit "Greater") 3 2)) :
    Eval env (ast.Con (some (Short (mlit "Greater"))) []) (ORDERING_TYPE GREATER) := con0 h rfl
theorem noneE {A : α → v → Prop}
    (h : getName env.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0)) :
    Eval env (ast.Con (some (Short (mlit "None"))) []) (OPTION_TYPE A none) := con0 h rfl
theorem someE {A : α → v → Prop} {x : α}
    (h : getName env.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1))
    (ha : Eval env a (A x)) :
    Eval env (ast.Con (some (Short (mlit "Some"))) [a]) (OPTION_TYPE A (some x)) :=
  con1 h ha fun u hu => ⟨u, rfl, hu⟩

macro_rules | `(tactic| cert_con) => `(tactic| apply lessE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply equalE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply greaterE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply noneE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply someE rfl)

macro_rules | `(tactic| cert_syn [$hs,*]) => `(tactic| first
  | (apply intAdd <;> cert_syn [$hs,*])
  | (apply intMul <;> cert_syn [$hs,*])
  | (focus (apply intDiv; cert_syn [$hs,*]; cert_syn [$hs,*]; cert_side))
  | (focus (apply intMod; cert_syn [$hs,*]; cert_syn [$hs,*]; cert_side))
  | (apply intGt <;> cert_syn [$hs,*])
  | (apply intGe <;> cert_syn [$hs,*])
  | (apply intEq <;> cert_syn [$hs,*])
  | (apply boolEq <;> cert_syn [$hs,*])
  | (apply explodeE; cert_syn [$hs,*])
  | (focus (apply polyEq; first | assumption | exact eqNum; cert_syn [$hs,*]; cert_syn [$hs,*])))

/-! arrows with fixed arguments -/

theorem eqArr1 {A : α → v → Prop} {B : β → v → Prop} {f : α → β} {x : α} {u : v} (h : Ap (A x) (B (f x)) u) :
    Arrow (ml_translator.Eq A x) B f u := by
  rintro x' w ⟨rfl, hx⟩
  exact h w hx

/-- one step of a chain of arrows with a fixed argument -/
theorem eqStep {A : α → v → Prop} {B : (β → v → Prop)} {f : α → β} {x : α} {u : v}
    {P : v → Prop} (h : Ap (A x) P u) (g : ∀ w, P w → B (f x) w) : Arrow (ml_translator.Eq A x) B f u :=
  eqArr1 (ap_mono h g)

/-- evaluation is deterministic: a family of results is reached by one value -/
theorem apAll {ι : Type} [Nonempty ι] {T : ι → v → Prop} {u : v} (h : ∀ i, Ap P (T i) u) :
    Ap P (fun w => ∀ i, T i w) u := by
  intro x hx rs po
  obtain ⟨e, a, _, _, _, ho, _, _⟩ := h (Classical.choice ‹Nonempty ι›) x hx rs po
  have g : Eval e a ((FUN_FORALL fun i (_ : Unit) => T i) ()) := by
    apply Eval_FUN_FORALL
    intro i rs po
    obtain ⟨e', a', m, q, w, ho', he, hw⟩ := h i x hx rs po
    rw [ho] at ho'
    cases ho'
    exact ⟨w, m, q, he, hw⟩
  obtain ⟨w, m, q, he, hw⟩ := g rs po
  exact ⟨e, a, m, q, w, ho, he, hw⟩

section Curry
variable {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {D : δ → v → Prop} {E : ε → v → Prop}
  {F : ζ → v → Prop} {u : v}
theorem toArr1 [Nonempty α] {f : α → β} (h : ∀ x, Ap P (Ap (A x) (B (f x))) u) : Ap P (Arrow A B f) u :=
  ap_mono (apAll h) fun _ h x => h x
theorem toArr2 [Nonempty α] [Nonempty β] {f : α → β → γ} (h : ∀ x y, Ap P (Ap (A x) (Ap (B y) (C (f x y)))) u) :
    Ap P (Arrow A (Arrow B C) f) u :=
  ap_mono (apAll fun x => apAll (h x)) fun _ h x => toArr1 (h x)
theorem toArr3 [Nonempty α] [Nonempty β] [Nonempty γ] {f : α → β → γ → δ}
    (h : ∀ x y z, Ap P (Ap (A x) (Ap (B y) (Ap (C z) (D (f x y z))))) u) :
    Ap P (Arrow A (Arrow B (Arrow C D)) f) u :=
  ap_mono (apAll fun x => apAll fun y => apAll (h x y)) fun _ h x => toArr2 (h x)
theorem toArr4 [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] {f : α → β → γ → δ → ε}
    (h : ∀ x y z t, Ap P (Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (E (f x y z t)))))) u) :
    Ap P (Arrow A (Arrow B (Arrow C (Arrow D E))) f) u :=
  ap_mono (apAll fun x => apAll fun y => apAll fun z => apAll (h x y z)) fun _ h x => toArr3 (h x)
end Curry

/-! pairs -/

theorem fst_cert (A : α → v → Prop) (B : β → v → Prop) : Arrow (PAIR_TYPE A B) A Prod.fst fst_v := by
  refine clA fun p u h => ?_
  obtain ⟨u1, u2, rfl, h1, h2⟩ := h
  cert_go []
  rfl

theorem snd_cert (A : α → v → Prop) (B : β → v → Prop) : Arrow (PAIR_TYPE A B) B Prod.snd snd_v := by
  refine clA fun p u h => ?_
  obtain ⟨u1, u2, rfl, h1, h2⟩ := h
  cert_go []
  rfl

end Aux.MCUPartA
