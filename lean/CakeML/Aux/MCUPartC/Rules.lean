/-
  Auxiliary (part C of the saved certificates): the evaluation rules used by the tactic `mc`
  (`CakeML.Aux.MCUPartC.Tactic`) and inversion of the representation predicates.
-/
import CakeML.Aux.MCUPartC.Cert

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog
open ml_translator hiding Eq And
open std_prelude
open _root_.Aux.M7PartE
open _root_.Aux.M5PartA (ifBool letEval)

variable {α β γ : Type} {A : α → v → Prop} {B : β → v → Prop} {env : sem_env v} {a b c d e : exp} {P Q R : v → Prop}

/-! inversion of representation predicates -/

inductive ListV (A : α → v → Prop) : List α → v → Prop
  | nil : ListV A [] (Conv (some (TypeStamp (mlit "[]") 1 0)) [])
  | cons {x : α} {xs : List α} {u w : v} (h1 : A x u) (h2 : LIST_TYPE A xs w) :
      ListV A (x :: xs) (Conv (some (TypeStamp (mlit "::") 1 1)) [u,w])

theorem inv_LIST_TYPE {xs : List α} {u : v} (h : LIST_TYPE A xs u) : ListV A xs u := by
  cases xs with
  | nil => cases h; exact .nil
  | cons x xs => obtain ⟨y,z,rfl,h1,h2⟩ := h; exact .cons h1 h2

inductive OptionV (A : α → v → Prop) : Option α → v → Prop
  | none : OptionV A none (Conv (some (TypeStamp (mlit "None") 2 0)) [])
  | some {x : α} {u : v} (h1 : A x u) : OptionV A (some x) (Conv (some (TypeStamp (mlit "Some") 2 1)) [u])

theorem inv_OPTION_TYPE {x : Option α} {u : v} (h : OPTION_TYPE A x u) : OptionV A x u := by
  cases x with
  | none => cases h; exact .none
  | some x => obtain ⟨y,rfl,h1⟩ := h; exact .some h1

inductive PairV (A : α → v → Prop) (B : β → v → Prop) : α × β → v → Prop
  | mk {x : α} {y : β} {u w : v} (h1 : A x u) (h2 : B y w) : PairV A B (x,y) (Conv none [u,w])

theorem inv_PAIR_TYPE {x : α × β} {u : v} (h : PAIR_TYPE A B x u) : PairV A B x u := by
  obtain ⟨x,y⟩ := x
  obtain ⟨y,z,rfl,h1,h2⟩ := h
  exact .mk h1 h2

inductive OrderingV : ordering → v → Prop
  | less : OrderingV .LESS (Conv (some (TypeStamp (mlit "Less") 3 0)) [])
  | equal : OrderingV .EQUAL (Conv (some (TypeStamp (mlit "Equal") 3 1)) [])
  | greater : OrderingV .GREATER (Conv (some (TypeStamp (mlit "Greater") 3 2)) [])

theorem inv_ORDERING_TYPE {x : ordering} {u : v} (h : ORDERING_TYPE x u) : OrderingV x u := by
  cases x <;> cases h
  · exact .less
  · exact .equal
  · exact .greater

inductive EqV (A : α → v → Prop) (x : α) : α → v → Prop
  | mk {u : v} (h1 : A x u) : EqV A x x u

theorem inv_Eq {x y : α} {u : v} (h : ml_translator.Eq A x y u) : EqV A x y u := by
  obtain ⟨rfl,h⟩ := h; exact .mk h

/-! constructors, under the names the tactic looks for -/

theorem con_nil (h : getName env.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0)) :
    Eval env (Con (some (Short (mlit "[]"))) []) (LIST_TYPE A []) := nilE h
theorem con_cons {x : α} {xs : List α}
    (h : getName env.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (ha : Eval env a (A x)) (hb : Eval env b (LIST_TYPE A xs)) :
    Eval env (Con (some (Short (mlit "::"))) [a,b]) (LIST_TYPE A (x :: xs)) := consE h ha hb
theorem con_None (h : getName env.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0)) :
    Eval env (Con (some (Short (mlit "None"))) []) (OPTION_TYPE A none) := noneE h
theorem con_Some {x : α} (h : getName env.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1))
    (ha : Eval env a (A x)) : Eval env (Con (some (Short (mlit "Some"))) [a]) (OPTION_TYPE A (some x)) := someE h ha
theorem con_Less (h : getName env.c (Short (mlit "Less")) = some (0,TypeStamp (mlit "Less") 3 0)) :
    Eval env (Con (some (Short (mlit "Less"))) []) (ORDERING_TYPE .LESS) := lessE h
theorem con_Equal (h : getName env.c (Short (mlit "Equal")) = some (0,TypeStamp (mlit "Equal") 3 1)) :
    Eval env (Con (some (Short (mlit "Equal"))) []) (ORDERING_TYPE .EQUAL) := equalE h
theorem con_Greater (h : getName env.c (Short (mlit "Greater")) = some (0,TypeStamp (mlit "Greater") 3 2)) :
    Eval env (Con (some (Short (mlit "Greater"))) []) (ORDERING_TYPE .GREATER) := greaterE h

/-! matches -/

theorem matG {n : «namespace».id mlstring mlstring} {w : v} {ps : List (pat × exp)}
    (h : getName env.v n = some w)
    (g : ∃ bs d, pick env.c w ps = some (bs,d) ∧ Eval (M7PartE.bindAll bs env) d Q) :
    Eval env (Mat (Ident n) ps) Q := by
  obtain ⟨bs,d,h1,h2⟩ := g
  exact matV h h1 h2

theorem pickG {w : v} {ps : List (pat × exp)} (bs : List (varN × v)) (d : exp)
    (h : pick env.c w ps = some (bs,d)) (g : Eval (M7PartE.bindAll bs env) d Q) :
    ∃ bs d, pick env.c w ps = some (bs,d) ∧ Eval (M7PartE.bindAll bs env) d Q := ⟨bs,d,h,g⟩

/-- as a hint of `mc`: matches on pairs give projections instead of new variables -/
theorem pairProj : True := trivial

theorem matPair {x : α × β} {ps : List (pat × exp)} (h : Eval env a (PAIR_TYPE A B x))
    (g : ∀ u w, A x.1 u → B x.2 w →
      ∃ bs d, pick env.c (Conv none [u,w]) ps = some (bs,d) ∧ Eval (M7PartE.bindAll bs env) d Q) :
    Eval env (Mat a ps) Q := by
  refine matE h ?_
  intro z hz
  obtain ⟨x,y⟩ := x
  obtain ⟨u,w,rfl,h1,h2⟩ := hz
  exact g u w h1 h2

/-- a hint of `mc` for a match on an option in an argument -/
theorem matOpt {x : Option α} {y : β} {f : α → β} {ps : List (pat × exp)} (h : Eval env a (OPTION_TYPE A x))
    (h1 : ∃ bs d, pick env.c (Conv (some (TypeStamp (mlit "None") 2 0)) []) ps = some (bs,d) ∧
      Eval (M7PartE.bindAll bs env) d (B y))
    (h2 : ∀ z u, A z u → ∃ bs d, pick env.c (Conv (some (TypeStamp (mlit "Some") 2 1)) [u]) ps = some (bs,d) ∧
      Eval (M7PartE.bindAll bs env) d (B (f z))) :
    Eval env (Mat a ps) (B (x.elim y f)) := by
  refine matE h ?_
  intro z hz
  cases inv_OPTION_TYPE hz with
  | none => exact h1
  | some h3 => exact h2 _ _ h3

theorem matPairC {ps : List (pat × exp)} (h : Eval env a P) (k : Eval env b R)
    (g : ∀ u w, P u → R w →
      ∃ bs d, pick env.c (Conv none [u,w]) ps = some (bs,d) ∧ Eval (M7PartE.bindAll bs env) d Q) :
    Eval env (Mat (Con none [a,b]) ps) Q := by
  refine matE (P := fun z => ∃ u w, z = Conv none [u,w] ∧ P u ∧ R w) ?_ ?_
  · refine Eval_Con_NONE env _ [(P,a),(R,b)] ⟨⟨h, k, trivial⟩, ?_⟩
    rintro (_ | ⟨u, _ | ⟨w, _ | _⟩⟩) hv <;> simp [LIST_REL] at hv
    exact ⟨u, w, rfl, hv.1, hv.2⟩
  · rintro z ⟨u,w,rfl,h1,h2⟩
    exact g u w h1 h2

theorem letN (h : Eval env a P) (g : ∀ u, P u → Eval env b Q) : Eval env (Let none a b) Q :=
  letEval h g

/-! conditionals and connectives that remember the condition -/

theorem ifG {T : α → v → Prop} {p : Prop} {x y : α} (h : Eval env a (BOOL p)) (g : p → Eval env b (T x))
    (k : ¬p → Eval env c (T y)) : Eval env (If a b c) (T (if p then x else y)) :=
  ifBool h (fun h => by rw [if_pos h]; exact g h) (fun h => by rw [if_neg h]; exact k h)

theorem andG {p q : Prop} (h : Eval env a (BOOL p)) (g : p → Eval env b (BOOL q)) :
    Eval env (Log Andalso a b) (BOOL (p ∧ q)) :=
  Eval_And env a b True p p q ⟨fun _ => h, g⟩ ⟨trivial, fun h => h⟩

theorem orG {p q : Prop} (h : Eval env a (BOOL p)) (g : ¬p → Eval env b (BOOL q)) :
    Eval env (Log Orelse a b) (BOOL (p ∨ q)) :=
  Eval_Or env a b True (¬p) p q ⟨fun _ => h, g⟩ ⟨trivial, fun h => h⟩

theorem litN {n : Nat} {i : Int} (h : (↑n : Int) = i) : Eval env (Lit (IntLit i)) (NUM n) := by
  subst h; exact Eval_Val_NUM env n

theorem boolEq {p q : Prop} (h : Eval env a (BOOL p)) (g : Eval env b (BOOL q)) :
    Eval env (App (Test ast.Equal BoolT) [a,b]) (BOOL (p ↔ q)) := Eval_BOOL_EQ env a b p q h g

theorem subCheck {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) :
    Eval env (Let (some (mlit "k")) (App (Arith ast.Sub IntT) [a, b])
      (If (App (Test (Compare Lt) IntT) [Var (Short (mlit "k")), Lit (IntLit 0)]) (Lit (IntLit 0))
        (Var (Short (mlit "k"))))) (NUM (m - n)) := Eval_NUM_SUB_check' env a b m n h g

/-! integers -/

theorem intAdd {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Arith ast.Add IntT) [a,b]) (INT (i + j)) := Eval_INT_ADD env a b i j h g
theorem intMul {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Arith ast.Mul IntT) [a,b]) (INT (i * j)) := Eval_INT_MULT env a b i j h g
theorem intDiv {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) (hj : j ≠ 0) :
    Eval env (App (Arith (ast.Div RoundDown) IntT) [a,b]) (INT (int_div i j)) := Eval_INT_DIV env a b i j h g hj
theorem intMod {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) (hj : j ≠ 0) :
    Eval env (App (Arith (ast.Mod RoundDown) IntT) [a,b]) (INT (int_mod i j)) := Eval_INT_MOD env a b i j h g hj
theorem intQuot {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) (hj : j ≠ 0) :
    Eval env (App (Arith (ast.Div TowardsZero) IntT) [a,b]) (INT (int_quot i j)) := Eval_INT_QUOT env a b i j h g hj
theorem intRem {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) (hj : j ≠ 0) :
    Eval env (App (Arith (ast.Mod TowardsZero) IntT) [a,b]) (INT (int_rem i j)) := Eval_INT_REM env a b i j h g hj
theorem intGt {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test (Compare Gt) IntT) [a,b]) (BOOL (i > j)) := Eval_INT_GREATER env a b i j h g
theorem intGe {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test (Compare Geq) IntT) [a,b]) (BOOL (i ≥ j)) := Eval_INT_GREATER_EQ env a b i j h g
theorem intEq {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test ast.Equal IntT) [a,b]) (BOOL (i = j)) := Eval_INT_EQ env a b i j h g

/-! characters, strings, vectors -/

theorem charLt {x y : char} (h : Eval env a (CHAR x)) (g : Eval env b (CHAR y)) :
    Eval env (App (Test (Compare Lt) CharT) [a,b]) (BOOL (char_lt x y)) := Eval_char_lt env a b x y h g
theorem explodeE {s : mlstring} (h : Eval env a (STRING_TYPE s)) :
    Eval env (App Explode [a]) (LIST_TYPE CHAR (explode s)) := Eval_explode s env a () h
theorem vsubE [Nonempty α] {w : regexp_compiler.vector α} {n : Nat} (h : Eval env a (VECTOR_TYPE A w))
    (g : Eval env b (NUM n)) (hn : n < regexp_compiler.length w) :
    Eval env (App Vsub [a,b]) (A (regexp_compiler.sub w n)) := Eval_sub env a b A n w h g hn
theorem vlenE {w : regexp_compiler.vector α} (h : Eval env a (VECTOR_TYPE A w)) :
    Eval env (App Vlength [a]) (NUM (regexp_compiler.length w)) := Eval_length env a () A () w h
theorem vecE {l : List α} (h : Eval env a (LIST_TYPE A l)) :
    Eval env (App VfromList [a]) (VECTOR_TYPE A (regexp_compiler.Vector l)) := Eval_vector env a A l h

/-! equality types -/

theorem eqty_LIST_TYPE (h : EqualityType A) : EqualityType (LIST_TYPE A) := cfLetAuto.EqualityType_LIST_TYPE A h
theorem eqty_PAIR_TYPE (h : EqualityType A) (g : EqualityType B) : EqualityType (PAIR_TYPE A B) :=
  cfLetAuto.EqualityType_PAIR_TYPE A B h g
theorem eqty_NUM : EqualityType NUM := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).1
theorem eqty_INT : EqualityType INT := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.1
theorem eqty_BOOL : EqualityType BOOL := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.1
theorem eqty_WORD : EqualityType (@WORD α) := (EqualityType_NUM_BOOL (α := α) (β := Unit)).2.2.2.1
theorem eqty_CHAR : EqualityType CHAR := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.1
theorem eqty_STRING_TYPE : EqualityType STRING_TYPE := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.2.1

theorem eqty_ORDERING_TYPE : EqualityType ORDERING_TYPE := by
  refine ⟨?_,?_,?_⟩
  · rintro x _ rfl; cases x <;> simp [ORDERING_v, no_closures]
  · rintro x _ y _ ⟨rfl,rfl⟩
    cases x <;> cases y <;> simp [ORDERING_v]
  · rintro x _ y _ ⟨rfl,rfl⟩
    cases x <;> cases y <;>
      simp [ORDERING_v, types_match, types_match_list, ctor_same_type, same_type]

theorem eqty_OPTION_TYPE (h : EqualityType A) : EqualityType (OPTION_TYPE A) := by
  refine ⟨?_,?_,?_⟩
  · intro x u hx
    cases inv_OPTION_TYPE hx with
    | none => simp [no_closures]
    | some h1 => simp [no_closures, h.1 _ _ h1]
  · rintro x u y w ⟨hx,hy⟩
    cases inv_OPTION_TYPE hx with
    | none => cases inv_OPTION_TYPE hy <;> simp
    | some h1 =>
      cases inv_OPTION_TYPE hy with
      | none => simp
      | some h2 => simpa using h.2.1 _ _ _ _ ⟨h1,h2⟩
  · rintro x u y w ⟨hx,hy⟩
    cases inv_OPTION_TYPE hx with
    | none => cases inv_OPTION_TYPE hy <;> simp [types_match, types_match_list, ctor_same_type, same_type]
    | some h1 =>
      cases inv_OPTION_TYPE hy with
      | none => simp [types_match, ctor_same_type, same_type]
      | some h2 => simp [types_match, types_match_list, ctor_same_type, same_type, h.2.2 _ _ _ _ ⟨h1,h2⟩]

theorem eqG {x y : α} (ha : Eval env a (A x)) (hb : Eval env b (A y)) (hA : EqualityType A) :
    Eval env (App Equality [a,b]) (BOOL (x = y)) := Eval_Equality env a b A x y ⟨ha,hb⟩ hA

end Aux.MCUPartC
