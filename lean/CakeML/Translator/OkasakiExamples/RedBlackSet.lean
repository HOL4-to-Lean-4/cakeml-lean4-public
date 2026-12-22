-- Translation of CakeML `translator/okasaki-examples/RedBlackSetScript.sml` (milestone 7).
import CakeML.Translator.OkasakiExamples.OkasakiMisc
import CakeML.Aux.M7PartC.Eval
import CakeML.Basis.ListProg
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace RedBlackSet
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: Datatype:
  color = Red | Black -/
inductive color where
  | Red | Black
  deriving DecidableEq
instance : Nonempty color := ⟨.Red⟩
export color (Red Black)
/- HOL4: color2num Red = 0 ∧ color2num Black = 1 -/
def color2num : color → Nat
  | .Red => 0
  | .Black => 1
/- HOL4: (∀a. num2color (color2num a) = a) ∧ ∀r. (λn. n < 2) r ⇔ color2num (num2color r) = r -/
/- HOL4: num2color 0 = Red ∧ num2color 1 = Black -/
private structure colorOutside where
  fn : Nat → color
  deriving Nonempty
private def colorOutside.pick : colorOutside := Classical.choice inferInstance
def num2color : Nat → color
  | 0 => .Red
  | 1 => .Black
  | m => colorOutside.pick.fn m
/- HOL4: ∀x v0 v1. (case x of Red => v0 | Black => v1) = (λm. if m = 0 then v0 else v1) (color2num x) -/
def color_CASE {ρ : Type} (x : color) (v0 : ρ) (v1 : ρ) : ρ :=
  match x with
  | .Red => v0
  | .Black => v1
/- HOL4: ∀x. color_size x = 0 -/
def color_size (_ : color) : Nat := 0
/- HOL4: Datatype:
  tree = Empty | Tree color tree 'a tree -/
inductive tree (α : Type) where
  | Empty : tree α
  | Tree : (color) → (tree α) → α → (tree α) → tree α
instance {α : Type} : Nonempty (tree α) := ⟨.Empty⟩
export tree (Empty Tree)
/- HOL4: (∀v f. tree_CASE Empty v f = v) ∧ ∀a0 a1 a2 a3 v f. tree_CASE (Tree a0 a1 a2 a3) v f = f a0 a1 a2 a3 -/
def tree_CASE {α ρ : Type} : tree α → (ρ) → ((color) → (tree α) → α → (tree α) → ρ) → ρ
  | .Empty, v, f => v
  | .Tree a0 a1 a2 a3, v, f => f a0 a1 a2 a3
/- HOL4: (∀f0. tree_size f0 Empty = 0) ∧
  ∀f0 a0 a1 a2 a3. tree_size f0 (Tree a0 a1 a2 a3) = 1 + color_size a0 + tree_size f0 a1 + f0 a2 + tree_size f0 a3 -/
def tree_size  {α : Type} (f0 : α → Nat) : tree α → Nat
  | .Empty => 0
  | .Tree a0 a1 a2 a3 => (((1 + (color_size a0)) + (tree_size f0 a1)) + (f0 a2)) + (tree_size f0 a3)
/- HOL4: treeMAP f Empty = Empty ∧ treeMAP f (Tree a0 a1 a2 a3) = Tree a0 (treeMAP f a1) (f a2) (treeMAP f a3) -/
def treeMAP {α β : Type} (f : α → β) : tree α → tree β
  | .Empty => Empty
  | .Tree a0 a1 a2 a3 => Tree a0 (treeMAP f a1) (f a2) (treeMAP f a3)
/- HOL4: treeSET Empty = ∅ ∧ treeSET (Tree a0 a1 a2 a3) = a2 INSERT treeSET a1 ∪ treeSET a3 -/
def treeSET {α : Type} : tree α → set α
  | .Empty => EMPTY
  | .Tree a0 a1 a2 a3 => INSERT a2 (UNION (treeSET a1) (treeSET a3))
/- HOL4: treeREL = (λR x y. ∃z. (∀p. p ∈ treeSET z ⇒ R (FST p) (SND p)) ∧ treeMAP FST z = x ∧ treeMAP SND z = y) -/
def treeREL {α β : Type} (R : α → β → Prop) (x : tree α) (y : tree β) : Prop :=
  ∃ z : tree (α × β), (∀ p, p ∈ treeSET z → R p.1 p.2) ∧ treeMAP Prod.fst z = x ∧ treeMAP Prod.snd z = y
def Aux.tree_from {α : Type} : Unit ⊕ ((color) × (tree α) × α × (tree α)) → tree α
  | .inl () => .Empty 
  | .inr ((x0, x1, x2, x3)) => .Tree x0 x1 x2 x3
def Aux.tree_layerSET {α : Type} : Unit ⊕ ((color) × (tree α) × α × (tree α)) → set α
  | .inl () => EMPTY
  | .inr ((x0, x1, x2, x3)) => (UNION (UNION (treeSET x1) (INSERT x2 EMPTY)) (treeSET x3))
/- HOL4: ∀f af. treeMAP f (tree_CONS af) = tree_CONS (SUM_MAP I (I ## treeMAP f ## f ## treeMAP f) af) -/
/- HOL4: ∀af.
    treeSET (tree_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG
         (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
            (BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
             setSND)) ∘ setR) af ∪
    BIGUNION
      (IMAGE treeSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
                  (BIMG
                     (S ($UNION ∘ BIMG $= ∘ setFST)
                        (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘ setSND)) ∘ setR) af)) -/
structure Aux.treeLayer where
  pack : {α : Type} → Unit ⊕ ((color) × (tree α) × α × (tree α)) → tree α
  natural : ∀ {α β : Type} (f : α → β) (x : Unit ⊕ ((color) × (tree α) × α × (tree α))),
    treeMAP f (pack x) = pack ((Sum.map _root_.id (Prod.map _root_.id (Prod.map (treeMAP f) (Prod.map f (treeMAP f))))) x)
  support : ∀ {α : Type} (x : Unit ⊕ ((color) × (tree α) × α × (tree α))), treeSET (pack x) = Aux.tree_layerSET x
def Aux.tree_layer : Aux.treeLayer :=
  Classical.choice ⟨⟨Aux.tree_from, by
    intro α β f x
    rcases x with ⟨⟩ | ⟨x0, x1, x2, x3⟩ <;> simp [Aux.tree_from, treeMAP, Prod.map, Sum.map], by
    intro α x
    rcases x with ⟨⟩ | ⟨x0, x1, x2, x3⟩ <;> (funext y; simp [Aux.tree_from, treeSET, Aux.tree_layerSET, UNION, INSERT, EMPTY, or_comm, or_left_comm, or_assoc])⟩⟩
/- HOL4: ∀f af. treeMAP f (tree_CONS af) = tree_CONS (SUM_MAP I (I ## treeMAP f ## f ## treeMAP f) af) -/
def tree_CONS {α : Type} : Unit ⊕ ((color) × (tree α) × α × (tree α)) → tree α := Aux.tree_layer.pack

/- HOL4: tree_to_set Empty = ∅ ∧ ∀v0 t1 x t2. tree_to_set (Tree v0 t1 x t2) = {x} ∪ tree_to_set t1 ∪ tree_to_set t2 -/
def tree_to_set : tree α → set α
  | .Empty => EMPTY
  | .Tree v0 t1 x t2 => UNION (UNION (INSERT x EMPTY) (tree_to_set t1)) (tree_to_set t2)
/- HOL4: (∀lt. is_bst lt Empty ⇔ T) ∧
  ∀lt v0 t1 x t2.
    is_bst lt (Tree v0 t1 x t2) ⇔
    is_bst lt t1 ∧ is_bst lt t2 ∧ (∀y. y ∈ tree_to_set t1 ⇒ lt y x) ∧ ∀y. y ∈ tree_to_set t2 ⇒ lt x y -/
def is_bst (lt : α → α → Prop) : tree α → Prop
  | .Empty => True
  | .Tree v0 t1 x t2 => (is_bst lt t1) ∧ ((is_bst lt t2) ∧ ((∀ y, (y ∈ (tree_to_set t1)) → (lt y x)) ∧ (∀ y, (y ∈ (tree_to_set t2)) → (lt x y))))
/- HOL4: (not_red (Tree Red t1 x t2) ⇔ F) ∧ (not_red Empty ⇔ T) ∧ (not_red (Tree Black v1 v2 v3) ⇔ T) -/
def not_red : tree α → Prop
  | .Tree .Red t1 x t2 => False
  | .Empty => True
  | .Tree .Black v1 v2 v3 => True
/- HOL4: (red_black_invariant1 Empty ⇔ T) ∧
  (∀x t2 t1. red_black_invariant1 (Tree Black t1 x t2) ⇔ red_black_invariant1 t1 ∧ red_black_invariant1 t2) ∧
  ∀x t2 t1.
    red_black_invariant1 (Tree Red t1 x t2) ⇔
    red_black_invariant1 t1 ∧ red_black_invariant1 t2 ∧ not_red t1 ∧ not_red t2 -/
def red_black_invariant1 : tree α → Prop
  | .Empty => True
  | .Tree .Black t1 x t2 => (red_black_invariant1 t1) ∧ (red_black_invariant1 t2)
  | .Tree .Red t1 x t2 => (red_black_invariant1 t1) ∧ ((red_black_invariant1 t2) ∧ ((not_red t1) ∧ (not_red t2)))
/- HOL4: red_black_invariant2 Empty = SOME 0 ∧
  ∀c t1 x t2.
    red_black_invariant2 (Tree c t1 x t2) =
    case red_black_invariant2 t1 of
      NONE => NONE
    | SOME n =>
      case red_black_invariant2 t2 of
        NONE => NONE
      | SOME n' => if n = n' then if c = Black then SOME (n + 1) else SOME n else NONE -/
def red_black_invariant2 : tree α → Option Nat
  | .Empty => some 0
  | .Tree c t1 x t2 => match red_black_invariant2 t1 with | none => none | some n => (match red_black_invariant2 t2 with | none => none | some n' => (if n = n' then if c = Black then some (n + 1) else some n else none) ) 
/- HOL4: empty = Empty -/
def empty : tree α :=
  Empty
/- HOL4: (∀lt x. member lt x Empty ⇔ F) ∧
  ∀lt x v0 a y b. member lt x (Tree v0 a y b) ⇔ if lt x y then member lt x a else if lt y x then member lt x b else T -/
def member (lt : α → α → Prop) (x : α) : tree α → Prop
  | .Empty => False
  | .Tree v0 a y b => if lt x y then member lt x a else if lt y x then member lt x b else True
/- HOL4: (balance Black (Tree Red (Tree Red a x b) y c) z d =
    Tree Red (Tree Black a x b) y (Tree Black c z d)) ∧
  (balance Black (Tree Red a x (Tree Red b y c)) z d =
    Tree Red (Tree Black a x b) y (Tree Black c z d)) ∧
  (balance Black a x (Tree Red (Tree Red b y c) z d) =
    Tree Red (Tree Black a x b) y (Tree Black c z d)) ∧
  (balance Black a x (Tree Red b y (Tree Red c z d)) =
    Tree Red (Tree Black a x b) y (Tree Black c z d)) ∧
  (balance col a x b = Tree col a x b) -/
def balance : color → tree α → α → tree α → tree α
  | .Black, .Tree .Red (.Tree .Red a x b) y c, z, d => Tree Red (Tree Black a x b) y (Tree Black c z d)
  | .Black, .Tree .Red a x (.Tree .Red b y c), z, d => Tree Red (Tree Black a x b) y (Tree Black c z d)
  | .Black, a, x, .Tree .Red (.Tree .Red b y c) z d => Tree Red (Tree Black a x b) y (Tree Black c z d)
  | .Black, a, x, .Tree .Red b y (.Tree .Red c z d) => Tree Red (Tree Black a x b) y (Tree Black c z d)
  | col, a, x, b => Tree col a x b
/- HOL4: ∀a z d.
    balance_left_left a z d =
    case a of
      Empty => NONE
    | Tree v4 Empty y c => NONE
    | Tree Red (Tree Red a x b) y c => SOME (Tree Red (Tree Black a x b) y (Tree Black c z d))
    | Tree Black (Tree Red a x b) y c => NONE
    | Tree v4 (Tree Black a x b) y c => NONE -/
def balance_left_left (a : tree α) (z : α) (d : tree α) : Option (tree α) :=
  match a with | .Empty => none | .Tree v4 .Empty y c => none | .Tree .Red (.Tree .Red a x b) y c => some (Tree Red (Tree Black a x b) y (Tree Black c z d)) | .Tree .Black (.Tree .Red a x b) y c => none | .Tree v4 (.Tree .Black a x b) y c => none 
/- HOL4: ∀a z d.
    balance_left_right a z d =
    case a of
      Empty => NONE
    | Tree v4 a x Empty => NONE
    | Tree Red a x (Tree Red b y c) => SOME (Tree Red (Tree Black a x b) y (Tree Black c z d))
    | Tree Black a x (Tree Red b y c) => NONE
    | Tree v4 a x (Tree Black b y c) => NONE -/
def balance_left_right (a : tree α) (z : α) (d : tree α) : Option (tree α) :=
  match a with | .Empty => none | .Tree v4 a x .Empty => none | .Tree .Red a x (.Tree .Red b y c) => some (Tree Red (Tree Black a x b) y (Tree Black c z d)) | .Tree .Black a x (.Tree .Red b y c) => none | .Tree v4 a x (.Tree .Black b y c) => none 
/- HOL4: ∀a x b.
    balance_right_left a x b =
    case b of
      Empty => NONE
    | Tree v4 Empty z d => NONE
    | Tree Red (Tree Red b y c) z d => SOME (Tree Red (Tree Black a x b) y (Tree Black c z d))
    | Tree Black (Tree Red b y c) z d => NONE
    | Tree v4 (Tree Black b y c) z d => NONE -/
def balance_right_left (a : tree α) (x : α) (b : tree α) : Option (tree α) :=
  match b with | .Empty => none | .Tree v4 .Empty z d => none | .Tree .Red (.Tree .Red b y c) z d => some (Tree Red (Tree Black a x b) y (Tree Black c z d)) | .Tree .Black (.Tree .Red b y c) z d => none | .Tree v4 (.Tree .Black b y c) z d => none 
/- HOL4: ∀a x b.
    balance_right_right a x b =
    case b of
      Empty => NONE
    | Tree v4 b y Empty => NONE
    | Tree Red b y (Tree Red c z d) => SOME (Tree Red (Tree Black a x b) y (Tree Black c z d))
    | Tree Black b y (Tree Red c z d) => NONE
    | Tree v4 b y (Tree Black c z d) => NONE -/
def balance_right_right (a : tree α) (x : α) (b : tree α) : Option (tree α) :=
  match b with | .Empty => none | .Tree v4 b y .Empty => none | .Tree .Red b y (.Tree .Red c z d) => some (Tree Red (Tree Black a x b) y (Tree Black c z d)) | .Tree .Black b y (.Tree .Red c z d) => none | .Tree v4 b y (.Tree .Black c z d) => none 
/- HOL4: ∀c a x b.
    balance' c a x b =
    if c = Black then
      case balance_left_left a x b of
        NONE =>
          (case balance_left_right a x b of
             NONE =>
               (case balance_right_left a x b of
                  NONE => (case balance_right_right a x b of NONE => Tree c a x b | SOME t => t)
                | SOME t => t)
           | SOME t => t)
      | SOME t => t
    else Tree c a x b -/
def balance' (c : color) (a : tree α) (x : α) (b : tree α) : tree α :=
  if c = Black then match balance_left_left a x b with | none => (match balance_left_right a x b with | none => (match balance_right_left a x b with | none => (match balance_right_right a x b with | none => Tree c a x b | some t => t ) | some t => t ) | some t => t ) | some t => t  else Tree c a x b
/- HOL4: (∀lt x. ins lt x Empty = Tree Red Empty x Empty) ∧
  ∀lt x col a y b.
    ins lt x (Tree col a y b) =
    if lt x y then balance' col (ins lt x a) y b else if lt y x then balance' col a y (ins lt x b) else Tree col a y b -/
def ins (lt : α → α → Prop) (x : α) : tree α → tree α
  | .Empty => Tree Red Empty x Empty
  | .Tree col a y b => if lt x y then balance' col (ins lt x a) y b else if lt y x then balance' col a y (ins lt x b) else Tree col a y b
/- HOL4: ∀lt x s. insert lt x s = case ins lt x s of Empty => ARB | Tree v a y b => Tree Black a y b -/
def insert (lt : α → α → Prop) (x : α) (s : tree α) : tree α :=
  match ins lt x s with | .Empty => ARB | .Tree v a y b => Tree Black a y b 
/- HOL4: (rbinv1_root Empty ⇔ T) ∧ ∀c t1 x t2. rbinv1_root (Tree c t1 x t2) ⇔ red_black_invariant1 t1 ∧ red_black_invariant1 t2 -/
def rbinv1_root : tree α → Prop
  | .Empty => True
  | .Tree c t1 x t2 => (red_black_invariant1 t1) ∧ (red_black_invariant1 t2)
/- HOL4: ∀v5 v7 v6. insert_side v5 v7 v6 ⇔ ins v5 v7 v6 ≠ Empty -/
def insert_side (v5 : α → α → Prop) (v7 : α) (v6 : tree α) : Prop :=
  (ins v5 v7 v6) ≠ Empty

/- HOL4: REDBLACKSET_COLOR_v Black = Conv (SOME (TypeStamp «Black» 6 1)) [] ∧
  REDBLACKSET_COLOR_v Red = Conv (SOME (TypeStamp «Red» 6 0)) [] -/
def REDBLACKSET_COLOR_v : color → v
  | .Black => Conv (some (TypeStamp (mlit "Black") 6 1)) []
  | .Red => Conv (some (TypeStamp (mlit "Red") 6 0)) []
/- HOL4: (∀v. REDBLACKSET_COLOR_TYPE Red v ⇔ v = Conv (SOME (TypeStamp «Red» 6 0)) []) ∧
  ∀v. REDBLACKSET_COLOR_TYPE Black v ⇔ v = Conv (SOME (TypeStamp «Black» 6 1)) [] -/
def REDBLACKSET_COLOR_TYPE : color → v → Prop
  | .Red, v => v = (Conv (some (TypeStamp (mlit "Red") 6 0)) [])
  | .Black, v => v = (Conv (some (TypeStamp (mlit "Black") 6 1)) [])
/- HOL4: (∀t_'a_v. REDBLACKSET_TREE_v t_'a_v Empty = Conv (SOME (TypeStamp «Empty» 7 0)) []) ∧
  ∀t_'a_v c t a t0.
    REDBLACKSET_TREE_v t_'a_v (Tree c t a t0) =
    Conv (SOME (TypeStamp «Tree» 7 1))
      [REDBLACKSET_COLOR_v c; REDBLACKSET_TREE_v t_'a_v t; t_'a_v a; REDBLACKSET_TREE_v t_'a_v t0] -/
def REDBLACKSET_TREE_v (t_'a_v : α → v) : tree α → v
  | .Empty => Conv (some (TypeStamp (mlit "Empty") 7 0)) []
  | .Tree c t a t0 => Conv (some (TypeStamp (mlit "Tree") 7 1)) [REDBLACKSET_COLOR_v c, REDBLACKSET_TREE_v t_'a_v t, t_'a_v a, REDBLACKSET_TREE_v t_'a_v t0]
/- HOL4: (∀a v. REDBLACKSET_TREE_TYPE a Empty v ⇔ v = Conv (SOME (TypeStamp «Empty» 7 0)) []) ∧
  ∀a x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ x_1_x2_4_ v.
    REDBLACKSET_TREE_TYPE a (Tree x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ x_1_x2_4_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4.
      v = Conv (SOME (TypeStamp «Tree» 7 1)) [v1_1; v1_2; v1_3; v1_4] ∧ REDBLACKSET_COLOR_TYPE x_4_x2_1_ v1_1 ∧
      REDBLACKSET_TREE_TYPE a x_3_x2_2_ v1_2 ∧ a x_2_x2_3_ v1_3 ∧ REDBLACKSET_TREE_TYPE a x_1_x2_4_ v1_4 -/
def REDBLACKSET_TREE_TYPE (a : α → v → Prop) : tree α → v → Prop
  | .Empty, v => v = (Conv (some (TypeStamp (mlit "Empty") 7 0)) [])
  | .Tree x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ x_1_x2_4_, v => ∃ v1_1 v1_2 v1_3 v1_4, (v = (Conv (some (TypeStamp (mlit "Tree") 7 1)) [v1_1, v1_2, v1_3, v1_4])) ∧ ((REDBLACKSET_COLOR_TYPE x_4_x2_1_ v1_1) ∧ ((REDBLACKSET_TREE_TYPE a x_3_x2_2_ v1_2) ∧ ((a x_2_x2_3_ v1_3) ∧ (REDBLACKSET_TREE_TYPE a x_1_x2_4_ v1_4))))
/- HOL4: empty_v, specified by the saved theorem REDBLACKSET_TREE_TYPE a empty empty_v (which determines it) -/
def empty_v : v := REDBLACKSET_TREE_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: RedBlackSet_env =
  write_cons «Black» (0,TypeStamp «Black» 6 1) (write_cons «Red» (0,TypeStamp «Red» 6 0) ListProg_env_81) -/
def RedBlackSet_env : sem_env v :=
  write_cons (mlit "Black") (0, TypeStamp (mlit "Black") 6 1) (write_cons (mlit "Red") (0, TypeStamp (mlit "Red") 6 0) ListProg_env_81)
/- HOL4: RedBlackSet_env_0 =
  write_cons «Tree» (4,TypeStamp «Tree» 7 1) (write_cons «Empty» (0,TypeStamp «Empty» 7 0) RedBlackSet_env) -/
def RedBlackSet_env_0 : sem_env v :=
  write_cons (mlit "Tree") (4, TypeStamp (mlit "Tree") 7 1) (write_cons (mlit "Empty") (0, TypeStamp (mlit "Empty") 7 0) RedBlackSet_env)
/- HOL4: RedBlackSet_env_1 = write «empty» empty_v RedBlackSet_env_0 -/
def RedBlackSet_env_1 : sem_env v :=
  write (mlit "empty") empty_v RedBlackSet_env_0
/- HOL4: member_1_v =
  Recclosure (merge_env RedBlackSet_env_1 init_env)
    [(«member_1»,«v5»,
      Fun «v7»
        (Fun «v6»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «Empty»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                If (App Opapp [App Opapp [Var (Short «v5»); Var (Short «v7»)]; Var (Short «v2»)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «member_1»); Var (Short «v5»)]; Var (Short «v7»)];
                      Var (Short «v3»)])
                  (If (App Opapp [App Opapp [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v7»)])
                     (App Opapp
                        [App Opapp [App Opapp [Var (Short «member_1»); Var (Short «v5»)]; Var (Short «v7»)];
                         Var (Short «v1»)]) (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))])))]
    «member_1» -/
def member_1_v : v :=
  Recclosure (merge_env RedBlackSet_env_1 init_env) [((mlit "member_1"), (mlit "v5"), ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "member_1")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v7"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "member_1")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))]) (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])))])))] (mlit "member_1")
/- HOL4: RedBlackSet_env_2 = write «member_1» member_1_v RedBlackSet_env_1 -/
def RedBlackSet_env_2 : sem_env v :=
  write (mlit "member_1") member_1_v RedBlackSet_env_1
/- HOL4: balance_left_left_v =
  Closure (merge_env RedBlackSet_env_2 init_env) «v11»
    (Fun «v10»
       (Fun «v9»
          (Mat (Var (Short «v11»))
             [(Pcon (SOME (Short «Empty»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Tree»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
               Mat (Var (Short «v7»))
                 [(Pcon (SOME (Short «Empty»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                   Mat (Var (Short «v4»))
                     [(Pcon (SOME (Short «Red»)) [],
                       Mat (Var (Short «v8»))
                         [(Pcon (SOME (Short «Red»)) [],
                           Con (SOME (Short «Some»))
                             [Con (SOME (Short «Tree»))
                                [Con (SOME (Short «Red»)) [];
                                 Con (SOME (Short «Tree»))
                                   [Con (SOME (Short «Black»)) []; Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)];
                                 Var (Short «v6»);
                                 Con (SOME (Short «Tree»))
                                   [Con (SOME (Short «Black»)) []; Var (Short «v5»); Var (Short «v10»);
                                    Var (Short «v9»)]]]); (Pcon (SOME (Short «Black»)) [],Con (SOME (Short «None»)) [])]);
                      (Pcon (SOME (Short «Black»)) [],Con (SOME (Short «None»)) [])])])]))) -/
def balance_left_left_v : v :=
  Closure (merge_env RedBlackSet_env_2 init_env) (mlit "v11") (ast.Fun (mlit "v10") (ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Red"))) [], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Red"))) [], ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Red"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Black"))) [], ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v6")), ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Black"))) [], ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9"))]]]), (ast.Pcon (some (Short (mlit "Black"))) [], ast.Con (some (Short (mlit "None"))) [])]), (ast.Pcon (some (Short (mlit "Black"))) [], ast.Con (some (Short (mlit "None"))) [])])])])))
/- HOL4: RedBlackSet_env_3 = write «balance_left_left» balance_left_left_v RedBlackSet_env_2 -/
def RedBlackSet_env_3 : sem_env v :=
  write (mlit "balance_left_left") balance_left_left_v RedBlackSet_env_2
/- HOL4: balance_left_right_v =
  Closure (merge_env RedBlackSet_env_3 init_env) «v11»
    (Fun «v10»
       (Fun «v9»
          (Mat (Var (Short «v11»))
             [(Pcon (SOME (Short «Empty»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Tree»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
               Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «Empty»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                   Mat (Var (Short «v4»))
                     [(Pcon (SOME (Short «Red»)) [],
                       Mat (Var (Short «v8»))
                         [(Pcon (SOME (Short «Red»)) [],
                           Con (SOME (Short «Some»))
                             [Con (SOME (Short «Tree»))
                                [Con (SOME (Short «Red»)) [];
                                 Con (SOME (Short «Tree»))
                                   [Con (SOME (Short «Black»)) []; Var (Short «v7»); Var (Short «v6»); Var (Short «v3»)];
                                 Var (Short «v2»);
                                 Con (SOME (Short «Tree»))
                                   [Con (SOME (Short «Black»)) []; Var (Short «v1»); Var (Short «v10»);
                                    Var (Short «v9»)]]]); (Pcon (SOME (Short «Black»)) [],Con (SOME (Short «None»)) [])]);
                      (Pcon (SOME (Short «Black»)) [],Con (SOME (Short «None»)) [])])])]))) -/
def balance_left_right_v : v :=
  Closure (merge_env RedBlackSet_env_3 init_env) (mlit "v11") (ast.Fun (mlit "v10") (ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Red"))) [], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Red"))) [], ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Red"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Black"))) [], ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Black"))) [], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9"))]]]), (ast.Pcon (some (Short (mlit "Black"))) [], ast.Con (some (Short (mlit "None"))) [])]), (ast.Pcon (some (Short (mlit "Black"))) [], ast.Con (some (Short (mlit "None"))) [])])])])))
/- HOL4: RedBlackSet_env_4 = write «balance_left_right» balance_left_right_v RedBlackSet_env_3 -/
def RedBlackSet_env_4 : sem_env v :=
  write (mlit "balance_left_right") balance_left_right_v RedBlackSet_env_3
/- HOL4: balance_right_left_v =
  Closure (merge_env RedBlackSet_env_4 init_env) «v11»
    (Fun «v10»
       (Fun «v9»
          (Mat (Var (Short «v9»))
             [(Pcon (SOME (Short «Empty»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Tree»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
               Mat (Var (Short «v7»))
                 [(Pcon (SOME (Short «Empty»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                   Mat (Var (Short «v4»))
                     [(Pcon (SOME (Short «Red»)) [],
                       Mat (Var (Short «v8»))
                         [(Pcon (SOME (Short «Red»)) [],
                           Con (SOME (Short «Some»))
                             [Con (SOME (Short «Tree»))
                                [Con (SOME (Short «Red»)) [];
                                 Con (SOME (Short «Tree»))
                                   [Con (SOME (Short «Black»)) []; Var (Short «v11»); Var (Short «v10»);
                                    Var (Short «v3»)]; Var (Short «v2»);
                                 Con (SOME (Short «Tree»))
                                   [Con (SOME (Short «Black»)) []; Var (Short «v1»); Var (Short «v6»); Var (Short «v5»)]]]);
                          (Pcon (SOME (Short «Black»)) [],Con (SOME (Short «None»)) [])]);
                      (Pcon (SOME (Short «Black»)) [],Con (SOME (Short «None»)) [])])])]))) -/
def balance_right_left_v : v :=
  Closure (merge_env RedBlackSet_env_4 init_env) (mlit "v11") (ast.Fun (mlit "v10") (ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Red"))) [], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Red"))) [], ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Red"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Black"))) [], ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Black"))) [], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]]]), (ast.Pcon (some (Short (mlit "Black"))) [], ast.Con (some (Short (mlit "None"))) [])]), (ast.Pcon (some (Short (mlit "Black"))) [], ast.Con (some (Short (mlit "None"))) [])])])])))
/- HOL4: RedBlackSet_env_5 = write «balance_right_left» balance_right_left_v RedBlackSet_env_4 -/
def RedBlackSet_env_5 : sem_env v :=
  write (mlit "balance_right_left") balance_right_left_v RedBlackSet_env_4
/- HOL4: balance_right_right_v =
  Closure (merge_env RedBlackSet_env_5 init_env) «v11»
    (Fun «v10»
       (Fun «v9»
          (Mat (Var (Short «v9»))
             [(Pcon (SOME (Short «Empty»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Tree»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
               Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «Empty»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                   Mat (Var (Short «v4»))
                     [(Pcon (SOME (Short «Red»)) [],
                       Mat (Var (Short «v8»))
                         [(Pcon (SOME (Short «Red»)) [],
                           Con (SOME (Short «Some»))
                             [Con (SOME (Short «Tree»))
                                [Con (SOME (Short «Red»)) [];
                                 Con (SOME (Short «Tree»))
                                   [Con (SOME (Short «Black»)) []; Var (Short «v11»); Var (Short «v10»);
                                    Var (Short «v7»)]; Var (Short «v6»);
                                 Con (SOME (Short «Tree»))
                                   [Con (SOME (Short «Black»)) []; Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]]]);
                          (Pcon (SOME (Short «Black»)) [],Con (SOME (Short «None»)) [])]);
                      (Pcon (SOME (Short «Black»)) [],Con (SOME (Short «None»)) [])])])]))) -/
def balance_right_right_v : v :=
  Closure (merge_env RedBlackSet_env_5 init_env) (mlit "v11") (ast.Fun (mlit "v10") (ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Red"))) [], ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Red"))) [], ast.Con (some (Short (mlit "Some"))) [ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Red"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Black"))) [], ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6")), ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Black"))) [], ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]), (ast.Pcon (some (Short (mlit "Black"))) [], ast.Con (some (Short (mlit "None"))) [])]), (ast.Pcon (some (Short (mlit "Black"))) [], ast.Con (some (Short (mlit "None"))) [])])])])))
/- HOL4: RedBlackSet_env_6 = write «balance_right_right» balance_right_right_v RedBlackSet_env_5 -/
def RedBlackSet_env_6 : sem_env v :=
  write (mlit "balance_right_right") balance_right_right_v RedBlackSet_env_5
/- HOL4: balance'_v =
  Closure (merge_env RedBlackSet_env_6 init_env) «v7»
    (Fun «v5»
       (Fun «v8»
          (Fun «v6»
             (If (App Equality [Var (Short «v7»); Con (SOME (Short «Black»)) []])
                (Mat
                   (App Opapp
                      [App Opapp [App Opapp [Var (Short «balance_left_left»); Var (Short «v5»)]; Var (Short «v8»)];
                       Var (Short «v6»)])
                   [(Pcon (SOME (Short «None»)) [],
                     Mat
                       (App Opapp
                          [App Opapp [App Opapp [Var (Short «balance_left_right»); Var (Short «v5»)]; Var (Short «v8»)];
                           Var (Short «v6»)])
                       [(Pcon (SOME (Short «None»)) [],
                         Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «balance_right_left»); Var (Short «v5»)]; Var (Short «v8»)];
                               Var (Short «v6»)])
                           [(Pcon (SOME (Short «None»)) [],
                             Mat
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «balance_right_right»); Var (Short «v5»)]; Var (Short «v8»)];
                                   Var (Short «v6»)])
                               [(Pcon (SOME (Short «None»)) [],
                                 Con (SOME (Short «Tree»))
                                   [Var (Short «v7»); Var (Short «v5»); Var (Short «v8»); Var (Short «v6»)]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v2»],Var (Short «v2»))]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v3»],Var (Short «v3»))]);
                    (Pcon (SOME (Short «Some»)) [Pvar «v4»],Var (Short «v4»))])
                (Con (SOME (Short «Tree»)) [Var (Short «v7»); Var (Short «v5»); Var (Short «v8»); Var (Short «v6»)]))))) -/
def balance'_v : v :=
  Closure (merge_env RedBlackSet_env_6 init_env) (mlit "v7") (ast.Fun (mlit "v5") (ast.Fun (mlit "v8") (ast.Fun (mlit "v6") (ast.If (ast.App ast.Equality [ast.Var (Short (mlit "v7")), ast.Con (some (Short (mlit "Black"))) []]) (ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "balance_left_left")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v6"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "balance_left_right")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v6"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "balance_right_left")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v6"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "balance_right_right")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v6"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v6"))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1")))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v2")], ast.Var (Short (mlit "v2")))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v3")], ast.Var (Short (mlit "v3")))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v4")], ast.Var (Short (mlit "v4")))]) (ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v6"))])))))
/- HOL4: RedBlackSet_env_7 = write «balance'» balance'_v RedBlackSet_env_6 -/
def RedBlackSet_env_7 : sem_env v :=
  write (mlit "balance'") balance'_v RedBlackSet_env_6
/- HOL4: ins_v =
  Recclosure (merge_env RedBlackSet_env_7 init_env)
    [(«ins»,«v5»,
      Fun «v7»
        (Fun «v6»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «Empty»)) [],
                Con (SOME (Short «Tree»))
                  [Con (SOME (Short «Red»)) []; Con (SOME (Short «Empty»)) []; Var (Short «v7»);
                   Con (SOME (Short «Empty»)) []]);
               (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                If (App Opapp [App Opapp [Var (Short «v5»); Var (Short «v7»)]; Var (Short «v2»)])
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «balance'»); Var (Short «v4»)];
                            App Opapp
                              [App Opapp [App Opapp [Var (Short «ins»); Var (Short «v5»)]; Var (Short «v7»)];
                               Var (Short «v3»)]]; Var (Short «v2»)]; Var (Short «v1»)])
                  (If (App Opapp [App Opapp [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v7»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «balance'»); Var (Short «v4»)]; Var (Short «v3»)];
                            Var (Short «v2»)];
                         App Opapp
                           [App Opapp [App Opapp [Var (Short «ins»); Var (Short «v5»)]; Var (Short «v7»)];
                            Var (Short «v1»)]])
                     (Con (SOME (Short «Tree»)) [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])))])))]
    «ins» -/
def ins_v : v :=
  Recclosure (merge_env RedBlackSet_env_7 init_env) [((mlit "ins"), (mlit "v5"), ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Red"))) [], ast.Con (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v7")), ast.Con (some (Short (mlit "Empty"))) []]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "balance'")), ast.Var (Short (mlit "v4"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "ins")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v3"))]], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]) (ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v7"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "balance'")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "ins")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v1"))]]) (ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])))] (mlit "ins")
/- HOL4: RedBlackSet_env_8 = write «ins» ins_v RedBlackSet_env_7 -/
def RedBlackSet_env_8 : sem_env v :=
  write (mlit "ins") ins_v RedBlackSet_env_7
/- HOL4: insert_v =
  Closure (merge_env RedBlackSet_env_8 init_env) «v5»
    (Fun «v7»
       (Fun «v6»
          (Mat
             (App Opapp
                [App Opapp [App Opapp [Var (Short «ins»); Var (Short «v5»)]; Var (Short «v7»)]; Var (Short «v6»)])
             [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
              (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
               Con (SOME (Short «Tree»))
                 [Con (SOME (Short «Black»)) []; Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])]))) -/
def insert_v : v :=
  Closure (merge_env RedBlackSet_env_8 init_env) (mlit "v5") (ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "ins")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))]) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Black"))) [], ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])])))
/- HOL4: RedBlackSet_env_9 = write «insert» insert_v RedBlackSet_env_8 -/
def RedBlackSet_env_9 : sem_env v :=
  write (mlit "insert") insert_v RedBlackSet_env_8
/- HOL4: ∀ffi po.
    RedBlackSet_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def RedBlackSet_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    RedBlackSet_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def RedBlackSet_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 8, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    RedBlackSet_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def RedBlackSet_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 8, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_insert_code : ast.exp
  temp_empty_code : ast.exp
  temp_balance_right_right_code : ast.exp
  temp_balance_right_left_code : ast.exp
  temp_balance_left_right_code : ast.exp
  temp_balance_left_left_code : ast.exp
  temp_balance'_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: RedBlackSet$@temp____insert_code____ : exp -/
def temp_insert_code : ast.exp := temporaryCode.temp_insert_code
/- HOL4: RedBlackSet$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: RedBlackSet$@temp____balance_right_right_code____ : exp -/
def temp_balance_right_right_code : ast.exp := temporaryCode.temp_balance_right_right_code
/- HOL4: RedBlackSet$@temp____balance_right_left_code____ : exp -/
def temp_balance_right_left_code : ast.exp := temporaryCode.temp_balance_right_left_code
/- HOL4: RedBlackSet$@temp____balance_left_right_code____ : exp -/
def temp_balance_left_right_code : ast.exp := temporaryCode.temp_balance_left_right_code
/- HOL4: RedBlackSet$@temp____balance_left_left_code____ : exp -/
def temp_balance_left_left_code : ast.exp := temporaryCode.temp_balance_left_left_code
/- HOL4: RedBlackSet$@temp____balance'_code____ : exp -/
def temp_balance'_code : ast.exp := temporaryCode.temp_balance'_code

/- HOL4: REDBLACKSET_TREE_TYPE a empty empty_v -/
end RedBlackSet

namespace Aux.M7PartC
open RedBlackSet HOL mlstring ast «namespace» semanticPrimitives
open ml_translator hiding Eq And
variable {α : Type} {a : α → v → Prop} {env : sem_env v}

theorem rbNode {c : color} {l r : tree α} {x : α} {e f g i : exp}
    (h : getName env.c (mlit "Tree") = some (4,TypeStamp (mlit "Tree") 7 1))
    (hc : Eval env e (REDBLACKSET_COLOR_TYPE c))
    (hl : Eval env f (REDBLACKSET_TREE_TYPE a l)) (hx : Eval env g (a x))
    (hr : Eval env i (REDBLACKSET_TREE_TYPE a r)) :
    Eval env (Con (some (Short (mlit "Tree"))) [e,f,g,i]) (REDBLACKSET_TREE_TYPE a (Tree c l x r)) := by
  refine Eval_Con env _ (Short (mlit "Tree"))
    [(REDBLACKSET_COLOR_TYPE c,e),(REDBLACKSET_TREE_TYPE a l,f),(a x,g),(REDBLACKSET_TREE_TYPE a r,i)]
    _ ⟨(lookup _ _).trans h, ⟨hc,hl,hx,hr,trivial⟩,?_⟩
  rintro (_ | ⟨u, _ | ⟨t, _ | ⟨w, _ | ⟨z, _ | _⟩⟩⟩⟩) hu <;> simp [LIST_REL] at hu
  exact ⟨u,t,w,z,rfl,hu⟩

theorem rbRed (h : getName env.c (mlit "Red") = some (0,TypeStamp (mlit "Red") 6 0)) :
    Eval env (Con (some (Short (mlit "Red"))) []) (REDBLACKSET_COLOR_TYPE Red) :=
  conZero h rfl

theorem rbBlack (h : getName env.c (mlit "Black") = some (0,TypeStamp (mlit "Black") 6 1)) :
    Eval env (Con (some (Short (mlit "Black"))) []) (REDBLACKSET_COLOR_TYPE Black) :=
  conZero h rfl

theorem rbEmpty (a : α → v → Prop) (h : getName env.c (mlit "Empty") = some (0,TypeStamp (mlit "Empty") 7 0)) :
    Eval env (Con (some (Short (mlit "Empty"))) []) (REDBLACKSET_TREE_TYPE a Empty) :=
  conZero h rfl

theorem rbNone (a : α → v → Prop) (h : getName env.c (mlit "None") = some (0,TypeStamp (mlit "None") 2 0)) :
    Eval env (Con (some (Short (mlit "None"))) []) (std_prelude.OPTION_TYPE a none) :=
  conZero h rfl

theorem rbSome {x : α} {e : exp}
    (h : getName env.c (mlit "Some") = some (1, TypeStamp (mlit "Some") 2 1))
    (hx : Eval env e (a x)) :
    Eval env (Con (some (Short (mlit "Some"))) [e]) (std_prelude.OPTION_TYPE a (some x)) := by
  refine Eval_Con env _ (Short (mlit "Some")) [(a x,e)] _ ⟨(lookup _ _).trans h, ⟨hx,trivial⟩,?_⟩
  rintro (_ | ⟨u, _ | _⟩) hu <;> simp [LIST_REL] at hu
  exact ⟨u,rfl,hu⟩

end Aux.M7PartC

namespace RedBlackSet
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

theorem empty_v_thm (a : α → v → Prop) : REDBLACKSET_TREE_TYPE a empty empty_v := by
  simp [REDBLACKSET_TREE_TYPE, empty, empty_v, REDBLACKSET_TREE_v]

/- HOL4: ((a ⟶ a ⟶ BOOL) ⟶ a ⟶ REDBLACKSET_TREE_TYPE a ⟶ BOOL) member member_1_v -/
theorem member_1_v_thm (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow (REDBLACKSET_TREE_TYPE a) BOOL)) member member_1_v := by
  by_cases h : Nonempty α
  · letI := h
    apply arrow3
    intro lt x t
    induction t with
    | Empty =>
      apply recur
      intro cmp hc
      apply funStep
      intro u hx
      apply funStep
      intro w ht
      rw [REDBLACKSET_TREE_TYPE] at ht
      subst w
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact Eval_Val_BOOL_F _
    | Tree c l y r il ir =>
      apply recur
      intro cmp hc
      apply funStep
      intro u hx
      apply funStep
      intro w ht
      obtain ⟨s,v₁,v₂,v₃,rfl,hs,hl,hy,hr⟩ := ht
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [member]
      refine branch (applyArg (call (hc x) rfl (variableEval hx rfl)) (variableEval hy rfl)) ?_ ?_
      · intro _
        exact appStep (appStep (call il
          rfl (variableEval hc rfl)) (variableEval hx rfl)) (variableEval hl rfl)
      · intro _
        refine branch (applyArg (call (hc y) rfl (variableEval hy rfl)) (variableEval hx rfl)) ?_ ?_
        · intro _
          exact appStep (appStep (call ir
            rfl (variableEval hc rfl)) (variableEval hx rfl)) (variableEval hr rfl)
        · intro _; exact Eval_Val_BOOL_T _
  · intro lt
    apply recur
    intro cmp hc
    apply Eval_Fun
    intro u x
    exact (h ⟨x⟩).elim

/- HOL4: (REDBLACKSET_TREE_TYPE a ⟶ a ⟶ REDBLACKSET_TREE_TYPE a ⟶ OPTION_TYPE (REDBLACKSET_TREE_TYPE a)) balance_left_left
  balance_left_left_v -/
theorem balance_left_left_v_thm (a : α → v → Prop) :
    Arrow (REDBLACKSET_TREE_TYPE a) (Arrow a (Arrow (REDBLACKSET_TREE_TYPE a) (std_prelude.OPTION_TYPE (REDBLACKSET_TREE_TYPE a))))
      balance_left_left balance_left_left_v := by
  apply closure
  intro l u hu
  apply Eval_Fun
  intro v₁₀ x hx
  apply Eval_Fun
  intro t r ht
  cases l with
  | Empty =>
    rw [REDBLACKSET_TREE_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact rbNone _ rfl
  | Tree c d y b =>
    obtain ⟨v₈,v₇,v₆,v₅,rfl,h8,h7,h6,h5⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    cases d with
    | Empty =>
      rw [REDBLACKSET_TREE_TYPE] at h7
      subst v₇
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact rbNone _ rfl
    | Tree k s f g =>
      obtain ⟨v₄,v₃,v₂,v₁,rfl,h4,h3,h2,h1⟩ := h7
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      cases k <;> rw [REDBLACKSET_COLOR_TYPE] at h4 <;> subst v₄
      · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        cases c <;> rw [REDBLACKSET_COLOR_TYPE] at h8 <;> subst v₈
        · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact rbSome rfl (rbNode rfl (rbRed rfl)
            (rbNode rfl (rbBlack rfl) (variableEval h3 rfl) (variableEval h2 rfl) (variableEval h1 rfl))
            (variableEval h6 rfl)
            (rbNode rfl (rbBlack rfl) (variableEval h5 rfl) (variableEval hx rfl) (variableEval ht rfl)))
        · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact rbNone _ rfl
      · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        exact rbNone _ rfl

/- HOL4: (REDBLACKSET_TREE_TYPE a ⟶ a ⟶ REDBLACKSET_TREE_TYPE a ⟶ OPTION_TYPE (REDBLACKSET_TREE_TYPE a)) balance_left_right
  balance_left_right_v -/
theorem balance_left_right_v_thm (a : α → v → Prop) :
    Arrow (REDBLACKSET_TREE_TYPE a) (Arrow a (Arrow (REDBLACKSET_TREE_TYPE a) (std_prelude.OPTION_TYPE (REDBLACKSET_TREE_TYPE a))))
      balance_left_right balance_left_right_v := by
  apply closure
  intro l u hu
  apply Eval_Fun
  intro v₁₀ x hx
  apply Eval_Fun
  intro t r ht
  cases l with
  | Empty =>
    rw [REDBLACKSET_TREE_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact rbNone _ rfl
  | Tree c d y b =>
    obtain ⟨v₈,v₇,v₆,v₅,rfl,h8,h7,h6,h5⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    cases b with
    | Empty =>
      rw [REDBLACKSET_TREE_TYPE] at h5
      subst v₅
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact rbNone _ rfl
    | Tree k s f g =>
      obtain ⟨v₄,v₃,v₂,v₁,rfl,h4,h3,h2,h1⟩ := h5
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      cases k <;> rw [REDBLACKSET_COLOR_TYPE] at h4 <;> subst v₄
      · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        cases c <;> rw [REDBLACKSET_COLOR_TYPE] at h8 <;> subst v₈
        · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact rbSome rfl (rbNode rfl (rbRed rfl)
            (rbNode rfl (rbBlack rfl) (variableEval h7 rfl) (variableEval h6 rfl) (variableEval h3 rfl))
            (variableEval h2 rfl)
            (rbNode rfl (rbBlack rfl) (variableEval h1 rfl) (variableEval hx rfl) (variableEval ht rfl)))
        · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact rbNone _ rfl
      · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        exact rbNone _ rfl

/- HOL4: (REDBLACKSET_TREE_TYPE a ⟶ a ⟶ REDBLACKSET_TREE_TYPE a ⟶ OPTION_TYPE (REDBLACKSET_TREE_TYPE a)) balance_right_left
  balance_right_left_v -/
theorem balance_right_left_v_thm (a : α → v → Prop) :
    Arrow (REDBLACKSET_TREE_TYPE a) (Arrow a (Arrow (REDBLACKSET_TREE_TYPE a) (std_prelude.OPTION_TYPE (REDBLACKSET_TREE_TYPE a))))
      balance_right_left balance_right_left_v := by
  apply closure
  intro l u hu
  apply Eval_Fun
  intro v₁₀ x hx
  apply Eval_Fun
  intro t r ht
  cases r with
  | Empty =>
    rw [REDBLACKSET_TREE_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact rbNone _ rfl
  | Tree c d y b =>
    obtain ⟨v₈,v₇,v₆,v₅,rfl,h8,h7,h6,h5⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    cases d with
    | Empty =>
      rw [REDBLACKSET_TREE_TYPE] at h7
      subst v₇
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact rbNone _ rfl
    | Tree k s f g =>
      obtain ⟨v₄,v₃,v₂,v₁,rfl,h4,h3,h2,h1⟩ := h7
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      cases k <;> rw [REDBLACKSET_COLOR_TYPE] at h4 <;> subst v₄
      · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        cases c <;> rw [REDBLACKSET_COLOR_TYPE] at h8 <;> subst v₈
        · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact rbSome rfl (rbNode rfl (rbRed rfl)
            (rbNode rfl (rbBlack rfl) (variableEval hu rfl) (variableEval hx rfl) (variableEval h3 rfl))
            (variableEval h2 rfl)
            (rbNode rfl (rbBlack rfl) (variableEval h1 rfl) (variableEval h6 rfl) (variableEval h5 rfl)))
        · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact rbNone _ rfl
      · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        exact rbNone _ rfl

/- HOL4: (REDBLACKSET_TREE_TYPE a ⟶ a ⟶ REDBLACKSET_TREE_TYPE a ⟶ OPTION_TYPE (REDBLACKSET_TREE_TYPE a)) balance_right_right
  balance_right_right_v -/
theorem balance_right_right_v_thm (a : α → v → Prop) :
    Arrow (REDBLACKSET_TREE_TYPE a) (Arrow a (Arrow (REDBLACKSET_TREE_TYPE a) (std_prelude.OPTION_TYPE (REDBLACKSET_TREE_TYPE a))))
      balance_right_right balance_right_right_v := by
  apply closure
  intro l u hu
  apply Eval_Fun
  intro v₁₀ x hx
  apply Eval_Fun
  intro t r ht
  cases r with
  | Empty =>
    rw [REDBLACKSET_TREE_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact rbNone _ rfl
  | Tree c d y b =>
    obtain ⟨v₈,v₇,v₆,v₅,rfl,h8,h7,h6,h5⟩ := ht
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    cases b with
    | Empty =>
      rw [REDBLACKSET_TREE_TYPE] at h5
      subst v₅
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact rbNone _ rfl
    | Tree k s f g =>
      obtain ⟨v₄,v₃,v₂,v₁,rfl,h4,h3,h2,h1⟩ := h5
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      cases k <;> rw [REDBLACKSET_COLOR_TYPE] at h4 <;> subst v₄
      · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        cases c <;> rw [REDBLACKSET_COLOR_TYPE] at h8 <;> subst v₈
        · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact rbSome rfl (rbNode rfl (rbRed rfl)
            (rbNode rfl (rbBlack rfl) (variableEval hu rfl) (variableEval hx rfl) (variableEval h7 rfl))
            (variableEval h6 rfl)
            (rbNode rfl (rbBlack rfl) (variableEval h3 rfl) (variableEval h2 rfl) (variableEval h1 rfl)))
        · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
          exact rbNone _ rfl
      · refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
        exact rbNone _ rfl

/- HOL4: (REDBLACKSET_COLOR_TYPE ⟶ REDBLACKSET_TREE_TYPE a ⟶ a ⟶ REDBLACKSET_TREE_TYPE a ⟶ REDBLACKSET_TREE_TYPE a) balance'
  balance'_v -/
theorem balance'_v_thm (a : α → v → Prop) :
    Arrow REDBLACKSET_COLOR_TYPE (Arrow (REDBLACKSET_TREE_TYPE a) (Arrow a
      (Arrow (REDBLACKSET_TREE_TYPE a) (REDBLACKSET_TREE_TYPE a)))) balance' balance'_v := by
  have eqc : EqualityType REDBLACKSET_COLOR_TYPE := by
    refine ⟨?_,?_,?_⟩
    · intro c w hw
      cases c <;> simp [REDBLACKSET_COLOR_TYPE] at hw <;> subst w <;> simp [no_closures]
    all_goals
      rintro c u d w ⟨hu,hw⟩
      cases c <;> cases d <;> simp [REDBLACKSET_COLOR_TYPE] at hu hw <;> subst u w <;>
        simp [types_match, ctor_same_type, same_type, types_match_list]
  apply closure
  intro c s hc
  apply Eval_Fun
  intro u l hl
  apply Eval_Fun
  intro t x hx
  apply Eval_Fun
  intro w r hr
  rw [balance']
  refine branch (Eval_Equality _ _ _ _ c Black ⟨variableEval hc rfl,rbBlack rfl⟩ eqc) ?_ ?_
  case refine_2 =>
    intro _
    exact rbNode rfl (variableEval hc rfl) (variableEval hl rfl)
      (variableEval hx rfl) (variableEval hr rfl)
  intro _
  apply Aux.M5PartA.matEval (applyArg (applyArg (call (balance_left_left_v_thm a l) rfl
    (variableEval hl rfl)) (variableEval hx rfl)) (variableEval hr rfl))
  intro p0 hp0 st0
  generalize balance_left_left l x r = o at hp0 ⊢
  cases o
  case some =>
    obtain ⟨val',rfl,hval⟩ := hp0
    exact ⟨ready_sound _ _ _ rfl, _, _, variableEval hval rfl, fun _ => selected _ _ _ rfl⟩
  rw [std_prelude.OPTION_TYPE] at hp0
  subst p0
  refine ⟨ready_sound _ _ _ rfl, _, _, ?_, fun _ => selected _ _ _ rfl⟩
  apply Aux.M5PartA.matEval (applyArg (applyArg (call (balance_left_right_v_thm a l) rfl
    (variableEval hl rfl)) (variableEval hx rfl)) (variableEval hr rfl))
  intro p1 hp1 st1
  generalize balance_left_right l x r = o at hp1 ⊢
  cases o
  case some =>
    obtain ⟨val',rfl,hval⟩ := hp1
    exact ⟨ready_sound _ _ _ rfl, _, _, variableEval hval rfl, fun _ => selected _ _ _ rfl⟩
  rw [std_prelude.OPTION_TYPE] at hp1
  subst p1
  refine ⟨ready_sound _ _ _ rfl, _, _, ?_, fun _ => selected _ _ _ rfl⟩
  apply Aux.M5PartA.matEval (applyArg (applyArg (call (balance_right_left_v_thm a l) rfl
    (variableEval hl rfl)) (variableEval hx rfl)) (variableEval hr rfl))
  intro p2 hp2 st2
  generalize balance_right_left l x r = o at hp2 ⊢
  cases o
  case some =>
    obtain ⟨val',rfl,hval⟩ := hp2
    exact ⟨ready_sound _ _ _ rfl, _, _, variableEval hval rfl, fun _ => selected _ _ _ rfl⟩
  rw [std_prelude.OPTION_TYPE] at hp2
  subst p2
  refine ⟨ready_sound _ _ _ rfl, _, _, ?_, fun _ => selected _ _ _ rfl⟩
  apply Aux.M5PartA.matEval (applyArg (applyArg (call (balance_right_right_v_thm a l) rfl
    (variableEval hl rfl)) (variableEval hx rfl)) (variableEval hr rfl))
  intro p3 hp3 st3
  generalize balance_right_right l x r = o at hp3 ⊢
  cases o
  case some =>
    obtain ⟨val',rfl,hval⟩ := hp3
    exact ⟨ready_sound _ _ _ rfl, _, _, variableEval hval rfl, fun _ => selected _ _ _ rfl⟩
  rw [std_prelude.OPTION_TYPE] at hp3
  subst p3
  refine ⟨ready_sound _ _ _ rfl, _, _, ?_, fun _ => selected _ _ _ rfl⟩
  exact rbNode rfl (variableEval hc rfl) (variableEval hl rfl)
    (variableEval hx rfl) (variableEval hr rfl)

/- HOL4: ((a ⟶ a ⟶ BOOL) ⟶ a ⟶ REDBLACKSET_TREE_TYPE a ⟶ REDBLACKSET_TREE_TYPE a) ins ins_v -/
theorem ins_v_thm (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow (REDBLACKSET_TREE_TYPE a) (REDBLACKSET_TREE_TYPE a)))
      ins ins_v := by
  by_cases h : Nonempty α
  · letI := h
    apply arrow3
    intro lt x t
    induction t with
    | Empty =>
      apply recur
      intro cmp hc
      apply funStep
      intro u hx
      apply funStep
      intro w ht
      rw [REDBLACKSET_TREE_TYPE] at ht
      subst w
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact rbNode rfl (rbRed rfl) (rbEmpty a rfl) (variableEval hx rfl) (rbEmpty a rfl)
    | Tree c l y r il ir =>
      apply recur
      intro cmp hc
      apply funStep
      intro u hx
      apply funStep
      intro w ht
      obtain ⟨s,v₁,v₂,v₃,rfl,hs,hl,hy,hr⟩ := ht
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [ins]
      refine branch (applyArg (call (hc x) rfl (variableEval hx rfl)) (variableEval hy rfl)) ?_ ?_
      · intro _
        exact applyArg (applyArg (applyArg (call (balance'_v_thm a c) rfl (variableEval hs rfl))
          (appStep (appStep (call il rfl (variableEval hc rfl)) (variableEval hx rfl))
            (variableEval hl rfl))) (variableEval hy rfl)) (variableEval hr rfl)
      · intro _
        refine branch (applyArg (call (hc y) rfl (variableEval hy rfl)) (variableEval hx rfl)) ?_ ?_
        · intro _
          exact applyArg (applyArg (applyArg (call (balance'_v_thm a c) rfl (variableEval hs rfl))
            (variableEval hl rfl)) (variableEval hy rfl))
            (appStep (appStep (call ir rfl (variableEval hc rfl)) (variableEval hx rfl)) (variableEval hr rfl))
        · intro _
          exact rbNode rfl (variableEval hs rfl) (variableEval hl rfl)
            (variableEval hy rfl) (variableEval hr rfl)
  · intro lt
    apply recur
    intro cmp hc
    apply Eval_Fun
    intro u x
    exact (h ⟨x⟩).elim

/- HOL4: hypotheses: PRECONDITION (insert_side v5 v7 v6)
   conclusion: (Eq (a ⟶ a ⟶ BOOL) v5 ⟶ Eq a v7 ⟶ Eq (REDBLACKSET_TREE_TYPE a) v6 ⟶ REDBLACKSET_TREE_TYPE a) insert insert_v -/
theorem insert_v_thm (a : α → v → Prop) (v5 : α → α → Prop) (v7 : α) (v6 : tree α) :
    PRECONDITION (insert_side v5 v7 v6) →
    Arrow (ml_translator.Eq (Arrow a (Arrow a BOOL)) v5) (Arrow (ml_translator.Eq a v7)
      (Arrow (ml_translator.Eq (REDBLACKSET_TREE_TYPE a) v6) (REDBLACKSET_TREE_TYPE a)))
      insert insert_v := by
  intro side
  apply closure
  rintro lt cmp ⟨rfl,hc⟩
  apply Eval_Fun
  rintro u x ⟨rfl,hx⟩
  apply Eval_Fun
  rintro t tr ⟨rfl,ht⟩
  apply Aux.M5PartA.matEval (applyArg (applyArg (call (ins_v_thm a v5) rfl
    (variableEval hc rfl)) (variableEval hx rfl)) (variableEval ht rfl))
  intro w hw st
  unfold insert
  unfold PRECONDITION insert_side at side
  generalize ins v5 v7 v6 = q at hw side ⊢
  cases q with
  | Empty => contradiction
  | Tree c l y r =>
    obtain ⟨s,v₁,v₂,v₃,rfl,hs,hl,hy,hr⟩ := hw
    refine ⟨ready_sound _ _ _ rfl, _, _, ?_, fun _ => selected _ _ _ rfl⟩
    exact rbNode rfl (rbBlack rfl) (variableEval hl rfl) (variableEval hy rfl) (variableEval hr rfl)

/- HOL4: !c a x b. balance' c a x b = balance c a x b -/
theorem balance'_correct : ∀ (c : color) (a : tree α) (x : α) (b : tree α),
    balance' c a x b = balance c a x b := by
  intro c a x b
  cases c with
  | Red => rfl
  | Black =>
    rcases a with _ | ⟨(_ | _), (_ | ⟨(_ | _), _, _, _⟩), _, (_ | ⟨(_ | _), _, _, _⟩)⟩ <;> try rfl
    all_goals
      rcases b with _ | ⟨(_ | _), (_ | ⟨(_ | _), _, _, _⟩), _, (_ | ⟨(_ | _), _, _, _⟩)⟩ <;> rfl

/- HOL4: !c t1 x t2. ∃c' t1' x' t2'. (balance' c t1 x t2 = Tree c' t1' x' t2') -/
theorem balance'_tree : ∀ (c : color) (t1 : tree α) (x : α) (t2 : tree α),
    ∃ c' t1' x' t2', balance' c t1 x t2 = tree.Tree c' t1' x' t2' := by
  intro c a x b
  rw [balance'_correct, balance.eq_def]
  split <;> exact ⟨_, _, _, _, rfl⟩

/- HOL4: !c t1 x t2. tree_to_set (balance' c t1 x t2) = tree_to_set (Tree c t1 x t2) -/
theorem balance'_set : ∀ (c : color) (t1 : tree α) (x : α) (t2 : tree α),
    tree_to_set (balance' c t1 x t2) = tree_to_set (tree.Tree c t1 x t2) := by
  intro c a x b
  rw [balance'_correct, balance.eq_def]
  split <;> funext z <;> simp [tree_to_set, UNION, INSERT, EMPTY] <;> grind

/- HOL4: !c t1 x t2.
  transitive lt ∧ is_bst lt (Tree c t1 x t2)
  ⇒
  is_bst lt (balance' c t1 x t2) -/
theorem balance'_bst (lt : α → α → Prop) : ∀ (c : color) (t1 : tree α) (x : α) (t2 : tree α),
    transitive lt ∧ is_bst lt (tree.Tree c t1 x t2) → is_bst lt (balance' c t1 x t2) := by
  rintro c a x b ⟨tr, h⟩
  rw [balance'_correct, balance.eq_def]
  split <;> simp [is_bst, tree_to_set, Membership.mem, UNION, INSERT, EMPTY] at * <;>
    grind (ematch := 3) [transitive]

/- HOL4: !lt x t. ?c t1 y t2. (ins lt x t = Tree c t1 y t2) -/
theorem ins_tree : ∀ (lt : α → α → Prop) (x : α) (t : tree α),
    ∃ c t1 y t2, ins lt x t = tree.Tree c t1 y t2 := by
  intro R x t
  cases t with
  | Empty => exact ⟨_, _, _, _, rfl⟩
  | Tree =>
    rw [ins]
    split
    · apply balance'_tree
    split
    · apply balance'_tree
    exact ⟨_, _, _, _, rfl⟩

/- HOL4: ∀lt x t.
  StrongLinearOrder lt
  ⇒
  (tree_to_set (ins lt x t) = {x} ∪ tree_to_set t) -/
theorem ins_set : ∀ (lt : α → α → Prop) (x : α) (t : tree α),
    StrongLinearOrder lt → tree_to_set (ins lt x t) = UNION (INSERT x EMPTY) (tree_to_set t) := by
  intro R x t ord
  induction t with
  | Empty => funext z; simp [ins, tree_to_set, UNION, EMPTY]
  | Tree c a y b ia ib =>
    rw [ins]
    have := ord.2 x y
    (repeat' split) <;> simp only [balance'_set, tree_to_set, ia, ib] <;>
      funext z <;> simp [UNION, INSERT, EMPTY] <;> grind

/- HOL4: !lt x t. StrongLinearOrder lt ∧ is_bst lt t ⇒ is_bst lt (ins lt x t) -/
theorem ins_bst : ∀ (lt : α → α → Prop) (x : α) (t : tree α),
    StrongLinearOrder lt ∧ is_bst lt t → is_bst lt (ins lt x t) := by
  intro R x t
  induction t with
  | Empty => simp [ins, is_bst, tree_to_set, Membership.mem, EMPTY]
  | Tree c a y b ia ib =>
    rintro ⟨ord, ha, hb, la, lb⟩
    rw [ins]
    split
    · rename_i e
      apply balance'_bst
      refine ⟨ord.1.2, ia ⟨ord, ha⟩, hb, ?_, lb⟩
      intro z hz
      rw [ins_set _ _ _ ord] at hz
      rcases hz with (rfl | h) | hz
      · exact e
      · contradiction
      · exact la _ hz
    split
    · rename_i e
      apply balance'_bst
      refine ⟨ord.1.2, ha, ib ⟨ord, hb⟩, la, ?_⟩
      intro z hz
      rw [ins_set _ _ _ ord] at hz
      rcases hz with (rfl | h) | hz
      · exact e
      · contradiction
      · exact lb _ hz
    exact ⟨ha, hb, la, lb⟩

/- HOL4: ∀lt x t.
  StrongLinearOrder lt
  ⇒
  (tree_to_set (insert lt x t) = {x} ∪ tree_to_set t) -/
theorem insert_set : ∀ (lt : α → α → Prop) (x : α) (t : tree α),
    StrongLinearOrder lt → tree_to_set (insert lt x t) = UNION (INSERT x EMPTY) (tree_to_set t) := by
  intro R x t h
  obtain ⟨c,a,y,b,e⟩ := ins_tree R x t
  rw [← ins_set _ _ _ h, insert, e]
  rfl

/- HOL4: !lt x t.
  StrongLinearOrder lt ∧ is_bst lt t
  ⇒
  is_bst lt (insert lt x t) -/
theorem insert_bst : ∀ (lt : α → α → Prop) (x : α) (t : tree α),
    StrongLinearOrder lt ∧ is_bst lt t → is_bst lt (insert lt x t) := by
  intro R x t h
  obtain ⟨c,a,y,b,e⟩ := ins_tree R x t
  have inv := ins_bst R x t h
  rw [e] at inv
  rw [insert, e]
  exact inv

/- HOL4: !lt t x.
  StrongLinearOrder lt ∧
  is_bst lt t
  ⇒
  (member lt x t <=> x ∈ tree_to_set t) -/
theorem member_correct : ∀ (lt : α → α → Prop) (t : tree α) (x : α),
    StrongLinearOrder lt ∧ is_bst lt t → (member lt x t ↔ x ∈ tree_to_set t) := by
  intro R t x
  induction t with
  | Empty => simp [member, tree_to_set, Membership.mem, EMPTY]
  | Tree c a y b ia ib =>
    rintro ⟨ord, ha, hb, la, lb⟩
    have irr := ord.1.1 x
    have tri := ord.2 x y
    have anti : R x y → R y x → False := fun h g => irr (ord.1.2 _ _ _ h g)
    have lhs := la x
    have rhs := lb x
    rw [member, tree_to_set]
    change _ ↔ ((x = y ∨ False) ∨ x ∈ tree_to_set a) ∨ x ∈ tree_to_set b
    rw [ia ⟨ord, ha⟩, ib ⟨ord, hb⟩]
    grind

/- HOL4: !x f z.
  ((case x of NONE => NONE | SOME y => f y) = SOME z) =
  (?y. (x = SOME y) ∧ (f y = SOME z)) -/
theorem case_opt_lem {β : Type} : ∀ (x : Option α) (f : α → Option β) (z : β),
    (match x with | none => none | some y => f y) = some z ↔ ∃ y, x = some y ∧ f y = some z := by
  intro x f z
  cases x <;> simp

/- HOL4: !c t1 a t2 n.
  (red_black_invariant2 t1 = SOME n) ∧
  (red_black_invariant2 t2 = SOME n) ∧
  (c = Black)
  ⇒
  (red_black_invariant2 (balance c t1 a t2) = SOME (n+1)) -/
theorem balance_inv2_black : ∀ (c : color) (t1 : tree α) (a : α) (t2 : tree α) (n : Nat),
    red_black_invariant2 t1 = some n ∧ red_black_invariant2 t2 = some n ∧ c = color.Black →
      red_black_invariant2 (balance c t1 a t2) = some (n + 1) := by
  rintro c a x b n ⟨ha, hb, rfl⟩
  have red : ∀ (l : tree α) y r, red_black_invariant2 (Tree Red l y r) = some n →
      red_black_invariant2 l = some n ∧ red_black_invariant2 r = some n := by
    intro l y r h
    cases el : red_black_invariant2 l <;> cases er : red_black_invariant2 r <;>
      simp [red_black_invariant2, el, er] at h <;> grind
  rw [balance.eq_def]
  split
  · obtain ⟨l,r⟩ := red _ _ _ ha
    obtain ⟨ll,lr⟩ := red _ _ _ l
    simp [red_black_invariant2, ll, lr, r, hb]
  · obtain ⟨l,r⟩ := red _ _ _ ha
    obtain ⟨rl,rr⟩ := red _ _ _ r
    simp [red_black_invariant2, l, rl, rr, hb]
  · obtain ⟨l,r⟩ := red _ _ _ hb
    obtain ⟨ll,lr⟩ := red _ _ _ l
    simp [red_black_invariant2, ha, ll, lr, r]
  · obtain ⟨l,r⟩ := red _ _ _ hb
    obtain ⟨rl,rr⟩ := red _ _ _ r
    simp [red_black_invariant2, ha, l, rl, rr]
  · simp [red_black_invariant2, ha, hb]

/- HOL4: !leq x t n.
  (red_black_invariant2 t = SOME n)
  ⇒
  (red_black_invariant2 (ins leq x t) = SOME n) -/
theorem ins_inv2 : ∀ (leq : α → α → Prop) (x : α) (t : tree α) (n : Nat),
    red_black_invariant2 t = some n → red_black_invariant2 (ins leq x t) = some n := by
  intro R x t
  induction t with
  | Empty => simp [ins, red_black_invariant2]
  | Tree c a y b ia ib =>
    intro n h
    rw [ins]
    have f : ∀ a' b', red_black_invariant2 a' = red_black_invariant2 a →
        red_black_invariant2 b' = red_black_invariant2 b →
        red_black_invariant2 (balance' c a' y b') = some n := by
      intro a' b' ha hb
      rw [balance'_correct]
      cases c with
      | Red =>
        change red_black_invariant2 (Tree Red a' y b') = _
        rw [red_black_invariant2, ha, hb]
        exact h
      | Black =>
        rw [red_black_invariant2] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        split at h <;> try contradiction
        simp at h
        subst n
        apply balance_inv2_black
        grind
    split
    · apply f _ _ _ rfl
      rw [red_black_invariant2] at h
      cases e : red_black_invariant2 a
      · simp [e] at h
      · exact ia _ e
    split
    · apply f _ _ rfl
      rw [red_black_invariant2] at h
      cases e : red_black_invariant2 b
      · cases t : red_black_invariant2 a <;> simp [t,e] at h
      · exact ib _ e
    exact h

/- HOL4: !leq x t n.
  (red_black_invariant2 t = SOME n)
  ⇒
  (red_black_invariant2 (insert leq x t) = SOME n) ∨
  (red_black_invariant2 (insert leq x t) = SOME (n + 1)) -/
theorem insert_invariant2 : ∀ (leq : α → α → Prop) (x : α) (t : tree α) (n : Nat),
    red_black_invariant2 t = some n →
      red_black_invariant2 (insert leq x t) = some n ∨
      red_black_invariant2 (insert leq x t) = some (n + 1) := by
  intro R x t n h
  obtain ⟨c,a,y,b,e⟩ := ins_tree R x t
  have inv := ins_inv2 R x t n h
  rw [e, red_black_invariant2] at inv
  rw [insert, e]
  cases c <;> cases ea : red_black_invariant2 a <;> cases eb : red_black_invariant2 b <;>
    simp [red_black_invariant2, ea, eb] at inv ⊢ <;> grind

/- HOL4: !c t1 a t2 n.
  red_black_invariant1 t1 ∧ rbinv1_root t2 ∧ (c = Black)
  ⇒
  red_black_invariant1 (balance c t1 a t2) ∧
  red_black_invariant1 (balance c t2 a t1) -/
theorem balance_inv1_black {β : Type} : ∀ (c : color) (t1 : tree α) (a : α) (t2 : tree α) (_n : β),
    red_black_invariant1 t1 ∧ rbinv1_root t2 ∧ c = color.Black →
      red_black_invariant1 (balance c t1 a t2) ∧ red_black_invariant1 (balance c t2 a t1) := by
  rintro c a x b _ ⟨ha,hb,rfl⟩
  constructor <;> rw [balance.eq_def] <;> split <;>
    simp [red_black_invariant1, rbinv1_root, not_red] at * <;> try grind
  all_goals
    split at hb <;> simp_all [red_black_invariant1, not_red]
    all_goals
      rename_i col l y r _ _
      cases col <;> rcases l with _ | ⟨(_ | _), _, _, _⟩ <;>
        rcases r with _ | ⟨(_ | _), _, _, _⟩ <;> simp_all [red_black_invariant1, not_red] <;> grind

/- HOL4: !t. red_black_invariant1 t ⇒ rbinv1_root t -/
theorem inv1_lemma : ∀ t : tree α, red_black_invariant1 t → rbinv1_root t := by
  intro t
  cases t with
  | Empty => simp [rbinv1_root]
  | Tree c => cases c <;> simp [red_black_invariant1, rbinv1_root] <;> grind

/- HOL4: !leq x t.
  red_black_invariant1 t
  ⇒
  (not_red t ⇒ red_black_invariant1 (ins leq x t)) ∧
  (¬not_red t ⇒ rbinv1_root (ins leq x t)) -/
theorem ins_inv1 : ∀ (leq : α → α → Prop) (x : α) (t : tree α),
    red_black_invariant1 t →
      (not_red t → red_black_invariant1 (ins leq x t)) ∧ (¬ not_red t → rbinv1_root (ins leq x t)) := by
  intro R x t
  have root : ∀ t : tree α, red_black_invariant1 t →
      (not_red t → red_black_invariant1 (ins R x t)) ∧ (¬ not_red t → rbinv1_root (ins R x t)) →
      rbinv1_root (ins R x t) := by
    intro u hu h
    by_cases e : not_red u
    · exact inv1_lemma _ (h.1 e)
    · exact h.2 e
  induction t with
  | Empty => simp [ins, not_red, red_black_invariant1]
  | Tree c a y b ia ib =>
    cases c with
    | Black =>
      rintro ⟨ha,hb⟩
      refine ⟨fun _ => ?_, by simp [not_red]⟩
      rw [ins]
      split
      · rw [balance'_correct]
        exact (balance_inv1_black _ b y (ins R x a) () ⟨hb, root a ha (ia ha), rfl⟩).2
      split
      · rw [balance'_correct]
        exact (balance_inv1_black _ a y (ins R x b) () ⟨ha, root b hb (ib hb), rfl⟩).1
      exact ⟨ha,hb⟩
    | Red =>
      rintro ⟨ha,hb,na,nb⟩
      refine ⟨by simp [not_red], fun _ => ?_⟩
      rw [ins]
      split
      · exact ⟨(ia ha).1 na,hb⟩
      split
      · exact ⟨ha,(ib hb).1 nb⟩
      exact ⟨ha,hb⟩

/- HOL4: !leq x t. red_black_invariant1 t ⇒ red_black_invariant1 (insert leq x t) -/
theorem insert_invariant1 : ∀ (leq : α → α → Prop) (x : α) (t : tree α),
    red_black_invariant1 t → red_black_invariant1 (insert leq x t) := by
  intro R x t inv
  have root : rbinv1_root (ins R x t) := by
    by_cases h : not_red t
    · exact inv1_lemma _ ((ins_inv1 R x t inv).1 h)
    · exact (ins_inv1 R x t inv).2 h
  obtain ⟨c,a,y,b,e⟩ := ins_tree R x t
  rw [insert, e]
  rw [e] at root
  exact root

/- HOL4: ∀leq x t. insert_side leq x t -/
theorem insert_side_thm : ∀ (leq : α → α → Prop) (x : α) (t : tree α), insert_side leq x t := by
  intro R x t
  obtain ⟨c,a,y,b,e⟩ := ins_tree R x t
  simp [insert_side, e]

end RedBlackSet

