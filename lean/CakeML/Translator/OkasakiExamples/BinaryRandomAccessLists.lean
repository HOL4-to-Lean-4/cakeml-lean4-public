-- Translation of CakeML `translator/okasaki-examples/BinaryRandomAccessListsScript.sml` (milestone 7).
import CakeML.Translator.OkasakiExamples.OkasakiMisc
import CakeML.Aux.M7PartB.Eval
import CakeML.Basis.ListProg
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace BinaryRandomAccessLists
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: Datatype:
  tree = Leaf 'a | Node num tree tree -/
inductive tree (α : Type) where
  | Leaf : α → tree α
  | Node : (Nat) → (tree α) → (tree α) → tree α
instance {α : Type} [Nonempty α] : Nonempty (tree α) := ⟨.Leaf Classical.ofNonempty⟩
export tree (Leaf Node)
/- HOL4: (∀a0 f f0. tree_CASE (Leaf a0) f f0 = f a0) ∧ ∀a0 a1 a2 f f0. tree_CASE (Node a0 a1 a2) f f0 = f0 a0 a1 a2 -/
def tree_CASE {α ρ : Type} : tree α → (α → ρ) → ((Nat) → (tree α) → (tree α) → ρ) → ρ
  | .Leaf a0, f, f0 => f a0
  | .Node a0 a1 a2, f, f0 => f0 a0 a1 a2
/- HOL4: (∀f0 a0. tree_size f0 (Leaf a0) = 1 + f0 a0) ∧
  ∀f0 a0 a1 a2. tree_size f0 (Node a0 a1 a2) = 1 + a0 + tree_size f0 a1 + tree_size f0 a2 -/
def tree_size  {α : Type} (f0 : α → Nat) : tree α → Nat
  | .Leaf a0 => 1 + (f0 a0)
  | .Node a0 a1 a2 => ((1 + a0) + (tree_size f0 a1)) + (tree_size f0 a2)
/- HOL4: treeMAP f (Leaf a0) = Leaf (f a0) ∧ treeMAP f (Node a0 a1 a2) = Node a0 (treeMAP f a1) (treeMAP f a2) -/
def treeMAP {α β : Type} (f : α → β) : tree α → tree β
  | .Leaf a0 => Leaf (f a0)
  | .Node a0 a1 a2 => Node a0 (treeMAP f a1) (treeMAP f a2)
/- HOL4: treeSET (Leaf a0) = {a0} ∧ treeSET (Node a0 a1 a2) = treeSET a1 ∪ treeSET a2 -/
def treeSET {α : Type} : tree α → set α
  | .Leaf a0 => INSERT a0 EMPTY
  | .Node a0 a1 a2 => UNION (treeSET a1) (treeSET a2)
/- HOL4: treeREL = (λR x y. ∃z. (∀p. p ∈ treeSET z ⇒ R (FST p) (SND p)) ∧ treeMAP FST z = x ∧ treeMAP SND z = y) -/
def treeREL {α β : Type} (R : α → β → Prop) (x : tree α) (y : tree β) : Prop :=
  ∃ z : tree (α × β), (∀ p, p ∈ treeSET z → R p.1 p.2) ∧ treeMAP Prod.fst z = x ∧ treeMAP Prod.snd z = y
def Aux.tree_from {α : Type} : (α) ⊕ ((Nat) × (tree α) × (tree α)) → tree α
  | .inl x0 => .Leaf x0
  | .inr ((x0, x1, x2)) => .Node x0 x1 x2
def Aux.tree_layerSET {α : Type} : (α) ⊕ ((Nat) × (tree α) × (tree α)) → set α
  | .inl x0 => (INSERT x0 EMPTY)
  | .inr ((x0, x1, x2)) => (UNION (treeSET x1) (treeSET x2))
/- HOL4: ∀f af. treeMAP f (tree_CONS af) = tree_CONS (SUM_MAP f (I ## treeMAP f ## treeMAP f) af) -/
/- HOL4: ∀af.
    treeSET (tree_CONS af) =
    S ($UNION ∘ BIMG $= ∘ setL)
      (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
       setR) af ∪
    BIGUNION
      (IMAGE treeSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘
             setR) af)) -/
structure Aux.treeLayer where
  pack : {α : Type} → (α) ⊕ ((Nat) × (tree α) × (tree α)) → tree α
  natural : ∀ {α β : Type} (f : α → β) (x : (α) ⊕ ((Nat) × (tree α) × (tree α))),
    treeMAP f (pack x) = pack ((Sum.map f (Prod.map _root_.id (Prod.map (treeMAP f) (treeMAP f)))) x)
  support : ∀ {α : Type} (x : (α) ⊕ ((Nat) × (tree α) × (tree α))), treeSET (pack x) = Aux.tree_layerSET x
def Aux.tree_layer : Aux.treeLayer :=
  Classical.choice ⟨⟨Aux.tree_from, by
    intro α β f x
    all_goals (repeat' first | (simp [Aux.tree_from, treeMAP, Prod.map, Sum.map]; done) | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›), by
    intro α x
    all_goals (repeat' first | (simp [Aux.tree_from, treeSET, Aux.tree_layerSET]; done) | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: ∀f af. treeMAP f (tree_CONS af) = tree_CONS (SUM_MAP f (I ## treeMAP f ## treeMAP f) af) -/
def tree_CONS {α : Type} : (α) ⊕ ((Nat) × (tree α) × (tree α)) → tree α := Aux.tree_layer.pack
/- HOL4: Datatype:
  digit = Zero | One ('a tree) -/
inductive digit (α : Type) where
  | Zero : digit α
  | One : (tree α) → digit α
instance {α : Type} : Nonempty (digit α) := ⟨.Zero⟩
export digit (Zero One)
/- HOL4: (∀v f. digit_CASE Zero v f = v) ∧ ∀a0 v f. digit_CASE (One a0) v f = f a0 -/
def digit_CASE {α ρ : Type} : digit α → (ρ) → ((tree α) → ρ) → ρ
  | .Zero, v, f => v
  | .One a0, v, f => f a0
/- HOL4: (∀f0. digit_size f0 Zero = 0) ∧ ∀f0 a0. digit_size f0 (One a0) = 1 + tree_size f0 a0 -/
def digit_size  {α : Type} (f0 : α → Nat) : digit α → Nat
  | .Zero => 0
  | .One a0 => 1 + (tree_size f0 a0)
/- HOL4: digitMAP f Zero = Zero ∧ digitMAP f (One a0) = One (treeMAP f a0) -/
def digitMAP {α β : Type} (f : α → β) : digit α → digit β
  | .Zero => Zero
  | .One a0 => One (treeMAP f a0)
/- HOL4: digitSET Zero = ∅ ∧ digitSET (One a0) = treeSET a0 -/
def digitSET {α : Type} : digit α → set α
  | .Zero => EMPTY
  | .One a0 => treeSET a0
/- HOL4: digitREL = (λR x y. ∃z. (∀p. p ∈ digitSET z ⇒ R (FST p) (SND p)) ∧ digitMAP FST z = x ∧ digitMAP SND z = y) -/
def digitREL {α β : Type} (R : α → β → Prop) (x : digit α) (y : digit β) : Prop :=
  ∃ z : digit (α × β), (∀ p, p ∈ digitSET z → R p.1 p.2) ∧ digitMAP Prod.fst z = x ∧ digitMAP Prod.snd z = y
def Aux.digit_from {α : Type} : Unit ⊕ ((tree α)) → digit α
  | .inl () => .Zero 
  | .inr (x0) => .One x0
def Aux.digit_to {α : Type} : digit α → Unit ⊕ ((tree α))
  | .Zero  => .inl ()
  | .One x0 => .inr (x0)
def Aux.digit_layerSET {α : Type} : Unit ⊕ ((tree α)) → set α
  | .inl () => EMPTY
  | .inr (x0) => (treeSET x0)
/- HOL4: (∀a. digit_ABS (digit_REP a) = a) ∧ ∀r. (λx. T) r ⇔ digit_REP (digit_ABS r) = r -/
/- HOL4: ∀f. digitMAP f = digit_ABS ∘ SUM_MAP I (treeMAP f) ∘ digit_REP -/
/- HOL4: digitSET = S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (BIMG $= ∘ treeSET) ∘ setR) ∘ digit_REP -/
structure Aux.digitFamily where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (Unit ⊕ ((tree α))) (digit α)
  natural : ∀ {α β : Type} (f : α → β) (x : digit α),
    digitMAP f x = (bij β).abs ((Sum.map _root_.id (treeMAP f)) ((bij α).rep x))
  support : ∀ {α : Type} (x : digit α), digitSET x = Aux.digit_layerSET ((bij α).rep x)
def Aux.digit_family : Aux.digitFamily :=
  Classical.choice ⟨⟨fun α => ⟨Aux.digit_from, Aux.digit_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩, by intro α β f x; cases x <;> rfl, by intro α x; cases x <;> rfl⟩⟩
/- HOL4: (∀a. digit_ABS (digit_REP a) = a) ∧ ∀r. (λx. T) r ⇔ digit_REP (digit_ABS r) = r -/
def digit_ABS {α : Type} : Unit ⊕ ((tree α)) → digit α := (Aux.digit_family.bij α).abs
/- HOL4: (∀a. digit_ABS (digit_REP a) = a) ∧ ∀r. (λx. T) r ⇔ digit_REP (digit_ABS r) = r -/
def digit_REP {α : Type} : digit α → Unit ⊕ ((tree α)) := (Aux.digit_family.bij α).rep
/- HOL4: digit_CONS = digit_ABS -/
def digit_CONS {α : Type} : Unit ⊕ ((tree α)) → digit α := digit_ABS

/- HOL4: Type rlist = ``:'a digit list`` -/
abbrev rlist (α : Type) : Type := List (digit α)

/- HOL4: empty = [] -/
def empty : List α :=
  []
/- HOL4: (is_empty [] ⇔ T) ∧ (is_empty (v::v1) ⇔ F) -/
def is_empty : List α → Prop
  | [] => True
  | v :: v1 => False
/- HOL4: (∀v0. size (Leaf v0) = 1) ∧ ∀w v1 v2. size (Node w v1 v2) = w -/
def size : tree α → Nat
  | .Leaf v0 => 1
  | .Node w v1 v2 => w
/- HOL4: ∀t1 t2. link t1 t2 = Node (size t1 + size t2) t1 t2 -/
def link (t1 : tree α) (t2 : tree α) : tree α :=
  Node ((size t1) + (size t2)) t1 t2
/- HOL4: (∀t. cons_tree t [] = [One t]) ∧ (∀ts t. cons_tree t (Zero::ts) = One t::ts) ∧
  ∀ts t2 t1. cons_tree t1 (One t2::ts) = Zero::cons_tree (link t1 t2) ts -/
def cons_tree : tree α → List (digit α) → List (digit α)
  | t, [] => [One t]
  | t, .Zero :: ts => (One t) :: ts
  | t1, (.One t2) :: ts => Zero :: (cons_tree (link t1 t2) ts)
/- HOL4: uncons_tree =
  WFREC (@R. WF R ∧ ∀ts. R ts (Zero::ts))
    (λuncons_tree a.
       case a of
         [] => ARB
       | Zero::ts => I (case uncons_tree ts of (Leaf v2,ts') => ARB | (Node v4 t1 t2,ts') => (t1,One t2::ts'))
       | [One t] => I (t,[])
       | One t::v8::v9 => I (t,Zero::v8::v9)) -/
/- HOL4: (∀t. uncons_tree [One t] = (t,[])) ∧ (∀v7 v6 t. uncons_tree (One t::v6::v7) = (t,Zero::v6::v7)) ∧
  ∀ts. uncons_tree (Zero::ts) = case uncons_tree ts of (Leaf v2,ts') => ARB | (Node v4 t1 t2,ts') => (t1,One t2::ts') -/
def uncons_tree [Nonempty α] : List (digit α) → tree α × List (digit α)
  | [.One t] => (t, [])
  | (.One t) :: (v6 :: v7) => (t, Zero :: (v6 :: v7))
  | .Zero :: ts => match uncons_tree ts with | (.Leaf v2, ts') => ARB | (.Node v4 t1 t2, ts') => (t1, (One t2) :: ts') 
  | [] => ARB
/- HOL4: ∀x ts. cons x ts = cons_tree (Leaf x) ts -/
def cons (x : α) (ts : List (digit α)) : List (digit α) :=
  cons_tree (Leaf x) ts
/- HOL4: ∀ts. head ts = case uncons_tree ts of (Leaf x,v1) => x | (Node v3 v4 v5,v1) => ARB -/
def head[Nonempty α] (ts : List (digit α)) : α :=
  match uncons_tree ts with | (.Leaf x, v1) => x | (.Node v3 v4 v5, v1) => ARB 
/- HOL4: ∀ts. tail ts = (let (x,ts') = uncons_tree ts in ts') -/
def tail[Nonempty α] (ts : List (digit α)) : List (digit α) :=
  let (x, ts') := uncons_tree ts; ts'
/- HOL4: (∀i x. lookup_tree i (Leaf x) = if i = 0 then x else ARB) ∧
  ∀i w t1 t2. lookup_tree i (Node w t1 t2) = if i < w DIV 2 then lookup_tree i t1 else lookup_tree (i − w DIV 2) t2 -/
def lookup_tree [Nonempty α] : Nat → tree α → α
  | i, .Leaf x => if i = 0 then x else ARB
  | i, .Node w t1 t2 => if i < (w / 2) then lookup_tree i t1 else lookup_tree (i - (w / 2)) t2
/- HOL4: (∀i y x. update_tree i y (Leaf x) = if i = 0 then Leaf y else ARB) ∧
  ∀i y w t1 t2.
    update_tree i y (Node w t1 t2) =
    if i < w DIV 2 then Node w (update_tree i y t1) t2 else Node w t1 (update_tree (i − w DIV 2) y t2) -/
def update_tree [Nonempty α] : Nat → α → tree α → tree α
  | i, y, .Leaf x => if i = 0 then Leaf y else ARB
  | i, y, .Node w t1 t2 => if i < (w / 2) then Node w (update_tree i y t1) t2 else Node w t1 (update_tree (i - (w / 2)) y t2)
private structure lookup_outside (α : Type) where
  fn : Nat → α
/-- values of `lookup` at the arguments for which HOL4 saves no equation -/
private def lookup_out {α : Type}[Nonempty α] : lookup_outside α := Classical.choice ⟨⟨fun _ => Classical.ofNonempty⟩⟩
/- HOL4: (∀ts i. lookup i (Zero::ts) = lookup i ts) ∧
  ∀ts t i. lookup i (One t::ts) = if i < size t then lookup_tree i t else lookup (i − size t) ts -/
def lookup [Nonempty α] : Nat → List (digit α) → α
  | i, .Zero :: ts => lookup i ts
  | i, (.One t) :: ts => if i < (size t) then lookup_tree i t else lookup (i - (size t)) ts
  | i, [] => lookup_out.fn i
private structure update_outside (α : Type) where
  fn : Nat → α → List (digit α)
/-- values of `update` at the arguments for which HOL4 saves no equation -/
private def update_out {α : Type} : update_outside α := Classical.choice ⟨⟨fun _ _ => []⟩⟩
/- HOL4: (∀y ts i. update i y (Zero::ts) = Zero::update i y ts) ∧
  ∀y ts t i.
    update i y (One t::ts) = if i < size t then One (update_tree i y t)::ts else One t::update (i − size t) y ts -/
def update [Nonempty α] : Nat → α → List (digit α) → List (digit α)
  | i, y, .Zero :: ts => Zero :: (update i y ts)
  | i, y, (.One t) :: ts => if i < (size t) then (One (update_tree i y t)) :: ts else (One t) :: (update (i - (size t)) y ts)
  | i, y, [] => update_out.fn i y

/- HOL4: ∀a0.
    uncons_tree_side a0 ⇔
    ((∃x1_ts_. a0 = Zero::x1_ts_) ∨ (∃x2_t_. a0 = [One x2_t_]) ∨ ∃x5_v7_ x4_v6_ x3_t_. a0 = One x3_t_::x4_v6_::x5_v7_) ∧
    ∀x10_v11_ x9_v10_.
      (a0 = [] ⇒ F) ∧
      (a0 = x10_v11_::x9_v10_ ⇒
       x10_v11_ = Zero ⇒
       ∀x8_v6_ x7_v5_.
         (T ∧ uncons_tree_side x9_v10_) ∧ (uncons_tree x9_v10_ = (x8_v6_,x7_v5_) ⇒ ∀x6_v1_. x8_v6_ = Leaf x6_v1_ ⇒ F)) -/
def uncons_tree_side [Nonempty α] : List (digit α) → Prop
  | [] => False
  | .Zero :: ts =>
    (True ∧ uncons_tree_side ts) ∧ ∀ t ts', uncons_tree ts = (t, ts') → ∀ x, t = Leaf x → False
  | .One _ :: _ => True
/- HOL4: ∀v7. head_side v7 ⇔ ∀v6 v5. uncons_tree_side v7 ∧ (uncons_tree v7 = (v6,v5) ⇒ ∀v4 v3 v2. v6 ≠ Node v4 v3 v2) -/
def head_side[Nonempty α] (v7 : List (digit α)) : Prop :=
  ∀ v6 v5, (uncons_tree_side v7) ∧ (((uncons_tree v7) = (v6, v5)) → (∀ v4 v3 v2, v6 ≠ (Node v4 v3 v2)))
/- HOL4: ∀v4. tail_side v4 ⇔ uncons_tree_side v4 -/
def tail_side[Nonempty α] (v4 : List (digit α)) : Prop :=
  uncons_tree_side v4
/- HOL4: ∀a0 a1.
    lookup_tree_side a0 a1 ⇔
    ∀x4_v1_ x3_v4_ x2_v3_ x1_v2_.
      (a1 = Leaf x4_v1_ ⇒ a0 ≠ 0 ⇒ F) ∧
      (a1 = Node x3_v4_ x2_v3_ x1_v2_ ⇒
       T ∧ (a0 < x3_v4_ DIV 2 ⇒ T ∧ lookup_tree_side a0 x2_v3_) ∧
       (¬(a0 < x3_v4_ DIV 2) ⇒ ((T ∧ x3_v4_ DIV 2 ≤ a0) ∧ lookup_tree_side (a0 − x3_v4_ DIV 2) x1_v2_) ∧ T)) -/
def lookup_tree_side : Nat → tree α → Prop
  | i, .Leaf _ => i ≠ 0 → False
  | i, .Node w t1 t2 =>
    True ∧ (i < w / 2 → True ∧ lookup_tree_side i t1) ∧
    (¬ (i < w / 2) → ((True ∧ w / 2 ≤ i) ∧ lookup_tree_side (i - w / 2) t2) ∧ True)
/- HOL4: ∀a0 a1 a2.
    update_tree_side a0 a1 a2 ⇔
    ∀x5_v1_ x4_v4_ x3_v3_ x2_v2_.
      (a2 = Leaf x5_v1_ ⇒ ∀x1_n_. a0 = SUC x1_n_ ⇒ F) ∧
      (a2 = Node x4_v4_ x3_v3_ x2_v2_ ⇒
       T ∧ (a0 < x4_v4_ DIV 2 ⇒ T ∧ update_tree_side a0 a1 x3_v3_) ∧
       (¬(a0 < x4_v4_ DIV 2) ⇒ ((T ∧ update_tree_side (a0 − x4_v4_ DIV 2) a1 x2_v2_) ∧ x4_v4_ DIV 2 ≤ a0) ∧ T)) -/
def update_tree_side : Nat → α → tree α → Prop
  | i, _, .Leaf _ => ∀ n, i = n + 1 → False
  | i, y, .Node w t1 t2 =>
    True ∧ (i < w / 2 → True ∧ update_tree_side i y t1) ∧
    (¬ (i < w / 2) → ((True ∧ update_tree_side (i - w / 2) y t2) ∧ w / 2 ≤ i) ∧ True)
/- HOL4: ∀a0 a1 a2.
    update_1_side a0 a1 a2 ⇔
    ((∃x1_ts_. a2 = Zero::x1_ts_) ∨ ∃x3_ts_ x2_t_. a2 = One x2_t_::x3_ts_) ∧
    ∀x6_v3_ x5_v2_.
      (a2 = [] ⇒ F) ∧
      (a2 = x6_v3_::x5_v2_ ⇒
       ∀x4_v1_.
         (x6_v3_ = Zero ⇒ T ∧ update_1_side a0 a1 x5_v2_) ∧
         (x6_v3_ = One x4_v1_ ⇒
          (a0 < size x4_v1_ ⇒ update_tree_side a0 a1 x4_v1_) ∧
          (¬(a0 < size x4_v1_) ⇒ (T ∧ update_1_side (a0 − size x4_v1_) a1 x5_v2_) ∧ size x4_v1_ ≤ a0))) -/
def update_1_side : Nat → α → List (digit α) → Prop
  | _, _, [] => False
  | i, y, .Zero :: ts => True ∧ update_1_side i y ts
  | i, y, .One t :: ts =>
    (i < size t → update_tree_side i y t) ∧
    (¬ (i < size t) → (True ∧ update_1_side (i - size t) y ts) ∧ size t ≤ i)

/- HOL4: (∀t_'a_v a. BINARYRANDOMACCESSLISTS_TREE_v t_'a_v (Leaf a) = Conv (SOME (TypeStamp «Leaf» 6 0)) [t_'a_v a]) ∧
  ∀t_'a_v n t t0.
    BINARYRANDOMACCESSLISTS_TREE_v t_'a_v (Node n t t0) =
    Conv (SOME (TypeStamp «Node» 6 1))
      [NUM_v n; BINARYRANDOMACCESSLISTS_TREE_v t_'a_v t; BINARYRANDOMACCESSLISTS_TREE_v t_'a_v t0] -/
def BINARYRANDOMACCESSLISTS_TREE_v (t_'a_v : α → v) : tree α → v
  | .Leaf a => Conv (some (TypeStamp (mlit "Leaf") 6 0)) [t_'a_v a]
  | .Node n t t0 => Conv (some (TypeStamp (mlit "Node") 6 1)) [NUM_v n, BINARYRANDOMACCESSLISTS_TREE_v t_'a_v t, BINARYRANDOMACCESSLISTS_TREE_v t_'a_v t0]
/- HOL4: (∀a x_1_x1_1_ v.
     BINARYRANDOMACCESSLISTS_TREE_TYPE a (Leaf x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Leaf» 6 0)) [v2_1] ∧ a x_1_x1_1_ v2_1) ∧
  ∀a x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ v.
    BINARYRANDOMACCESSLISTS_TREE_TYPE a (Node x_4_x2_1_ x_3_x2_2_ x_2_x2_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Node» 6 1)) [v1_1; v1_2; v1_3] ∧ NUM x_4_x2_1_ v1_1 ∧
      BINARYRANDOMACCESSLISTS_TREE_TYPE a x_3_x2_2_ v1_2 ∧ BINARYRANDOMACCESSLISTS_TREE_TYPE a x_2_x2_3_ v1_3 -/
def BINARYRANDOMACCESSLISTS_TREE_TYPE (a : α → v → Prop) : tree α → v → Prop
  | .Leaf x_1_x1_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Leaf") 6 0)) [v2_1])) ∧ (a x_1_x1_1_ v2_1)
  | .Node x_4_x2_1_ x_3_x2_2_ x_2_x2_3_, v => ∃ v1_1 v1_2 v1_3, (v = (Conv (some (TypeStamp (mlit "Node") 6 1)) [v1_1, v1_2, v1_3])) ∧ ((NUM x_4_x2_1_ v1_1) ∧ ((BINARYRANDOMACCESSLISTS_TREE_TYPE a x_3_x2_2_ v1_2) ∧ (BINARYRANDOMACCESSLISTS_TREE_TYPE a x_2_x2_3_ v1_3)))
/- HOL4: (∀t_'a_v. BINARYRANDOMACCESSLISTS_DIGIT_v t_'a_v Zero = Conv (SOME (TypeStamp «Zero» 7 0)) []) ∧
  ∀t_'a_v t.
    BINARYRANDOMACCESSLISTS_DIGIT_v t_'a_v (One t) =
    Conv (SOME (TypeStamp «One» 7 1)) [BINARYRANDOMACCESSLISTS_TREE_v t_'a_v t] -/
def BINARYRANDOMACCESSLISTS_DIGIT_v (t_'a_v : α → v) : digit α → v
  | .Zero => Conv (some (TypeStamp (mlit "Zero") 7 0)) []
  | .One t => Conv (some (TypeStamp (mlit "One") 7 1)) [BINARYRANDOMACCESSLISTS_TREE_v t_'a_v t]
/- HOL4: (∀a v. BINARYRANDOMACCESSLISTS_DIGIT_TYPE a Zero v ⇔ v = Conv (SOME (TypeStamp «Zero» 7 0)) []) ∧
  ∀a x_1_x2_1_ v.
    BINARYRANDOMACCESSLISTS_DIGIT_TYPE a (One x_1_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «One» 7 1)) [v1_1] ∧ BINARYRANDOMACCESSLISTS_TREE_TYPE a x_1_x2_1_ v1_1 -/
def BINARYRANDOMACCESSLISTS_DIGIT_TYPE (a : α → v → Prop) : digit α → v → Prop
  | .Zero, v => v = (Conv (some (TypeStamp (mlit "Zero") 7 0)) [])
  | .One x_1_x2_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "One") 7 1)) [v1_1])) ∧ (BINARYRANDOMACCESSLISTS_TREE_TYPE a x_1_x2_1_ v1_1)
/- HOL4: empty_v, specified by the saved theorem LIST_TYPE a empty empty_v (which determines it) -/
def empty_v : v := LIST_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: BinaryRandomAccessLists_env = write «empty» empty_v ListProg_env_81 -/
def BinaryRandomAccessLists_env : sem_env v :=
  write (mlit "empty") empty_v ListProg_env_81
/- HOL4: is_empty_v =
  Closure (merge_env BinaryRandomAccessLists_env init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_empty_v : v :=
  Closure (merge_env BinaryRandomAccessLists_env init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: BinaryRandomAccessLists_env_0 = write «is_empty» is_empty_v BinaryRandomAccessLists_env -/
def BinaryRandomAccessLists_env_0 : sem_env v :=
  write (mlit "is_empty") is_empty_v BinaryRandomAccessLists_env
/- HOL4: BinaryRandomAccessLists_env_1 =
  write_cons «Node» (3,TypeStamp «Node» 6 1) (write_cons «Leaf» (1,TypeStamp «Leaf» 6 0) BinaryRandomAccessLists_env_0) -/
def BinaryRandomAccessLists_env_1 : sem_env v :=
  write_cons (mlit "Node") (3, TypeStamp (mlit "Node") 6 1) (write_cons (mlit "Leaf") (1, TypeStamp (mlit "Leaf") 6 0) BinaryRandomAccessLists_env_0)
/- HOL4: size_v =
  Closure (merge_env BinaryRandomAccessLists_env_1 init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Leaf»)) [Pvar «v1»],Lit (IntLit 1));
        (Pcon (SOME (Short «Node»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],Var (Short «v4»))]) -/
def size_v : v :=
  Closure (merge_env BinaryRandomAccessLists_env_1 init_env) (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Leaf"))) [ast.Pvar (mlit "v1")], ast.Lit (ast.IntLit 1)), (ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Var (Short (mlit "v4")))])
/- HOL4: BinaryRandomAccessLists_env_2 = write «size» size_v BinaryRandomAccessLists_env_1 -/
def BinaryRandomAccessLists_env_2 : sem_env v :=
  write (mlit "size") size_v BinaryRandomAccessLists_env_1
/- HOL4: link_v =
  Closure (merge_env BinaryRandomAccessLists_env_2 init_env) «v1»
    (Fun «v2»
       (Con (SOME (Short «Node»))
          [App (Arith Add IntT)
             [App Opapp [Var (Short «size»); Var (Short «v1»)]; App Opapp [Var (Short «size»); Var (Short «v2»)]];
           Var (Short «v1»); Var (Short «v2»)])) -/
def link_v : v :=
  Closure (merge_env BinaryRandomAccessLists_env_2 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Con (some (Short (mlit "Node"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v1"))], ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: BinaryRandomAccessLists_env_3 = write «link» link_v BinaryRandomAccessLists_env_2 -/
def BinaryRandomAccessLists_env_3 : sem_env v :=
  write (mlit "link") link_v BinaryRandomAccessLists_env_2
/- HOL4: BinaryRandomAccessLists_env_4 =
  write_cons «One» (1,TypeStamp «One» 7 1) (write_cons «Zero» (0,TypeStamp «Zero» 7 0) BinaryRandomAccessLists_env_3) -/
def BinaryRandomAccessLists_env_4 : sem_env v :=
  write_cons (mlit "One") (1, TypeStamp (mlit "One") 7 1) (write_cons (mlit "Zero") (0, TypeStamp (mlit "Zero") 7 0) BinaryRandomAccessLists_env_3)
/- HOL4: cons_tree_v =
  Recclosure (merge_env BinaryRandomAccessLists_env_4 init_env)
    [(«cons_tree»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],
             Con (SOME (Short «::»)) [Con (SOME (Short «One»)) [Var (Short «v4»)]; Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «Zero»)) [],
                 Con (SOME (Short «::»)) [Con (SOME (Short «One»)) [Var (Short «v4»)]; Var (Short «v2»)]);
                (Pcon (SOME (Short «One»)) [Pvar «v1»],
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Zero»)) [];
                    App Opapp
                      [App Opapp
                         [Var (Short «cons_tree»);
                          App Opapp [App Opapp [Var (Short «link»); Var (Short «v4»)]; Var (Short «v1»)]];
                       Var (Short «v2»)]])])]))] «cons_tree» -/
def cons_tree_v : v :=
  Recclosure (merge_env BinaryRandomAccessLists_env_4 init_env) [((mlit "cons_tree"), (mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v4"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Zero"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "cons_tree")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v2"))]])])]))] (mlit "cons_tree")
/- HOL4: BinaryRandomAccessLists_env_5 = write «cons_tree» cons_tree_v BinaryRandomAccessLists_env_4 -/
def BinaryRandomAccessLists_env_5 : sem_env v :=
  write (mlit "cons_tree") cons_tree_v BinaryRandomAccessLists_env_4
/- HOL4: uncons_tree_v =
  Recclosure (merge_env BinaryRandomAccessLists_env_5 init_env)
    [(«uncons_tree»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
         (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
          Mat (Var (Short «v11»))
            [(Pcon (SOME (Short «Zero»)) [],
              Mat (App Opapp [Var (Short «uncons_tree»); Var (Short «v10»)])
                [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                  Mat (Var (Short «v6»))
                    [(Pcon (SOME (Short «Leaf»)) [Pvar «v1»],Raise (Con (SOME (Short «Bind»)) []));
                     (Pcon (SOME (Short «Node»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                      Con NONE
                        [Var (Short «v3»);
                         Con (SOME (Short «::»)) [Con (SOME (Short «One»)) [Var (Short «v2»)]; Var (Short «v5»)]])])]);
             (Pcon (SOME (Short «One»)) [Pvar «v9»],
              Mat (Var (Short «v10»))
                [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v9»); Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                  Con NONE
                    [Var (Short «v9»);
                     Con (SOME (Short «::»))
                       [Con (SOME (Short «Zero»)) []; Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v7»)]]])])])])]
    «uncons_tree» -/
def uncons_tree_v : v :=
  Recclosure (merge_env BinaryRandomAccessLists_env_5 init_env) [((mlit "uncons_tree"), (mlit "v"), ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "uncons_tree")), ast.Var (Short (mlit "v10"))]) [(ast.Pcon none [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Leaf"))) [ast.Pvar (mlit "v1")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Con none [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))]])])]), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v9")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con none [ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Con none [ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Zero"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]]])])])])] (mlit "uncons_tree")
/- HOL4: BinaryRandomAccessLists_env_6 = write «uncons_tree» uncons_tree_v BinaryRandomAccessLists_env_5 -/
def BinaryRandomAccessLists_env_6 : sem_env v :=
  write (mlit "uncons_tree") uncons_tree_v BinaryRandomAccessLists_env_5
/- HOL4: cons_v =
  Closure (merge_env BinaryRandomAccessLists_env_6 init_env) «v2»
    (Fun «v1»
       (App Opapp [App Opapp [Var (Short «cons_tree»); Con (SOME (Short «Leaf»)) [Var (Short «v2»)]]; Var (Short «v1»)])) -/
def cons_v : v :=
  Closure (merge_env BinaryRandomAccessLists_env_6 init_env) (mlit "v2") (ast.Fun (mlit "v1") (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "cons_tree")), ast.Con (some (Short (mlit "Leaf"))) [ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]))
/- HOL4: BinaryRandomAccessLists_env_7 = write «cons» cons_v BinaryRandomAccessLists_env_6 -/
def BinaryRandomAccessLists_env_7 : sem_env v :=
  write (mlit "cons") cons_v BinaryRandomAccessLists_env_6
/- HOL4: head_v =
  Closure (merge_env BinaryRandomAccessLists_env_7 init_env) «v7»
    (Mat (App Opapp [Var (Short «uncons_tree»); Var (Short «v7»)])
       [(Pcon NONE [Pvar «v6»; Pvar «v5»],
         Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «Leaf»)) [Pvar «v1»],Var (Short «v1»));
            (Pcon (SOME (Short «Node»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],Raise (Con (SOME (Short «Bind»)) []))])]) -/
def head_v : v :=
  Closure (merge_env BinaryRandomAccessLists_env_7 init_env) (mlit "v7") (ast.Mat (ast.App ast.Opapp [ast.Var (Short (mlit "uncons_tree")), ast.Var (Short (mlit "v7"))]) [(ast.Pcon none [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Leaf"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1"))), (ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))])])
/- HOL4: BinaryRandomAccessLists_env_8 = write «head» head_v BinaryRandomAccessLists_env_7 -/
def BinaryRandomAccessLists_env_8 : sem_env v :=
  write (mlit "head") head_v BinaryRandomAccessLists_env_7
/- HOL4: tail_v =
  Closure (merge_env BinaryRandomAccessLists_env_8 init_env) «v4»
    (Let (SOME «v3») (App Opapp [Var (Short «uncons_tree»); Var (Short «v4»)])
       (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v1»))])) -/
def tail_v : v :=
  Closure (merge_env BinaryRandomAccessLists_env_8 init_env) (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "uncons_tree")), ast.Var (Short (mlit "v4"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1")))]))
/- HOL4: BinaryRandomAccessLists_env_9 = write «tail» tail_v BinaryRandomAccessLists_env_8 -/
def BinaryRandomAccessLists_env_9 : sem_env v :=
  write (mlit "tail") tail_v BinaryRandomAccessLists_env_8
/- HOL4: lookup_tree_v =
  Recclosure (merge_env BinaryRandomAccessLists_env_9 init_env)
    [(«lookup_tree»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «Leaf»)) [Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)]) (Var (Short «v1»))
               (Raise (Con (SOME (Short «Bind»)) [])));
            (Pcon (SOME (Short «Node»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
             If
               (App (Test (Compare Lt) IntT)
                  [Var (Short «v5»); App (Arith (Div RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)]])
               (App Opapp [App Opapp [Var (Short «lookup_tree»); Var (Short «v5»)]; Var (Short «v3»)])
               (App Opapp
                  [App Opapp
                     [Var (Short «lookup_tree»);
                      App (Arith Sub IntT)
                        [Var (Short «v5»); App (Arith (Div RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)]]];
                   Var (Short «v2»)]))]))] «lookup_tree» -/
def lookup_tree_v : v :=
  Recclosure (merge_env BinaryRandomAccessLists_env_9 init_env) [((mlit "lookup_tree"), (mlit "v5"), ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Leaf"))) [ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v1"))) (ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))), (ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v5")), ast.App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lookup_tree")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "lookup_tree")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v5")), ast.App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]]], ast.Var (Short (mlit "v2"))]))]))] (mlit "lookup_tree")
/- HOL4: BinaryRandomAccessLists_env_10 = write «lookup_tree» lookup_tree_v BinaryRandomAccessLists_env_9 -/
def BinaryRandomAccessLists_env_10 : sem_env v :=
  write (mlit "lookup_tree") lookup_tree_v BinaryRandomAccessLists_env_9
/- HOL4: update_tree_v =
  Recclosure (merge_env BinaryRandomAccessLists_env_10 init_env)
    [(«update_tree»,«v5»,
      Fun «v7»
        (Fun «v6»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «Leaf»)) [Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)])
                  (Con (SOME (Short «Leaf»)) [Var (Short «v7»)]) (Raise (Con (SOME (Short «Bind»)) [])));
               (Pcon (SOME (Short «Node»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                If
                  (App (Test (Compare Lt) IntT)
                     [Var (Short «v5»); App (Arith (Div RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)]])
                  (Con (SOME (Short «Node»))
                     [Var (Short «v4»);
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «update_tree»); Var (Short «v5»)]; Var (Short «v7»)];
                         Var (Short «v3»)]; Var (Short «v2»)])
                  (Con (SOME (Short «Node»))
                     [Var (Short «v4»); Var (Short «v3»);
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «update_tree»);
                               App (Arith Sub IntT)
                                 [Var (Short «v5»); App (Arith (Div RoundDown) IntT) [Var (Short «v4»); Lit (IntLit 2)]]];
                            Var (Short «v7»)]; Var (Short «v2»)]]))])))] «update_tree» -/
def update_tree_v : v :=
  Recclosure (merge_env BinaryRandomAccessLists_env_10 init_env) [((mlit "update_tree"), (mlit "v5"), ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Leaf"))) [ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal ast.IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Leaf"))) [ast.Var (Short (mlit "v7"))]) (ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))), (ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v5")), ast.App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]]) (ast.Con (some (Short (mlit "Node"))) [ast.Var (Short (mlit "v4")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "update_tree")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Node"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "update_tree")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v5")), ast.App (ast.Arith (ast.Div ast.RoundDown) ast.IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 2)]]], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v2"))]]))])))] (mlit "update_tree")
/- HOL4: BinaryRandomAccessLists_env_11 = write «update_tree» update_tree_v BinaryRandomAccessLists_env_10 -/
def BinaryRandomAccessLists_env_11 : sem_env v :=
  write (mlit "update_tree") update_tree_v BinaryRandomAccessLists_env_10
/- HOL4: update_1_v =
  Recclosure (merge_env BinaryRandomAccessLists_env_11 init_env)
    [(«update_1»,«v4»,
      Fun «v5»
        (Fun «v»
           (Mat (Var (Short «v»))
              [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
               (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                Mat (Var (Short «v3»))
                  [(Pcon (SOME (Short «Zero»)) [],
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Zero»)) [];
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «update_1»); Var (Short «v4»)]; Var (Short «v5»)];
                          Var (Short «v2»)]]);
                   (Pcon (SOME (Short «One»)) [Pvar «v1»],
                    If
                      (App (Test (Compare Lt) IntT) [Var (Short «v4»); App Opapp [Var (Short «size»); Var (Short «v1»)]])
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «One»))
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «update_tree»); Var (Short «v4»)]; Var (Short «v5»)];
                                Var (Short «v1»)]]; Var (Short «v2»)])
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «One»)) [Var (Short «v1»)];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «update_1»);
                                   App (Arith Sub IntT)
                                     [Var (Short «v4»); App Opapp [Var (Short «size»); Var (Short «v1»)]]];
                                Var (Short «v5»)]; Var (Short «v2»)]]))])])))] «update_1» -/
def update_1_v : v :=
  Recclosure (merge_env BinaryRandomAccessLists_env_11 init_env) [((mlit "update_1"), (mlit "v4"), ast.Fun (mlit "v5") (ast.Fun (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Zero"))) [], ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Zero"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "update_1")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]]), (ast.Pcon (some (Short (mlit "One"))) [ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Var (Short (mlit "v4")), ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v1"))]]) (ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "One"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "update_tree")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "One"))) [ast.Var (Short (mlit "v1"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "update_1")), ast.App (ast.Arith ast.Sub ast.IntT) [ast.Var (Short (mlit "v4")), ast.App ast.Opapp [ast.Var (Short (mlit "size")), ast.Var (Short (mlit "v1"))]]], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]]))])])))] (mlit "update_1")
/- HOL4: BinaryRandomAccessLists_env_12 = write «update_1» update_1_v BinaryRandomAccessLists_env_11 -/
def BinaryRandomAccessLists_env_12 : sem_env v :=
  write (mlit "update_1") update_1_v BinaryRandomAccessLists_env_11
/- HOL4: ∀ffi po.
    BinaryRandomAccessLists_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def BinaryRandomAccessLists_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 6, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    BinaryRandomAccessLists_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def BinaryRandomAccessLists_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    BinaryRandomAccessLists_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def BinaryRandomAccessLists_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 8, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_tail_code : ast.exp
  temp_size_code : ast.exp
  temp_link_code : ast.exp
  temp_is_empty_code : ast.exp
  temp_head_code : ast.exp
  temp_empty_code : ast.exp
  temp_cons_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: BinaryRandomAccessLists$@temp____tail_code____ : exp -/
def temp_tail_code : ast.exp := temporaryCode.temp_tail_code
/- HOL4: BinaryRandomAccessLists$@temp____size_code____ : exp -/
def temp_size_code : ast.exp := temporaryCode.temp_size_code
/- HOL4: BinaryRandomAccessLists$@temp____link_code____ : exp -/
def temp_link_code : ast.exp := temporaryCode.temp_link_code
/- HOL4: BinaryRandomAccessLists$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: BinaryRandomAccessLists$@temp____head_code____ : exp -/
def temp_head_code : ast.exp := temporaryCode.temp_head_code
/- HOL4: BinaryRandomAccessLists$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: BinaryRandomAccessLists$@temp____cons_code____ : exp -/
def temp_cons_code : ast.exp := temporaryCode.temp_cons_code

end BinaryRandomAccessLists

namespace Aux.M7PartB
open HOL mlstring ast «namespace» semanticPrimitives ml_prog BinaryRandomAccessLists
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem treeSizeEval {α : Type} (a : α → v → Prop) :
    Arrow (BINARYRANDOMACCESSLISTS_TREE_TYPE a) NUM size size_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env BinaryRandomAccessLists_env_1 init_env).c (Short (mlit "Leaf")) =
      some (1, TypeStamp (mlit "Leaf") 6 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env BinaryRandomAccessLists_env_1 init_env).c (Short (mlit "Node")) =
      some (3, TypeStamp (mlit "Node") 6 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | Leaf x =>
    obtain ⟨u,rfl,hu⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · exact Eval_Val_NUM _ 1
  | Node n l r =>
    obtain ⟨u,y,z,rfl,hu,hy,hz⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · apply Aux.M7PartB.readVar hu
        repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
end Aux.M7PartB

namespace BinaryRandomAccessLists
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α : Type}

/- HOL4: PRECONDITION (update_tree_side v5 v7 v6) ⊢
  (Eq NUM v5 ⟶ Eq a v7 ⟶ Eq (BINARYRANDOMACCESSLISTS_TREE_TYPE a) v6 ⟶ BINARYRANDOMACCESSLISTS_TREE_TYPE a) update_tree
  update_tree_v -/
theorem update_tree_v_thm [Nonempty α] (a : α → v → Prop) (v5 : Nat) (v7 : α) (v6 : tree α) :
    PRECONDITION (update_tree_side v5 v7 v6) →
    Arrow (ml_translator.Eq NUM v5) (Arrow (ml_translator.Eq a v7)
      (Arrow (ml_translator.Eq (BINARYRANDOMACCESSLISTS_TREE_TYPE a) v6)
        (BINARYRANDOMACCESSLISTS_TREE_TYPE a))) update_tree update_tree_v := by
  intro h
  induction v6 generalizing v5 with
  | Leaf x =>
    have he : v5 = 0 := by
      cases v5 with
      | zero => rfl
      | succ n => exact (h n rfl).elim
    subst v5
    intro i
    apply Aux.M7PartB.recAt
    rintro u ⟨e,hu⟩
    subst i
    apply Eval_Fun
    rintro v' y ⟨e,hy⟩
    subst y
    apply Eval_Fun
    rintro w t ⟨e,hw⟩
    subst t
    obtain ⟨z,rfl,hz⟩ := hw
    rw [update_tree, if_pos rfl]
    refine Aux.M7PartB.onLeaf (x0 := z) ?_ ?_ ?_ (Aux.M5PartA.ifBool
      (Eval_NUM_EQ _ _ _ 0 0 (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 0))
      (fun _ => Aux.M7PartB.con1 (t := TypeStamp (mlit "Leaf") 6 0)
        (Aux.M7PartB.readVar hy ?_) ?_ (fun r h => ⟨r,rfl,h⟩)) (fun hn => False.elim (hn rfl)))
    all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | Node n l r ihl ihr =>
    intro i
    apply Aux.M7PartB.recAt
    rintro u ⟨e,hu⟩
    subst i
    apply Eval_Fun
    rintro v' y ⟨e,hy⟩
    subst y
    apply Eval_Fun
    rintro w t ⟨e,hw⟩
    subst t
    obtain ⟨q,i,j,rfl,hq,hl,hr⟩ := hw
    rw [update_tree]
    refine Aux.M7PartB.onNode (x0 := q) (x1 := i) (x2 := j) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,Aux.M7PartB.litEq])
      (Aux.M5PartA.ifBool (Eval_NUM_LESS _ _ _ v5 (n/2) (Aux.M7PartB.readVar hu ?_)
        (Eval_NUM_DIV _ _ _ n 2 (Aux.M7PartB.readVar hq ?_) (Eval_Val_NUM _ 2)
          (by unfold PRECONDITION; decide))) ?_ ?_)
    all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
    · intro hp
      rw [if_pos hp]
      refine Aux.M7PartB.con3 (t := TypeStamp (mlit "Node") 6 1)
        (Aux.M7PartB.readVar hq ?_)
        (Eval_Arrow _ _ _ _ _ _ l
          (Eval_Arrow _ _ _ _ _ _ v7 (Eval_Arrow _ _ update_tree _ _ _ v5
            (Aux.M7PartB.readVar (ihl v5 (h.2.1 hp).2 ) ?_)
            (Eval_Eq _ _ NUM _ (Aux.M7PartB.readVar hu ?_)))
            (Eval_Eq _ _ a v7 (Aux.M7PartB.readVar hy ?_)))
          (Eval_Eq _ _ _ _ (Aux.M7PartB.readVar hl ?_)))
        (Aux.M7PartB.readVar hr ?_)
        ?_ (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · intro hp
      rw [if_neg hp]
      refine Aux.M7PartB.con3 (t := TypeStamp (mlit "Node") 6 1)
        (Aux.M7PartB.readVar hq ?_)
        (Aux.M7PartB.readVar hl ?_)
        (Eval_Arrow _ _ _ _ _ _ r
          (Eval_Arrow _ _ _ _ _ _ v7 (Eval_Arrow _ _ update_tree _ _ _ (v5-n/2)
            (Aux.M7PartB.readVar (ihr (v5-n/2) (h.2.2 hp).1.1.2 ) ?_)
            (Eval_Eq _ _ NUM _ (Eval_NUM_SUB _ _ _ (n/2) v5 (Aux.M7PartB.readVar hu ?_)
              (Eval_NUM_DIV _ _ _ n 2 (Aux.M7PartB.readVar hq ?_) (Eval_Val_NUM _ 2)
                (by unfold PRECONDITION; decide)) (Nat.le_of_not_gt hp))))
            (Eval_Eq _ _ a v7 (Aux.M7PartB.readVar hy ?_)))
          (Eval_Eq _ _ _ _ (Aux.M7PartB.readVar hr ?_)))
        ?_ (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: PRECONDITION (update_1_side v4 v5 v) ⊢
  (Eq NUM v4 ⟶ Eq a v5 ⟶ Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) v ⟶
 LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) update update_1_v -/
theorem update_1_v_thm [Nonempty α] (a : α → v → Prop) (v4 : Nat) (v5 : α) (v0 : List (digit α)) :
    PRECONDITION (update_1_side v4 v5 v0) →
    Arrow (ml_translator.Eq NUM v4) (Arrow (ml_translator.Eq a v5)
      (Arrow (ml_translator.Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) v0)
        (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)))) update update_1_v := by
  intro h
  induction v0 generalizing v4 with
  | nil => simp [PRECONDITION,update_1_side] at h
  | cons d ts ih =>
    intro i
    apply recAt
    rintro u ⟨e,hu⟩
    subst i
    apply Eval_Fun
    rintro v' y ⟨e,hy⟩
    subst y
    apply Eval_Fun
    rintro w xs ⟨e,hw⟩
    subst xs
    obtain ⟨z,t,rfl,hz,ht⟩ := hw
    refine consCase (x := z) (xs := t) ?_ ?_ (by apply litNe; decide) ?_ ?_
    all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
    cases d with
    | Zero =>
      rw [BINARYRANDOMACCESSLISTS_DIGIT_TYPE] at hz
      subst z
      rw [update]
      refine onZero ?_ ?_ ?_ (consList
        (con0 (t := TypeStamp (mlit "Zero") 7 0) ?_ rfl)
        (Eval_Arrow _ _ _ _ _ _ ts
            (Eval_Arrow _ _ _ _ _ _ v5
              (Eval_Arrow _ _ update _ _ _ v4 (readVar (ih v4 h.2) ?_)
                (Eval_Eq _ _ NUM _ (readVar hu ?_)))
              (Eval_Eq _ _ a v5 (readVar hy ?_)))
            (Eval_Eq _ _ _ ts (readVar ht ?_))) ?_)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    | One tr =>
      obtain ⟨r,rfl,hr⟩ := hz
      rw [update]
      refine onOne (x0 := r) ?_ ?_ ?_
        (Aux.M5PartA.ifBool (Eval_NUM_LESS _ _ _ v4 (size tr) (readVar hu ?_)
          (Eval_Arrow _ _ size _ _ _ tr (readVar (treeSizeEval a) ?_) (readVar hr ?_))) ?_ ?_)
      all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
      · intro hp
        rw [if_pos hp]
        refine consList (con1 (t := TypeStamp (mlit "One") 7 1)
          (Eval_Arrow _ _ _ _ _ _ tr
            (Eval_Arrow _ _ _ _ _ _ v5
              (Eval_Arrow _ _ update_tree _ _ _ v4 (readVar (update_tree_v_thm a v4 v5 tr (h.1 hp)) ?_)
                (Eval_Eq _ _ NUM _ (readVar hu ?_)))
              (Eval_Eq _ _ a v5 (readVar hy ?_)))
            (Eval_Eq _ _ _ tr (readVar hr ?_)))
          ?_ (fun q hq => ⟨q,rfl,hq⟩)) (readVar ht ?_) ?_
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
      · intro hp
        rw [if_neg hp]
        refine consList (con1 (t := TypeStamp (mlit "One") 7 1)
          (readVar hr ?_) ?_ (fun q hq => ⟨q,rfl,hq⟩))
          (Eval_Arrow _ _ _ _ _ _ ts
            (Eval_Arrow _ _ _ _ _ _ v5
              (Eval_Arrow _ _ update _ _ _ (v4-size tr) (readVar (ih _ (h.2 hp).1.2) ?_)
                (Eval_Eq _ _ NUM _ (Eval_NUM_SUB _ _ _ (size tr) v4 (readVar hu ?_)
                  (Eval_Arrow _ _ size _ _ _ tr (readVar (treeSizeEval a) ?_) (readVar hr ?_)) (h.2 hp).2)))
              (Eval_Eq _ _ a v5 (readVar hy ?_)))
            (Eval_Eq _ _ _ ts (readVar ht ?_))) ?_
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: PRECONDITION (uncons_tree_side v) ⊢
  (Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) v ⟶
 PAIR_TYPE (BINARYRANDOMACCESSLISTS_TREE_TYPE a) (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a))) uncons_tree
  uncons_tree_v -/
theorem uncons_tree_v_thm [Nonempty α] (a : α → v → Prop) (v0 : List (digit α)) :
    PRECONDITION (uncons_tree_side v0) →
    Arrow (ml_translator.Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) v0)
      (PAIR_TYPE (BINARYRANDOMACCESSLISTS_TREE_TYPE a) (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)))
      uncons_tree uncons_tree_v := by
  intro h
  induction v0 with
  | nil => simp [PRECONDITION,uncons_tree_side] at h
  | cons digit ts ih =>
    intro xs
    apply Aux.M7PartB.recAt
    rintro w ⟨e,hw⟩
    subst xs
    obtain ⟨z,t,rfl,hz,ht⟩ := hw
    refine Aux.M7PartB.consCase (x := z) (xs := t) ?_ ?_ (by apply Aux.M7PartB.litNe; decide) ?_ ?_
    all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
    cases digit with
    | One x =>
      obtain ⟨u,rfl,hu⟩ := hz
      refine Aux.M7PartB.onOne (x0 := u) ?_ ?_ ?_ ?_
      all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
      cases ts with
      | nil =>
        rw [LIST_TYPE] at ht
        subst t
        rw [uncons_tree]
        refine Aux.M7PartB.nilCase ?_ ?_ ?_
          (Aux.M7PartB.pair (Aux.M7PartB.readVar hu ?_) (Aux.M7PartB.nilList _ ?_))
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
      | cons y ys =>
        obtain ⟨i,j,rfl,hi,hj⟩ := ht
        rw [uncons_tree]
        refine Aux.M7PartB.consCase (x := i) (xs := j) ?_ ?_ (by apply Aux.M7PartB.litNe; decide) ?_
          (Aux.M7PartB.pair (Aux.M7PartB.readVar hu ?_)
            (Aux.M7PartB.consList (Aux.M7PartB.con0 (t := TypeStamp (mlit "Zero") 7 0) ?_ rfl)
              (Aux.M7PartB.consList (Aux.M7PartB.readVar hi ?_) (Aux.M7PartB.readVar hj ?_) ?_) ?_))
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    | Zero =>
      rw [BINARYRANDOMACCESSLISTS_DIGIT_TYPE] at hz
      subst z
      rw [uncons_tree]
      refine Aux.M7PartB.onZero ?_ ?_ ?_ (Aux.M7PartB.pairMatch
        (Eval_Arrow _ _ uncons_tree _ _ _ ts (Aux.M7PartB.readVar (ih h.1.2) ?_)
          (Eval_Eq _ _ _ ts (Aux.M7PartB.readVar ht ?_))) (by apply Aux.M7PartB.litNe; decide) ?_)
      all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
      intro u w hu hw
      obtain ⟨tr,rest,he⟩ : ∃ tr rest, uncons_tree ts = (tr,rest) := ⟨_,_,rfl⟩
      rw [he] at hu hw ⊢
      cases tr with
      | Leaf x => exact (h.2 _ _ he x rfl).elim
      | Node n l r =>
        obtain ⟨q,i,j,rfl,hq,hi,hj⟩ := hu
        refine Aux.M7PartB.onNode (x0 := q) (x1 := i) (x2 := j) ?_ ?_ ?_
          (by simp +decide [ALL_DISTINCT,Aux.M7PartB.litEq])
          (Aux.M7PartB.pair (Aux.M7PartB.readVar hi ?_)
            (Aux.M7PartB.consList
              (Aux.M7PartB.con1 (t := TypeStamp (mlit "One") 7 1)
                (Aux.M7PartB.readVar hj ?_) ?_ (fun y hy => ⟨y,rfl,hy⟩))
              (Aux.M7PartB.readVar hw ?_) ?_))
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: PRECONDITION (tail_side v4) ⊢
  (Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) v4 ⟶ LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) tail
  tail_v -/
theorem tail_v_thm [Nonempty α] (a : α → v → Prop) (v4 : List (digit α)) :
    PRECONDITION (tail_side v4) →
    Arrow (ml_translator.Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) v4)
      (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) tail tail_v := by
  intro h
  apply Aux.M7PartB.closure
  rintro xs w ⟨e,hw⟩
  subst xs
  refine Aux.M5PartA.letEval
    (Eval_Arrow _ _ uncons_tree _ _ _ v4 (Aux.M7PartB.readVar (uncons_tree_v_thm a v4 h) ?_)
      (Eval_Eq _ _ _ v4 (Aux.M7PartB.readVar hw ?_))) ?_
  all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
  intro u hu
  refine Aux.M7PartB.pairMatch (Aux.M7PartB.readVar hu ?_) (by apply Aux.M7PartB.litNe; decide) ?_
  · apply Aux.M7PartB.hit
  intro x y hx hy
  apply Aux.M7PartB.readVar hy
  apply Aux.M7PartB.hit

/- HOL4: (BINARYRANDOMACCESSLISTS_TREE_TYPE a ⟶ NUM) size size_v -/
theorem size_v_thm (a : α → v → Prop) :
    Arrow (BINARYRANDOMACCESSLISTS_TREE_TYPE a) NUM size size_v := by
  exact Aux.M7PartB.treeSizeEval a

/- HOL4: PRECONDITION (lookup_tree_side v5 v6) ⊢
  (Eq NUM v5 ⟶ Eq (BINARYRANDOMACCESSLISTS_TREE_TYPE a) v6 ⟶ a) lookup_tree lookup_tree_v -/
theorem lookup_tree_v_thm [Nonempty α] (a : α → v → Prop) (v5 : Nat) (v6 : tree α) :
    PRECONDITION (lookup_tree_side v5 v6) →
    Arrow (ml_translator.Eq NUM v5)
      (Arrow (ml_translator.Eq (BINARYRANDOMACCESSLISTS_TREE_TYPE a) v6) a)
      lookup_tree lookup_tree_v := by
  intro h
  induction v6 generalizing v5 with
  | Leaf x =>
    have he : v5 = 0 := by
      exact Classical.byContradiction h
    subst v5
    intro i
    apply Aux.M7PartB.recAt
    rintro u ⟨e,hu⟩
    subst i
    apply Eval_Fun
    rintro w t ⟨e,hw⟩
    subst t
    obtain ⟨z,rfl,hz⟩ := hw
    rw [lookup_tree, if_pos rfl]
    refine Aux.M7PartB.onLeaf (x0 := z) ?_ ?_ ?_ (Aux.M5PartA.ifBool
      (Eval_NUM_EQ _ _ _ 0 0 (Aux.M7PartB.readVar hu ?_) (Eval_Val_NUM _ 0))
      (fun _ => Aux.M7PartB.readVar hz ?_) (fun hn => False.elim (hn rfl)))
    all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  | Node n l r ihl ihr =>
    intro i
    apply Aux.M7PartB.recAt
    rintro u ⟨e,hu⟩
    subst i
    apply Eval_Fun
    rintro w t ⟨e,hw⟩
    subst t
    obtain ⟨q,i,j,rfl,hq,hl,hr⟩ := hw
    rw [lookup_tree]
    refine Aux.M7PartB.onNode (x0 := q) (x1 := i) (x2 := j) ?_ ?_ ?_
      (by simp +decide [ALL_DISTINCT,Aux.M7PartB.litEq])
      (Aux.M5PartA.ifBool (Eval_NUM_LESS _ _ _ v5 (n/2) (Aux.M7PartB.readVar hu ?_)
        (Eval_NUM_DIV _ _ _ n 2 (Aux.M7PartB.readVar hq ?_) (Eval_Val_NUM _ 2)
          (by unfold PRECONDITION; decide))) ?_ ?_)
    all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
    · intro hp
      rw [if_pos hp]
      refine (Eval_Arrow _ _ _ _ _ _ l
          (Eval_Arrow _ _ lookup_tree _ _ _ v5
            (Aux.M7PartB.readVar (ihl v5 (h.2.1 hp).2 ) ?_)
            (Eval_Eq _ _ NUM _ (Aux.M7PartB.readVar hu ?_)))
          (Eval_Eq _ _ _ _ (Aux.M7PartB.readVar hl ?_)))
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    · intro hp
      rw [if_neg hp]
      refine (Eval_Arrow _ _ _ _ _ _ r
          (Eval_Arrow _ _ lookup_tree _ _ _ (v5-n/2)
            (Aux.M7PartB.readVar (ihr (v5-n/2) (h.2.2 hp).1.2 ) ?_)
            (Eval_Eq _ _ NUM _ (Eval_NUM_SUB _ _ _ (n/2) v5 (Aux.M7PartB.readVar hu ?_)
              (Eval_NUM_DIV _ _ _ n 2 (Aux.M7PartB.readVar hq ?_) (Eval_Val_NUM _ 2)
                (by unfold PRECONDITION; decide)) (Nat.le_of_not_gt hp))))
          (Eval_Eq _ _ _ _ (Aux.M7PartB.readVar hr ?_)))
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (BINARYRANDOMACCESSLISTS_TREE_TYPE a ⟶ BINARYRANDOMACCESSLISTS_TREE_TYPE a ⟶ BINARYRANDOMACCESSLISTS_TREE_TYPE a) link
  link_v -/
theorem link_v_thm (a : α → v → Prop) :
    Arrow (BINARYRANDOMACCESSLISTS_TREE_TYPE a) (Arrow (BINARYRANDOMACCESSLISTS_TREE_TYPE a)
      (BINARYRANDOMACCESSLISTS_TREE_TYPE a)) link link_v := by
  apply Aux.M7PartB.closure
  intro x u hx
  apply Eval_Fun
  intro w y hy
  refine Aux.M7PartB.con3 (t := TypeStamp (mlit "Node") 6 1)
    (Eval_NUM_ADD _ _ _ (size x) (size y) ?_ ?_)
    (Aux.M7PartB.readVar hx ?_) (Aux.M7PartB.readVar hy ?_) ?_ ?_
  · refine Eval_Arrow _ _ size _ _ _ x (Aux.M7PartB.readVar (size_v_thm a) ?_)
      (Aux.M7PartB.readVar hx ?_)
    all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  · refine Eval_Arrow _ _ size _ _ _ y (Aux.M7PartB.readVar (size_v_thm a) ?_)
      (Aux.M7PartB.readVar hy ?_)
    all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  · repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  · exact fun z l r hz hl hr => ⟨z,l,r,rfl,hz,hl,hr⟩

/- HOL4: (LIST_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) BOOL is_empty is_empty_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env BinaryRandomAccessLists_env init_env).c (Short (mlit "[]")) =
      some (0, TypeStamp (mlit "[]") 1 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env BinaryRandomAccessLists_env init_env).c (Short (mlit "::")) =
      some (2, TypeStamp (mlit "::") 1 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | nil =>
    rw [LIST_TYPE] at hw
    subst w
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · exact Eval_Val_BOOL_T _
  | cons x xs =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hw
    apply Aux.M7PartB.casesVar
    intro st
    constructor
    · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
    · apply Exists.intro
      apply Exists.intro
      constructor
      · intro j
        simp +decide [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
          Aux.M7PartB.litEq, pmatch, pmatch_list, write, h0, h1, same_type, same_ctor, LENGTH]
        rfl
      · exact Eval_Val_BOOL_F _

/- HOL4: PRECONDITION (head_side v7) ⊢
  (Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) v7 ⟶ a) head head_v -/
theorem head_v_thm [Nonempty α] (a : α → v → Prop) (v7 : List (digit α)) :
    PRECONDITION (head_side v7) →
    Arrow (ml_translator.Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) v7) a
      head head_v := by
  intro h
  apply Aux.M7PartB.closure
  rintro xs w ⟨e,hw⟩
  subst xs
  obtain ⟨tr,rest,he⟩ : ∃ tr rest, uncons_tree v7 = (tr,rest) := ⟨_,_,rfl⟩
  refine Aux.M7PartB.pairMatch
    (Eval_Arrow _ _ uncons_tree _ _ _ v7 (Aux.M7PartB.readVar (uncons_tree_v_thm a v7 (h tr rest).1) ?_)
      (Eval_Eq _ _ _ v7 (Aux.M7PartB.readVar hw ?_))) (by apply Aux.M7PartB.litNe; decide) ?_
  all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
  intro u t hu ht
  unfold head
  rw [he] at hu ⊢
  cases tr with
  | Node n l r => exact ((h _ _).2 he n l r rfl).elim
  | Leaf x =>
    obtain ⟨z,rfl,hz⟩ := hu
    refine Aux.M7PartB.onLeaf (x0 := z) ?_ ?_ ?_ (Aux.M7PartB.readVar hz ?_)
    all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: LIST_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : LIST_TYPE a empty empty_v := by
  rfl

end BinaryRandomAccessLists

namespace Aux.M7PartB
open HOL mlstring ast «namespace» semanticPrimitives ml_prog BinaryRandomAccessLists
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem consTreeEval {α : Type} (a : α → v → Prop) :
    Arrow (BINARYRANDOMACCESSLISTS_TREE_TYPE a)
      (Arrow (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a))
        (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a))) cons_tree cons_tree_v := by
  have loop : ∀ ts, Arrow (BINARYRANDOMACCESSLISTS_TREE_TYPE a)
      (Arrow (ml_translator.Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) ts)
        (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a))) cons_tree cons_tree_v := by
    intro ts
    induction ts with
    | nil =>
      intro x
      apply recAt
      intro u hu
      apply Eval_Fun
      rintro w ys ⟨rfl,hw⟩
      rw [LIST_TYPE] at hw
      subst w
      rw [cons_tree]
      refine nilCase ?_ ?_ ?_ (consList
        (con1 (t := TypeStamp (mlit "One") 7 1) (readVar hu ?_) ?_
          (fun y hy => ⟨y,rfl,hy⟩)) (nilList _ ?_) ?_)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
    | cons digit ts ih =>
      intro x
      apply recAt
      intro u hu
      apply Eval_Fun
      rintro w ys ⟨rfl,hw⟩
      obtain ⟨z,t,rfl,hz,ht⟩ := hw
      refine consCase (x := z) (xs := t) ?_ ?_ (by apply litNe; decide) ?_ ?_
      all_goals try (solve | repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide))
      cases digit with
      | Zero =>
        rw [BINARYRANDOMACCESSLISTS_DIGIT_TYPE] at hz
        subst z
        rw [cons_tree]
        refine onZero ?_ ?_ ?_ (consList
          (con1 (t := TypeStamp (mlit "One") 7 1) (readVar hu ?_) ?_
            (fun y hy => ⟨y,rfl,hy⟩)) (readVar ht ?_) ?_)
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
      | One y =>
        obtain ⟨r,rfl,hr⟩ := hz
        rw [cons_tree]
        refine onOne (x0 := r) ?_ ?_ ?_ (consList
          (con0 (t := TypeStamp (mlit "Zero") 7 0) ?_ rfl)
          (Eval_Arrow _ _ _ _ _ _ ts
            (Eval_Arrow _ _ cons_tree _ _ _ (link x y) (readVar ih ?_)
              (Eval_Arrow _ _ _ _ _ _ y
                (Eval_Arrow _ _ link _ _ _ x (readVar (link_v_thm a) ?_) (readVar hu ?_))
                (readVar hr ?_)))
            (Eval_Eq _ _ _ ts (readVar ht ?_))) ?_)
        all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  apply mapArrow (collect (R := fun ts =>
    Arrow (ml_translator.Eq (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) ts)
      (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a))) loop)
  intro x w h
  exact unrestricted h
end Aux.M7PartB

namespace BinaryRandomAccessLists
open HOL mlstring ast «namespace» semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α : Type}

/- HOL4: (a ⟶ LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a) ⟶ LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) cons cons_v -/
theorem cons_v_thm (a : α → v → Prop) :
    Arrow a (Arrow (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a))
      (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a))) cons cons_v := by
  apply closure
  intro x u hx
  apply Eval_Fun
  intro w xs hw
  refine Eval_Arrow _ _ _ _ _ _ xs
    (Eval_Arrow _ _ cons_tree _ _ _ (Leaf x) (readVar (consTreeEval a) ?_)
      (con1 (t := TypeStamp (mlit "Leaf") 6 0) (readVar hx ?_) ?_
        (fun y hy => ⟨y,rfl,hy⟩))) (readVar hw ?_)
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: (BINARYRANDOMACCESSLISTS_TREE_TYPE a ⟶ LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a) ⟶
 LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a)) cons_tree cons_tree_v -/
theorem cons_tree_v_thm (a : α → v → Prop) :
    Arrow (BINARYRANDOMACCESSLISTS_TREE_TYPE a)
      (Arrow (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a))
        (LIST_TYPE (BINARYRANDOMACCESSLISTS_DIGIT_TYPE a))) cons_tree cons_tree_v := by
  exact consTreeEval a

end BinaryRandomAccessLists

