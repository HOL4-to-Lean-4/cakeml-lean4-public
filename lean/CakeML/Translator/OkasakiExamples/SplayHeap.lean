-- Translation of CakeML `translator/okasaki-examples/SplayHeapScript.sml` (milestone 7).
import CakeML.Translator.OkasakiExamples.OkasakiMisc
import CakeML.Prelude.BagExtra
import CakeML.Basis.ListProg
import CakeML.Aux.M7PartD.Pairs
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace SplayHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: Datatype:
  heap = Empty | Tree heap 'a heap -/
inductive heap (α : Type) where
  | Empty : heap α
  | Tree : (heap α) → α → (heap α) → heap α
instance {α : Type} : Nonempty (heap α) := ⟨.Empty⟩
export heap (Empty Tree)
/- HOL4: (∀v f. heap_CASE Empty v f = v) ∧ ∀a0 a1 a2 v f. heap_CASE (Tree a0 a1 a2) v f = f a0 a1 a2 -/
def heap_CASE {α ρ : Type} : heap α → (ρ) → ((heap α) → α → (heap α) → ρ) → ρ
  | .Empty, v, f => v
  | .Tree a0 a1 a2, v, f => f a0 a1 a2
/- HOL4: (∀f0. heap_size f0 Empty = 0) ∧
  ∀f0 a0 a1 a2. heap_size f0 (Tree a0 a1 a2) = 1 + heap_size f0 a0 + f0 a1 + heap_size f0 a2 -/
def heap_size  {α : Type} (f0 : α → Nat) : heap α → Nat
  | .Empty => 0
  | .Tree a0 a1 a2 => ((1 + (heap_size f0 a0)) + (f0 a1)) + (heap_size f0 a2)
/- HOL4: heapMAP f Empty = Empty ∧ heapMAP f (Tree a0 a1 a2) = Tree (heapMAP f a0) (f a1) (heapMAP f a2) -/
def heapMAP {α β : Type} (f : α → β) : heap α → heap β
  | .Empty => Empty
  | .Tree a0 a1 a2 => Tree (heapMAP f a0) (f a1) (heapMAP f a2)
/- HOL4: heapSET Empty = ∅ ∧ heapSET (Tree a0 a1 a2) = a1 INSERT heapSET a0 ∪ heapSET a2 -/
def heapSET {α : Type} : heap α → set α
  | .Empty => EMPTY
  | .Tree a0 a1 a2 => INSERT a1 (UNION (heapSET a0) (heapSET a2))
/- HOL4: heapREL = (λR x y. ∃z. (∀p. p ∈ heapSET z ⇒ R (FST p) (SND p)) ∧ heapMAP FST z = x ∧ heapMAP SND z = y) -/
def heapREL {α β : Type} (R : α → β → Prop) (x : heap α) (y : heap β) : Prop :=
  ∃ z : heap (α × β), (∀ p, p ∈ heapSET z → R p.1 p.2) ∧ heapMAP Prod.fst z = x ∧ heapMAP Prod.snd z = y
def Aux.heap_from {α : Type} : Unit ⊕ ((heap α) × α × (heap α)) → heap α
  | .inl () => .Empty 
  | .inr ((x0, x1, x2)) => .Tree x0 x1 x2
def Aux.heap_layerSET {α : Type} : Unit ⊕ ((heap α) × α × (heap α)) → set α
  | .inl () => EMPTY
  | .inr ((x0, x1, x2)) => (UNION (UNION (heapSET x0) (INSERT x1 EMPTY)) (heapSET x2))
/- HOL4: ∀f af. heapMAP f (heap_CONS af) = heap_CONS (SUM_MAP I (heapMAP f ## f ## heapMAP f) af) -/
/- HOL4: ∀af.
    heapSET (heap_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
       setR) af ∪
    BIGUNION
      (IMAGE heapSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘
             setR) af)) -/
structure Aux.heapLayer where
  pack : {α : Type} → Unit ⊕ ((heap α) × α × (heap α)) → heap α
  natural : ∀ {α β : Type} (f : α → β) (x : Unit ⊕ ((heap α) × α × (heap α))),
    heapMAP f (pack x) = pack ((Sum.map _root_.id (Prod.map (heapMAP f) (Prod.map f (heapMAP f)))) x)
  support : ∀ {α : Type} (x : Unit ⊕ ((heap α) × α × (heap α))), heapSET (pack x) = Aux.heap_layerSET x
def Aux.heap_layer : Aux.heapLayer :=
  Classical.choice ⟨⟨Aux.heap_from, by
    intro α β f x
    rcases x with ⟨⟩ | ⟨x0, x1, x2⟩ <;> simp [Aux.heap_from, heapMAP, Prod.map, Sum.map], by
    intro α x
    rcases x with ⟨⟩ | ⟨x0, x1, x2⟩ <;> (funext y; simp [Aux.heap_from, heapSET, Aux.heap_layerSET, UNION, INSERT, EMPTY, or_comm, or_left_comm, or_assoc])⟩⟩
/- HOL4: ∀f af. heapMAP f (heap_CONS af) = heap_CONS (SUM_MAP I (heapMAP f ## f ## heapMAP f) af) -/
def heap_CONS {α : Type} : Unit ⊕ ((heap α) × α × (heap α)) → heap α := Aux.heap_layer.pack

/- HOL4: heap_to_bag Empty = {||} ∧ ∀h1 x h2. heap_to_bag (Tree h1 x h2) = BAG_INSERT x (heap_to_bag h1 ⊎ heap_to_bag h2) -/
def heap_to_bag : heap α → bag α
  | .Empty => EMPTY_BAG
  | .Tree h1 x h2 => BAG_INSERT x (BAG_UNION (heap_to_bag h1) (heap_to_bag h2))
/- HOL4: (∀get_key leq. is_heap_ordered get_key leq Empty ⇔ T) ∧
  ∀get_key leq h1 x h2.
    is_heap_ordered get_key leq (Tree h1 x h2) ⇔
    is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2 ∧
    BAG_EVERY (λy. leq (get_key y) (get_key x)) (heap_to_bag h1) ∧
    BAG_EVERY (λy. leq (get_key x) (get_key y)) (heap_to_bag h2) -/
def is_heap_ordered (get_key : α → β) (leq : β → β → Prop) : heap α → Prop
  | .Empty => True
  | .Tree h1 x h2 => (is_heap_ordered get_key leq h1) ∧ ((is_heap_ordered get_key leq h2) ∧ ((BAG_EVERY (fun y => leq (get_key y) (get_key x)) (heap_to_bag h1)) ∧ (BAG_EVERY (fun y => leq (get_key x) (get_key y)) (heap_to_bag h2))))
/- HOL4: empty = Empty -/
def empty : heap α :=
  Empty
/- HOL4: (is_empty Empty ⇔ T) ∧ (is_empty (Tree v v1 v2) ⇔ F) -/
def is_empty : heap α → Prop
  | .Empty => True
  | .Tree v v1 v2 => False
/- HOL4: (∀pivot leq get_key. partition get_key leq pivot Empty = (Empty,Empty)) ∧
  ∀x pivot leq get_key b a.
    partition get_key leq pivot (Tree a x b) =
    if leq (get_key x) (get_key pivot) then
      case b of
        Empty => (Tree a x b,Empty)
      | Tree b1 y b2 =>
        if leq (get_key y) (get_key pivot) then
          (let (small,big) = partition get_key leq pivot b2 in (Tree (Tree a x b1) y small,big))
        else (let (small,big) = partition get_key leq pivot b1 in (Tree a x small,Tree big y b2))
    else
      case a of
        Empty => (Empty,Tree a x b)
      | Tree a1 y a2 =>
        if leq (get_key y) (get_key pivot) then
          (let (small,big) = partition get_key leq pivot a2 in (Tree a1 y small,Tree big x b))
        else (let (small,big) = partition get_key leq pivot a1 in (small,Tree big y (Tree a2 x b))) -/
def partition (get_key : α → β) (leq : β → β → Prop) (pivot : α) : heap α → heap α × heap α
  | .Empty => (Empty, Empty)
  | .Tree a x b => if leq (get_key x) (get_key pivot) then match b with | .Empty => (Tree a x b, Empty) | .Tree b1 y b2 => if leq (get_key y) (get_key pivot) then let (small, big) := partition get_key leq pivot b2; (Tree (Tree a x b1) y small, big) else let (small, big) := partition get_key leq pivot b1; (Tree a x small, Tree big y b2)  else match a with | .Empty => (Empty, Tree a x b) | .Tree a1 y a2 => if leq (get_key y) (get_key pivot) then let (small, big) := partition get_key leq pivot a2; (Tree a1 y small, Tree big x b) else let (small, big) := partition get_key leq pivot a1; (small, Tree big y (Tree a2 x b)) 
termination_by h => sizeOf h

/- HOL4: !get_key leq p h1 h2 h3.
  ((h2,h3) = partition get_key leq p h1)
  ⇒
  heap_size f h2 ≤ heap_size f h1 ∧ heap_size f h3 ≤ heap_size f h1 -/
theorem partition_size (f : α → Nat) :
    ∀ (get_key : α → β) (leq : β → β → Prop) (p : α) (h1 h2 h3 : heap α),
    (h2, h3) = partition get_key leq p h1 →
    heap_size f h2 ≤ heap_size f h1 ∧ heap_size f h3 ≤ heap_size f h1 := by
  intro k r p h
  fun_induction partition k r p h <;> intro a b e <;> cases e
  all_goals simp only [heap_size] at * <;> grind

/- HOL4: ∀get_key leq x t. insert get_key leq x t = (let (a,b) = partition get_key leq x t in Tree a x b) -/
def insert (get_key : α → β) (leq : β → β → Prop) (x : α) (t : heap α) : heap α :=
  let (a, b) := partition get_key leq x t; Tree a x b

/-- `partition` keeps the number of nodes; needed for the termination of `merge` -/
theorem Aux.partition_size (get_key : α → β) (leq : β → β → Prop) (pivot : α) (h : heap α) :
    heap_size (fun _ => 0) (partition get_key leq pivot h).1 + heap_size (fun _ => 0) (partition get_key leq pivot h).2
      = heap_size (fun _ => 0) h := by
  fun_induction partition get_key leq pivot h <;> simp_all [heap_size] <;> omega
/- HOL4: (∀leq h2 get_key. merge get_key leq Empty h2 = h2) ∧
  ∀x leq h2 get_key b a.
    merge get_key leq (Tree a x b) h2 =
    (let (ta,tb) = partition get_key leq x h2 in Tree (merge get_key leq ta a) x (merge get_key leq tb b)) -/
def merge (get_key : α → β) (leq : β → β → Prop) : heap α → heap α → heap α
  | .Empty, h2 => h2
  | .Tree a x b, h2 =>
    match _h : partition get_key leq x h2 with
    | (ta, tb) => Tree (merge get_key leq ta a) x (merge get_key leq tb b)
termination_by h1 h2 => heap_size (fun _ => 0) h1 + heap_size (fun _ => 0) h2
decreasing_by
  all_goals
    have hp := Aux.partition_size get_key leq x h2
    rw [_h] at hp
    simp only [heap_size] at hp ⊢
    omega

/- HOL4: find_min =
  WFREC (@R. WF R ∧ ∀b x v5 v4 v3. R (Tree v3 v4 v5) (Tree (Tree v3 v4 v5) x b))
    (λfind_min a'.
       case a' of Empty => ARB | Tree Empty x b => I x | Tree (Tree v6 v7 v8) x b => I (find_min (Tree v6 v7 v8))) -/
/- HOL4: (∀x b. find_min (Tree Empty x b) = x) ∧ ∀x v5 v4 v3 b. find_min (Tree (Tree v3 v4 v5) x b) = find_min (Tree v3 v4 v5) -/
def find_min [Nonempty α] : heap α → α
  | .Tree .Empty x b => x
  | .Tree (.Tree v3 v4 v5) x b => find_min (Tree v3 v4 v5)
  | .Empty => ARB
/- HOL4: delete_min =
  WFREC (@R. WF R ∧ ∀c y b x v8 v7 v6. R (Tree v6 v7 v8) (Tree (Tree (Tree v6 v7 v8) x b) y c))
    (λdelete_min a'.
       case a' of
         Empty => ARB
       | Tree Empty x b => I b
       | Tree (Tree Empty x' b') x b => I (Tree b' x b)
       | Tree (Tree (Tree v9 v10 v11) x' b') x b => I (Tree (delete_min (Tree v9 v10 v11)) x' (Tree b' x b))) -/
/- HOL4: (∀x b. delete_min (Tree Empty x b) = b) ∧ (∀y x c b. delete_min (Tree (Tree Empty x b) y c) = Tree b y c) ∧
  ∀y x v8 v7 v6 c b. delete_min (Tree (Tree (Tree v6 v7 v8) x b) y c) = Tree (delete_min (Tree v6 v7 v8)) x (Tree b y c) -/
def delete_min : heap α → heap α
  | .Tree .Empty x b => b
  | .Tree (.Tree .Empty x b) y c => Tree b y c
  | .Tree (.Tree (.Tree v6 v7 v8) x b) y c => Tree (delete_min (Tree v6 v7 v8)) x (Tree b y c)
  | .Empty => ARB
/- HOL4: ∀a0.
    find_min_side a0 ⇔
    ((∃x1_b_ x. a0 = Tree Empty x x1_b_) ∨ ∃x5_b_ x x4_v5_ x3_v4_ x2_v3_. a0 = Tree (Tree x2_v3_ x3_v4_ x4_v5_) x x5_b_) ∧
    ∀x11_v6_ x10_v5_ x9_v4_.
      (a0 = Empty ⇒ F) ∧
      (a0 = Tree x11_v6_ x10_v5_ x9_v4_ ⇒
       ∀x8_v3_ x7_v2_ x6_v1_. x11_v6_ = Tree x8_v3_ x7_v2_ x6_v1_ ⇒ T ∧ find_min_side (Tree x8_v3_ x7_v2_ x6_v1_)) -/
def find_min_side : heap α → Prop
  | .Empty => False
  | .Tree .Empty _ _ => True
  | .Tree (.Tree v3 v4 v5) _ _ => True ∧ find_min_side (.Tree v3 v4 v5)
/- HOL4: ∀a0.
    delete_min_side a0 ⇔
    ((∃x1_b_ x. a0 = Tree Empty x x1_b_) ∨ (∃x3_b_ x x2_b'_ x'. a0 = Tree (Tree Empty x' x2_b'_) x x3_b_) ∨
     ∃x8_b_ x x7_b'_ x' x6_v8_ x5_v7_ x4_v6_. a0 = Tree (Tree (Tree x4_v6_ x5_v7_ x6_v8_) x' x7_b'_) x x8_b_) ∧
    ∀x17_v9_ x16_v8_ x15_v7_.
      (a0 = Empty ⇒ F) ∧
      (a0 = Tree x17_v9_ x16_v8_ x15_v7_ ⇒
       ∀x14_v6_ x13_v5_ x12_v4_.
         x17_v9_ = Tree x14_v6_ x13_v5_ x12_v4_ ⇒
         ∀x11_v3_ x10_v2_ x9_v1_.
           x14_v6_ = Tree x11_v3_ x10_v2_ x9_v1_ ⇒ T ∧ delete_min_side (Tree x11_v3_ x10_v2_ x9_v1_)) -/
def delete_min_side : heap α → Prop
  | .Empty => False
  | .Tree .Empty _ _ => True
  | .Tree (.Tree .Empty _ _) _ _ => True
  | .Tree (.Tree (.Tree v6 v7 v8) _ _) _ _ => True ∧ delete_min_side (.Tree v6 v7 v8)

/- HOL4: (∀t_'a_v. SPLAYHEAP_HEAP_v t_'a_v Empty = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  ∀t_'a_v h a h0.
    SPLAYHEAP_HEAP_v t_'a_v (Tree h a h0) =
    Conv (SOME (TypeStamp «Tree» 6 1)) [SPLAYHEAP_HEAP_v t_'a_v h; t_'a_v a; SPLAYHEAP_HEAP_v t_'a_v h0] -/
def SPLAYHEAP_HEAP_v (t_'a_v : α → v) : heap α → v
  | .Empty => Conv (some (TypeStamp (mlit "Empty") 6 0)) []
  | .Tree h a h0 => Conv (some (TypeStamp (mlit "Tree") 6 1)) [SPLAYHEAP_HEAP_v t_'a_v h, t_'a_v a, SPLAYHEAP_HEAP_v t_'a_v h0]
/- HOL4: (∀a v. SPLAYHEAP_HEAP_TYPE a Empty v ⇔ v = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  ∀a x_3_x2_1_ x_2_x2_2_ x_1_x2_3_ v.
    SPLAYHEAP_HEAP_TYPE a (Tree x_3_x2_1_ x_2_x2_2_ x_1_x2_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Tree» 6 1)) [v1_1; v1_2; v1_3] ∧ SPLAYHEAP_HEAP_TYPE a x_3_x2_1_ v1_1 ∧
      a x_2_x2_2_ v1_2 ∧ SPLAYHEAP_HEAP_TYPE a x_1_x2_3_ v1_3 -/
def SPLAYHEAP_HEAP_TYPE (a : α → v → Prop) : heap α → v → Prop
  | .Empty, v => v = (Conv (some (TypeStamp (mlit "Empty") 6 0)) [])
  | .Tree x_3_x2_1_ x_2_x2_2_ x_1_x2_3_, v => ∃ v1_1 v1_2 v1_3, (v = (Conv (some (TypeStamp (mlit "Tree") 6 1)) [v1_1, v1_2, v1_3])) ∧ ((SPLAYHEAP_HEAP_TYPE a x_3_x2_1_ v1_1) ∧ ((a x_2_x2_2_ v1_2) ∧ (SPLAYHEAP_HEAP_TYPE a x_1_x2_3_ v1_3)))
/- HOL4: empty_v, specified by the saved theorem SPLAYHEAP_HEAP_TYPE a empty empty_v (which determines it) -/
def empty_v : v := SPLAYHEAP_HEAP_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: SplayHeap_env =
  write_cons «Tree» (3,TypeStamp «Tree» 6 1) (write_cons «Empty» (0,TypeStamp «Empty» 6 0) ListProg_env_81) -/
def SplayHeap_env : sem_env v :=
  write_cons (mlit "Tree") (3, TypeStamp (mlit "Tree") 6 1) (write_cons (mlit "Empty") (0, TypeStamp (mlit "Empty") 6 0) ListProg_env_81)
/- HOL4: SplayHeap_env_0 = write «empty» empty_v SplayHeap_env -/
def SplayHeap_env_0 : sem_env v :=
  write (mlit "empty") empty_v SplayHeap_env
/- HOL4: is_empty_v =
  Closure (merge_env SplayHeap_env_0 init_env) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Empty»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_empty_v : v :=
  Closure (merge_env SplayHeap_env_0 init_env) (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: SplayHeap_env_1 = write «is_empty» is_empty_v SplayHeap_env_0 -/
def SplayHeap_env_1 : sem_env v :=
  write (mlit "is_empty") is_empty_v SplayHeap_env_0
/- HOL4: partition_1_v =
  Recclosure (merge_env SplayHeap_env_1 init_env)
    [(«partition_1»,«v22»,
      Fun «v23»
        (Fun «v24»
           (Fun «v25»
              (Mat (Var (Short «v25»))
                 [(Pcon (SOME (Short «Empty»)) [],
                   Con NONE [Con (SOME (Short «Empty»)) []; Con (SOME (Short «Empty»)) []]);
                  (Pcon (SOME (Short «Tree»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
                   If
                     (App Opapp
                        [App Opapp [Var (Short «v23»); App Opapp [Var (Short «v22»); Var (Short «v20»)]];
                         App Opapp [Var (Short «v22»); Var (Short «v24»)]])
                     (Mat (Var (Short «v19»))
                        [(Pcon (SOME (Short «Empty»)) [],
                          Con NONE
                            [Con (SOME (Short «Tree»)) [Var (Short «v21»); Var (Short «v20»); Var (Short «v19»)];
                             Con (SOME (Short «Empty»)) []]);
                         (Pcon (SOME (Short «Tree»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                          If
                            (App Opapp
                               [App Opapp [Var (Short «v23»); App Opapp [Var (Short «v22»); Var (Short «v8»)]];
                                App Opapp [Var (Short «v22»); Var (Short «v24»)]])
                            (Let (SOME «v3»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «partition_1»); Var (Short «v22»)]; Var (Short «v23»)];
                                      Var (Short «v24»)]; Var (Short «v7»)])
                               (Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Con NONE
                                      [Con (SOME (Short «Tree»))
                                         [Con (SOME (Short «Tree»))
                                            [Var (Short «v21»); Var (Short «v20»); Var (Short «v9»)]; Var (Short «v8»);
                                          Var (Short «v2»)]; Var (Short «v1»)])]))
                            (Let (SOME «v6»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «partition_1»); Var (Short «v22»)]; Var (Short «v23»)];
                                      Var (Short «v24»)]; Var (Short «v9»)])
                               (Mat (Var (Short «v6»))
                                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                    Con NONE
                                      [Con (SOME (Short «Tree»))
                                         [Var (Short «v21»); Var (Short «v20»); Var (Short «v5»)];
                                       Con (SOME (Short «Tree»)) [Var (Short «v4»); Var (Short «v8»); Var (Short «v7»)]])])))])
                     (Mat (Var (Short «v21»))
                        [(Pcon (SOME (Short «Empty»)) [],
                          Con NONE
                            [Con (SOME (Short «Empty»)) [];
                             Con (SOME (Short «Tree»)) [Var (Short «v21»); Var (Short «v20»); Var (Short «v19»)]]);
                         (Pcon (SOME (Short «Tree»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
                          If
                            (App Opapp
                               [App Opapp [Var (Short «v23»); App Opapp [Var (Short «v22»); Var (Short «v17»)]];
                                App Opapp [Var (Short «v22»); Var (Short «v24»)]])
                            (Let (SOME «v12»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «partition_1»); Var (Short «v22»)]; Var (Short «v23»)];
                                      Var (Short «v24»)]; Var (Short «v16»)])
                               (Mat (Var (Short «v12»))
                                  [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                    Con NONE
                                      [Con (SOME (Short «Tree»))
                                         [Var (Short «v18»); Var (Short «v17»); Var (Short «v11»)];
                                       Con (SOME (Short «Tree»))
                                         [Var (Short «v10»); Var (Short «v20»); Var (Short «v19»)]])]))
                            (Let (SOME «v15»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «partition_1»); Var (Short «v22»)]; Var (Short «v23»)];
                                      Var (Short «v24»)]; Var (Short «v18»)])
                               (Mat (Var (Short «v15»))
                                  [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                    Con NONE
                                      [Var (Short «v14»);
                                       Con (SOME (Short «Tree»))
                                         [Var (Short «v13»); Var (Short «v17»);
                                          Con (SOME (Short «Tree»))
                                            [Var (Short «v16»); Var (Short «v20»); Var (Short «v19»)]]])])))]))]))))]
    «partition_1» -/
def partition_1_v : v :=
  Recclosure (merge_env SplayHeap_env_1 init_env) [((mlit "partition_1"), (mlit "v22"), ast.Fun (mlit "v23") (ast.Fun (mlit "v24") (ast.Fun (mlit "v25") (ast.Mat (ast.Var (Short (mlit "v25"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con none [ast.Con (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Empty"))) []]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v21"), ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v23")), ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v20"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v24"))]]) (ast.Mat (ast.Var (Short (mlit "v19"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con none [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19"))], ast.Con (some (Short (mlit "Empty"))) []]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v23")), ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v8"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v24"))]]) (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v7"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])])) (ast.Let (some (mlit "v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v9"))]) (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Con none [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v5"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]])])))]) (ast.Mat (ast.Var (Short (mlit "v21"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con none [ast.Con (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v21")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19"))]]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17"), ast.Pvar (mlit "v16")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v23")), ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v17"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v22")), ast.Var (Short (mlit "v24"))]]) (ast.Let (some (mlit "v12")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v16"))]) (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon none [ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Con none [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v18")), ast.Var (Short (mlit "v17")), ast.Var (Short (mlit "v11"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19"))]])])) (ast.Let (some (mlit "v15")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v23"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v18"))]) (ast.Mat (ast.Var (Short (mlit "v15"))) [(ast.Pcon none [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Con none [ast.Var (Short (mlit "v14")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v13")), ast.Var (Short (mlit "v17")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v16")), ast.Var (Short (mlit "v20")), ast.Var (Short (mlit "v19"))]]])])))]))]))))] (mlit "partition_1")
/- HOL4: SplayHeap_env_2 = write «partition_1» partition_1_v SplayHeap_env_1 -/
def SplayHeap_env_2 : sem_env v :=
  write (mlit "partition_1") partition_1_v SplayHeap_env_1
/- HOL4: insert_v =
  Closure (merge_env SplayHeap_env_2 init_env) «v4»
    (Fun «v5»
       (Fun «v7»
          (Fun «v6»
             (Let (SOME «v3»)
                (App Opapp
                   [App Opapp
                      [App Opapp [App Opapp [Var (Short «partition_1»); Var (Short «v4»)]; Var (Short «v5»)];
                       Var (Short «v7»)]; Var (Short «v6»)])
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Short «Tree»)) [Var (Short «v2»); Var (Short «v7»); Var (Short «v1»)])]))))) -/
def insert_v : v :=
  Closure (merge_env SplayHeap_env_2 init_env) (mlit "v4") (ast.Fun (mlit "v5") (ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v1"))])])))))
/- HOL4: SplayHeap_env_3 = write «insert» insert_v SplayHeap_env_2 -/
def SplayHeap_env_3 : sem_env v :=
  write (mlit "insert") insert_v SplayHeap_env_2
/- HOL4: merge_v =
  Recclosure (merge_env SplayHeap_env_3 init_env)
    [(«merge»,«v8»,
      Fun «v9»
        (Fun «v10»
           (Fun «v7»
              (Mat (Var (Short «v10»))
                 [(Pcon (SOME (Short «Empty»)) [],Var (Short «v7»));
                  (Pcon (SOME (Short «Tree»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                   Let (SOME «v3»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «partition_1»); Var (Short «v8»)]; Var (Short «v9»)];
                            Var (Short «v5»)]; Var (Short «v7»)])
                     (Mat (Var (Short «v3»))
                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                          Con (SOME (Short «Tree»))
                            [App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v8»)]; Var (Short «v9»)];
                                   Var (Short «v2»)]; Var (Short «v6»)]; Var (Short «v5»);
                             App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v8»)]; Var (Short «v9»)];
                                   Var (Short «v1»)]; Var (Short «v4»)]])]))]))))] «merge» -/
def merge_v : v :=
  Recclosure (merge_env SplayHeap_env_3 init_env) [((mlit "merge"), (mlit "v8"), ast.Fun (mlit "v9") (ast.Fun (mlit "v10") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "partition_1")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v7"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Tree"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))]])]))]))))] (mlit "merge")
/- HOL4: SplayHeap_env_4 = write «merge» merge_v SplayHeap_env_3 -/
def SplayHeap_env_4 : sem_env v :=
  write (mlit "merge") merge_v SplayHeap_env_3
/- HOL4: find_min_v =
  Recclosure (merge_env SplayHeap_env_4 init_env)
    [(«find_min»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
         (Pcon (SOME (Short «Tree»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
          Mat (Var (Short «v6»))
            [(Pcon (SOME (Short «Empty»)) [],Var (Short «v5»));
             (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
              App Opapp
                [Var (Short «find_min»);
                 Con (SOME (Short «Tree»)) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]])])])] «find_min» -/
def find_min_v : v :=
  Recclosure (merge_env SplayHeap_env_4 init_env) [((mlit "find_min"), (mlit "v"), ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v5"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "find_min")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])])])] (mlit "find_min")
/- HOL4: SplayHeap_env_5 = write «find_min» find_min_v SplayHeap_env_4 -/
def SplayHeap_env_5 : sem_env v :=
  write (mlit "find_min") find_min_v SplayHeap_env_4
/- HOL4: delete_min_v =
  Recclosure (merge_env SplayHeap_env_5 init_env)
    [(«delete_min»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
         (Pcon (SOME (Short «Tree»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Mat (Var (Short «v9»))
            [(Pcon (SOME (Short «Empty»)) [],Var (Short «v7»));
             (Pcon (SOME (Short «Tree»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
              Mat (Var (Short «v6»))
                [(Pcon (SOME (Short «Empty»)) [],
                  Con (SOME (Short «Tree»)) [Var (Short «v4»); Var (Short «v8»); Var (Short «v7»)]);
                 (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «Tree»))
                    [App Opapp
                       [Var (Short «delete_min»);
                        Con (SOME (Short «Tree»)) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]];
                     Var (Short «v5»); Con (SOME (Short «Tree»)) [Var (Short «v4»); Var (Short «v8»); Var (Short «v7»)]])])])])]
    «delete_min» -/
def delete_min_v : v :=
  Recclosure (merge_env SplayHeap_env_5 init_env) [((mlit "delete_min"), (mlit "v"), ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Tree"))) [ast.App ast.Opapp [ast.Var (Short (mlit "delete_min")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]])])])])] (mlit "delete_min")
/- HOL4: SplayHeap_env_6 = write «delete_min» delete_min_v SplayHeap_env_5 -/
def SplayHeap_env_6 : sem_env v :=
  write (mlit "delete_min") delete_min_v SplayHeap_env_5
/- HOL4: ∀ffi po.
    SplayHeap_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def SplayHeap_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SplayHeap_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def SplayHeap_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_is_empty_code : ast.exp
  temp_insert_code : ast.exp
  temp_empty_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: SplayHeap$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: SplayHeap$@temp____insert_code____ : exp -/
def temp_insert_code : ast.exp := temporaryCode.temp_insert_code
/- HOL4: SplayHeap$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code

/- HOL4: !get_key leq p h1 h2 h3.
  ((h2,h3) = partition get_key leq p h1)
  ⇒
  (heap_to_bag h1 = BAG_UNION (heap_to_bag h2) (heap_to_bag h3)) -/
theorem partition_bags : ∀ (get_key : α → β) (leq : β → β → Prop) (p : α) (h1 h2 h3 : heap α),
    (h2, h3) = partition get_key leq p h1 →
    heap_to_bag h1 = BAG_UNION (heap_to_bag h2) (heap_to_bag h3) := by
  intro k r p h
  fun_induction partition k r p h <;> intro a b e <;> cases e
  all_goals simp only [heap_to_bag]
  all_goals try rename_i ih; rw [ih _ _ rfl]
  all_goals funext z
  all_goals simp_all only [heap_to_bag, BAG_INSERT, BAG_UNION, EMPTY_BAG] <;> grind

/- HOL4: !get_key leq p h1 h2 h3.
  transitive leq ∧
  trichotomous leq ∧
  ((h2,h3) = partition get_key leq p h1) ∧
  is_heap_ordered get_key leq h1
  ⇒
  BAG_EVERY (\y. leq (get_key y) (get_key p)) (heap_to_bag h2) ∧
  BAG_EVERY (\y. ¬leq (get_key y) (get_key p)) (heap_to_bag h3) -/
end SplayHeap

namespace Aux.M7PartD
open HOL SplayHeap 
variable {α : Type}

theorem splayMem {a b : heap α} {x z : α} :
    BAG_IN z (heap_to_bag (Tree a x b)) ↔
    z = x ∨ BAG_IN z (heap_to_bag a) ∨ BAG_IN z (heap_to_bag b) := by
  simp only [heap_to_bag, BAG_IN, BAG_INSERT, BAG_UNION]
  split <;> grind

theorem splayAll {a b : heap α} {x : α} {P : α → Prop} :
    BAG_EVERY P (heap_to_bag (Tree a x b)) ↔
    P x ∧ BAG_EVERY P (heap_to_bag a) ∧ BAG_EVERY P (heap_to_bag b) := by
  simp only [BAG_EVERY,splayMem]
  grind

theorem splayNil {P : α → Prop} : BAG_EVERY P (heap_to_bag Empty) := by
  simp [BAG_EVERY, heap_to_bag, BAG_IN, EMPTY_BAG]

end Aux.M7PartD

namespace SplayHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}
open _root_.Aux.M7PartD

theorem partition_split : ∀ (get_key : α → β) (leq : β → β → Prop) (p : α) (h1 h2 h3 : heap α),
    transitive leq ∧ trichotomous leq ∧ (h2, h3) = partition get_key leq p h1 ∧
      is_heap_ordered get_key leq h1 →
    BAG_EVERY (fun y => leq (get_key y) (get_key p)) (heap_to_bag h2) ∧
    BAG_EVERY (fun y => ¬ leq (get_key y) (get_key p)) (heap_to_bag h3) := by
  intro k r p h
  fun_induction partition k r p h <;> rintro a b ⟨tr,tc,e,o⟩ <;> cases e
  all_goals simp only [is_heap_ordered,splayAll,splayNil] at o ⊢
  all_goals try
    rename_i eq ih
    have g := ih _ _ ⟨tr,tc,eq.symm,by grind⟩
  all_goals try simp only [BAG_EVERY] at *
  all_goals grind [transitive]

/- HOL4: !get_key leq p h1 h2 h3.
  (partition get_key leq p h1 = (h2, h3)) ⇒
  BAG_EVERY P (heap_to_bag h1) ⇒
  BAG_EVERY P (heap_to_bag h2) ∧ BAG_EVERY P (heap_to_bag h3) -/
theorem partition_heap_ordered_lem (P : α → Prop) :
    ∀ (get_key : α → β) (leq : β → β → Prop) (p : α) (h1 h2 h3 : heap α),
    partition get_key leq p h1 = (h2, h3) →
    BAG_EVERY P (heap_to_bag h1) →
    BAG_EVERY P (heap_to_bag h2) ∧ BAG_EVERY P (heap_to_bag h3) := by
  intro k r p h a b e g
  rw [partition_bags k r p h a b e.symm] at g
  constructor <;> intro z hz <;> apply g <;> simp only [BAG_IN,BAG_UNION] at * <;> omega

/- HOL4: !get_key leq p h1 h2 h3.
  WeakLinearOrder leq ∧
  ((h2,h3) = partition get_key leq p h1) ∧
  is_heap_ordered get_key leq h1
  ⇒
  is_heap_ordered get_key leq h2 ∧ is_heap_ordered get_key leq h3 -/
theorem partition_heap_ordered :
    ∀ (get_key : α → β) (leq : β → β → Prop) (p : α) (h1 h2 h3 : heap α),
    WeakLinearOrder leq ∧ (h2, h3) = partition get_key leq p h1 ∧
      is_heap_ordered get_key leq h1 →
    is_heap_ordered get_key leq h2 ∧ is_heap_ordered get_key leq h3 := by
  intro k r p h
  fun_induction partition k r p h <;> rintro a b ⟨w,e,o⟩ <;> cases e
  all_goals simp only [is_heap_ordered,splayAll,splayNil] at o ⊢
  all_goals try
    rename_i eq ih
    have g := ih _ _ ⟨w,eq.symm,by grind⟩
    have sub := partition_bags _ _ _ _ _ _ eq.symm
    rw [sub] at o
  all_goals
    have tr := w.1.2.2
    simp only [BAG_EVERY,BAG_IN,BAG_UNION] at *
    grind [transitive]

/- HOL4: !h get_key leq x.
  heap_to_bag (insert get_key leq x h) =
  BAG_INSERT x (heap_to_bag h) -/
theorem insert_bag : ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop) (x : α),
    heap_to_bag (insert get_key leq x h) = BAG_INSERT x (heap_to_bag h) := by
  intro h k r x
  unfold insert
  generalize e : partition k r x h = p
  obtain ⟨a,b⟩ := p
  rw [partition_bags k r x h a b e.symm]
  rfl

/- HOL4: !get_key leq x h.
  WeakLinearOrder leq ∧ is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (insert get_key leq x h) -/
theorem insert_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (x : α) (h : heap α),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h →
    is_heap_ordered get_key leq (insert get_key leq x h) := by
  rintro k r x h ⟨w,o⟩
  unfold insert
  generalize e : partition k r x h = p
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hb⟩ := partition_heap_ordered k r x h _ _ ⟨w,e.symm,o⟩
  obtain ⟨la,lb⟩ := partition_split k r x h _ _ ⟨w.1.2.2,w.2,e.symm,o⟩
  refine ⟨ha,hb,la,?_⟩
  intro y hy
  have := lb y hy
  rcases w.2 (k x) (k y) with t|t|t
  · assumption
  · contradiction
  · rw [t]; exact w.1.1 _

/- HOL4: !get_key leq h1 h2.
  (heap_to_bag (merge get_key leq h1 h2) =
    BAG_UNION (heap_to_bag h1) (heap_to_bag h2)) -/
theorem merge_bag : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : heap α),
    heap_to_bag (merge get_key leq h1 h2) = BAG_UNION (heap_to_bag h1) (heap_to_bag h2) := by
  intro k r a b
  fun_induction merge k r a b with
  | case1 => funext z; simp [heap_to_bag, BAG_UNION, EMPTY_BAG]
  | case2 a x b h u v e ia ib =>
    rw [heap_to_bag,heap_to_bag,ia,ib,partition_bags k r x h u v e.symm]
    funext z
    simp only [BAG_INSERT,BAG_UNION]
    grind

/- HOL4: !get_key leq h1 h2.
  WeakLinearOrder leq ∧ is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2
  ⇒
  is_heap_ordered get_key leq (merge get_key leq h1 h2) -/
theorem merge_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : heap α),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2 →
    is_heap_ordered get_key leq (merge get_key leq h1 h2) := by
  rintro k r a b ⟨w,oa,ob⟩
  fun_induction merge k r a b with
  | case1 => exact ob
  | case2 a x b h u v e ia ib =>
    obtain ⟨ou,ov⟩ := partition_heap_ordered k r x h _ _ ⟨w,e.symm,ob⟩
    obtain ⟨lu,lv⟩ := partition_split k r x h _ _ ⟨w.1.2.2,w.2,e.symm,ob⟩
    obtain ⟨sa,sb,la,lb⟩ := oa
    refine ⟨ia ou sa, ib ov sb, ?_, ?_⟩
    · rw [merge_bag]
      intro z hz
      have := lu z
      have := la z
      simp only [BAG_IN,BAG_UNION] at *
      grind
    · rw [merge_bag]
      intro z hz
      have hv := lv z
      have hb := lb z
      have hc := w.2 (k z) (k x)
      have hr := w.1.1 (k x)
      simp only [BAG_IN,BAG_UNION] at *
      grind

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧ (h ≠ Empty) ∧ is_heap_ordered get_key leq h
  ⇒
  BAG_IN (find_min h) (heap_to_bag h) ∧
  (!y. BAG_IN y (heap_to_bag h) ⇒
       leq (get_key (find_min h)) (get_key y)) -/
theorem find_min_correct [Nonempty α] :
    ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ Empty ∧ is_heap_ordered get_key leq h →
    BAG_IN (find_min h) (heap_to_bag h) ∧
    (∀ y, BAG_IN y (heap_to_bag h) → leq (get_key (find_min h)) (get_key y)) := by
  intro h k r
  fun_induction find_min h <;> rintro ⟨w,ne,o⟩
  · have refl := w.1.1
    have g := o.2.2.2
    simp only [splayMem]
    have emp : ∀ x : α, ¬ BAG_IN x (heap_to_bag Empty) := by simp [BAG_IN,heap_to_bag,EMPTY_BAG]
    grind [BAG_EVERY,reflexive]
  · rename_i ih
    obtain ⟨hm,hl⟩ := ih ⟨w,by simp,o.1⟩
    have tr := w.1.2.2
    have l := o.2.2.1 _ hm
    have g := o.2.2.2
    rw [splayMem]
    refine ⟨Or.inr (Or.inl hm),?_⟩
    intro y hy
    rw [splayMem] at hy
    grind [transitive,BAG_EVERY]
  · contradiction

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧
  (h ≠ Empty) ∧
  is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (delete_min h) ∧
  (heap_to_bag (delete_min h) =
   BAG_DIFF (heap_to_bag h) (EL_BAG (find_min h))) -/
theorem delete_min_correct [Nonempty α] :
    ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ Empty ∧ is_heap_ordered get_key leq h →
    is_heap_ordered get_key leq (delete_min h) ∧
    heap_to_bag (delete_min h) = BAG_DIFF (heap_to_bag h) (EL_BAG (find_min h)) := by
  intro h k r
  fun_induction delete_min h <;> rintro ⟨w,ne,o⟩
  · refine ⟨o.2.1,?_⟩
    funext z
    simp only [heap_to_bag, BAG_DIFF, EL_BAG, BAG_INSERT, EMPTY_BAG, BAG_UNION,find_min]
    grind
  · constructor
    · simp only [is_heap_ordered,splayAll] at *
      grind
    · funext z
      simp only [heap_to_bag, BAG_DIFF, EL_BAG, BAG_INSERT, EMPTY_BAG, BAG_UNION,find_min]
      grind
  · rename_i a x b y c z d ih
    obtain ⟨hd,he⟩ := ih ⟨w,by simp,o.1.1⟩
    have hm := (find_min_correct (Tree a x b) k r ⟨w,by simp,o.1.1⟩).1
    constructor
    · have tr := w.1.2.2
      obtain ⟨⟨_,oc,lo,hi⟩,od,le,ge⟩ := o
      rw [splayAll] at le
      rw [is_heap_ordered,is_heap_ordered,splayAll,he]
      simp only [BAG_EVERY,BAG_IN,BAG_DIFF] at *
      grind [transitive]
    · funext t
      rw [heap_to_bag,he,find_min,find_min]
      generalize Tree a x b = u at hm ⊢
      simp only [heap_to_bag,BAG_IN,BAG_DIFF,EL_BAG,BAG_INSERT,EMPTY_BAG,BAG_UNION] at hm ⊢
      grind
  · contradiction

/- HOL4: !h. delete_min_side h = (h ≠ Empty) -/
theorem delete_min_side_thm : ∀ h : heap α, delete_min_side h ↔ h ≠ Empty := by
  intro h
  fun_induction delete_min_side h <;> simp_all [delete_min_side]

/- HOL4: !h. find_min_side h = (h ≠ Empty) -/
theorem find_min_side_thm : ∀ h : heap α, find_min_side h ↔ h ≠ Empty := by
  intro h
  fun_induction find_min_side h <;> simp_all [find_min_side]

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ a ⟶ SPLAYHEAP_HEAP_TYPE a ⟶ PAIR_TYPE (SPLAYHEAP_HEAP_TYPE a) (SPLAYHEAP_HEAP_TYPE a))
  partition partition_1_v -/
end SplayHeap

namespace Aux.M7PartD
open SplayHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

theorem spTree {a : α → v → Prop} {l r : heap α} {x : α} {e : sem_env v} {p q t : ast.exp}
    (h : nsLookup e.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1))
    (hl : Eval e p (SPLAYHEAP_HEAP_TYPE a l)) (hx : Eval e q (a x))
    (hr : Eval e t (SPLAYHEAP_HEAP_TYPE a r)) :
    Eval e (ast.Con (some (Short (mlit "Tree"))) [p,q,t]) (SPLAYHEAP_HEAP_TYPE a (Tree l x r)) := by
  apply Eval_Con _ _ _ [(SPLAYHEAP_HEAP_TYPE a l,p),(a x,q),(SPLAYHEAP_HEAP_TYPE a r,t)]
    (TypeStamp (mlit "Tree") 6 1)
  refine ⟨h,⟨hl,hx,hr,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|⟨k,_|os⟩⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨i,j,k,rfl,g⟩

theorem spEmpty {a : α → v → Prop} {e : sem_env v}
    (h : nsLookup e.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0)) :
    Eval e (ast.Con (some (Short (mlit "Empty"))) []) (SPLAYHEAP_HEAP_TYPE a Empty) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "Empty") 6 0)
  refine ⟨h,trivial,?_⟩
  intro vs g
  cases vs <;> simp [LIST_REL,SPLAYHEAP_HEAP_TYPE] at g ⊢

end Aux.M7PartD

namespace SplayHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}
open _root_.Aux.M7PartD

theorem partition_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (SPLAYHEAP_HEAP_TYPE a)
        (PAIR_TYPE (SPLAYHEAP_HEAP_TYPE a) (SPLAYHEAP_HEAP_TYPE a)))))
      partition partition_1_v := by
  set_option maxHeartbeats 20000000 in
  let H := SPLAYHEAP_HEAP_TYPE a
  let P := PAIR_TYPE H H
  let E := merge_env SplayHeap_env_1 init_env
  let body := match partition_1_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ (.Fun _ t)))] _ => t
    | _ => ast.Var (Short (mlit "partition_1"))
  let base := write (mlit "partition_1") partition_1_v E
  let run := fun (l : α) (r : heap α) =>
    ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
    Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → a l vl → H r vr →
    ml_translator.Eval (write (mlit "v25") vr (write (mlit "v24") vl
      (write (mlit "v23") vc (write (mlit "v22") vg base)))) body (P (partition g c l r))
  have curry : ∀ (L : α → v → Prop) (R : heap α → semanticPrimitives.v → Prop),
      (∀ l r, ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
        Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → L l vl → R r vr →
        ml_translator.Eval (write (mlit "v25") vr (write (mlit "v24") vl
          (write (mlit "v23") vc (write (mlit "v22") vg base)))) body (P (partition g c l r))) →
      Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL)) (Arrow L (Arrow R P))) partition partition_1_v := by
    intro L R h g vg hg rs po
    have ev : ml_translator.Eval (write (mlit "v22") vg base)
        (ast.Fun (mlit "v23") (ast.Fun (mlit "v24") (ast.Fun (mlit "v25") body)))
        (Arrow (Arrow b (Arrow b BOOL)) (Arrow L (Arrow R P)) (partition g)) := by
      apply Eval_Fun
      intro vc c hc
      apply Eval_Fun
      intro vl l hl
      apply Eval_Fun
      intro vr r hr
      exact h l r g c vg vc vl vr hg hc hl hr
    obtain ⟨w,m,p,hw,hv⟩ := ev rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,partition_1_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have lift : ∀ l r, run l r →
      Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
        (Arrow (ml_translator.Eq a l) (Arrow (ml_translator.Eq H r) P))) partition partition_1_v := by
    intro l r h
    apply curry
    rintro _ _ g c vg vc vl vr hg hc ⟨rfl,hl⟩ ⟨rfl,hr⟩
    exact h g c vg vc vl vr hg hc hl hr
  have h0 : nsLookup base.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  suffices all : ∀ d : Nat, ∀ pivot t, sizeOf t < d → run pivot t from
    curry a H (fun pivot t => all _ pivot t (Nat.lt_succ_self _))
  intro d
  induction d with
  | zero => intro p t h; omega
  | succ d ih =>
    intro pivot t less g c vg vc vl vr hg hc hl hr
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP,if_pos rfl]
    simp only [body,partition_1_v]
    cases t
    all_goals
      unfold H at hr
      rw [SPLAYHEAP_HEAP_TYPE] at hr
      first | subst vr | obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hr
      apply Aux.M5PartA.matEval (ev _ _ _)
      rintro _ rfl s
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      rw [partition.eq_def]
    · apply pairEval <;> exact spEmpty h0
    rename_i l x r
    apply Aux.M5PartA.ifBool (p := c (g x) (g pivot))
    · apply Eval_Arrow b BOOL
      · apply Eval_Arrow b (Arrow b BOOL)
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply Eval_Arrow a b
        · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_Arrow a b
      · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro hp; simp only [if_pos hp]
      apply Aux.M5PartA.matEval (P := fun w => w = k)
      · apply Eval_Var_Short (fun w => w = k) k rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ rfl t
      cases r
      all_goals
        rw [SPLAYHEAP_HEAP_TYPE] at hk
        first | (subst hk; have hk : H Empty (Conv (some (TypeStamp (mlit "Empty") 6 0)) []) := rfl) | obtain ⟨u,vv,w,rfl,hu,hv,hw⟩ := hk
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
      · apply pairEval
        · apply spTree
          · exact h1
          · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · exact spEmpty h0
      rename_i l' y r'
      apply Aux.M5PartA.ifBool (p := c (g y) (g pivot))
      · apply Eval_Arrow b BOOL
        · apply Eval_Arrow b (Arrow b BOOL)
          · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Arrow a b
          · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply Eval_Arrow a b
        · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · intro hy; simp only [if_pos hy]
        apply Aux.M5PartA.letEval (P := P (partition g c pivot r'))
        · apply Eval_Arrow (ml_translator.Eq H r')
          apply Eval_Arrow (ml_translator.Eq a pivot)
          apply Eval_Arrow (Arrow b (Arrow b BOOL))
          apply Eval_Arrow (Arrow a b)
          · apply Eval_Var_Short _ _ (lift pivot r' (ih _ _ (by simp at less ⊢; omega))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Eq; apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Eq; apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        rintro _ ⟨small,big,rfl,hs,hb⟩
        apply Aux.M5PartA.matEval (P := fun w => w = Conv none [small,big])
        · apply Eval_Var_Short (fun w => w = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        rintro _ rfl st
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,same_type,same_ctor,LENGTH,pmatch_list]
        simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
        apply pairEval
        · apply spTree
          · exact h1
          · apply spTree
            · exact h1
            · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hu; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hs; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hb; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      intro hy; simp only [if_neg hy]
      apply Aux.M5PartA.letEval (P := P (partition g c pivot l'))
      · apply Eval_Arrow (ml_translator.Eq H l')
        apply Eval_Arrow (ml_translator.Eq a pivot)
        apply Eval_Arrow (Arrow b (Arrow b BOOL))
        apply Eval_Arrow (Arrow a b)
        · apply Eval_Var_Short _ _ (lift pivot l' (ih _ _ (by simp at less ⊢; omega))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hu; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ ⟨small,big,rfl,hs,hb⟩
      apply Aux.M5PartA.matEval (P := fun w => w = Conv none [small,big])
      · apply Eval_Var_Short (fun w => w = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ rfl st
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      apply pairEval
      · apply spTree
        · exact h1
        · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hs; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply spTree
        · exact h1
        · apply Eval_Var_Short _ _ hb; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro hp; simp only [if_neg hp]
    apply Aux.M5PartA.matEval (P := fun w => w = i)
    · apply Eval_Var_Short (fun w => w = i) i rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl t
    cases l
    all_goals
      rw [SPLAYHEAP_HEAP_TYPE] at hi
      first | (subst hi; have hi : H Empty (Conv (some (TypeStamp (mlit "Empty") 6 0)) []) := rfl) | obtain ⟨u,vv,w,rfl,hu,hv,hw⟩ := hi
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · apply pairEval
      · exact spEmpty h0
      · apply spTree
        · exact h1
        · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rename_i l' y r'
    apply Aux.M5PartA.ifBool (p := c (g y) (g pivot))
    · apply Eval_Arrow b BOOL
      · apply Eval_Arrow b (Arrow b BOOL)
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply Eval_Arrow a b
        · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_Arrow a b
      · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro hy; simp only [if_pos hy]
      apply Aux.M5PartA.letEval (P := P (partition g c pivot r'))
      · apply Eval_Arrow (ml_translator.Eq H r')
        apply Eval_Arrow (ml_translator.Eq a pivot)
        apply Eval_Arrow (Arrow b (Arrow b BOOL))
        apply Eval_Arrow (Arrow a b)
        · apply Eval_Var_Short _ _ (lift pivot r' (ih _ _ (by simp at less ⊢; omega))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ ⟨small,big,rfl,hs,hb⟩
      apply Aux.M5PartA.matEval (P := fun w => w = Conv none [small,big])
      · apply Eval_Var_Short (fun w => w = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ rfl st
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      apply pairEval
      · apply spTree
        · exact h1
        · apply Eval_Var_Short _ _ hu; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hs; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply spTree
        · exact h1
        · apply Eval_Var_Short _ _ hb; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro hy; simp only [if_neg hy]
    apply Aux.M5PartA.letEval (P := P (partition g c pivot l'))
    · apply Eval_Arrow (ml_translator.Eq H l')
      apply Eval_Arrow (ml_translator.Eq a pivot)
      apply Eval_Arrow (Arrow b (Arrow b BOOL))
      apply Eval_Arrow (Arrow a b)
      · apply Eval_Var_Short _ _ (lift pivot l' (ih _ _ (by simp at less ⊢; omega))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Eq; apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Eq; apply Eval_Var_Short _ _ hu; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ ⟨small,big,rfl,hs,hb⟩
    apply Aux.M5PartA.matEval (P := fun w => w = Conv none [small,big])
    · apply Eval_Var_Short (fun w => w = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl st
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,mlit,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    apply pairEval
    · apply Eval_Var_Short _ _ hs; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply spTree
      · exact h1
      · apply Eval_Var_Short _ _ hb; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hv; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply spTree
        · exact h1
        · apply Eval_Var_Short _ _ hw; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ SPLAYHEAP_HEAP_TYPE a ⟶ SPLAYHEAP_HEAP_TYPE a ⟶ SPLAYHEAP_HEAP_TYPE a) merge merge_v -/
theorem merge_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (SPLAYHEAP_HEAP_TYPE a) (Arrow (SPLAYHEAP_HEAP_TYPE a) (SPLAYHEAP_HEAP_TYPE a))))
      merge merge_v := by
  set_option maxHeartbeats 12000000 in
  let H := SPLAYHEAP_HEAP_TYPE a
  let E := merge_env SplayHeap_env_3 init_env
  let body := match merge_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ (.Fun _ t)))] _ => t
    | _ => ast.Var (Short (mlit "merge"))
  let base := write (mlit "merge") merge_v E
  let run := fun (l r : heap α) =>
    ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
    Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → H l vl → H r vr →
    ml_translator.Eval (write (mlit "v7") vr (write (mlit "v10") vl
      (write (mlit "v9") vc (write (mlit "v8") vg base)))) body (H (merge g c l r))
  have curry : ∀ (L R : heap α → semanticPrimitives.v → Prop),
      (∀ l r, ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
        Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → L l vl → R r vr →
        ml_translator.Eval (write (mlit "v7") vr (write (mlit "v10") vl
          (write (mlit "v9") vc (write (mlit "v8") vg base)))) body (H (merge g c l r))) →
      Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL)) (Arrow L (Arrow R H))) merge merge_v := by
    intro L R h g vg hg rs po
    have ev : ml_translator.Eval (write (mlit "v8") vg base)
        (ast.Fun (mlit "v9") (ast.Fun (mlit "v10") (ast.Fun (mlit "v7") body)))
        (Arrow (Arrow b (Arrow b BOOL)) (Arrow L (Arrow R H)) (merge g)) := by
      apply Eval_Fun
      intro vc c hc
      apply Eval_Fun
      intro vl l hl
      apply Eval_Fun
      intro vr r hr
      exact h l r g c vg vc vl vr hg hc hl hr
    obtain ⟨w,m,p,hw,hv⟩ := ev rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,merge_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have lift : ∀ l r, run l r →
      Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
        (Arrow (ml_translator.Eq H l) (Arrow (ml_translator.Eq H r) H))) merge merge_v := by
    intro l r h
    apply curry
    rintro _ _ g c vg vc vl vr hg hc ⟨rfl,hl⟩ ⟨rfl,hr⟩
    exact h g c vg vc vl vr hg hc hl hr
  have h0 : nsLookup base.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  let sz := heap_size (α := α) (fun _ => 0)
  suffices all : ∀ d : Nat, ∀ l r, sz l + sz r < d → run l r from
    curry H H (fun l r => all _ l r (Nat.lt_succ_self _))
  intro d
  induction d with
  | zero => intro l r h; omega
  | succ d ih =>
    intro l r less g c vg vc vl vr hg hc hl hr
    simp only [body,merge_v]
    apply Aux.M5PartA.matEval (P := fun w => w = vl)
    · apply Eval_Var_Short (fun w => w = vl) vl rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl s
    cases l
    all_goals
      unfold H at hl
      rw [SPLAYHEAP_HEAP_TYPE] at hl
      first | subst hl | obtain ⟨i,j,k,rfl,hi,hx,hk⟩ := hl
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      rw [merge]
    · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rename_i l x m
    apply Aux.M5PartA.letEval (P := PAIR_TYPE H H (partition g c x r))
    · apply Eval_Arrow H
      apply Eval_Arrow a
      apply Eval_Arrow (Arrow b (Arrow b BOOL))
      apply Eval_Arrow (Arrow a b)
      · apply Eval_Var_Short _ _ (partition_1_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro w hw
    have hp := SplayHeap.Aux.partition_size g c x r
    cases he : partition g c x r with
    | mk ta tb =>
      rw [he] at hp hw
      simp only at hp
      obtain ⟨small,big,rfl,hs,hb⟩ := hw
      simp only [sz,heap_size] at less
      unfold sz at ih
      change H ta small at hs
      change H tb big at hb
      apply Aux.M5PartA.matEval (P := fun w => w = Conv none [small,big])
      · apply Eval_Var_Short (fun w => w = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ rfl st
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      apply spTree
      · exact h1
      · apply Eval_Arrow (ml_translator.Eq H l)
        apply Eval_Arrow (ml_translator.Eq H ta)
        apply Eval_Arrow (Arrow b (Arrow b BOOL))
        apply Eval_Arrow (Arrow a b)
        · apply Eval_Var_Short _ _ (lift ta l (ih _ _ (by omega))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hs; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Arrow (ml_translator.Eq H m)
        apply Eval_Arrow (ml_translator.Eq H tb)
        apply Eval_Arrow (Arrow b (Arrow b BOOL))
        apply Eval_Arrow (Arrow a b)
        · apply Eval_Var_Short _ _ (lift tb m (ih _ _ (by omega))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hb; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: (SPLAYHEAP_HEAP_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (SPLAYHEAP_HEAP_TYPE a) BOOL is_empty is_empty_v := by
  unfold is_empty_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u t hu
  cases t <;> rw [SPLAYHEAP_HEAP_TYPE] at hu
  all_goals first | subst u | obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
  all_goals
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP, if_pos rfl]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    have look :
        nsLookup (merge_env SplayHeap_env_0 init_env).c (Short (mlit "Empty")) =
          some (0, TypeStamp (mlit "Empty") 6 0) ∧
        nsLookup (merge_env SplayHeap_env_0 init_env).c (Short (mlit "Tree")) =
          some (3, TypeStamp (mlit "Tree") 6 1) := by
      unfold merge_env SplayHeap_env_0 SplayHeap_env
      simp only [write_cons,write]
      cases ListProg_env_81.c; cases init_env.c
      simp +decide [nsAppend,nsSing,nsLookup,ALOOKUP,mlit]
    simp only [mlit] at look
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
    · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      first | exact Eval_Val_BOOL_T _ | exact Eval_Val_BOOL_F _

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ a ⟶ SPLAYHEAP_HEAP_TYPE a ⟶ SPLAYHEAP_HEAP_TYPE a) insert insert_v -/
theorem insert_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (SPLAYHEAP_HEAP_TYPE a) (SPLAYHEAP_HEAP_TYPE a)))) insert insert_v := by
  let H := SPLAYHEAP_HEAP_TYPE a
  unfold insert_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro vg g hg
  apply Eval_Fun
  intro vc c hc
  apply Eval_Fun
  intro vx x hx
  apply Eval_Fun
  intro vr r hr
  unfold insert
  apply Aux.M5PartA.letEval (P := PAIR_TYPE H H (partition g c x r))
  · apply Eval_Arrow H
    apply Eval_Arrow a
    apply Eval_Arrow (Arrow b (Arrow b BOOL))
    apply Eval_Arrow (Arrow a b)
    · apply Eval_Var_Short _ _ (partition_1_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ ⟨small,big,rfl,hs,hb⟩
  apply Aux.M5PartA.matEval (P := fun w => w = Conv none [small,big])
  · apply Eval_Var_Short (fun w => w = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl st
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,mlit,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  apply spTree
  · change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hs; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hb; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: [PRECONDITION (find_min_side v)]
  ⊢ (Eq (SPLAYHEAP_HEAP_TYPE a) v ⟶ a) find_min find_min_v -/
theorem find_min_v_thm [Nonempty α] (a : α → v → Prop) (v : heap α)
    (h : PRECONDITION (find_min_side v)) :
    Arrow (ml_translator.Eq (SPLAYHEAP_HEAP_TYPE a) v) a find_min find_min_v := by
  let E := merge_env SplayHeap_env_4 init_env
  let base := write (mlit "find_min") find_min_v E
  let body := match find_min_v with
    | .Recclosure _ [(_,_,t)] _ => t
    | _ => ast.Var (Short (mlit "find_min"))
  have step : ∀ q : heap α, (∀ u, SPLAYHEAP_HEAP_TYPE a q u →
      ml_translator.Eval (write (mlit "v") u base) body (a (find_min q))) →
      Arrow (ml_translator.Eq (SPLAYHEAP_HEAP_TYPE a) q) a find_min find_min_v := by
    rintro q g _ u ⟨rfl,hu⟩ rs po
    obtain ⟨w,m,p,hw,hv⟩ := g u hu rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,find_min_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have h0 : nsLookup base.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  change find_min_side v at h
  induction v with
  | Empty => simp [find_min_side] at h
  | Tree l x r ih _ =>
    apply step
    intro u hu
    rw [SPLAYHEAP_HEAP_TYPE] at hu
    obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
    simp only [body,find_min_v]
    apply Aux.M5PartA.matEval (P := fun u => u = Conv (some (TypeStamp (mlit "Tree") 6 1)) [i,j,k])
    · rw [Eval_Var_SIMP,if_pos rfl]
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    apply Aux.M5PartA.matEval (P := fun y => y = i)
    · apply Eval_Var_Short (fun y => y = i) i rfl
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl t
    cases l
    all_goals
      rw [SPLAYHEAP_HEAP_TYPE] at hi
      first | subst hi | obtain ⟨p,q,z,rfl,hp,hq,hz⟩ := hi
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      rw [find_min]
    · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rename_i l y m
    rw [find_min_side] at h
    apply Eval_Arrow (ml_translator.Eq (SPLAYHEAP_HEAP_TYPE a) (Tree l y m)) a find_min
    · apply Eval_Var_Short _ _ (ih h.2); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply Eval_Eq
    apply Eval_Con _ _ _ [(SPLAYHEAP_HEAP_TYPE a l,_),(a y,_),(SPLAYHEAP_HEAP_TYPE a m,_)]
      (TypeStamp (mlit "Tree") 6 1)
    refine ⟨h1,⟨?_,?_,?_,trivial⟩,?_⟩
    · apply Eval_Var_Short _ _ hp; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hq; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro (_|⟨u,_|⟨w,_|⟨o,_|os⟩⟩⟩) g <;> simp [LIST_REL] at g
    exact ⟨u,w,o,rfl,g⟩

/- HOL4: SPLAYHEAP_HEAP_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : SPLAYHEAP_HEAP_TYPE a empty empty_v := by
  rfl

/- HOL4: [PRECONDITION (delete_min_side v)]
  ⊢ (Eq (SPLAYHEAP_HEAP_TYPE a) v ⟶ SPLAYHEAP_HEAP_TYPE a) delete_min delete_min_v -/
theorem delete_min_v_thm (a : α → v → Prop) (v : heap α)
    (h : PRECONDITION (delete_min_side v)) :
    Arrow (ml_translator.Eq (SPLAYHEAP_HEAP_TYPE a) v) (SPLAYHEAP_HEAP_TYPE a)
      delete_min delete_min_v := by
  let E := merge_env SplayHeap_env_5 init_env
  let base := write (mlit "delete_min") delete_min_v E
  let body := match delete_min_v with
    | .Recclosure _ [(_,_,t)] _ => t
    | _ => ast.Var (Short (mlit "delete_min"))
  have step : ∀ q : heap α, (∀ u, SPLAYHEAP_HEAP_TYPE a q u →
      ml_translator.Eval (write (mlit "v") u base) body (SPLAYHEAP_HEAP_TYPE a (delete_min q))) →
      Arrow (ml_translator.Eq (SPLAYHEAP_HEAP_TYPE a) q) (SPLAYHEAP_HEAP_TYPE a) delete_min delete_min_v := by
    rintro q g _ u ⟨rfl,hu⟩ rs po
    obtain ⟨w,m,p,hw,hv⟩ := g u hu rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,delete_min_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have h0 : nsLookup base.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  change delete_min_side v at h
  suffices go : ∀ n : Nat, ∀ q : heap α, sizeOf q < n → delete_min_side q →
      Arrow (ml_translator.Eq (SPLAYHEAP_HEAP_TYPE a) q)
        (SPLAYHEAP_HEAP_TYPE a) delete_min delete_min_v from go _ v (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
    rintro (_|⟨l,x,r⟩) hq hs
    · contradiction
    apply step
    intro u hu
    rw [SPLAYHEAP_HEAP_TYPE] at hu
    obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
    simp only [body,delete_min_v]
    apply Aux.M5PartA.matEval (P := fun w => w = Conv (some (TypeStamp (mlit "Tree") 6 1)) [i,j,k])
    · rw [Eval_Var_SIMP,if_pos rfl]
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    apply Aux.M5PartA.matEval (P := fun w => w = i)
    · apply Eval_Var_Short (fun w => w = i) i rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl t
    cases l
    all_goals
      rw [SPLAYHEAP_HEAP_TYPE] at hi
      first | subst hi | obtain ⟨p,q,z,rfl,hp,hq',hz⟩ := hi
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
    · rw [delete_min]; apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rename_i l y m
    apply Aux.M5PartA.matEval (P := fun w => w = p)
    · apply Eval_Var_Short (fun w => w = p) p rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl t'
    cases l
    all_goals
      rw [SPLAYHEAP_HEAP_TYPE] at hp
      first | subst hp | obtain ⟨d,f,o,rfl,hd,hf,ho⟩ := hp
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      rw [delete_min]
    · apply spTree
      · exact h1
      · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rename_i a1 u a2
    rw [delete_min_side] at hs
    apply spTree
    · exact h1
    · apply Eval_Arrow (ml_translator.Eq (SPLAYHEAP_HEAP_TYPE a) (Tree a1 u a2)) _ delete_min
      · apply Eval_Var_Short _ _ (ih _ (by simp at hq ⊢; omega) hs.2); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_Eq
      apply spTree
      · exact h1
      · apply Eval_Var_Short _ _ hd; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hf; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ ho; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hq'; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply spTree
    · exact h1
    · apply Eval_Var_Short _ _ hz; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

end SplayHeap

