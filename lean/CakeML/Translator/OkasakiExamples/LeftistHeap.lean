-- Translation of CakeML `translator/okasaki-examples/LeftistHeapScript.sml` (milestone 7).
import CakeML.Translator.OkasakiExamples.OkasakiMisc
import CakeML.Prelude.BagExtra
import CakeML.Basis.ListProg
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace LeftistHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: Datatype:
  heap = Empty | Tree num 'a heap heap -/
inductive heap (α : Type) where
  | Empty : heap α
  | Tree : (Nat) → α → (heap α) → (heap α) → heap α
instance {α : Type} : Nonempty (heap α) := ⟨.Empty⟩
export heap (Empty Tree)
/- HOL4: (∀v f. heap_CASE Empty v f = v) ∧ ∀a0 a1 a2 a3 v f. heap_CASE (Tree a0 a1 a2 a3) v f = f a0 a1 a2 a3 -/
def heap_CASE {α ρ : Type} : heap α → (ρ) → ((Nat) → α → (heap α) → (heap α) → ρ) → ρ
  | .Empty, v, f => v
  | .Tree a0 a1 a2 a3, v, f => f a0 a1 a2 a3
/- HOL4: (∀f0. heap_size f0 Empty = 0) ∧
  ∀f0 a0 a1 a2 a3. heap_size f0 (Tree a0 a1 a2 a3) = 1 + a0 + f0 a1 + heap_size f0 a2 + heap_size f0 a3 -/
def heap_size  {α : Type} (f0 : α → Nat) : heap α → Nat
  | .Empty => 0
  | .Tree a0 a1 a2 a3 => (((1 + a0) + (f0 a1)) + (heap_size f0 a2)) + (heap_size f0 a3)
/- HOL4: heapMAP f Empty = Empty ∧ heapMAP f (Tree a0 a1 a2 a3) = Tree a0 (f a1) (heapMAP f a2) (heapMAP f a3) -/
def heapMAP {α β : Type} (f : α → β) : heap α → heap β
  | .Empty => Empty
  | .Tree a0 a1 a2 a3 => Tree a0 (f a1) (heapMAP f a2) (heapMAP f a3)
/- HOL4: heapSET Empty = ∅ ∧ heapSET (Tree a0 a1 a2 a3) = a1 INSERT heapSET a2 ∪ heapSET a3 -/
def heapSET {α : Type} : heap α → set α
  | .Empty => EMPTY
  | .Tree a0 a1 a2 a3 => INSERT a1 (UNION (heapSET a2) (heapSET a3))
/- HOL4: heapREL = (λR x y. ∃z. (∀p. p ∈ heapSET z ⇒ R (FST p) (SND p)) ∧ heapMAP FST z = x ∧ heapMAP SND z = y) -/
def heapREL {α β : Type} (R : α → β → Prop) (x : heap α) (y : heap β) : Prop :=
  ∃ z : heap (α × β), (∀ p, p ∈ heapSET z → R p.1 p.2) ∧ heapMAP Prod.fst z = x ∧ heapMAP Prod.snd z = y
def Aux.heap_from {α : Type} : Unit ⊕ ((Nat) × α × (heap α) × (heap α)) → heap α
  | .inl () => .Empty 
  | .inr ((x0, x1, x2, x3)) => .Tree x0 x1 x2 x3
def Aux.heap_layerSET {α : Type} : Unit ⊕ ((Nat) × α × (heap α) × (heap α)) → set α
  | .inl () => EMPTY
  | .inr ((x0, x1, x2, x3)) => (UNION (UNION (INSERT x1 EMPTY) (heapSET x2)) (heapSET x3))
/- HOL4: ∀f af. heapMAP f (heap_CONS af) = heap_CONS (SUM_MAP I (I ## f ## heapMAP f ## heapMAP f) af) -/
/- HOL4: ∀af.
    heapSET (heap_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG
         (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
            (BIMG
               (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
             setSND)) ∘ setR) af ∪
    BIGUNION
      (IMAGE heapSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
                  (BIMG
                     (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
                        (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘ setSND)) ∘ setR) af)) -/
structure Aux.heapLayer where
  pack : {α : Type} → Unit ⊕ ((Nat) × α × (heap α) × (heap α)) → heap α
  natural : ∀ {α β : Type} (f : α → β) (x : Unit ⊕ ((Nat) × α × (heap α) × (heap α))),
    heapMAP f (pack x) = pack ((Sum.map _root_.id (Prod.map _root_.id (Prod.map f (Prod.map (heapMAP f) (heapMAP f))))) x)
  support : ∀ {α : Type} (x : Unit ⊕ ((Nat) × α × (heap α) × (heap α))), heapSET (pack x) = Aux.heap_layerSET x
def Aux.heap_layer : Aux.heapLayer :=
  Classical.choice ⟨⟨Aux.heap_from, by
    intro α β f x
    rcases x with ⟨⟩ | ⟨x0, x1, x2, x3⟩ <;> simp [Aux.heap_from, heapMAP, Prod.map, Sum.map], by
    intro α x
    rcases x with ⟨⟩ | ⟨x0, x1, x2, x3⟩ <;> (funext y; simp [Aux.heap_from, heapSET, Aux.heap_layerSET, UNION, INSERT, EMPTY, or_comm, or_left_comm, or_assoc])⟩⟩
/- HOL4: ∀f af. heapMAP f (heap_CONS af) = heap_CONS (SUM_MAP I (I ## f ## heapMAP f ## heapMAP f) af) -/
def heap_CONS {α : Type} : Unit ⊕ ((Nat) × α × (heap α) × (heap α)) → heap α := Aux.heap_layer.pack

/- HOL4: heap_to_bag Empty = {||} ∧ ∀v0 x h1 h2. heap_to_bag (Tree v0 x h1 h2) = BAG_INSERT x (heap_to_bag h1 ⊎ heap_to_bag h2) -/
def heap_to_bag : heap α → bag α
  | .Empty => EMPTY_BAG
  | .Tree v0 x h1 h2 => BAG_INSERT x (BAG_UNION (heap_to_bag h1) (heap_to_bag h2))
/- HOL4: rank Empty = 0 ∧ ∀r v0 v1 v2. rank (Tree r v0 v1 v2) = r -/
def rank : heap α → Nat
  | .Empty => 0
  | .Tree r v0 v1 v2 => r
/- HOL4: (∀get_key leq. is_heap_ordered get_key leq Empty ⇔ T) ∧
  ∀get_key leq v0 x h1 h2.
    is_heap_ordered get_key leq (Tree v0 x h1 h2) ⇔
    is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2 ∧
    BAG_EVERY (λy. leq (get_key x) (get_key y)) (heap_to_bag h1) ∧
    BAG_EVERY (λy. leq (get_key x) (get_key y)) (heap_to_bag h2) ∧ rank h1 ≥ rank h2 -/
def is_heap_ordered (get_key : α → β) (leq : β → β → Prop) : heap α → Prop
  | .Empty => True
  | .Tree v0 x h1 h2 => (is_heap_ordered get_key leq h1) ∧ ((is_heap_ordered get_key leq h2) ∧ ((BAG_EVERY (fun y => leq (get_key x) (get_key y)) (heap_to_bag h1)) ∧ ((BAG_EVERY (fun y => leq (get_key x) (get_key y)) (heap_to_bag h2)) ∧ ((rank h1) ≥ (rank h2)))))
/- HOL4: ∀x a b. make_node x a b = if rank a ≥ rank b then Tree (rank b + 1) x a b else Tree (rank a + 1) x b a -/
def make_node (x : α) (a : heap α) (b : heap α) : heap α :=
  if (rank a) ≥ (rank b) then Tree ((rank b) + 1) x a b else Tree ((rank a) + 1) x b a
/- HOL4: empty = Empty -/
def empty : heap α :=
  Empty
/- HOL4: (is_empty Empty ⇔ T) ∧ (is_empty (Tree v v1 v2 v3) ⇔ F) -/
def is_empty : heap α → Prop
  | .Empty => True
  | .Tree v v1 v2 v3 => False
/- HOL4: (∀leq h get_key. merge get_key leq h Empty = h) ∧
  (∀v9 v8 v7 v6 leq get_key. merge get_key leq Empty (Tree v6 v7 v8 v9) = Tree v6 v7 v8 v9) ∧
  ∀y x n2 n1 leq get_key b2 b1 a2 a1.
    merge get_key leq (Tree n1 x a1 b1) (Tree n2 y a2 b2) =
    if leq (get_key x) (get_key y) then make_node x a1 (merge get_key leq b1 (Tree n2 y a2 b2))
    else make_node y a2 (merge get_key leq (Tree n1 x a1 b1) b2) -/
def merge (get_key : α → β) (leq : β → β → Prop) : heap α → heap α → heap α
  | h, .Empty => h
  | .Empty, .Tree v6 v7 v8 v9 => Tree v6 v7 v8 v9
  | .Tree n1 x a1 b1, .Tree n2 y a2 b2 => if leq (get_key x) (get_key y) then make_node x a1 (merge get_key leq b1 (Tree n2 y a2 b2)) else make_node y a2 (merge get_key leq (Tree n1 x a1 b1) b2)
/- HOL4: ∀get_key leq x h. insert get_key leq x h = merge get_key leq (Tree 1 x Empty Empty) h -/
def insert (get_key : α → β) (leq : β → β → Prop) (x : α) (h : heap α) : heap α :=
  merge get_key leq (Tree 1 x Empty Empty) h
private structure find_min_outside (α : Type) where
  fn : α
/-- values of `find_min` at the arguments for which HOL4 saves no equation -/
private def find_min_out {α : Type}[Nonempty α] : find_min_outside α := Classical.choice ⟨⟨Classical.ofNonempty⟩⟩
/- HOL4: ∀v0 x v1 v2. find_min (Tree v0 x v1 v2) = x -/
def find_min [Nonempty α] : heap α → α
  | .Tree v0 x v1 v2 => x
  | .Empty => find_min_out.fn
private structure delete_min_outside (α β : Type) where
  fn : (α → β) → (β → β → Prop) → heap α
/-- values of `delete_min` at the arguments for which HOL4 saves no equation -/
private def delete_min_out {α β : Type} : delete_min_outside α β := Classical.choice ⟨⟨fun _ _ => .Empty⟩⟩
/- HOL4: ∀get_key leq v0 x a b. delete_min get_key leq (Tree v0 x a b) = merge get_key leq a b -/
def delete_min (get_key : α → β) (leq : β → β → Prop) : heap α → heap α
  | .Tree v0 x a b => merge get_key leq a b
  | .Empty => delete_min_out.fn get_key leq
/- HOL4: ∀v. find_min_side v ⇔ v ≠ Empty ∧ ∃v2 v1 x v0. v = Tree v0 x v1 v2 -/
def find_min_side (v : heap α) : Prop :=
  (v ≠ Empty) ∧ (∃ v2 v1 x v0, v = (Tree v0 x v1 v2))
/- HOL4: ∀v5 v6 v. delete_min_side v5 v6 v ⇔ (∃b a x v0. v = Tree v0 x a b) ∧ v ≠ Empty -/
def delete_min_side (v5 : α → β) (v6 : β → β → Prop) (v : heap α) : Prop :=
  (∃ b a x v0, v = (Tree v0 x a b)) ∧ (v ≠ Empty)

/- HOL4: (∀t_'a_v. LEFTISTHEAP_HEAP_v t_'a_v Empty = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  ∀t_'a_v n a h h0.
    LEFTISTHEAP_HEAP_v t_'a_v (Tree n a h h0) =
    Conv (SOME (TypeStamp «Tree» 6 1)) [NUM_v n; t_'a_v a; LEFTISTHEAP_HEAP_v t_'a_v h; LEFTISTHEAP_HEAP_v t_'a_v h0] -/
def LEFTISTHEAP_HEAP_v (t_'a_v : α → v) : heap α → v
  | .Empty => Conv (some (TypeStamp (mlit "Empty") 6 0)) []
  | .Tree n a h h0 => Conv (some (TypeStamp (mlit "Tree") 6 1)) [NUM_v n, t_'a_v a, LEFTISTHEAP_HEAP_v t_'a_v h, LEFTISTHEAP_HEAP_v t_'a_v h0]
/- HOL4: (∀a v. LEFTISTHEAP_HEAP_TYPE a Empty v ⇔ v = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  ∀a x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ x_1_x2_4_ v.
    LEFTISTHEAP_HEAP_TYPE a (Tree x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ x_1_x2_4_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4.
      v = Conv (SOME (TypeStamp «Tree» 6 1)) [v1_1; v1_2; v1_3; v1_4] ∧ NUM x_4_x2_1_ v1_1 ∧ a x_3_x2_2_ v1_2 ∧
      LEFTISTHEAP_HEAP_TYPE a x_2_x2_3_ v1_3 ∧ LEFTISTHEAP_HEAP_TYPE a x_1_x2_4_ v1_4 -/
def LEFTISTHEAP_HEAP_TYPE (a : α → v → Prop) : heap α → v → Prop
  | .Empty, v => v = (Conv (some (TypeStamp (mlit "Empty") 6 0)) [])
  | .Tree x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ x_1_x2_4_, v => ∃ v1_1 v1_2 v1_3 v1_4, (v = (Conv (some (TypeStamp (mlit "Tree") 6 1)) [v1_1, v1_2, v1_3, v1_4])) ∧ ((NUM x_4_x2_1_ v1_1) ∧ ((a x_3_x2_2_ v1_2) ∧ ((LEFTISTHEAP_HEAP_TYPE a x_2_x2_3_ v1_3) ∧ (LEFTISTHEAP_HEAP_TYPE a x_1_x2_4_ v1_4))))
/- HOL4: empty_v, specified by the saved theorem LEFTISTHEAP_HEAP_TYPE a empty empty_v (which determines it) -/
def empty_v : v := LEFTISTHEAP_HEAP_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: LeftistHeap_env =
  write_cons «Tree» (4,TypeStamp «Tree» 6 1) (write_cons «Empty» (0,TypeStamp «Empty» 6 0) ListProg_env_81) -/
def LeftistHeap_env : sem_env v :=
  write_cons (mlit "Tree") (4, TypeStamp (mlit "Tree") 6 1) (write_cons (mlit "Empty") (0, TypeStamp (mlit "Empty") 6 0) ListProg_env_81)
/- HOL4: rank_v =
  Closure (merge_env LeftistHeap_env init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Empty»)) [],Lit (IntLit 0));
        (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def rank_v : v :=
  Closure (merge_env LeftistHeap_env init_env) (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v4")))])
/- HOL4: LeftistHeap_env_0 = write «rank» rank_v LeftistHeap_env -/
def LeftistHeap_env_0 : sem_env v :=
  write (mlit "rank") rank_v LeftistHeap_env
/- HOL4: make_node_v =
  Closure (merge_env LeftistHeap_env_0 init_env) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (App (Test (Compare Geq) IntT)
                [App Opapp [Var (Short «rank»); Var (Short «v1»)]; App Opapp [Var (Short «rank»); Var (Short «v2»)]])
             (Con (SOME (Short «Tree»))
                [App (Arith Add IntT) [App Opapp [Var (Short «rank»); Var (Short «v2»)]; Lit (IntLit 1)];
                 Var (Short «v3»); Var (Short «v1»); Var (Short «v2»)])
             (Con (SOME (Short «Tree»))
                [App (Arith Add IntT) [App Opapp [Var (Short «rank»); Var (Short «v1»)]; Lit (IntLit 1)];
                 Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])))) -/
def make_node_v : v :=
  Closure (merge_env LeftistHeap_env_0 init_env) (mlit "v3") (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v1"))], ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "Tree"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Tree"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))))
/- HOL4: LeftistHeap_env_1 = write «make_node» make_node_v LeftistHeap_env_0 -/
def LeftistHeap_env_1 : sem_env v :=
  write (mlit "make_node") make_node_v LeftistHeap_env_0
/- HOL4: LeftistHeap_env_2 = write «empty» empty_v LeftistHeap_env_1 -/
def LeftistHeap_env_2 : sem_env v :=
  write (mlit "empty") empty_v LeftistHeap_env_1
/- HOL4: is_empty_v =
  Closure (merge_env LeftistHeap_env_2 init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Empty»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_empty_v : v :=
  Closure (merge_env LeftistHeap_env_2 init_env) (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: LeftistHeap_env_3 = write «is_empty» is_empty_v LeftistHeap_env_2 -/
def LeftistHeap_env_3 : sem_env v :=
  write (mlit "is_empty") is_empty_v LeftistHeap_env_2
/- HOL4: merge_v =
  Recclosure (merge_env LeftistHeap_env_3 init_env)
    [(«merge»,«v12»,
      Fun «v9»
        (Fun «v10»
           (Fun «v11»
              (Mat (Var (Short «v11»))
                 [(Pcon (SOME (Short «Empty»)) [],Var (Short «v10»));
                  (Pcon (SOME (Short «Tree»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
                   Mat (Var (Short «v10»))
                     [(Pcon (SOME (Short «Empty»)) [],
                       Con (SOME (Short «Tree»))
                         [Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»)]);
                      (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «v9»); App Opapp [Var (Short «v12»); Var (Short «v3»)]];
                             App Opapp [Var (Short «v12»); Var (Short «v7»)]])
                         (App Opapp
                            [App Opapp [App Opapp [Var (Short «make_node»); Var (Short «v3»)]; Var (Short «v2»)];
                             App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v12»)]; Var (Short «v9»)];
                                   Var (Short «v1»)];
                                Con (SOME (Short «Tree»))
                                  [Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»)]]])
                         (App Opapp
                            [App Opapp [App Opapp [Var (Short «make_node»); Var (Short «v7»)]; Var (Short «v6»)];
                             App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v12»)]; Var (Short «v9»)];
                                   Con (SOME (Short «Tree»))
                                     [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]];
                                Var (Short «v5»)]]))])]))))] «merge» -/
def merge_v : v :=
  Recclosure (merge_env LeftistHeap_env_3 init_env) [((mlit "merge"), (mlit "v12"), ast.Fun (mlit "v9") (ast.Fun (mlit "v10") (ast.Fun (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v10"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v9")), ast.App ast.Opapp [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v3"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v7"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "make_node")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "make_node")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v9"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v5"))]]))])]))))] (mlit "merge")
/- HOL4: LeftistHeap_env_4 = write «merge» merge_v LeftistHeap_env_3 -/
def LeftistHeap_env_4 : sem_env v :=
  write (mlit "merge") merge_v LeftistHeap_env_3
/- HOL4: insert_v =
  Closure (merge_env LeftistHeap_env_4 init_env) «v1»
    (Fun «v3»
       (Fun «v4»
          (Fun «v2»
             (App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v1»)]; Var (Short «v3»)];
                    Con (SOME (Short «Tree»))
                      [Lit (IntLit 1); Var (Short «v4»); Con (SOME (Short «Empty»)) []; Con (SOME (Short «Empty»)) []]];
                 Var (Short «v2»)])))) -/
def insert_v : v :=
  Closure (merge_env LeftistHeap_env_4 init_env) (mlit "v1") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "Tree"))) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Empty"))) []]], ast.Var (Short (mlit "v2"))]))))
/- HOL4: LeftistHeap_env_5 = write «insert» insert_v LeftistHeap_env_4 -/
def LeftistHeap_env_5 : sem_env v :=
  write (mlit "insert") insert_v LeftistHeap_env_4
/- HOL4: find_min_v =
  Closure (merge_env LeftistHeap_env_5 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def find_min_v : v :=
  Closure (merge_env LeftistHeap_env_5 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v3")))])
/- HOL4: LeftistHeap_env_6 = write «find_min» find_min_v LeftistHeap_env_5 -/
def LeftistHeap_env_6 : sem_env v :=
  write (mlit "find_min") find_min_v LeftistHeap_env_5
/- HOL4: delete_min_v =
  Closure (merge_env LeftistHeap_env_6 init_env) «v5»
    (Fun «v6»
       (Fun «v»
          (Mat (Var (Short «v»))
             [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
              (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
               App Opapp
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v5»)]; Var (Short «v6»)]; Var (Short «v2»)];
                  Var (Short «v1»)])]))) -/
def delete_min_v : v :=
  Closure (merge_env LeftistHeap_env_6 init_env) (mlit "v5") (ast.Fun (mlit "v6") (ast.Fun (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])])))
/- HOL4: LeftistHeap_env_7 = write «delete_min» delete_min_v LeftistHeap_env_6 -/
def LeftistHeap_env_7 : sem_env v :=
  write (mlit "delete_min") delete_min_v LeftistHeap_env_6
/- HOL4: ∀ffi po.
    LeftistHeap_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def LeftistHeap_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    LeftistHeap_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def LeftistHeap_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_rank_code : ast.exp
  temp_make_node_code : ast.exp
  temp_is_empty_code : ast.exp
  temp_insert_code : ast.exp
  temp_find_min_code : ast.exp
  temp_empty_code : ast.exp
  temp_delete_min_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: LeftistHeap$@temp____rank_code____ : exp -/
def temp_rank_code : ast.exp := temporaryCode.temp_rank_code
/- HOL4: LeftistHeap$@temp____make_node_code____ : exp -/
def temp_make_node_code : ast.exp := temporaryCode.temp_make_node_code
/- HOL4: LeftistHeap$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: LeftistHeap$@temp____insert_code____ : exp -/
def temp_insert_code : ast.exp := temporaryCode.temp_insert_code
/- HOL4: LeftistHeap$@temp____find_min_code____ : exp -/
def temp_find_min_code : ast.exp := temporaryCode.temp_find_min_code
/- HOL4: LeftistHeap$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: LeftistHeap$@temp____delete_min_code____ : exp -/
def temp_delete_min_code : ast.exp := temporaryCode.temp_delete_min_code

/- HOL4: !get_key leq h1 h2.
  heap_to_bag (merge get_key leq h1 h2) =
  BAG_UNION (heap_to_bag h1) (heap_to_bag h2) -/
theorem merge_bag : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : heap α),
    heap_to_bag (merge get_key leq h1 h2) = BAG_UNION (heap_to_bag h1) (heap_to_bag h2) := by
  intro k r a b
  fun_induction merge k r a b
  all_goals try unfold make_node; split
  all_goals funext z; simp_all only [heap_to_bag, BAG_UNION,BAG_INSERT,EMPTY_BAG] <;> grind

/- HOL4: !get_key leq h1 h2.
  WeakLinearOrder leq ∧
  is_heap_ordered get_key leq h1 ∧
  is_heap_ordered get_key leq h2
  ⇒
  is_heap_ordered get_key leq (merge get_key leq h1 h2) -/
theorem merge_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : heap α),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2 →
    is_heap_ordered get_key leq (merge get_key leq h1 h2) := by
  rintro k r a b ⟨w,oa,ob⟩
  have tr := w.1.2.2
  have refl := w.1.1
  have node : ∀ x a b, is_heap_ordered k r a → is_heap_ordered k r b →
      BAG_EVERY (fun y => r (k x) (k y)) (heap_to_bag a) →
      BAG_EVERY (fun y => r (k x) (k y)) (heap_to_bag b) →
      is_heap_ordered k r (make_node x a b) := by
    intros
    unfold make_node
    split <;> simp [is_heap_ordered, *] <;> omega
  fun_induction merge k r a b
  all_goals first | assumption | apply node
  all_goals simp only [is_heap_ordered] at *
  all_goals try solve | grind
  all_goals
    intro z hz
    rw [merge_bag] at hz
    simp only [heap_to_bag, BAG_IN, BAG_UNION, BAG_INSERT] at hz
    have cmp := w.2
    simp only [BAG_EVERY,BAG_IN] at *
    grind [transitive,trichotomous,reflexive]

/- HOL4: !h get_key leq x.
  heap_to_bag (insert get_key leq x h) = BAG_INSERT x (heap_to_bag h) -/
theorem insert_bag : ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop) (x : α),
    heap_to_bag (insert get_key leq x h) = BAG_INSERT x (heap_to_bag h) := by
  intro h k r x
  rw [insert,merge_bag]
  funext z
  simp [heap_to_bag,BAG_INSERT,BAG_UNION,EMPTY_BAG]
  grind

/- HOL4: !get_key leq x h.
  WeakLinearOrder leq ∧ is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (insert get_key leq x h) -/
theorem insert_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (x : α) (h : heap α),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h →
    is_heap_ordered get_key leq (insert get_key leq x h) := by
  rintro k r x h ⟨w,o⟩
  exact merge_heap_ordered _ _ _ _ ⟨w,by simp [is_heap_ordered,heap_to_bag,BAG_EVERY,BAG_IN,EMPTY_BAG],o⟩

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧ (h ≠ Empty) ∧ is_heap_ordered get_key leq h
  ⇒
  BAG_IN (find_min h) (heap_to_bag h) ∧
  (!y. BAG_IN y (heap_to_bag h) ⇒ leq (get_key (find_min h)) (get_key y)) -/
theorem find_min_correct [Nonempty α] :
    ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ Empty ∧ is_heap_ordered get_key leq h →
    BAG_IN (find_min h) (heap_to_bag h) ∧
    (∀ y, BAG_IN y (heap_to_bag h) → leq (get_key (find_min h)) (get_key y)) := by
  rintro h k r ⟨w,ne,o⟩
  cases h with
  | Empty => contradiction
  | Tree n x a b =>
    obtain ⟨_,_,ha,hb,_⟩ := o
    simp only [find_min,heap_to_bag,BAG_IN,BAG_INSERT,BAG_UNION]
    constructor
    · simp
    intro y hy
    have u := ha y
    have v := hb y
    have z := w.1.1 (k x)
    unfold BAG_IN at u v
    grind

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧ (h ≠ Empty) ∧ is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (delete_min get_key leq h) ∧
  (heap_to_bag (delete_min get_key leq h) =
   BAG_DIFF (heap_to_bag h) (EL_BAG (find_min h))) -/
theorem delete_min_correct [Nonempty α] :
    ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ Empty ∧ is_heap_ordered get_key leq h →
    is_heap_ordered get_key leq (delete_min get_key leq h) ∧
    heap_to_bag (delete_min get_key leq h) =
      BAG_DIFF (heap_to_bag h) (EL_BAG (find_min h)) := by
  rintro h k r ⟨w,ne,o⟩
  cases h with
  | Empty => contradiction
  | Tree n x a b =>
    rw [delete_min]
    refine ⟨merge_heap_ordered _ _ _ _ ⟨w,o.1,o.2.1⟩,?_⟩
    rw [merge_bag]
    funext z
    simp [heap_to_bag,find_min,BAG_DIFF,EL_BAG,BAG_INSERT,EMPTY_BAG]
    grind

/- HOL4: !get_key leq h. delete_min_side get_key leq h = (h ≠ Empty) -/
theorem delete_min_side_thm : ∀ (get_key : α → β) (leq : β → β → Prop) (h : heap α),
    delete_min_side get_key leq h ↔ h ≠ Empty := by
  intro k r h
  cases h <;> simp [delete_min_side]

/- HOL4: !h. find_min_side h = (h ≠ Empty) -/
theorem find_min_side_thm : ∀ h : heap α, find_min_side h ↔ h ≠ Empty := by
  intro h
  cases h <;> simp [find_min_side]

/- HOL4: (LEFTISTHEAP_HEAP_TYPE a ⟶ NUM) rank rank_v -/
theorem rank_v_thm (a : α → v → Prop) : Arrow (LEFTISTHEAP_HEAP_TYPE a) NUM rank rank_v := by
  unfold rank_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u t hu
  cases t <;> rw [LEFTISTHEAP_HEAP_TYPE] at hu
  all_goals first | subst u | obtain ⟨i,j,k,l,rfl,hi,hj,hk⟩ := hu
  all_goals
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP, if_pos rfl]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    have look :
        nsLookup (merge_env LeftistHeap_env init_env).c (Short (mlit "Empty")) =
          some (0, TypeStamp (mlit "Empty") 6 0) ∧
        nsLookup (merge_env LeftistHeap_env init_env).c (Short (mlit "Tree")) =
          some (4, TypeStamp (mlit "Tree") 6 1) := by
      unfold merge_env LeftistHeap_env
      simp only [write_cons,write]
      cases ListProg_env_81.c; cases init_env.c
      simp +decide [nsAppend,nsSing,nsLookup,ALOOKUP,mlit]
    simp only [mlit] at look
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
    · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      first | exact Eval_Val_NUM _ 0 | exact Eval_Var_Short _ _ hi _ _ (by cases (merge_env LeftistHeap_env init_env).v; simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit])

end LeftistHeap

namespace Aux.M7PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog LeftistHeap
open ml_translator hiding Eq And
set_option maxRecDepth 8192
theorem makeNode {α : Type} (a : α → v → Prop) :
    Arrow a (Arrow (LEFTISTHEAP_HEAP_TYPE a) (Arrow (LEFTISTHEAP_HEAP_TYPE a)
      (LEFTISTHEAP_HEAP_TYPE a))) make_node make_node_v := by
  unfold make_node_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro vx x hx
  apply Eval_Fun
  intro vl l hl
  apply Eval_Fun
  intro vr r hr
  let e := write (mlit "v2") vr (write (mlit "v1") vl
    (write (mlit "v3") vx (merge_env LeftistHeap_env_0 init_env)))
  have key : ml_translator.Eval e (ast.Var (Short (mlit "rank")))
      (Arrow (LEFTISTHEAP_HEAP_TYPE a) NUM rank) := by
    apply Eval_Var_Short _ _ (rank_v_thm a)
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have el : ml_translator.Eval e (ast.Var (Short (mlit "v1"))) (LEFTISTHEAP_HEAP_TYPE a l) := by
    unfold e; simp +decide [Eval_Var_SIMP,mlit,hl]
  have er : ml_translator.Eval e (ast.Var (Short (mlit "v2"))) (LEFTISTHEAP_HEAP_TYPE a r) := by
    unfold e; rw [Eval_Var_SIMP,if_pos rfl]; exact hr
  have ex : ml_translator.Eval e (ast.Var (Short (mlit "v3"))) (a x) := by
    unfold e; simp +decide [Eval_Var_SIMP,mlit,hx]
  have rl := Eval_Arrow _ _ _ _ _ _ _ key el
  have rr := Eval_Arrow _ _ _ _ _ _ _ key er
  unfold make_node
  apply Aux.M5PartA.ifBool (Eval_NUM_GREATER_EQ _ _ _ _ _ rl rr)
  · intro h; rw [if_pos h]
    apply Eval_Con _ _ _ [(NUM (rank r + 1),_), (a x,_),
        (LEFTISTHEAP_HEAP_TYPE a l,_),(LEFTISTHEAP_HEAP_TYPE a r,_)] (TypeStamp (mlit "Tree") 6 1)
    refine ⟨?_,⟨Eval_NUM_ADD _ _ _ _ _ rr (Eval_Val_NUM _ 1),ex,el,er,trivial⟩,?_⟩
    · change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    rintro (_|⟨i,_|⟨j,_|⟨k,_|⟨o,_|os⟩⟩⟩⟩) g <;> simp [LIST_REL] at g
    exact ⟨i,j,k,o,rfl,g⟩
  · intro h; rw [if_neg h]
    apply Eval_Con _ _ _ [(NUM (rank l + 1),_), (a x,_),
        (LEFTISTHEAP_HEAP_TYPE a r,_),(LEFTISTHEAP_HEAP_TYPE a l,_)] (TypeStamp (mlit "Tree") 6 1)
    refine ⟨?_,⟨Eval_NUM_ADD _ _ _ _ _ rl (Eval_Val_NUM _ 1),ex,er,el,trivial⟩,?_⟩
    · change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    rintro (_|⟨i,_|⟨j,_|⟨k,_|⟨o,_|os⟩⟩⟩⟩) g <;> simp [LIST_REL] at g
    exact ⟨i,j,k,o,rfl,g⟩
end Aux.M7PartD

namespace LeftistHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ LEFTISTHEAP_HEAP_TYPE a ⟶ LEFTISTHEAP_HEAP_TYPE a ⟶ LEFTISTHEAP_HEAP_TYPE a) merge merge_v -/
theorem merge_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (LEFTISTHEAP_HEAP_TYPE a) (Arrow (LEFTISTHEAP_HEAP_TYPE a)
        (LEFTISTHEAP_HEAP_TYPE a)))) merge merge_v := by
  set_option maxHeartbeats 12000000 in
  let H := LEFTISTHEAP_HEAP_TYPE a
  let E := merge_env LeftistHeap_env_3 init_env
  let body := match merge_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ (.Fun _ t)))] _ => t
    | _ => ast.Var (Short (mlit "merge"))
  let base := write (mlit "merge") merge_v E
  let run := fun (l r : heap α) =>
    ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
    Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → H l vl → H r vr →
    ml_translator.Eval (write (mlit "v11") vr (write (mlit "v10") vl
      (write (mlit "v9") vc (write (mlit "v12") vg base)))) body (H (merge g c l r))
  have curry : ∀ (L R : heap α → semanticPrimitives.v → Prop),
      (∀ l r, ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
        Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → L l vl → R r vr →
        ml_translator.Eval (write (mlit "v11") vr (write (mlit "v10") vl
          (write (mlit "v9") vc (write (mlit "v12") vg base)))) body (H (merge g c l r))) →
      Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL)) (Arrow L (Arrow R H))) merge merge_v := by
    intro L R h g vg hg rs po
    have ev : ml_translator.Eval (write (mlit "v12") vg base)
        (ast.Fun (mlit "v9") (ast.Fun (mlit "v10") (ast.Fun (mlit "v11") body)))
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
  have h0 : nsLookup E.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup E.c (Short (mlit "Tree")) = some (4,TypeStamp (mlit "Tree") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have tree : ∀ (e : sem_env v) n x l r i j k o,
      e.c = E.c → ml_translator.Eval e i (NUM n) → ml_translator.Eval e j (a x) →
      ml_translator.Eval e k (H l) → ml_translator.Eval e o (H r) →
      ml_translator.Eval e (ast.Con (some (Short (mlit "Tree"))) [i,j,k,o]) (H (Tree n x l r)) := by
    intro e n x l r i j k o he hi hj hk ho
    apply Eval_Con _ _ _ [(NUM n,i),(a x,j),(H l,k),(H r,o)] (TypeStamp (mlit "Tree") 6 1)
    refine ⟨?_,⟨hi,hj,hk,ho,trivial⟩,?_⟩
    · unfold lookup_cons; rw [he]; exact h1
    rintro (_|⟨u,_|⟨w,_|⟨z,_|⟨q,_|os⟩⟩⟩⟩) h <;> simp [LIST_REL] at h
    exact ⟨u,w,z,q,rfl,h⟩
  change nsLookup base.c _ = _ at h0 h1
  simp only [mlit] at h0 h1
  let sz := heap_size (α := α) (fun _ => 0)
  suffices all : ∀ d : Nat, ∀ l r, sz l + sz r < d → run l r from
    curry H H (fun l r => all _ l r (Nat.lt_succ_self _))
  intro d
  induction d with
  | zero => intro l r h; omega
  | succ d ih =>
    intro l r less g c vg vc vl vr hg hc hl hr
    have ev : ∀ (n : mlstring) (x : semanticPrimitives.v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP, if_pos rfl]
    change ml_translator.Eval _ (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v10"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v9")), ast.App ast.Opapp [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v3"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v7"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "make_node")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "make_node")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v9"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v5"))]]))])]) _
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    unfold H at hr hl
    cases r with
    | Empty =>
      rw [LEFTISTHEAP_HEAP_TYPE] at hr
      subst hr
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      rw [merge]
      apply Eval_Var_Short _ _ hl
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    | Tree m y p q =>
      rw [LEFTISTHEAP_HEAP_TYPE] at hr
      obtain ⟨um,uy,up,uq,rfl,hm,hy,hp,hq⟩ := hr
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      apply Aux.M5PartA.matEval (P := fun u => u = vl)
      · apply Eval_Var_Short (fun u => u = vl) vl rfl
        change nsLookup («namespace».Bind _ _) _ = _
        simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ rfl t
      cases l with
      | Empty =>
        rw [LEFTISTHEAP_HEAP_TYPE] at hl
        subst hl
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
        rw [merge]
        apply tree
        · rfl
        · apply Eval_Var_Short _ _ hm; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hp; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hq; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      | Tree n x i j =>
        rw [LEFTISTHEAP_HEAP_TYPE] at hl
        obtain ⟨un,ux,ui,uj,rfl,hn,hx,hi,hj⟩ := hl
        constructor
        · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
          h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
        refine ⟨_,_,?_,fun _ => rfl⟩
        rw [merge]
        have left := lift j (Tree m y p q) (ih _ _ (by simp [sz,heap_size] at less ⊢; omega))
        have right := lift (Tree n x i j) q (ih _ _ (by simp [sz,heap_size] at less ⊢; omega))
        apply Aux.M5PartA.ifBool (p := c (g x) (g y))
        · apply Eval_Arrow b BOOL
          · apply Eval_Arrow b (Arrow b BOOL)
            · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            apply Eval_Arrow a b
            · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Arrow a b
          · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · intro cond
          rw [if_pos cond]
          apply Eval_Arrow H
          · apply Eval_Arrow H
            · apply Eval_Arrow a
              · apply Eval_Var_Short _ _ (Aux.M7PartD.makeNode a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Arrow (ml_translator.Eq H (Tree m y p q))
          apply Eval_Arrow (ml_translator.Eq H j)
          apply Eval_Arrow (Arrow b (Arrow b BOOL))
          apply Eval_Arrow (Arrow a b)
          · apply Eval_Var_Short _ _ left; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Eq; apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Eq
            apply tree
            · rfl
            · apply Eval_Var_Short _ _ hm; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hp; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hq; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · intro cond
          rw [if_neg cond]
          apply Eval_Arrow H
          · apply Eval_Arrow H
            · apply Eval_Arrow a
              · apply Eval_Var_Short _ _ (Aux.M7PartD.makeNode a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hp; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Arrow (ml_translator.Eq H q)
          apply Eval_Arrow (ml_translator.Eq H (Tree n x i j))
          apply Eval_Arrow (Arrow b (Arrow b BOOL))
          apply Eval_Arrow (Arrow a b)
          · apply Eval_Var_Short _ _ right; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Eq
            apply tree
            · rfl
            · apply Eval_Var_Short _ _ hn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Eq; apply Eval_Var_Short _ _ hq; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: (a ⟶ LEFTISTHEAP_HEAP_TYPE a ⟶ LEFTISTHEAP_HEAP_TYPE a ⟶ LEFTISTHEAP_HEAP_TYPE a) make_node make_node_v -/
theorem make_node_v_thm (a : α → v → Prop) :
    Arrow a (Arrow (LEFTISTHEAP_HEAP_TYPE a) (Arrow (LEFTISTHEAP_HEAP_TYPE a)
      (LEFTISTHEAP_HEAP_TYPE a))) make_node make_node_v := by
  exact Aux.M7PartD.makeNode a

/- HOL4: (LEFTISTHEAP_HEAP_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (LEFTISTHEAP_HEAP_TYPE a) BOOL is_empty is_empty_v := by
  unfold is_empty_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u t hu
  cases t <;> rw [LEFTISTHEAP_HEAP_TYPE] at hu
  all_goals first | subst u | obtain ⟨i,j,k,l,rfl,hi,hj,hk⟩ := hu
  all_goals
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP, if_pos rfl]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    have look :
        nsLookup (merge_env LeftistHeap_env_2 init_env).c (Short (mlit "Empty")) =
          some (0, TypeStamp (mlit "Empty") 6 0) ∧
        nsLookup (merge_env LeftistHeap_env_2 init_env).c (Short (mlit "Tree")) =
          some (4, TypeStamp (mlit "Tree") 6 1) := by
      unfold merge_env LeftistHeap_env_2 LeftistHeap_env_1 LeftistHeap_env_0 LeftistHeap_env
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

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ a ⟶ LEFTISTHEAP_HEAP_TYPE a ⟶ LEFTISTHEAP_HEAP_TYPE a) insert insert_v -/
theorem insert_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (LEFTISTHEAP_HEAP_TYPE a) (LEFTISTHEAP_HEAP_TYPE a)))) insert insert_v := by
  unfold insert_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro vg g hg
  apply Eval_Fun
  intro vc c hc
  apply Eval_Fun
  intro vx x hx
  apply Eval_Fun
  intro vt t ht
  unfold insert
  apply Eval_Arrow (LEFTISTHEAP_HEAP_TYPE a)
  apply Eval_Arrow (LEFTISTHEAP_HEAP_TYPE a)
  apply Eval_Arrow (Arrow b (Arrow b BOOL))
  apply Eval_Arrow (Arrow a b)
  · apply Eval_Var_Short _ _ (merge_v_thm a b)
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hg
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hc
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  · have emp : ∀ e : sem_env v, nsLookup e.c (Short (mlit "Empty")) =
        some (0,TypeStamp (mlit "Empty") 6 0) →
        ml_translator.Eval e (ast.Con (some (Short (mlit "Empty"))) [])
          (LEFTISTHEAP_HEAP_TYPE a Empty) := by
      intro e he
      apply Eval_Con _ _ _ [] (TypeStamp (mlit "Empty") 6 0)
      refine ⟨he,trivial,?_⟩
      intro vs hv
      cases vs <;> simp [LIST_REL,LEFTISTHEAP_HEAP_TYPE] at hv ⊢
    apply Eval_Con _ _ _ [(NUM 1,_),(a x,_),(LEFTISTHEAP_HEAP_TYPE a Empty,_),
        (LEFTISTHEAP_HEAP_TYPE a Empty,_)] (TypeStamp (mlit "Tree") 6 1)
    refine ⟨?_,⟨Eval_Val_NUM _ 1,Eval_Var_Short _ _ hx _ _ ?_,emp _ ?_,emp _ ?_,trivial⟩,?_⟩
    all_goals try
      change nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    rintro (_|⟨i,_|⟨j,_|⟨k,_|⟨o,_|os⟩⟩⟩⟩) h <;> simp [LIST_REL] at h
    exact ⟨i,j,k,o,rfl,h⟩
  · apply Eval_Var_Short _ _ ht
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: [PRECONDITION (find_min_side v)]
  ⊢ (Eq (LEFTISTHEAP_HEAP_TYPE a) v ⟶ a) find_min find_min_v -/
theorem find_min_v_thm [Nonempty α] (a : α → v → Prop) (v : heap α)
    (h : PRECONDITION (find_min_side v)) :
    Arrow (ml_translator.Eq (LEFTISTHEAP_HEAP_TYPE a) v) a find_min find_min_v := by
  unfold find_min_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u _ ⟨rfl,hu⟩
  cases v
  · simp [PRECONDITION,find_min_side] at h
  rw [LEFTISTHEAP_HEAP_TYPE] at hu
  obtain ⟨i,j,k,l,rfl,hi,hj,hk⟩ := hu
  all_goals
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP, if_pos rfl]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    have look :
        nsLookup (merge_env LeftistHeap_env_5 init_env).c (Short (mlit "Empty")) =
          some (0, TypeStamp (mlit "Empty") 6 0) ∧
        nsLookup (merge_env LeftistHeap_env_5 init_env).c (Short (mlit "Tree")) =
          some (4, TypeStamp (mlit "Tree") 6 1) := by
      unfold merge_env LeftistHeap_env_5 LeftistHeap_env_4 LeftistHeap_env_3 LeftistHeap_env_2 LeftistHeap_env_1 LeftistHeap_env_0 LeftistHeap_env
      simp only [write_cons,write]
      cases ListProg_env_81.c; cases init_env.c
      simp +decide [nsAppend,nsSing,nsLookup,ALOOKUP,mlit]
    simp only [mlit] at look
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
    · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      exact Eval_Var_Short _ _ hj _ _ (by cases (merge_env LeftistHeap_env_5 init_env).v; simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit])

/- HOL4: LEFTISTHEAP_HEAP_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : LEFTISTHEAP_HEAP_TYPE a empty empty_v := by
  rfl

/- HOL4: [PRECONDITION (delete_min_side v5 v6 v)]
  ⊢ (Eq (a ⟶ b) v5 ⟶ Eq (b ⟶ b ⟶ BOOL) v6 ⟶ Eq (LEFTISTHEAP_HEAP_TYPE a) v ⟶ LEFTISTHEAP_HEAP_TYPE a) delete_min
  delete_min_v -/
theorem delete_min_v_thm (a : α → v → Prop) (b : β → v → Prop)
    (v5 : α → β) (v6 : β → β → Prop) (v : heap α)
    (h : PRECONDITION (delete_min_side v5 v6 v)) :
    Arrow (ml_translator.Eq (Arrow a b) v5) (Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) v6)
      (Arrow (ml_translator.Eq (LEFTISTHEAP_HEAP_TYPE a) v) (LEFTISTHEAP_HEAP_TYPE a)))
      delete_min delete_min_v := by
  unfold delete_min_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro vg _ ⟨rfl,hg⟩
  apply Eval_Fun
  rintro vc _ ⟨rfl,hc⟩
  apply Eval_Fun
  rintro vt _ ⟨rfl,ht⟩
  obtain ⟨r,l,x,n,rfl⟩ := h.1
  rw [LEFTISTHEAP_HEAP_TYPE] at ht
  obtain ⟨i,j,k,o,rfl,hi,hj,hk,ho⟩ := ht
  apply Aux.M5PartA.matEval (P := fun y => y = Conv (some (TypeStamp (mlit "Tree") 6 1)) [i,j,k,o])
  · rw [Eval_Var_SIMP,if_pos rfl]
  rintro _ rfl s
  have h0 : nsLookup (merge_env LeftistHeap_env_6 init_env).c (Short (mlit "Empty")) =
      some (0,TypeStamp (mlit "Empty") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup (merge_env LeftistHeap_env_6 init_env).c (Short (mlit "Tree")) =
      some (4,TypeStamp (mlit "Tree") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  rw [delete_min]
  apply Eval_Arrow (LEFTISTHEAP_HEAP_TYPE a)
  apply Eval_Arrow (LEFTISTHEAP_HEAP_TYPE a)
  apply Eval_Arrow (Arrow b (Arrow b BOOL))
  apply Eval_Arrow (Arrow a b)
  · apply Eval_Var_Short _ _ (merge_v_thm a b)
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hg
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hc
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hk
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ ho
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]

end LeftistHeap

