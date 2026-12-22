-- Translation of CakeML `translator/okasaki-examples/LazyPairingHeapScript.sml` (milestone 7).
import CakeML.Translator.OkasakiExamples.OkasakiMisc
import CakeML.Aux.M7PartB.Eval
import CakeML.Prelude.BagExtra
import CakeML.Basis.ListProg
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace LazyPairingHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: Datatype:
  heap = Empty | Tree 'a heap heap -/
inductive heap (α : Type) where
  | Empty : heap α
  | Tree : α → (heap α) → (heap α) → heap α
instance {α : Type} : Nonempty (heap α) := ⟨.Empty⟩
export heap (Empty Tree)
/- HOL4: (∀v f. heap_CASE Empty v f = v) ∧ ∀a0 a1 a2 v f. heap_CASE (Tree a0 a1 a2) v f = f a0 a1 a2 -/
def heap_CASE {α ρ : Type} : heap α → (ρ) → (α → (heap α) → (heap α) → ρ) → ρ
  | .Empty, v, f => v
  | .Tree a0 a1 a2, v, f => f a0 a1 a2
/- HOL4: (∀f0. heap_size f0 Empty = 0) ∧
  ∀f0 a0 a1 a2. heap_size f0 (Tree a0 a1 a2) = 1 + f0 a0 + heap_size f0 a1 + heap_size f0 a2 -/
def heap_size  {α : Type} (f0 : α → Nat) : heap α → Nat
  | .Empty => 0
  | .Tree a0 a1 a2 => ((1 + (f0 a0)) + (heap_size f0 a1)) + (heap_size f0 a2)
/- HOL4: heapMAP f Empty = Empty ∧ heapMAP f (Tree a0 a1 a2) = Tree (f a0) (heapMAP f a1) (heapMAP f a2) -/
def heapMAP {α β : Type} (f : α → β) : heap α → heap β
  | .Empty => Empty
  | .Tree a0 a1 a2 => Tree (f a0) (heapMAP f a1) (heapMAP f a2)
/- HOL4: heapSET Empty = ∅ ∧ heapSET (Tree a0 a1 a2) = a0 INSERT heapSET a1 ∪ heapSET a2 -/
def heapSET {α : Type} : heap α → set α
  | .Empty => EMPTY
  | .Tree a0 a1 a2 => INSERT a0 (UNION (heapSET a1) (heapSET a2))
/- HOL4: heapREL = (λR x y. ∃z. (∀p. p ∈ heapSET z ⇒ R (FST p) (SND p)) ∧ heapMAP FST z = x ∧ heapMAP SND z = y) -/
def heapREL {α β : Type} (R : α → β → Prop) (x : heap α) (y : heap β) : Prop :=
  ∃ z : heap (α × β), (∀ p, p ∈ heapSET z → R p.1 p.2) ∧ heapMAP Prod.fst z = x ∧ heapMAP Prod.snd z = y
def Aux.heap_from {α : Type} : Unit ⊕ (α × (heap α) × (heap α)) → heap α
  | .inl () => .Empty 
  | .inr ((x0, x1, x2)) => .Tree x0 x1 x2
def Aux.heap_layerSET {α : Type} : Unit ⊕ (α × (heap α) × (heap α)) → set α
  | .inl () => EMPTY
  | .inr ((x0, x1, x2)) => (UNION (UNION (INSERT x0 EMPTY) (heapSET x1)) (heapSET x2))
/- HOL4: ∀f af. heapMAP f (heap_CONS af) = heap_CONS (SUM_MAP I (f ## heapMAP f ## heapMAP f) af) -/
/- HOL4: ∀af.
    heapSET (heap_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
       setR) af ∪
    BIGUNION
      (IMAGE heapSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘
             setR) af)) -/
structure Aux.heapLayer where
  pack : {α : Type} → Unit ⊕ (α × (heap α) × (heap α)) → heap α
  natural : ∀ {α β : Type} (f : α → β) (x : Unit ⊕ (α × (heap α) × (heap α))),
    heapMAP f (pack x) = pack ((Sum.map _root_.id (Prod.map f (Prod.map (heapMAP f) (heapMAP f)))) x)
  support : ∀ {α : Type} (x : Unit ⊕ (α × (heap α) × (heap α))), heapSET (pack x) = Aux.heap_layerSET x
def Aux.heap_layer : Aux.heapLayer :=
  Classical.choice ⟨⟨Aux.heap_from, by
    intro α β f x
    rcases x with ⟨⟩ | ⟨x0, x1, x2⟩ <;> simp [Aux.heap_from, heapMAP, Prod.map, Sum.map], by
    intro α x
    rcases x with ⟨⟩ | ⟨x0, x1, x2⟩ <;> (funext y; simp [Aux.heap_from, heapSET, Aux.heap_layerSET, UNION, INSERT, EMPTY, or_comm, or_left_comm, or_assoc])⟩⟩
/- HOL4: ∀f af. heapMAP f (heap_CONS af) = heap_CONS (SUM_MAP I (f ## heapMAP f ## heapMAP f) af) -/
def heap_CONS {α : Type} : Unit ⊕ (α × (heap α) × (heap α)) → heap α := Aux.heap_layer.pack

/- HOL4: heap_to_bag Empty = {||} ∧ ∀x h1 h2. heap_to_bag (Tree x h1 h2) = BAG_INSERT x (heap_to_bag h1 ⊎ heap_to_bag h2) -/
def heap_to_bag : heap α → bag α
  | .Empty => EMPTY_BAG
  | .Tree x h1 h2 => BAG_INSERT x (BAG_UNION (heap_to_bag h1) (heap_to_bag h2))
/- HOL4: (∀get_key leq. is_heap_ordered get_key leq Empty ⇔ T) ∧
  ∀get_key leq x h1 h2.
    is_heap_ordered get_key leq (Tree x h1 h2) ⇔
    is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2 ∧
    BAG_EVERY (λy. leq (get_key x) (get_key y)) (heap_to_bag h1) ∧
    BAG_EVERY (λy. leq (get_key x) (get_key y)) (heap_to_bag h2) -/
def is_heap_ordered (get_key : α → β) (leq : β → β → Prop) : heap α → Prop
  | .Empty => True
  | .Tree x h1 h2 => (is_heap_ordered get_key leq h1) ∧ ((is_heap_ordered get_key leq h2) ∧ ((BAG_EVERY (fun y => leq (get_key x) (get_key y)) (heap_to_bag h1)) ∧ (BAG_EVERY (fun y => leq (get_key x) (get_key y)) (heap_to_bag h2))))
/- HOL4: empty = Empty -/
def empty : heap α :=
  Empty
/- HOL4: (is_empty Empty ⇔ T) ∧ (is_empty (Tree v v1 v2) ⇔ F) -/
def is_empty : heap α → Prop
  | .Empty => True
  | .Tree v v1 v2 => False

/-- `merge` together with the size equation that its nested recursion needs -/
def Aux.merge_sized (get_key : α → β) (leq : β → β → Prop) :
    (a b : heap α) → { h : heap α // heap_size (fun _ => 0) h = heap_size (fun _ => 0) a + heap_size (fun _ => 0) b }
  | a, .Empty => ⟨a, by simp [heap_size]⟩
  | .Empty, .Tree v9 v10 v11 => ⟨.Tree v9 v10 v11, by simp [heap_size]⟩
  | .Tree x h1 h2, .Tree y h1' h2' =>
    if leq (get_key x) (get_key y) then
      match h1 with
      | .Empty => ⟨.Tree x (.Tree y h1' h2') h2, by simp [heap_size]; omega⟩
      | .Tree v3 v4 v5 =>
        match Aux.merge_sized get_key leq (.Tree y h1' h2') (.Tree v3 v4 v5) with
        | ⟨r, hr⟩ =>
          match Aux.merge_sized get_key leq r h2 with
          | ⟨s, hs⟩ => ⟨.Tree x .Empty s, by simp only [heap_size] at hr hs ⊢; omega⟩
    else
      match h1' with
      | .Empty => ⟨.Tree y (.Tree x h1 h2) h2', by simp [heap_size]; omega⟩
      | .Tree v3 v4 v5 =>
        match Aux.merge_sized get_key leq (.Tree x h1 h2) (.Tree v3 v4 v5) with
        | ⟨r, hr⟩ =>
          match Aux.merge_sized get_key leq r h2' with
          | ⟨s, hs⟩ => ⟨.Tree y .Empty s, by simp only [heap_size] at hr hs ⊢; omega⟩
termination_by a b => heap_size (fun _ => 0) a + heap_size (fun _ => 0) b
decreasing_by
  · simp only [heap_size]; omega
  · simp only [heap_size] at hr ⊢; omega
  · simp only [heap_size]; omega
  · simp only [heap_size] at hr ⊢; omega
/- HOL4: (∀leq get_key a. merge get_key leq a Empty = a) ∧
  (∀v9 v11 v10 leq get_key. merge get_key leq Empty (Tree v9 v10 v11) = Tree v9 v10 v11) ∧
  ∀y x leq h2' h2 h1' h1 get_key.
    merge get_key leq (Tree x h1 h2) (Tree y h1' h2') =
    if leq (get_key x) (get_key y) then
      case h1 of
        Empty => Tree x (Tree y h1' h2') h2
      | Tree v3 v4 v5 => Tree x Empty (merge get_key leq (merge get_key leq (Tree y h1' h2') h1) h2)
    else
      case h1' of
        Empty => Tree y (Tree x h1 h2) h2'
      | Tree v3 v4 v5 => Tree y Empty (merge get_key leq (merge get_key leq (Tree x h1 h2) h1') h2') -/
def merge (get_key : α → β) (leq : β → β → Prop) (a b : heap α) : heap α := (Aux.merge_sized get_key leq a b).1

/- HOL4: ∀get_key leq x a. insert get_key leq x a = merge get_key leq (Tree x Empty Empty) a -/
def insert (get_key : α → β) (leq : β → β → Prop) (x : α) (a : heap α) : heap α :=
  merge get_key leq (Tree x Empty Empty) a
private structure find_min_outside (α : Type) where
  fn : α
/-- values of `find_min` at the arguments for which HOL4 saves no equation -/
private def find_min_out {α : Type}[Nonempty α] : find_min_outside α := Classical.choice ⟨⟨Classical.ofNonempty⟩⟩
/- HOL4: ∀x v0 v1. find_min (Tree x v0 v1) = x -/
def find_min [Nonempty α] : heap α → α
  | .Tree x v0 v1 => x
  | .Empty => find_min_out.fn
private structure delete_min_outside (α β : Type) where
  fn : (α → β) → (β → β → Prop) → heap α
/-- values of `delete_min` at the arguments for which HOL4 saves no equation -/
private def delete_min_out {α β : Type} : delete_min_outside α β := Classical.choice ⟨⟨fun _ _ => .Empty⟩⟩
/- HOL4: ∀get_key leq v0 a b. delete_min get_key leq (Tree v0 a b) = merge get_key leq a b -/
def delete_min (get_key : α → β) (leq : β → β → Prop) : heap α → heap α
  | .Tree v0 a b => merge get_key leq a b
  | .Empty => delete_min_out.fn get_key leq
/- HOL4: ∀v. find_min_side v ⇔ v ≠ Empty ∧ ∃v1 v0 x. v = Tree x v0 v1 -/
def find_min_side (v : heap α) : Prop :=
  (v ≠ Empty) ∧ (∃ v1 v0 x, v = (Tree x v0 v1))
/- HOL4: ∀v4 v5 v. delete_min_side v4 v5 v ⇔ (∃b a v0. v = Tree v0 a b) ∧ v ≠ Empty -/
def delete_min_side (v4 : α → β) (v5 : β → β → Prop) (v : heap α) : Prop :=
  (∃ b a v0, v = (Tree v0 a b)) ∧ (v ≠ Empty)

/- HOL4: (∀t_'a_v. LAZYPAIRINGHEAP_HEAP_v t_'a_v Empty = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  ∀t_'a_v a h h0.
    LAZYPAIRINGHEAP_HEAP_v t_'a_v (Tree a h h0) =
    Conv (SOME (TypeStamp «Tree» 6 1)) [t_'a_v a; LAZYPAIRINGHEAP_HEAP_v t_'a_v h; LAZYPAIRINGHEAP_HEAP_v t_'a_v h0] -/
def LAZYPAIRINGHEAP_HEAP_v (t_'a_v : α → v) : heap α → v
  | .Empty => Conv (some (TypeStamp (mlit "Empty") 6 0)) []
  | .Tree a h h0 => Conv (some (TypeStamp (mlit "Tree") 6 1)) [t_'a_v a, LAZYPAIRINGHEAP_HEAP_v t_'a_v h, LAZYPAIRINGHEAP_HEAP_v t_'a_v h0]
/- HOL4: (∀a v. LAZYPAIRINGHEAP_HEAP_TYPE a Empty v ⇔ v = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  ∀a x_3_x2_1_ x_2_x2_2_ x_1_x2_3_ v.
    LAZYPAIRINGHEAP_HEAP_TYPE a (Tree x_3_x2_1_ x_2_x2_2_ x_1_x2_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Tree» 6 1)) [v1_1; v1_2; v1_3] ∧ a x_3_x2_1_ v1_1 ∧
      LAZYPAIRINGHEAP_HEAP_TYPE a x_2_x2_2_ v1_2 ∧ LAZYPAIRINGHEAP_HEAP_TYPE a x_1_x2_3_ v1_3 -/
def LAZYPAIRINGHEAP_HEAP_TYPE (a : α → v → Prop) : heap α → v → Prop
  | .Empty, v => v = (Conv (some (TypeStamp (mlit "Empty") 6 0)) [])
  | .Tree x_3_x2_1_ x_2_x2_2_ x_1_x2_3_, v => ∃ v1_1 v1_2 v1_3, (v = (Conv (some (TypeStamp (mlit "Tree") 6 1)) [v1_1, v1_2, v1_3])) ∧ ((a x_3_x2_1_ v1_1) ∧ ((LAZYPAIRINGHEAP_HEAP_TYPE a x_2_x2_2_ v1_2) ∧ (LAZYPAIRINGHEAP_HEAP_TYPE a x_1_x2_3_ v1_3)))
/- HOL4: empty_v, specified by the saved theorem LAZYPAIRINGHEAP_HEAP_TYPE a empty empty_v (which determines it) -/
def empty_v : v := LAZYPAIRINGHEAP_HEAP_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: LazyPairingHeap_env =
  write_cons «Tree» (3,TypeStamp «Tree» 6 1) (write_cons «Empty» (0,TypeStamp «Empty» 6 0) ListProg_env_81) -/
def LazyPairingHeap_env : sem_env v :=
  write_cons (mlit "Tree") (3, TypeStamp (mlit "Tree") 6 1) (write_cons (mlit "Empty") (0, TypeStamp (mlit "Empty") 6 0) ListProg_env_81)
/- HOL4: LazyPairingHeap_env_0 = write «empty» empty_v LazyPairingHeap_env -/
def LazyPairingHeap_env_0 : sem_env v :=
  write (mlit "empty") empty_v LazyPairingHeap_env
/- HOL4: is_empty_v =
  Closure (merge_env LazyPairingHeap_env_0 init_env) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Empty»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_empty_v : v :=
  Closure (merge_env LazyPairingHeap_env_0 init_env) (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: LazyPairingHeap_env_1 = write «is_empty» is_empty_v LazyPairingHeap_env_0 -/
def LazyPairingHeap_env_1 : sem_env v :=
  write (mlit "is_empty") is_empty_v LazyPairingHeap_env_0
/- HOL4: merge_v =
  Recclosure (merge_env LazyPairingHeap_env_1 init_env)
    [(«merge»,«v15»,
      Fun «v16»
        (Fun «v13»
           (Fun «v14»
              (Mat (Var (Short «v14»))
                 [(Pcon (SOME (Short «Empty»)) [],Var (Short «v13»));
                  (Pcon (SOME (Short «Tree»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
                   Mat (Var (Short «v13»))
                     [(Pcon (SOME (Short «Empty»)) [],
                       Con (SOME (Short «Tree»)) [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»)]);
                      (Pcon (SOME (Short «Tree»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «v16»); App Opapp [Var (Short «v15»); Var (Short «v9»)]];
                             App Opapp [Var (Short «v15»); Var (Short «v12»)]])
                         (Mat (Var (Short «v8»))
                            [(Pcon (SOME (Short «Empty»)) [],
                              Con (SOME (Short «Tree»))
                                [Var (Short «v9»);
                                 Con (SOME (Short «Tree»)) [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»)];
                                 Var (Short «v7»)]);
                             (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «Tree»))
                                [Var (Short «v9»); Con (SOME (Short «Empty»)) [];
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v15»)]; Var (Short «v16»)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «merge»); Var (Short «v15»)]; Var (Short «v16»)];
                                             Con (SOME (Short «Tree»))
                                               [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»)]];
                                          Var (Short «v8»)]]; Var (Short «v7»)]])])
                         (Mat (Var (Short «v11»))
                            [(Pcon (SOME (Short «Empty»)) [],
                              Con (SOME (Short «Tree»))
                                [Var (Short «v12»);
                                 Con (SOME (Short «Tree»)) [Var (Short «v9»); Var (Short «v8»); Var (Short «v7»)];
                                 Var (Short «v10»)]);
                             (Pcon (SOME (Short «Tree»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                              Con (SOME (Short «Tree»))
                                [Var (Short «v12»); Con (SOME (Short «Empty»)) [];
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v15»)]; Var (Short «v16»)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «merge»); Var (Short «v15»)]; Var (Short «v16»)];
                                             Con (SOME (Short «Tree»))
                                               [Var (Short «v9»); Var (Short «v8»); Var (Short «v7»)]];
                                          Var (Short «v11»)]]; Var (Short «v10»)]])]))])]))))] «merge» -/
def merge_v : v :=
  Recclosure (merge_env LazyPairingHeap_env_1 init_env) [((mlit "merge"), (mlit "v15"), ast.Fun (mlit "v16") (ast.Fun (mlit "v13") (ast.Fun (mlit "v14") (ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v13"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11"), ast.Pvar (mlit "v10")], ast.Mat (ast.Var (Short (mlit "v13"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v16")), ast.App ast.Opapp [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v9"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v15")), ast.Var (Short (mlit "v12"))]]) (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v7"))]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v9")), ast.Con (some (Short (mlit "Empty"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v16"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v12")), ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))]], ast.Var (Short (mlit "v8"))]], ast.Var (Short (mlit "v7"))]])]) (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v12")), ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v10"))]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v12")), ast.Con (some (Short (mlit "Empty"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v16"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v15"))], ast.Var (Short (mlit "v16"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]], ast.Var (Short (mlit "v11"))]], ast.Var (Short (mlit "v10"))]])]))])]))))] (mlit "merge")
/- HOL4: LazyPairingHeap_env_2 = write «merge» merge_v LazyPairingHeap_env_1 -/
def LazyPairingHeap_env_2 : sem_env v :=
  write (mlit "merge") merge_v LazyPairingHeap_env_1
/- HOL4: insert_v =
  Closure (merge_env LazyPairingHeap_env_2 init_env) «v2»
    (Fun «v3»
       (Fun «v4»
          (Fun «v1»
             (App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v2»)]; Var (Short «v3»)];
                    Con (SOME (Short «Tree»))
                      [Var (Short «v4»); Con (SOME (Short «Empty»)) []; Con (SOME (Short «Empty»)) []]];
                 Var (Short «v1»)])))) -/
def insert_v : v :=
  Closure (merge_env LazyPairingHeap_env_2 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v1") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Empty"))) []]], ast.Var (Short (mlit "v1"))]))))
/- HOL4: LazyPairingHeap_env_3 = write «insert» insert_v LazyPairingHeap_env_2 -/
def LazyPairingHeap_env_3 : sem_env v :=
  write (mlit "insert") insert_v LazyPairingHeap_env_2
/- HOL4: find_min_v =
  Closure (merge_env LazyPairingHeap_env_3 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def find_min_v : v :=
  Closure (merge_env LazyPairingHeap_env_3 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v3")))])
/- HOL4: LazyPairingHeap_env_4 = write «find_min» find_min_v LazyPairingHeap_env_3 -/
def LazyPairingHeap_env_4 : sem_env v :=
  write (mlit "find_min") find_min_v LazyPairingHeap_env_3
/- HOL4: delete_min_v =
  Closure (merge_env LazyPairingHeap_env_4 init_env) «v4»
    (Fun «v5»
       (Fun «v»
          (Mat (Var (Short «v»))
             [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
              (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
               App Opapp
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v4»)]; Var (Short «v5»)]; Var (Short «v2»)];
                  Var (Short «v1»)])]))) -/
def delete_min_v : v :=
  Closure (merge_env LazyPairingHeap_env_4 init_env) (mlit "v4") (ast.Fun (mlit "v5") (ast.Fun (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])])))
/- HOL4: LazyPairingHeap_env_5 = write «delete_min» delete_min_v LazyPairingHeap_env_4 -/
def LazyPairingHeap_env_5 : sem_env v :=
  write (mlit "delete_min") delete_min_v LazyPairingHeap_env_4
/- HOL4: ∀ffi po.
    LazyPairingHeap_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def LazyPairingHeap_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    LazyPairingHeap_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def LazyPairingHeap_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_is_empty_code : ast.exp
  temp_insert_code : ast.exp
  temp_find_min_code : ast.exp
  temp_empty_code : ast.exp
  temp_delete_min_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: LazyPairingHeap$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: LazyPairingHeap$@temp____insert_code____ : exp -/
def temp_insert_code : ast.exp := temporaryCode.temp_insert_code
/- HOL4: LazyPairingHeap$@temp____find_min_code____ : exp -/
def temp_find_min_code : ast.exp := temporaryCode.temp_find_min_code
/- HOL4: LazyPairingHeap$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: LazyPairingHeap$@temp____delete_min_code____ : exp -/
def temp_delete_min_code : ast.exp := temporaryCode.temp_delete_min_code

/- HOL4: !get_key leq h1 h2.
  heap_size (\x.0) (merge get_key leq h1 h2) =
  heap_size (\x.0) h1 + heap_size (\x.0) h2 -/
theorem merge_size : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : heap α),
    heap_size (fun _ => 0) (merge get_key leq h1 h2) =
      heap_size (fun _ => 0) h1 + heap_size (fun _ => 0) h2 := by
  intro f r a b
  exact (Aux.merge_sized f r a b).property

/- HOL4: (heap_size (\x.0) (merge get_key leq (Tree x h1 h2) h1') <
  heap_size (\x.0) h1 + heap_size (\x.0) h2 + heap_size (\x.0) h1' + 2) = T -/
theorem merge_size_lem (get_key : α → β) (leq : β → β → Prop) (x : α) (h1 h2 h1' : heap α) :
    (heap_size (fun _ => 0) (merge get_key leq (Tree x h1 h2) h1') <
      heap_size (fun _ => 0) h1 + heap_size (fun _ => 0) h2 + heap_size (fun _ => 0) h1' + 2) =
      True := by
  rw [merge_size,heap_size]
  apply propext
  simp
  omega

/- HOL4: (∀leq get_key a. merge get_key leq a Empty = a) ∧
  (∀v9 v11 v10 leq get_key. merge get_key leq Empty (Tree v9 v10 v11) = Tree v9 v10 v11) ∧
  ∀y x leq h2' h2 h1' h1 get_key.
    merge get_key leq (Tree x h1 h2) (Tree y h1' h2') =
    if leq (get_key x) (get_key y) then
      case h1 of
        Empty => Tree x (Tree y h1' h2') h2
      | Tree v3 v4 v5 => Tree x Empty (merge get_key leq (merge get_key leq (Tree y h1' h2') h1) h2)
    else
      case h1' of
        Empty => Tree y (Tree x h1 h2) h2'
      | Tree v3 v4 v5 => Tree y Empty (merge get_key leq (merge get_key leq (Tree x h1 h2) h1') h2') -/
theorem merge_def :
    (∀ (leq : β → β → Prop) (get_key : α → β) (a : heap α), merge get_key leq a Empty = a) ∧
    (∀ (v9 : α) (v11 v10 : heap α) (leq : β → β → Prop) (get_key : α → β),
      merge get_key leq Empty (Tree v9 v10 v11) = Tree v9 v10 v11) ∧
    ∀ (y x : α) (leq : β → β → Prop) (h2' h2 h1' h1 : heap α) (get_key : α → β),
      merge get_key leq (Tree x h1 h2) (Tree y h1' h2') =
        if leq (get_key x) (get_key y) then
          match h1 with
          | .Empty => Tree x (Tree y h1' h2') h2
          | .Tree _ _ _ =>
            Tree x Empty (merge get_key leq (merge get_key leq (Tree y h1' h2') h1) h2)
        else
          match h1' with
          | .Empty => Tree y (Tree x h1 h2) h2'
          | .Tree _ _ _ =>
            Tree y Empty (merge get_key leq (merge get_key leq (Tree x h1 h2) h1') h2') := by
  refine ⟨?_,?_,?_⟩
  · intro r f a
    unfold merge
    rw [Aux.merge_sized]
  · intro x b a r f
    unfold merge
    rw [Aux.merge_sized]
  · intro y x r b' b a' a f
    unfold merge
    cases a <;> cases a' <;>
      conv => lhs; rw [Aux.merge_sized]
    all_goals split <;> rfl

/- HOL4: ∀P. (∀get_key leq a. P get_key leq a Empty) ∧ (∀get_key leq v9 v10 v11. P get_key leq Empty (Tree v9 v10 v11)) ∧
      (∀get_key leq x h1 h2 y h1' h2'.
         (∀v3 v4 v5.
            ¬leq (get_key x) (get_key y) ∧ h1' = Tree v3 v4 v5 ⇒
            P get_key leq (merge get_key leq (Tree x h1 h2) (Tree v3 v4 v5)) h2') ∧
         (∀v3 v4 v5.
            leq (get_key x) (get_key y) ∧ h1 = Tree v3 v4 v5 ⇒
            P get_key leq (merge get_key leq (Tree y h1' h2') (Tree v3 v4 v5)) h2) ∧
         (∀v3 v4 v5. ¬leq (get_key x) (get_key y) ∧ h1' = Tree v3 v4 v5 ⇒ P get_key leq (Tree x h1 h2) (Tree v3 v4 v5)) ∧
         (∀v3 v4 v5. leq (get_key x) (get_key y) ∧ h1 = Tree v3 v4 v5 ⇒ P get_key leq (Tree y h1' h2') (Tree v3 v4 v5)) ⇒
         P get_key leq (Tree x h1 h2) (Tree y h1' h2')) ⇒
      ∀v v1 v2 v3. P v v1 v2 v3 -/
theorem merge_ind : ∀ P : (α → β) → (β → β → Prop) → heap α → heap α → Prop,
    (∀ get_key leq a, P get_key leq a Empty) ∧
    (∀ get_key leq v9 v10 v11, P get_key leq Empty (Tree v9 v10 v11)) ∧
    (∀ get_key leq x h1 h2 y h1' h2',
      (∀ v3 v4 v5, ¬ leq (get_key x) (get_key y) ∧ h1' = Tree v3 v4 v5 →
        P get_key leq (merge get_key leq (Tree x h1 h2) (Tree v3 v4 v5)) h2') ∧
      (∀ v3 v4 v5, leq (get_key x) (get_key y) ∧ h1 = Tree v3 v4 v5 →
        P get_key leq (merge get_key leq (Tree y h1' h2') (Tree v3 v4 v5)) h2) ∧
      (∀ v3 v4 v5, ¬ leq (get_key x) (get_key y) ∧ h1' = Tree v3 v4 v5 →
        P get_key leq (Tree x h1 h2) (Tree v3 v4 v5)) ∧
      (∀ v3 v4 v5, leq (get_key x) (get_key y) ∧ h1 = Tree v3 v4 v5 →
        P get_key leq (Tree y h1' h2') (Tree v3 v4 v5)) →
      P get_key leq (Tree x h1 h2) (Tree y h1' h2')) →
    ∀ v v1 v2 v3, P v v1 v2 v3 := by
  rintro P ⟨a,b,c⟩ f r x y
  suffices ∀ n, ∀ u v : heap α, heap_size (fun _ => 0) u + heap_size (fun _ => 0) v < n →
      P f r u v from this _ x y (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro u v h
    cases v with
    | Empty => exact a _ _ _
    | Tree y e g =>
      cases u with
      | Empty => exact b _ _ _ _ _
      | Tree x d l =>
        apply c
        refine ⟨?_,?_,?_,?_⟩ <;> rintro i j k ⟨_,rfl⟩ <;> apply ih <;>
          simp only [merge_size, heap_size] at h ⊢ <;> omega

/- HOL4: merge get_key leq a b =
    case (a,b) of
    | (a,Empty) => a
    | (Empty,b) => b
    | (Tree x h1 h2, Tree y h1' h2') =>
        if leq (get_key x) (get_key y) then
          case h1 of
          | Empty => Tree x (Tree y h1' h2') h2
          | _ =>
            Tree x Empty (merge get_key leq
                         (merge get_key leq (Tree y h1' h2') h1) h2)
        else
          case h1' of
          | Empty => Tree y (Tree x h1 h2) h2'
          | _ =>
            Tree y Empty (merge get_key leq
                         (merge get_key leq (Tree x h1 h2) h1') h2') -/
theorem merge_thm (get_key : α → β) (leq : β → β → Prop) (a b : heap α) :
    merge get_key leq a b =
      match (a, b) with
      | (a, .Empty) => a
      | (.Empty, b) => b
      | (.Tree x h1 h2, .Tree y h1' h2') =>
        if leq (get_key x) (get_key y) then
          match h1 with
          | .Empty => Tree x (Tree y h1' h2') h2
          | _ => Tree x Empty (merge get_key leq (merge get_key leq (Tree y h1' h2') h1) h2)
        else
          match h1' with
          | .Empty => Tree y (Tree x h1 h2) h2'
          | _ => Tree y Empty (merge get_key leq (merge get_key leq (Tree x h1 h2) h1') h2') := by
  cases b with
  | Empty => exact merge_def.1 _ _ _
  | Tree y l r =>
    cases a with
    | Empty => exact merge_def.2.1 _ _ _ _ _
    | Tree x d e =>
      rw [merge_def.2.2]
      cases l <;> cases d <;> rfl

/- HOL4: !get_key leq h1 h2.
  heap_to_bag (merge get_key leq h1 h2) =
  BAG_UNION (heap_to_bag h1) (heap_to_bag h2) -/
theorem merge_bag : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : heap α),
    heap_to_bag (merge get_key leq h1 h2) = BAG_UNION (heap_to_bag h1) (heap_to_bag h2) := by
  apply merge_ind
  refine ⟨?_,?_,?_⟩
  · intro f r a; rw [merge_def.1]; funext z; simp [heap_to_bag,BAG_UNION,EMPTY_BAG]
  · intro f r y l t; rw [merge_def.2.1]; funext z; simp [heap_to_bag,BAG_UNION,EMPTY_BAG]
  · rintro f r x a b y c d ⟨u,v,w,t⟩
    rw [merge_def.2.2]
    split
    · rename_i h
      cases a
      · simp only [heap_to_bag]
        funext z
        simp only [BAG_UNION,BAG_INSERT,EMPTY_BAG]
        grind
      · rename_i i j k
        simp only [heap_to_bag,v i j k ⟨h,rfl⟩,t i j k ⟨h,rfl⟩]
        funext z
        simp only [BAG_UNION,BAG_INSERT,EMPTY_BAG]
        grind
    · rename_i h
      cases c
      · simp only [heap_to_bag]
        funext z
        simp only [BAG_UNION,BAG_INSERT,EMPTY_BAG]
        grind
      · rename_i i j k
        simp only [heap_to_bag,u i j k ⟨h,rfl⟩,w i j k ⟨h,rfl⟩]
        funext z
        simp only [BAG_UNION,BAG_INSERT,EMPTY_BAG]
        grind

/- HOL4: !get_key leq h1 h2.
  WeakLinearOrder leq ∧
  is_heap_ordered get_key leq h1 ∧
  is_heap_ordered get_key leq h2
  ⇒
  is_heap_ordered get_key leq (merge get_key leq h1 h2) -/
theorem merge_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : heap α),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2 →
    is_heap_ordered get_key leq (merge get_key leq h1 h2) := by
  have both (f : α → β) (r : β → β → Prop) (x : α) (a b : heap α)
      (ha : BAG_EVERY (fun z => r (f x) (f z)) (heap_to_bag a))
      (hb : BAG_EVERY (fun z => r (f x) (f z)) (heap_to_bag b)) :
      BAG_EVERY (fun z => r (f x) (f z)) (heap_to_bag (merge f r a b)) := by
    rw [merge_bag]
    intro z hz
    by_cases e : BAG_IN z (heap_to_bag a)
    · exact ha z e
    · apply hb; unfold BAG_IN at *; unfold BAG_UNION at hz; omega
  have lower (f : α → β) (r : β → β → Prop) (x y : α) (a b : heap α)
      (o : WeakLinearOrder r) (h : r (f x) (f y)) (t : is_heap_ordered f r (Tree y a b)) :
      BAG_EVERY (fun z => r (f x) (f z)) (heap_to_bag (Tree y a b)) := by
    intro z hz
    by_cases e : z = y
    · rwa [e]
    rw [is_heap_ordered] at t
    simp only [heap_to_bag,BAG_IN,BAG_INSERT,if_neg e,BAG_UNION] at hz
    apply o.1.2.2 _ _ _ h
    by_cases g : BAG_IN z (heap_to_bag a)
    · exact t.2.2.1 z g
    · apply t.2.2.2; unfold BAG_IN at *; omega
  apply merge_ind
  refine ⟨?_,?_,?_⟩
  · rintro f r a ⟨_,h,_⟩; rw [merge_def.1]; exact h
  · rintro f r y c d ⟨_,_,h⟩; rw [merge_def.2.1]; exact h
  · rintro f r x a b y c d ⟨u,v,w,t⟩ ⟨o,hx,hy⟩
    rw [merge_def.2.2]
    split
    · rename_i h
      have g := lower f r x y c d o h hy
      rw [is_heap_ordered] at hx
      cases a with
      | Empty => exact ⟨hy,hx.2.1,g,hx.2.2.2⟩
      | Tree i j k =>
        have e := t i j k ⟨h,rfl⟩ ⟨o,hy,hx.1⟩
        exact ⟨trivial,v i j k ⟨h,rfl⟩ ⟨o,e,hx.2.1⟩,
          by simp [heap_to_bag,BAG_EVERY,BAG_IN,EMPTY_BAG],
          both f r x _ _ (both f r x _ _ g hx.2.2.1) hx.2.2.2⟩
    · rename_i h
      have le : r (f y) (f x) := by
        rcases o.2 (f x) (f y) with a|a|a
        · contradiction
        · exact a
        · rw [a]; exact o.1.1 _
      have g := lower f r y x a b o le hx
      rw [is_heap_ordered] at hy
      cases c with
      | Empty => exact ⟨hx,hy.2.1,g,hy.2.2.2⟩
      | Tree i j k =>
        have e := w i j k ⟨h,rfl⟩ ⟨o,hx,hy.1⟩
        exact ⟨trivial,u i j k ⟨h,rfl⟩ ⟨o,e,hy.2.1⟩,
          by simp [heap_to_bag,BAG_EVERY,BAG_IN,EMPTY_BAG],
          both f r y _ _ (both f r y _ _ g hy.2.2.1) hy.2.2.2⟩

/- HOL4: !h get_key leq x.
  heap_to_bag (insert get_key leq x h) = BAG_INSERT x (heap_to_bag h) -/
theorem insert_bag : ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop) (x : α),
    heap_to_bag (insert get_key leq x h) = BAG_INSERT x (heap_to_bag h) := by
  intro h f r x
  rw [insert,merge_bag]
  funext z
  by_cases e : z = x
  · subst z; simp [heap_to_bag,BAG_INSERT,BAG_UNION,EMPTY_BAG,Nat.add_comm]
  · simp [heap_to_bag,BAG_INSERT,BAG_UNION,EMPTY_BAG,e]

/- HOL4: !get_key leq x h.
  WeakLinearOrder leq ∧ is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (insert get_key leq x h) -/
theorem insert_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (x : α) (h : heap α),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h →
    is_heap_ordered get_key leq (insert get_key leq x h) := by
  rintro f r x h ⟨a,b⟩
  apply merge_heap_ordered
  exact ⟨a,by simp [is_heap_ordered,heap_to_bag,BAG_EVERY,BAG_IN,EMPTY_BAG],b⟩

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧ (h ≠ Empty) ∧ is_heap_ordered get_key leq h
  ⇒
  BAG_IN (find_min h) (heap_to_bag h) ∧
  (!y. BAG_IN y (heap_to_bag h) ⇒ leq (get_key (find_min h)) (get_key y)) -/
theorem find_min_correct [Nonempty α] : ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ Empty ∧ is_heap_ordered get_key leq h →
    BAG_IN (find_min h) (heap_to_bag h) ∧
    ∀ y, BAG_IN y (heap_to_bag h) → leq (get_key (find_min h)) (get_key y) := by
  rintro (_|⟨x,a,b⟩) f r ⟨o,n,h⟩
  · contradiction
  rw [find_min,heap_to_bag]
  constructor
  · simp [BAG_IN,BAG_INSERT]
  · intro y g
    by_cases e : y = x
    · subst y; exact o.1.1 _
    simp only [BAG_IN,BAG_INSERT,if_neg e,BAG_UNION] at g
    rw [is_heap_ordered] at h
    by_cases t : BAG_IN y (heap_to_bag a)
    · exact h.2.2.1 y t
    · apply h.2.2.2 y; unfold BAG_IN at *; omega

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧ (h ≠ Empty) ∧ is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (delete_min get_key leq h) ∧
  (heap_to_bag (delete_min get_key leq h) =
   BAG_DIFF (heap_to_bag h) (EL_BAG (find_min h))) -/
theorem delete_min_correct [Nonempty α] : ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ Empty ∧ is_heap_ordered get_key leq h →
    is_heap_ordered get_key leq (delete_min get_key leq h) ∧
    heap_to_bag (delete_min get_key leq h) =
      BAG_DIFF (heap_to_bag h) (EL_BAG (find_min h)) := by
  rintro (_|⟨x,a,b⟩) f r ⟨o,n,h⟩
  · contradiction
  rw [delete_min,find_min]
  rw [is_heap_ordered] at h
  constructor
  · exact merge_heap_ordered f r a b ⟨o,h.1,h.2.1⟩
  · rw [merge_bag,heap_to_bag]
    funext y
    by_cases e : y = x <;> simp [BAG_DIFF,EL_BAG,BAG_INSERT,EMPTY_BAG,e]

/- HOL4: !get_key leq h. delete_min_side get_key leq h = (h ≠ Empty) -/
theorem delete_min_side_thm : ∀ (get_key : α → β) (leq : β → β → Prop) (h : heap α),
    delete_min_side get_key leq h ↔ h ≠ Empty := by
  intro f r h; cases h <;> simp [delete_min_side]

/- HOL4: !h. find_min_side h = (h ≠ Empty) -/
theorem find_min_side_thm : ∀ h : heap α, find_min_side h ↔ h ≠ Empty := by
  intro h; cases h <;> simp [find_min_side]

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ LAZYPAIRINGHEAP_HEAP_TYPE a ⟶ LAZYPAIRINGHEAP_HEAP_TYPE a ⟶ LAZYPAIRINGHEAP_HEAP_TYPE a)
  merge merge_v -/
end LazyPairingHeap
namespace Aux.M7PartB
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog LazyPairingHeap
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
variable {α β : Type} {env : sem_env v} {Q : v → Prop}
theorem onEmpty {e d : exp} {id : «namespace».id modN varN}
    {s10 s11 s12 : mlstring}
    (h0 : nsLookup env.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0))
    (h1 : nsLookup env.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Empty") 6 0)) []))
    (h : Eval {env with v := nsAppend (alist_to_ns []) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Empty"))) [], e),
      (Pcon (some (Short (mlit "Tree"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, h0, same_type, same_ctor, LENGTH]
theorem onTree {e d : exp} {id : «namespace».id modN varN}
    {s10 s11 s12 : mlstring}{x0 x1 x2 : v}
    (h0 : nsLookup env.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0))
    (h1 : nsLookup env.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Tree") 6 1)) [x0,x1,x2]))
    (hd : ALL_DISTINCT [s12,s11,s10])
    (h : Eval {env with v := nsAppend (alist_to_ns [(s12,x2),(s11,x1),(s10,x0)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Empty"))) [], e),
      (Pcon (some (Short (mlit "Tree"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, hd, ALL_DISTINCT,
      pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
theorem heapNode {a : α → v → Prop} {x : α} {l r : heap α} {e d g : exp}
    (hx : Eval env e (a x)) (hl : Eval env d (LAZYPAIRINGHEAP_HEAP_TYPE a l))
    (hr : Eval env g (LAZYPAIRINGHEAP_HEAP_TYPE a r))
    (h : nsLookup env.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1)) :
    Eval env (Con (some (Short (mlit "Tree"))) [e,d,g])
      (LAZYPAIRINGHEAP_HEAP_TYPE a (Tree x l r)) :=
  con3 hx hl hr h fun u v w hu hv hw => ⟨u,v,w,rfl,hu,hv,hw⟩
end Aux.M7PartB
namespace LazyPairingHeap
open HOL mlstring ast «namespace» semanticPrimitives ml_prog Aux.M7PartB
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
variable {α β : Type}
theorem merge_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (LAZYPAIRINGHEAP_HEAP_TYPE a)
        (Arrow (LAZYPAIRINGHEAP_HEAP_TYPE a) (LAZYPAIRINGHEAP_HEAP_TYPE a)))) merge merge_v := by
  let H := LAZYPAIRINGHEAP_HEAP_TYPE a
  let F := Arrow a b
  let G := Arrow b (Arrow b BOOL)
  have loop : ∀ f g l r, Arrow (ml_translator.Eq F f) (Arrow (ml_translator.Eq G g)
      (Arrow (ml_translator.Eq H l) (Arrow (ml_translator.Eq H r) H))) merge merge_v := by
    unfold H F G
    apply merge_ind
    refine ⟨?_,?_,?_⟩
    · intro f g l
      intro f'
      apply recAt
      rintro vf ⟨ef,hf⟩
      subst f'
      apply Eval_Fun
      rintro vg g' ⟨eg,hg⟩
      subst g'
      apply Eval_Fun
      rintro vl l' ⟨el,hl⟩
      subst l'
      apply Eval_Fun
      rintro vr r' ⟨er,hr⟩
      subst r'
      rw [LAZYPAIRINGHEAP_HEAP_TYPE] at hr
      subst vr
      rw [merge_def.1]
      refine onEmpty ?_ ?_ ?_ (readVar hl ?_)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    · intro f g y py qy
      intro f'
      apply recAt
      rintro vf ⟨ef,hf⟩
      subst f'
      apply Eval_Fun
      rintro vg g' ⟨eg,hg⟩
      subst g'
      apply Eval_Fun
      rintro vl l' ⟨el,hl⟩
      subst l'
      apply Eval_Fun
      rintro vr r' ⟨er,hr⟩
      subst r'
      rw [LAZYPAIRINGHEAP_HEAP_TYPE] at hl
      subst vl
      rw [merge_def.2.1]
      obtain ⟨uy,vy,wy,rfl,hy,hpy,hqy⟩ := hr
      refine onTree (x0 := uy) (x1 := vy) (x2 := wy) ?_ ?_ ?_
        (by simp +decide [ALL_DISTINCT,litEq]) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      refine onEmpty ?_ ?_ ?_ (heapNode (readVar hy ?_) (readVar hpy ?_) (readVar hqy ?_) ?_)
      all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
    · rintro f g x px qx y py qy ⟨ih1,ih2,ih3,ih4⟩
      intro f'
      apply recAt
      rintro vf ⟨ef,hf⟩
      subst f'
      apply Eval_Fun
      rintro vg g' ⟨eg,hg⟩
      subst g'
      apply Eval_Fun
      rintro vl l' ⟨el,hl⟩
      subst l'
      apply Eval_Fun
      rintro vr r' ⟨er,hr⟩
      subst r'
      rw [merge_def.2.2]
      obtain ⟨uy,vy,wy,rfl,hy,hpy,hqy⟩ := hr
      refine onTree (x0 := uy) (x1 := vy) (x2 := wy) ?_ ?_ ?_
        (by simp +decide [ALL_DISTINCT,litEq]) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      obtain ⟨ux,vx,wx,rfl,hx,hpx,hqx⟩ := hl
      refine onTree (x0 := ux) (x1 := vx) (x2 := wx) ?_ ?_ ?_
        (by simp +decide [ALL_DISTINCT,litEq]) ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      refine Aux.M5PartA.ifBool
        (Eval_Arrow _ _ _ _ _ _ (f y)
          (Eval_Arrow _ _ g _ _ _ (f x) (readVar hg ?_)
            (Eval_Arrow _ _ f _ _ _ x (readVar hf ?_) (readVar hx ?_)))
          (Eval_Arrow _ _ f _ _ _ y (readVar hf ?_) (readVar hy ?_))) ?_ ?_
      all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
      · intro h
        rw [if_pos h]
        cases px with
        | Empty =>
          rw [LAZYPAIRINGHEAP_HEAP_TYPE] at hpx
          subst vx
          refine onEmpty ?_ ?_ ?_ (heapNode (readVar hx ?_)
            (heapNode (readVar hy ?_) (readVar hpy ?_) (readVar hqy ?_) ?_) (readVar hqx ?_) ?_)
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
        | Tree i j k =>
          have hi := ih4 i j k ⟨h,rfl⟩
          have ho := ih2 i j k ⟨h,rfl⟩
          have hp := hpx
          obtain ⟨u,v',w,rfl,_,_,_⟩ := hpx
          refine onTree (x0 := u) (x1 := v') (x2 := w) ?_ ?_ ?_
            (by simp +decide [ALL_DISTINCT,litEq]) (heapNode (readVar hx ?_)
              (con0 (t := TypeStamp (mlit "Empty") 6 0) ?_ rfl)
              (Eval_Arrow _ _ _ _ _ _ _
                (Eval_Arrow _ _ _ _ _ _ _
                  (Eval_Arrow _ _ _ _ _ _ g
                    (Eval_Arrow _ _ merge _ _ _ f
                      (readVar ho ?_) (Eval_Eq _ _ _ f (readVar hf ?_)))
                    (Eval_Eq _ _ _ g (readVar hg ?_)))
                  (Eval_Eq _ _ _ _ (Eval_Arrow _ _ _ _ _ _ _
                (Eval_Arrow _ _ _ _ _ _ _
                  (Eval_Arrow _ _ _ _ _ _ g
                    (Eval_Arrow _ _ merge _ _ _ f
                      (readVar hi ?_) (Eval_Eq _ _ _ f (readVar hf ?_)))
                    (Eval_Eq _ _ _ g (readVar hg ?_)))
                  (Eval_Eq _ _ _ _ (heapNode (readVar hy ?_) (readVar hpy ?_) (readVar hqy ?_) ?_)))
                (Eval_Eq _ _ _ _ (readVar hp ?_)))))
                (Eval_Eq _ _ _ _ (readVar hqx ?_))) ?_)
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
      · intro h
        rw [if_neg h]
        cases py with
        | Empty =>
          rw [LAZYPAIRINGHEAP_HEAP_TYPE] at hpy
          subst vy
          refine onEmpty ?_ ?_ ?_ (heapNode (readVar hy ?_)
            (heapNode (readVar hx ?_) (readVar hpx ?_) (readVar hqx ?_) ?_) (readVar hqy ?_) ?_)
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
        | Tree i j k =>
          have hi := ih3 i j k ⟨h,rfl⟩
          have ho := ih1 i j k ⟨h,rfl⟩
          have hp := hpy
          obtain ⟨u,v',w,rfl,_,_,_⟩ := hpy
          refine onTree (x0 := u) (x1 := v') (x2 := w) ?_ ?_ ?_
            (by simp +decide [ALL_DISTINCT,litEq]) (heapNode (readVar hy ?_)
              (con0 (t := TypeStamp (mlit "Empty") 6 0) ?_ rfl)
              (Eval_Arrow _ _ _ _ _ _ _
                (Eval_Arrow _ _ _ _ _ _ _
                  (Eval_Arrow _ _ _ _ _ _ g
                    (Eval_Arrow _ _ merge _ _ _ f
                      (readVar ho ?_) (Eval_Eq _ _ _ f (readVar hf ?_)))
                    (Eval_Eq _ _ _ g (readVar hg ?_)))
                  (Eval_Eq _ _ _ _ (Eval_Arrow _ _ _ _ _ _ _
                (Eval_Arrow _ _ _ _ _ _ _
                  (Eval_Arrow _ _ _ _ _ _ g
                    (Eval_Arrow _ _ merge _ _ _ f
                      (readVar hi ?_) (Eval_Eq _ _ _ f (readVar hf ?_)))
                    (Eval_Eq _ _ _ g (readVar hg ?_)))
                  (Eval_Eq _ _ _ _ (heapNode (readVar hx ?_) (readVar hpx ?_) (readVar hqx ?_) ?_)))
                (Eval_Eq _ _ _ _ (readVar hp ?_)))))
                (Eval_Eq _ _ _ _ (readVar hqy ?_))) ?_)
          all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  intro f
  suffices hh : Arrow (ml_translator.Eq F f) (Arrow G (Arrow H (Arrow H H))) merge merge_v from
    fun w hw => hh f w ⟨rfl,hw⟩
  apply mapArrow (collect (R := fun g => Arrow (ml_translator.Eq G g)
    (Arrow H (Arrow H H))) ?_)
  · intro _ _ h
    exact unrestricted h
  intro g
  apply mapArrow (collect (R := fun l => Arrow (ml_translator.Eq G g)
    (Arrow (ml_translator.Eq H l) (Arrow H H))) ?_)
  · intro _ _ h
    apply mapArrow (collect (R := fun l => Arrow (ml_translator.Eq H l) (Arrow H H)) h)
    intro _ _ h'
    exact unrestricted h'
  intro l
  apply mapArrow (collect (R := fun r => Arrow (ml_translator.Eq G g)
    (Arrow (ml_translator.Eq H l) (Arrow (ml_translator.Eq H r) H))) (loop f g l))
  intro _ _ h
  apply mapArrow (collect (R := fun r => Arrow (ml_translator.Eq H l)
    (Arrow (ml_translator.Eq H r) H)) h)
  intro _ _ h'
  apply mapArrow (collect (R := fun r => Arrow (ml_translator.Eq H r) H) h')
  intro _ _ h''
  exact unrestricted h''

/- HOL4: (LAZYPAIRINGHEAP_HEAP_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (LAZYPAIRINGHEAP_HEAP_TYPE a) BOOL is_empty is_empty_v := by
  apply Aux.M7PartB.closure
  intro x w hw
  have h0 : nsLookup (merge_env LazyPairingHeap_env_0 init_env).c (Short (mlit "Empty")) =
      some (0, TypeStamp (mlit "Empty") 6 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env LazyPairingHeap_env_0 init_env).c (Short (mlit "Tree")) =
      some (3, TypeStamp (mlit "Tree") 6 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  cases x with
  | Empty =>
    rw [LAZYPAIRINGHEAP_HEAP_TYPE] at hw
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
  | Tree l y r =>
    obtain ⟨u,yv,z,rfl,_⟩ := hw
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

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ a ⟶ LAZYPAIRINGHEAP_HEAP_TYPE a ⟶ LAZYPAIRINGHEAP_HEAP_TYPE a) insert insert_v -/
theorem insert_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (LAZYPAIRINGHEAP_HEAP_TYPE a) (LAZYPAIRINGHEAP_HEAP_TYPE a))))
      insert insert_v := by
  apply Aux.M7PartB.closure
  intro f u hf
  apply Eval_Fun
  intro v' g hg
  apply Eval_Fun
  intro z x hx
  apply Eval_Fun
  intro w h hh
  refine Eval_Arrow _ _ _ _ _ _ h
    (Eval_Arrow _ _ _ _ _ _ (Tree x Empty Empty)
      (Eval_Arrow _ _ _ _ _ _ g
        (Eval_Arrow _ _ merge _ _ _ f
          (Aux.M7PartB.readVar (merge_v_thm a b) ?_)
          (Aux.M7PartB.readVar hf ?_))
        (Aux.M7PartB.readVar hg ?_))
      (Aux.M7PartB.con3 (t := TypeStamp (mlit "Tree") 6 1)
        (Aux.M7PartB.readVar hx ?_)
        (Aux.M7PartB.con0 (t := TypeStamp (mlit "Empty") 6 0)
          (Q := LAZYPAIRINGHEAP_HEAP_TYPE a Empty) ?_ rfl)
        (Aux.M7PartB.con0 (t := TypeStamp (mlit "Empty") 6 0)
          (Q := LAZYPAIRINGHEAP_HEAP_TYPE a Empty) ?_ rfl) ?_
        (fun i j k hi hj hk => ⟨i,j,k,rfl,hi,hj,hk⟩)))
    (Aux.M7PartB.readVar hh ?_)
  all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

/- HOL4: PRECONDITION (find_min_side v) ⊢
  (Eq (LAZYPAIRINGHEAP_HEAP_TYPE a) v ⟶ a) find_min find_min_v -/
theorem find_min_v_thm [Nonempty α] (a : α → v → Prop) (v0 : heap α) :
    PRECONDITION (find_min_side v0) →
    Arrow (ml_translator.Eq (LAZYPAIRINGHEAP_HEAP_TYPE a) v0) a find_min find_min_v := by
  rintro ⟨_,_,_,_,rfl⟩
  apply Aux.M7PartB.closure
  rintro _ w ⟨rfl,hw⟩
  have h0 : nsLookup (merge_env LazyPairingHeap_env_3 init_env).c (Short (mlit "Empty")) =
      some (0, TypeStamp (mlit "Empty") 6 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env LazyPairingHeap_env_3 init_env).c (Short (mlit "Tree")) =
      some (3, TypeStamp (mlit "Tree") 6 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  obtain ⟨u,y,z,rfl,hu,_⟩ := hw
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

/- HOL4: LAZYPAIRINGHEAP_HEAP_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : LAZYPAIRINGHEAP_HEAP_TYPE a empty empty_v := by
  rfl

/- HOL4: PRECONDITION (delete_min_side v4 v5 v) ⊢
  (Eq (a ⟶ b) v4 ⟶ Eq (b ⟶ b ⟶ BOOL) v5 ⟶ Eq (LAZYPAIRINGHEAP_HEAP_TYPE a) v ⟶ LAZYPAIRINGHEAP_HEAP_TYPE a) delete_min
  delete_min_v -/
theorem delete_min_v_thm (a : α → v → Prop) (b : β → v → Prop) (v4 : α → β) (v5 : β → β → Prop)
    (v0 : heap α) :
    PRECONDITION (delete_min_side v4 v5 v0) →
    Arrow (ml_translator.Eq (Arrow a b) v4) (Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) v5)
      (Arrow (ml_translator.Eq (LAZYPAIRINGHEAP_HEAP_TYPE a) v0) (LAZYPAIRINGHEAP_HEAP_TYPE a)))
      delete_min delete_min_v := by
  rintro ⟨⟨r,l,x,rfl⟩,_⟩
  apply Aux.M7PartB.closure
  rintro f' f ⟨e,hf⟩
  subst f'
  apply Eval_Fun
  rintro g g' ⟨e,hg⟩
  subst g'
  apply Eval_Fun
  rintro w _ ⟨rfl,hw⟩
  have h0 : nsLookup (merge_env LazyPairingHeap_env_4 init_env).c (Short (mlit "Empty")) =
      some (0, TypeStamp (mlit "Empty") 6 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  have h1 : nsLookup (merge_env LazyPairingHeap_env_4 init_env).c (Short (mlit "Tree")) =
      some (3, TypeStamp (mlit "Tree") 6 1) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  obtain ⟨u,y,z,rfl,_,hy,hz⟩ := hw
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
    · refine Eval_Arrow _ _ _ _ _ _ r
        (Eval_Arrow _ _ _ _ _ _ l
          (Eval_Arrow _ _ _ _ _ _ v5
            (Eval_Arrow _ _ merge _ _ _ v4
              (Aux.M7PartB.readVar (merge_v_thm a b) ?_)
              (Aux.M7PartB.readVar hf ?_))
            (Aux.M7PartB.readVar hg ?_))
          (Aux.M7PartB.readVar hy ?_))
        (Aux.M7PartB.readVar hz ?_)
      all_goals repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)

end LazyPairingHeap

