-- Translation of CakeML `translator/okasaki-examples/PairingHeapScript.sml` (milestone 7).
import CakeML.Translator.OkasakiExamples.OkasakiMisc
import CakeML.Aux.M7PartC.Eval
import CakeML.Prelude.BagExtra
import CakeML.Basis.ListProg

noncomputable section
open Classical
namespace PairingHeap
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: Datatype:
  heap = Empty | Tree 'a (heap list) -/
inductive heap (α : Type) where
  | Empty : heap α
  | Tree : α → (List (heap α)) → heap α
instance {α : Type} : Nonempty (heap α) := ⟨.Empty⟩
export heap (Empty Tree)
/- HOL4: (∀v f. heap_CASE Empty v f = v) ∧ ∀a0 a1 v f. heap_CASE (Tree a0 a1) v f = f a0 a1 -/
def heap_CASE {α ρ : Type} : heap α → (ρ) → (α → (List (heap α)) → ρ) → ρ
  | .Empty, v, f => v
  | .Tree a0 a1, v, f => f a0 a1

mutual
/- HOL4: (∀f0. heap_size f0 Empty = 0) ∧ ∀f0 a0 a1. heap_size f0 (Tree a0 a1) = 1 + f0 a0 + list_size (heap_size f0) a1 -/
def heap_size (f0 : α → Nat) : heap α → Nat
  | .Empty => 0
  | .Tree a0 a1 => 1 + f0 a0 + Aux.heap_list_size f0 a1
/- HOL4: list_size (heap_size f0) (the instance used above) -/
def Aux.heap_list_size (f0 : α → Nat) : List (heap α) → Nat
  | [] => 0
  | x :: xs => 1 + (heap_size f0 x + Aux.heap_list_size f0 xs)
end

mutual
/- HOL4: heapMAP f Empty = Empty ∧ heapMAP f (Tree a0 a1) = Tree (f a0) (MAP (heapMAP f) a1) -/
def heapMAP (f : α → β) : heap α → heap β
  | .Empty => .Empty
  | .Tree a0 a1 => .Tree (f a0) (Aux.heapMAP_list f a1)
/- HOL4: MAP (heapMAP f) (the instance used above) -/
def Aux.heapMAP_list (f : α → β) : List (heap α) → List (heap β)
  | [] => []
  | x :: xs => heapMAP f x :: Aux.heapMAP_list f xs
end

mutual
/- HOL4: heapSET Empty = ∅ ∧ heapSET (Tree a0 a1) = a0 INSERT BIGUNION (IMAGE heapSET (set a1)) -/
def heapSET : heap α → set α
  | .Empty => EMPTY
  | .Tree a0 a1 => INSERT a0 (Aux.heapSET_list a1)
/- HOL4: \l. BIGUNION (IMAGE heapSET (set l)) (the instance used above) -/
def Aux.heapSET_list : List (heap α) → set α
  | [] => EMPTY
  | x :: xs => UNION (heapSET x) (Aux.heapSET_list xs)
end

/- HOL4: heapREL = (λR x y. ∃z. (∀p. p ∈ heapSET z ⇒ R (FST p) (SND p)) ∧ heapMAP FST z = x ∧ heapMAP SND z = y) -/
def heapREL (R : α → β → Prop) (x : heap α) (y : heap β) : Prop :=
  ∃ z : heap (α × β), (∀ p, p ∈ heapSET z → R p.1 p.2) ∧ heapMAP Prod.fst z = x ∧ heapMAP Prod.snd z = y

theorem Aux.heapMAP_list_eq (f : α → β) : ∀ l, Aux.heapMAP_list f l = MAP (heapMAP f) l
  | [] => by simp [Aux.heapMAP_list, MAP]
  | x :: xs => by simp [Aux.heapMAP_list, MAP, Aux.heapMAP_list_eq f xs]
def Aux.heap_from : Unit ⊕ (α × List (heap α)) → heap α
  | .inl () => .Empty
  | .inr (x, l) => .Tree x l
def Aux.heap_layerSET : Unit ⊕ (α × List (heap α)) → set α
  | .inl () => EMPTY
  | .inr (x, l) => INSERT x (Aux.heapSET_list l)
/- HOL4: ∀f af. heapMAP f (heap_CONS af) = heap_CONS (SUM_MAP I (f ## MAP (heapMAP f)) af) -/
/- HOL4: ∀af.
    heapSET (heap_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (BIMG (K ∅) ∘ set) ∘ setSND)) ∘ setR) af ∪
    BIGUNION
      (IMAGE heapSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setR) af)) -/
structure Aux.heapLayer where
  pack : {α : Type} → Unit ⊕ (α × List (heap α)) → heap α
  natural : ∀ {α β : Type} (f : α → β) (x : Unit ⊕ (α × List (heap α))),
    heapMAP f (pack x) = pack (Sum.map _root_.id (Prod.map f (MAP (heapMAP f))) x)
  support : ∀ {α : Type} (x : Unit ⊕ (α × List (heap α))), heapSET (pack x) = Aux.heap_layerSET x
def Aux.heap_layer : Aux.heapLayer :=
  Classical.choice ⟨⟨Aux.heap_from, by
    intro α β f x
    rcases x with ⟨⟩ | ⟨x, l⟩ <;> simp [Aux.heap_from, heapMAP, Aux.heapMAP_list_eq], by
    intro α x
    rcases x with ⟨⟩ | ⟨x, l⟩ <;> simp [Aux.heap_from, heapSET, Aux.heap_layerSET]⟩⟩
/- HOL4: heap_CONS (characterised by the equations for heapMAP and heapSET above) -/
def heap_CONS : Unit ⊕ (α × List (heap α)) → heap α := Aux.heap_layer.pack

mutual
/- HOL4: heap_to_bag Empty = {||} ∧ (∀x hs. heap_to_bag (Tree x hs) = BAG_INSERT x (heaps_to_bag hs)) ∧
  heaps_to_bag [] = {||} ∧ ∀hs h. heaps_to_bag (h::hs) = heap_to_bag h ⊎ heaps_to_bag hs -/
def heap_to_bag : heap α → bag α
  | .Empty => EMPTY_BAG
  | .Tree x hs => BAG_INSERT x (heaps_to_bag hs)
/- HOL4: heap_to_bag Empty = {||} ∧ (∀x hs. heap_to_bag (Tree x hs) = BAG_INSERT x (heaps_to_bag hs)) ∧
  heaps_to_bag [] = {||} ∧ ∀hs h. heaps_to_bag (h::hs) = heap_to_bag h ⊎ heaps_to_bag hs -/
def heaps_to_bag : List (heap α) → bag α
  | [] => EMPTY_BAG
  | h :: hs => BAG_UNION (heap_to_bag h) (heaps_to_bag hs)
end
mutual
/- HOL4: (∀leq get_key. is_heap_ordered get_key leq Empty ⇔ T) ∧
  ∀x leq hs get_key.
    is_heap_ordered get_key leq (Tree x hs) ⇔
    EVERY (is_heap_ordered get_key leq) hs ∧ BAG_EVERY (λy. leq (get_key x) (get_key y)) (heaps_to_bag hs) -/
def is_heap_ordered (get_key : α → β) (leq : β → β → Prop) : heap α → Prop
  | .Empty => True
  | .Tree x hs => (Aux.is_heap_ordered_list get_key leq hs) ∧ (BAG_EVERY (fun y => leq (get_key x) (get_key y)) (heaps_to_bag hs))
/- HOL4: EVERY (is_heap_ordered get_key leq) (the instance used above) -/
def Aux.is_heap_ordered_list (get_key : α → β) (leq : β → β → Prop) : List (heap α) → Prop
  | [] => True
  | h :: hs => is_heap_ordered get_key leq h ∧ Aux.is_heap_ordered_list get_key leq hs
end
/- HOL4: empty = Empty -/
def empty : heap α :=
  Empty
/- HOL4: (is_empty Empty ⇔ T) ∧ (is_empty (Tree v v1) ⇔ F) -/
def is_empty : heap α → Prop
  | .Empty => True
  | .Tree v v1 => False
/- HOL4: merge get_key leq h Empty = h ∧ merge get_key leq Empty (Tree v6 v7) = Tree v6 v7 ∧
  merge get_key leq (Tree x hs1) (Tree y hs2) =
  if leq (get_key x) (get_key y) then Tree x (Tree y hs2::hs1) else Tree y (Tree x hs1::hs2) -/
def merge (get_key : α → β) (leq : β → β → Prop) : heap α → heap α → heap α
  | h, .Empty => h
  | .Empty, .Tree v6 v7 => Tree v6 v7
  | .Tree x hs1, .Tree y hs2 => if leq (get_key x) (get_key y) then Tree x ((Tree y hs2) :: hs1) else Tree y ((Tree x hs1) :: hs2)
/- HOL4: ∀get_key leq x h. insert get_key leq x h = merge get_key leq (Tree x []) h -/
def insert (get_key : α → β) (leq : β → β → Prop) (x : α) (h : heap α) : heap α :=
  merge get_key leq (Tree x []) h
/- HOL4: (∀leq get_key. merge_pairs get_key leq [] = Empty) ∧ (∀leq h get_key. merge_pairs get_key leq [h] = h) ∧
  ∀leq hs h2 h1 get_key.
    merge_pairs get_key leq (h1::h2::hs) = merge get_key leq (merge get_key leq h1 h2) (merge_pairs get_key leq hs) -/
def merge_pairs (get_key : α → β) (leq : β → β → Prop) : List (heap α) → heap α
  | [] => Empty
  | [h] => h
  | h1 :: (h2 :: hs) => merge get_key leq (merge get_key leq h1 h2) (merge_pairs get_key leq hs)
private structure find_min_outside (α : Type) where
  fn : α
/-- values of `find_min` at the arguments for which HOL4 saves no equation -/
private def find_min_out {α : Type}[Nonempty α] : find_min_outside α := Classical.choice ⟨⟨Classical.ofNonempty⟩⟩
/- HOL4: ∀x v0. find_min (Tree x v0) = x -/
def find_min [Nonempty α] : heap α → α
  | .Tree x v0 => x
  | .Empty => find_min_out.fn
private structure delete_min_outside (α β : Type) where
  fn : (α → β) → (β → β → Prop) → heap α
/-- values of `delete_min` at the arguments for which HOL4 saves no equation -/
private def delete_min_out {α β : Type} : delete_min_outside α β := Classical.choice ⟨⟨fun _ _ => .Empty⟩⟩
/- HOL4: ∀get_key leq x hs. delete_min get_key leq (Tree x hs) = merge_pairs get_key leq hs -/
def delete_min (get_key : α → β) (leq : β → β → Prop) : heap α → heap α
  | .Tree x hs => merge_pairs get_key leq hs
  | .Empty => delete_min_out.fn get_key leq
/- HOL4: ∀v. find_min_side v ⇔ v ≠ Empty ∧ ∃v0 x. v = Tree x v0 -/
def find_min_side (v : heap α) : Prop :=
  (v ≠ Empty) ∧ (∃ v0 x, v = (Tree x v0))
/- HOL4: ∀v3 v4 v. delete_min_side v3 v4 v ⇔ (∃hs x. v = Tree x hs) ∧ v ≠ Empty -/
def delete_min_side (v3 : α → β) (v4 : β → β → Prop) (v : heap α) : Prop :=
  (∃ hs x, v = (Tree x hs)) ∧ (v ≠ Empty)

mutual
/- HOL4: (∀t_'a_v. PAIRINGHEAP_HEAP_v t_'a_v Empty = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  (∀t_'a_v l a.
     PAIRINGHEAP_HEAP_v t_'a_v (Tree a l) =
     Conv (SOME (TypeStamp «Tree» 6 1)) [t_'a_v a; PAIRINGHEAP_HEAP_v_aux_1 t_'a_v l]) ∧
  (∀t_'a_v. PAIRINGHEAP_HEAP_v_aux_1 t_'a_v [] = Conv (SOME (TypeStamp «[]» 1 0)) []) ∧
  ∀t_'a_v t h.
    PAIRINGHEAP_HEAP_v_aux_1 t_'a_v (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [PAIRINGHEAP_HEAP_v t_'a_v h; PAIRINGHEAP_HEAP_v_aux_1 t_'a_v t] -/
def PAIRINGHEAP_HEAP_v (t_'a_v : α → v) : heap α → v
  | .Empty => Conv (some (TypeStamp (mlit "Empty") 6 0)) []
  | .Tree a l => Conv (some (TypeStamp (mlit "Tree") 6 1)) [t_'a_v a, PAIRINGHEAP_HEAP_v_aux_1 t_'a_v l]
/- HOL4: (∀t_'a_v. PAIRINGHEAP_HEAP_v t_'a_v Empty = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  (∀t_'a_v l a.
     PAIRINGHEAP_HEAP_v t_'a_v (Tree a l) =
     Conv (SOME (TypeStamp «Tree» 6 1)) [t_'a_v a; PAIRINGHEAP_HEAP_v_aux_1 t_'a_v l]) ∧
  (∀t_'a_v. PAIRINGHEAP_HEAP_v_aux_1 t_'a_v [] = Conv (SOME (TypeStamp «[]» 1 0)) []) ∧
  ∀t_'a_v t h.
    PAIRINGHEAP_HEAP_v_aux_1 t_'a_v (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [PAIRINGHEAP_HEAP_v t_'a_v h; PAIRINGHEAP_HEAP_v_aux_1 t_'a_v t] -/
def PAIRINGHEAP_HEAP_v_aux_1 (t_'a_v : α → v) : List (heap α) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [PAIRINGHEAP_HEAP_v t_'a_v h, PAIRINGHEAP_HEAP_v_aux_1 t_'a_v t]
end
mutual
/- HOL4: (∀a v. PAIRINGHEAP_HEAP_TYPE a Empty v ⇔ v = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ a v.
    PAIRINGHEAP_HEAP_TYPE a (Tree x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Tree» 6 1)) [v1_1; v1_2] ∧ a x_2_x2_1_ v1_1 ∧
      LIST_TYPE (PAIRINGHEAP_HEAP_TYPE a) x_1_x2_2_ v1_2 -/
def PAIRINGHEAP_HEAP_TYPE (a : α → v → Prop) : heap α → v → Prop
  | .Empty, v => v = (Conv (some (TypeStamp (mlit "Empty") 6 0)) [])
  | .Tree x_2_x2_1_ x_1_x2_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Tree") 6 1)) [v1_1, v1_2])) ∧ ((a x_2_x2_1_ v1_1) ∧ (Aux.PAIRINGHEAP_HEAP_TYPE_list a x_1_x2_2_ v1_2))
/- HOL4: LIST_TYPE (PAIRINGHEAP_HEAP_TYPE a) (the instance used above) -/
def Aux.PAIRINGHEAP_HEAP_TYPE_list (a : α → v → Prop) : List (heap α) → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ PAIRINGHEAP_HEAP_TYPE a x y ∧ Aux.PAIRINGHEAP_HEAP_TYPE_list a xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
end
/- HOL4: empty_v, specified by the saved theorem PAIRINGHEAP_HEAP_TYPE a empty empty_v (which determines it) -/
def empty_v : v := PAIRINGHEAP_HEAP_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: PairingHeap_env =
  write_cons «Tree» (2,TypeStamp «Tree» 6 1) (write_cons «Empty» (0,TypeStamp «Empty» 6 0) ListProg_env_81) -/
def PairingHeap_env : sem_env v :=
  write_cons (mlit "Tree") (2, TypeStamp (mlit "Tree") 6 1) (write_cons (mlit "Empty") (0, TypeStamp (mlit "Empty") 6 0) ListProg_env_81)
/- HOL4: PairingHeap_env_0 = write «empty» empty_v PairingHeap_env -/
def PairingHeap_env_0 : sem_env v :=
  write (mlit "empty") empty_v PairingHeap_env
/- HOL4: is_empty_v =
  Closure (merge_env PairingHeap_env_0 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Empty»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_empty_v : v :=
  Closure (merge_env PairingHeap_env_0 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: PairingHeap_env_1 = write «is_empty» is_empty_v PairingHeap_env_0 -/
def PairingHeap_env_1 : sem_env v :=
  write (mlit "is_empty") is_empty_v PairingHeap_env_0
/- HOL4: merge_v =
  Closure (merge_env PairingHeap_env_1 init_env) «v5»
    (Fun «v6»
       (Fun «v7»
          (Fun «v8»
             (Mat (Var (Short «v8»))
                [(Pcon (SOME (Short «Empty»)) [],Var (Short «v7»));
                 (Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»],
                  Mat (Var (Short «v7»))
                    [(Pcon (SOME (Short «Empty»)) [],Con (SOME (Short «Tree»)) [Var (Short «v4»); Var (Short «v3»)]);
                     (Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
                      If
                        (App Opapp
                           [App Opapp [Var (Short «v6»); App Opapp [Var (Short «v5»); Var (Short «v2»)]];
                            App Opapp [Var (Short «v5»); Var (Short «v4»)]])
                        (Con (SOME (Short «Tree»))
                           [Var (Short «v2»);
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «Tree»)) [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v1»)]])
                        (Con (SOME (Short «Tree»))
                           [Var (Short «v4»);
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «Tree»)) [Var (Short «v2»); Var (Short «v1»)]; Var (Short «v3»)]]))])])))) -/
def merge_v : v :=
  Closure (merge_env PairingHeap_env_1 init_env) (mlit "v5") (ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.App ast.Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]]) (ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))]]))])]))))
/- HOL4: PairingHeap_env_2 = write «merge» merge_v PairingHeap_env_1 -/
def PairingHeap_env_2 : sem_env v :=
  write (mlit "merge") merge_v PairingHeap_env_1
/- HOL4: insert_v =
  Closure (merge_env PairingHeap_env_2 init_env) «v1»
    (Fun «v3»
       (Fun «v4»
          (Fun «v2»
             (App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v1»)]; Var (Short «v3»)];
                    Con (SOME (Short «Tree»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]; Var (Short «v2»)])))) -/
def insert_v : v :=
  Closure (merge_env PairingHeap_env_2 init_env) (mlit "v1") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "[]"))) []]], ast.Var (Short (mlit "v2"))]))))
/- HOL4: PairingHeap_env_3 = write «insert» insert_v PairingHeap_env_2 -/
def PairingHeap_env_3 : sem_env v :=
  write (mlit "insert") insert_v PairingHeap_env_2
/- HOL4: merge_pairs_v =
  Recclosure (merge_env PairingHeap_env_3 init_env)
    [(«merge_pairs»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Empty»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v5»)]; Var (Short «v6»)];
                          App Opapp
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v5»)]; Var (Short «v6»)];
                                Var (Short «v4»)]; Var (Short «v2»)]];
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «merge_pairs»); Var (Short «v5»)]; Var (Short «v6»)];
                          Var (Short «v1»)]])])])))] «merge_pairs» -/
def merge_pairs_v : v :=
  Recclosure (merge_env PairingHeap_env_3 init_env) [((mlit "merge_pairs"), (mlit "v5"), ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "Empty"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge_pairs")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]])])])))] (mlit "merge_pairs")
/- HOL4: PairingHeap_env_4 = write «merge_pairs» merge_pairs_v PairingHeap_env_3 -/
def PairingHeap_env_4 : sem_env v :=
  write (mlit "merge_pairs") merge_pairs_v PairingHeap_env_3
/- HOL4: find_min_v =
  Closure (merge_env PairingHeap_env_4 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def find_min_v : v :=
  Closure (merge_env PairingHeap_env_4 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v2")))])
/- HOL4: PairingHeap_env_5 = write «find_min» find_min_v PairingHeap_env_4 -/
def PairingHeap_env_5 : sem_env v :=
  write (mlit "find_min") find_min_v PairingHeap_env_4
/- HOL4: delete_min_v =
  Closure (merge_env PairingHeap_env_5 init_env) «v3»
    (Fun «v4»
       (Fun «v»
          (Mat (Var (Short «v»))
             [(Pcon (SOME (Short «Empty»)) [],Raise (Con (SOME (Short «Bind»)) []));
              (Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
               App Opapp
                 [App Opapp [App Opapp [Var (Short «merge_pairs»); Var (Short «v3»)]; Var (Short «v4»)];
                  Var (Short «v1»)])]))) -/
def delete_min_v : v :=
  Closure (merge_env PairingHeap_env_5 init_env) (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge_pairs")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))])])))
/- HOL4: PairingHeap_env_6 = write «delete_min» delete_min_v PairingHeap_env_5 -/
def PairingHeap_env_6 : sem_env v :=
  write (mlit "delete_min") delete_min_v PairingHeap_env_5
/- HOL4: ∀ffi po.
    PairingHeap_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def PairingHeap_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    PairingHeap_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def PairingHeap_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_merge_code : ast.exp
  temp_is_empty_code : ast.exp
  temp_insert_code : ast.exp
  temp_find_min_code : ast.exp
  temp_empty_code : ast.exp
  temp_delete_min_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: PairingHeap$@temp____merge_code____ : exp -/
def temp_merge_code : ast.exp := temporaryCode.temp_merge_code
/- HOL4: PairingHeap$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: PairingHeap$@temp____insert_code____ : exp -/
def temp_insert_code : ast.exp := temporaryCode.temp_insert_code
/- HOL4: PairingHeap$@temp____find_min_code____ : exp -/
def temp_find_min_code : ast.exp := temporaryCode.temp_find_min_code
/- HOL4: PairingHeap$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: PairingHeap$@temp____delete_min_code____ : exp -/
def temp_delete_min_code : ast.exp := temporaryCode.temp_delete_min_code

/- HOL4: PAIRINGHEAP_HEAP_TYPE a empty empty_v -/
end PairingHeap

namespace Aux.M7PartC
open PairingHeap HOL mlstring ast «namespace» semanticPrimitives
open ml_translator hiding Eq And

theorem heapList {α : Type} (a : α → v → Prop) (xs : List (heap α)) :
    PairingHeap.Aux.PAIRINGHEAP_HEAP_TYPE_list a xs = LIST_TYPE (PAIRINGHEAP_HEAP_TYPE a) xs := by
  induction xs <;> funext w <;>
    simp [PairingHeap.Aux.PAIRINGHEAP_HEAP_TYPE_list, LIST_TYPE, *]

theorem heapTree {α : Type} {a : α → v → Prop} {env : sem_env v} {x : α} {xs : List (heap α)}
    {e d : exp} (h : getName env.c (mlit "Tree") = some (2,TypeStamp (mlit "Tree") 6 1))
    (hx : Eval env e (a x)) (hs : Eval env d (LIST_TYPE (PAIRINGHEAP_HEAP_TYPE a) xs)) :
    Eval env (Con (some (Short (mlit "Tree"))) [e,d]) (PAIRINGHEAP_HEAP_TYPE a (Tree x xs)) :=
  conTwo h hx hs (fun u t hu ht => ⟨u,t,rfl,hu,by rw [heapList]; exact ht⟩)

end Aux.M7PartC

namespace PairingHeap
open _root_.Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

theorem empty_v_thm (a : α → v → Prop) : PAIRINGHEAP_HEAP_TYPE a empty empty_v := by
  simp [PAIRINGHEAP_HEAP_TYPE, empty, empty_v, PAIRINGHEAP_HEAP_v]

/- HOL4: (PAIRINGHEAP_HEAP_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) :
    Arrow (PAIRINGHEAP_HEAP_TYPE a) BOOL is_empty is_empty_v := by
  apply closure
  intro h w hw
  cases h with
  | Empty =>
    rw [PAIRINGHEAP_HEAP_TYPE] at hw
    subst w
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_BOOL_T _
  | Tree x xs =>
    obtain ⟨u,t,rfl,_,_⟩ := hw
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_BOOL_F _

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ PAIRINGHEAP_HEAP_TYPE a ⟶ PAIRINGHEAP_HEAP_TYPE a ⟶ PAIRINGHEAP_HEAP_TYPE a) merge merge_v -/
theorem merge_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (PAIRINGHEAP_HEAP_TYPE a) (Arrow (PAIRINGHEAP_HEAP_TYPE a) (PAIRINGHEAP_HEAP_TYPE a))))
      merge merge_v := by
  apply closure
  intro key k hk
  apply Eval_Fun
  intro c le hc
  apply Eval_Fun
  intro l h₁ hl
  apply Eval_Fun
  intro r h₂ hr
  cases h₂ with
  | Empty =>
    rw [PAIRINGHEAP_HEAP_TYPE] at hr
    subst r
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval hl rfl
  | Tree y ys =>
    obtain ⟨v₂,t₂,rfl,hy,hys⟩ := hr
    rw [heapList] at hys
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    cases h₁ with
    | Empty =>
      rw [PAIRINGHEAP_HEAP_TYPE] at hl
      subst l
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      exact heapTree rfl (variableEval hy rfl) (variableEval hys rfl)
    | Tree x xs =>
      obtain ⟨v₁,t₁,rfl,hx,hxs⟩ := hl
      rw [heapList] at hxs
      refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
      rw [merge]
      refine branch (applyArg (call (hc (key x)) rfl (call (hk x) rfl (variableEval hx rfl)))
        (call (hk y) rfl (variableEval hy rfl))) ?_ ?_
      · intro _
        exact heapTree rfl (variableEval hx rfl) (consEval rfl
          (heapTree rfl (variableEval hy rfl) (variableEval hys rfl)) (variableEval hxs rfl))
      · intro _
        exact heapTree rfl (variableEval hy rfl) (consEval rfl
          (heapTree rfl (variableEval hx rfl) (variableEval hxs rfl)) (variableEval hys rfl))

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ a ⟶ PAIRINGHEAP_HEAP_TYPE a ⟶ PAIRINGHEAP_HEAP_TYPE a) insert insert_v -/
theorem insert_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (PAIRINGHEAP_HEAP_TYPE a) (PAIRINGHEAP_HEAP_TYPE a))))
      insert insert_v := by
  apply closure
  intro key k hk
  apply Eval_Fun
  intro c le hc
  apply Eval_Fun
  intro u x hx
  apply Eval_Fun
  intro t h ht
  rw [insert]
  exact applyArg (applyArg (applyArg (call (merge_v_thm a b key) rfl (variableEval hk rfl))
    (variableEval hc rfl)) (heapTree rfl (variableEval hx rfl)
      (nilEval (PAIRINGHEAP_HEAP_TYPE a) rfl))) (variableEval ht rfl)

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ LIST_TYPE (PAIRINGHEAP_HEAP_TYPE a) ⟶ PAIRINGHEAP_HEAP_TYPE a) merge_pairs merge_pairs_v -/
theorem merge_pairs_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (LIST_TYPE (PAIRINGHEAP_HEAP_TYPE a)) (PAIRINGHEAP_HEAP_TYPE a)))
      merge_pairs merge_pairs_v := by
  apply arrow3
  intro key le hs
  induction hs using merge_pairs.induct with
  | case1 =>
    apply recur
    intro k hk
    apply funStep
    intro c hc
    apply funStep
    intro t ht
    rw [LIST_TYPE] at ht
    subst t
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl (by rw [merge_pairs, PAIRINGHEAP_HEAP_TYPE])
  | case2 h =>
    apply recur
    intro k hk
    apply funStep
    intro c hc
    apply funStep
    intro t ht
    obtain ⟨x,y,rfl,hx,hy⟩ := ht
    rw [LIST_TYPE] at hy
    subst y
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact variableEval hx rfl
  | case3 h₁ h₂ hs ih =>
    apply recur
    intro k hk
    apply funStep
    intro c hc
    apply funStep
    intro t ht
    obtain ⟨x,y,rfl,hx,hy⟩ := ht
    obtain ⟨z,u,rfl,hz,hu⟩ := hy
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    rw [merge_pairs]
    exact applyArg (applyArg (applyArg (call (merge_v_thm a b key) rfl (variableEval hk rfl))
      (variableEval hc rfl)) (applyArg (applyArg (applyArg (call (merge_v_thm a b key) rfl
        (variableEval hk rfl)) (variableEval hc rfl)) (variableEval hx rfl)) (variableEval hz rfl)))
      (appStep (appStep (call ih rfl (variableEval hk rfl)) (variableEval hc rfl)) (variableEval hu rfl))

/- HOL4: hypotheses: PRECONDITION (find_min_side v)
   conclusion: (Eq (PAIRINGHEAP_HEAP_TYPE a) v ⟶ a) find_min find_min_v -/
theorem find_min_v_thm [Nonempty α] (a : α → v → Prop) (v : heap α) :
    PRECONDITION (find_min_side v) →
    Arrow (ml_translator.Eq (PAIRINGHEAP_HEAP_TYPE a) v) a find_min find_min_v := by
  rintro ⟨_,xs,x,rfl⟩
  apply closure
  rintro h w ⟨rfl,hw⟩
  obtain ⟨u,t,rfl,hx,_⟩ := hw
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  exact variableEval hx rfl

/- HOL4: hypotheses: PRECONDITION (delete_min_side v3 v4 v)
   conclusion: (Eq (a ⟶ b) v3 ⟶ Eq (b ⟶ b ⟶ BOOL) v4 ⟶ Eq (PAIRINGHEAP_HEAP_TYPE a) v ⟶ PAIRINGHEAP_HEAP_TYPE a) delete_min
  delete_min_v -/
theorem delete_min_v_thm (a : α → v → Prop) (b : β → v → Prop)
    (v3 : α → β) (v4 : β → β → Prop) (v : heap α) :
    PRECONDITION (delete_min_side v3 v4 v) →
    Arrow (ml_translator.Eq (Arrow a b) v3) (Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) v4)
      (Arrow (ml_translator.Eq (PAIRINGHEAP_HEAP_TYPE a) v) (PAIRINGHEAP_HEAP_TYPE a)))
      delete_min delete_min_v := by
  rintro ⟨⟨xs,x,rfl⟩,_⟩
  apply closure
  rintro key k ⟨rfl,hk⟩
  apply Eval_Fun
  rintro c le ⟨rfl,hc⟩
  apply Eval_Fun
  rintro w h ⟨rfl,hw⟩
  obtain ⟨u,t,rfl,_,ht⟩ := hw
  rw [heapList] at ht
  refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
  rw [delete_min]
  exact applyArg (applyArg (call (merge_pairs_v_thm a b _) rfl (variableEval hk rfl))
    (variableEval hc rfl)) (variableEval ht rfl)

/- HOL4: !get_key leq h1 h2.
  heap_to_bag (merge get_key leq h1 h2) =
  BAG_UNION (heap_to_bag h1) (heap_to_bag h2) -/
theorem merge_bag : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : heap α),
    heap_to_bag (merge get_key leq h1 h2) = BAG_UNION (heap_to_bag h1) (heap_to_bag h2) := by
  intro k R a b
  funext z
  cases a <;> cases b <;> simp [merge, heap_to_bag, BAG_UNION, EMPTY_BAG]
  split <;> simp only [heap_to_bag, heaps_to_bag, BAG_INSERT, BAG_UNION] <;> grind

/- HOL4: !get_key leq h1 h2.
  WeakLinearOrder leq ∧
  is_heap_ordered get_key leq h1 ∧
  is_heap_ordered get_key leq h2
  ⇒
  is_heap_ordered get_key leq (merge get_key leq h1 h2) -/
theorem merge_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : heap α),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2 →
      is_heap_ordered get_key leq (merge get_key leq h1 h2) := by
  intro k R a b
  rintro ⟨ord, ha, hb⟩
  have link : ∀ x y (xs ys : List (heap α)), R (k x) (k y) →
      is_heap_ordered k R (Tree x xs) → is_heap_ordered k R (Tree y ys) →
      is_heap_ordered k R (Tree x (Tree y ys :: xs)) := by
    intro x y xs ys e hx hy
    rw [is_heap_ordered] at hx ⊢
    rw [Aux.is_heap_ordered_list, heaps_to_bag]
    refine ⟨⟨hy, hx.1⟩, ?_⟩
    intro z hz
    by_cases h : z = y
    · exact h.symm ▸ e
    by_cases hz' : BAG_IN z (heaps_to_bag xs)
    · exact hx.2 _ hz'
    rw [is_heap_ordered] at hy
    apply ord.1.2.2 _ _ _ e (hy.2 _ ?_)
    simp only [BAG_IN, BAG_UNION, heap_to_bag, BAG_INSERT, if_neg h] at *
    omega
  cases a with
  | Empty => cases b <;> exact hb
  | Tree x xs =>
    cases b with
    | Empty => exact ha
    | Tree y ys =>
      rw [merge]
      split
      · exact link _ _ _ _ ‹_› ha hb
      · rename_i e
        exact link _ _ _ _ ((okasaki_misc.WeakLinearOrder_neg _ _ _ ord).mp e).1 hb ha

/- HOL4: !h get_key leq x.
  heap_to_bag (insert get_key leq x h) = BAG_INSERT x (heap_to_bag h) -/
theorem insert_bag : ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop) (x : α),
    heap_to_bag (insert get_key leq x h) = BAG_INSERT x (heap_to_bag h) := by
  intro h k R x
  rw [insert, merge_bag]
  funext z
  by_cases e : z = x <;> simp [heap_to_bag, heaps_to_bag, BAG_INSERT, EMPTY_BAG, BAG_UNION, e, Nat.add_comm]

/- HOL4: !get_key leq x h.
  WeakLinearOrder leq ∧ is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (insert get_key leq x h) -/
theorem insert_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (x : α) (h : heap α),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h →
      is_heap_ordered get_key leq (insert get_key leq x h) := by
  rintro k R x h ⟨ord, hh⟩
  apply merge_heap_ordered
  exact ⟨ord, by simp [is_heap_ordered, Aux.is_heap_ordered_list, BAG_EVERY, BAG_IN, heaps_to_bag, EMPTY_BAG], hh⟩

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧ (h ≠ Empty) ∧ is_heap_ordered get_key leq h
  ⇒
  BAG_IN (find_min h) (heap_to_bag h) ∧
  (!y. BAG_IN y (heap_to_bag h) ⇒ leq (get_key (find_min h)) (get_key y)) -/
theorem find_min_correct [Nonempty α] : ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ heap.Empty ∧ is_heap_ordered get_key leq h →
      BAG_IN (find_min h) (heap_to_bag h) ∧
      ∀ y, BAG_IN y (heap_to_bag h) → leq (get_key (find_min h)) (get_key y) := by
  rintro h k R ⟨ord, ne, inv⟩
  cases h with
  | Empty => contradiction
  | Tree x hs =>
    rw [is_heap_ordered] at inv
    rw [find_min, heap_to_bag]
    refine ⟨by simp [BAG_IN, BAG_INSERT], ?_⟩
    intro y hy
    by_cases e : y = x
    · subst y; exact ord.1.1 _
    · apply inv.2
      simpa [BAG_IN, BAG_INSERT, e] using hy

/- HOL4: !get_key leq hs. heap_to_bag (merge_pairs get_key leq hs) = heaps_to_bag hs -/
theorem merge_pairs_bag : ∀ (get_key : α → β) (leq : β → β → Prop) (hs : List (heap α)),
    heap_to_bag (merge_pairs get_key leq hs) = heaps_to_bag hs := by
  intro k R hs
  induction hs using merge_pairs.induct with
  | case1 => simp [merge_pairs, heap_to_bag, heaps_to_bag]
  | case2 h => funext z; simp [merge_pairs, heaps_to_bag, BAG_UNION, EMPTY_BAG]
  | case3 h g hs ih =>
    rw [merge_pairs, merge_bag, merge_bag, ih, heaps_to_bag, heaps_to_bag]
    funext z
    simp [BAG_UNION, Nat.add_assoc]

/- HOL4: !get_key leq hs.
  WeakLinearOrder leq ∧ EVERY (is_heap_ordered get_key leq) hs
  ⇒
  is_heap_ordered get_key leq (merge_pairs get_key leq hs) -/
theorem merge_pairs_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (hs : List (heap α)),
    WeakLinearOrder leq ∧ EVERY (is_heap_ordered get_key leq) hs →
      is_heap_ordered get_key leq (merge_pairs get_key leq hs) := by
  intro k R hs
  induction hs using merge_pairs.induct with
  | case1 => simp [merge_pairs, is_heap_ordered]
  | case2 h => exact fun h => h.2.1
  | case3 h g hs ih =>
    rintro ⟨ord, all⟩
    rw [merge_pairs]
    exact merge_heap_ordered _ _ _ _ ⟨ord, merge_heap_ordered _ _ _ _
      ⟨ord, all.1, all.2.1⟩, ih ⟨ord, all.2.2⟩⟩

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧ (h ≠ Empty) ∧ is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (delete_min get_key leq h) ∧
  (heap_to_bag (delete_min get_key leq h) =
   BAG_DIFF (heap_to_bag h) (EL_BAG (find_min h))) -/
theorem delete_min_correct [Nonempty α] : ∀ (h : heap α) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ heap.Empty ∧ is_heap_ordered get_key leq h →
      is_heap_ordered get_key leq (delete_min get_key leq h) ∧
      heap_to_bag (delete_min get_key leq h) = BAG_DIFF (heap_to_bag h) (EL_BAG (find_min h)) := by
  rintro h k R ⟨ord, ne, inv⟩
  cases h with
  | Empty => contradiction
  | Tree x hs =>
    rw [is_heap_ordered] at inv
    rw [delete_min, merge_pairs_bag, heap_to_bag, find_min, okasaki_misc.BAG_DIFF_INSERT2]
    refine ⟨merge_pairs_heap_ordered _ _ _ ⟨ord, ?_⟩, rfl⟩
    have aux := inv.1
    clear inv ne
    induction hs with
    | nil => trivial
    | cons a l ih =>
      rw [Aux.is_heap_ordered_list] at aux
      exact ⟨aux.1, ih aux.2⟩

/- HOL4: !get_key leq h. delete_min_side get_key leq h = (h ≠ Empty) -/
theorem delete_min_side_thm : ∀ (get_key : α → β) (leq : β → β → Prop) (h : heap α),
    delete_min_side get_key leq h ↔ h ≠ heap.Empty := by
  intro k R h
  cases h <;> simp [delete_min_side]

/- HOL4: !h. find_min_side h = (h ≠ Empty) -/
theorem find_min_side_thm : ∀ h : heap α, find_min_side h ↔ h ≠ heap.Empty := by
  intro h
  cases h <;> simp [find_min_side]

end PairingHeap

